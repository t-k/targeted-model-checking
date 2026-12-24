#pragma once
#include "cprover_contracts.hpp"
#include "ir_cache.hpp"
#include "ir_batch.hpp"
#include "ir_identity.hpp"
#include "verdict_json.hpp"
#include <memory>
#include <map>
#include <optional>
#include <fcntl.h>
#include <set>
#include <z3.h>

namespace ir {

#ifdef __APPLE__
// Pipe SDK stdout directly to the helper; accept results only if both processes exit cleanly.
inline bool compileWithSdk(const std::vector<string> &command, const fs::path &log) {
    struct Pipe {
        int fd[2] = {-1,-1};
        ~Pipe() { for (int f : fd) if (f>=0) close(f); }
    } channel;
    if (pipe(channel.fd))
        throw runtime_error("SDK pipe");
    auto &[reader,writer] = channel.fd;
    for (int &fd : channel.fd) {
        // Avoid colliding with transfer descriptors even if the caller closed stdin/stdout/stderr.
        if (fd<=2) {
            int copy = fcntl(fd,F_DUPFD_CLOEXEC,3);
            if (copy<0)
                throw runtime_error("SDK descriptor");
            close(fd);
            fd = copy;
        } else if (fcntl(fd,F_SETFD,FD_CLOEXEC)) {
            throw runtime_error("SDK descriptor");
        }
    }
    Child compiler(command,log,{},Streams{reader,-1});
    close(reader);
    reader = -1;
    try {
        Child sdk({"/usr/bin/xcrun","--show-sdk-path"},{},{},Streams{-1,writer});
        close(writer);
        writer = -1;
        return sdk.finish()==0 && compiler.finish()==0;
    } catch (...) {
        if (writer>=0) {
            close(writer);
            writer = -1;
        }
        throw;
    }
}
#endif

// An entry without a verdict because the verifier itself failed. It never affects the verdicts of other entries.
inline verdict::Outcome errorOutcome(const string &entry, const string &why, const verdict::Policy &policy) {
    verdict::Outcome out;
    out.status = 2;
    out.record = {entry, "ERROR", "llvm", false, "none", "unknown", "tool_error", policy.unwindBound, why};
    out.text = errorLine(entry, why);
    return out;
}

// Turn one verifier reply into a verdict, publishing its caches when it passed. Empty when the reply is not acceptable.
inline std::optional<verdict::Outcome> settleReply(int rc, string report, const string &entry, const string &stamp,
                                                   const InputProof &proof, const verdict::Policy &policy,
                                                   bool commit = true) {
    string qualifier;
    if (rc == 0 && acceptSlice(report, stamp, entry, commit, &qualifier)) {
        if (commit)
            proof.save(qualifier);
        return verdict::passOutcome(entry, "llvm", report.rfind("HIT " + entry, 0) == 0, qualifier, policy);
    }
    verdict::Outcome out;
    if (rc == 10 && report.rfind("FAIL " + entry + "\n", 0) == 0) {
        string reason = verdict::classifyIrFailReason(report);
        bool asUnknown = verdict::isUnwindingReason(reason) && policy.unwindAsUnknown;
        out.status = asUnknown ? 124 : 10;
        out.record = {entry, asUnknown ? "UNKNOWN" : "FAIL", "llvm", false,
                      "none", "reachable", reason, policy.unwindBound, report};
        out.text = !asUnknown ? report
                 : "UNKNOWN " + entry + " (" +
                       (reason == "recursion_bound" ? "recursion bound" : "unwinding assertion") + ")\n";
        return out;
    }
    if (rc == 124) {
        string detail = verdict::extractIrUnknownDetail(report, entry);
        out.status = 124;
        out.record = {entry, "UNKNOWN", "llvm", false, "none", "unknown",
                      verdict::classifyIrUnknownReason(detail), policy.unwindBound, detail};
        out.text = report;
        return out;
    }
    return std::nullopt;
}

// Everything the supervisor needs to accept replies that a batch helper finished before the global deadline.
struct Batch {
    string stamp;
    std::vector<string> bitcode;
    std::vector<std::pair<string, string>> replies; // Entry name and reply path.

    std::vector<string> encode() const {
        std::vector<string> out{stamp, std::to_string(bitcode.size())};
        out.insert(out.end(), bitcode.begin(), bitcode.end());
        for (auto &[entry, path] : replies)
            out.insert(out.end(), {entry, path});
        return out;
    }
    static std::optional<Batch> decode(const std::vector<string> &f) {
        if (f.size() < 2)
            return std::nullopt;
        size_t units = std::strtoul(f[1].c_str(), nullptr, 10);
        if (units > f.size() - 2 || (f.size() - 2 - units) % 2)
            return std::nullopt;
        Batch out;
        out.stamp = f[0];
        out.bitcode.assign(f.begin() + 2, f.begin() + 2 + units);
        for (size_t i = 2 + units; i < f.size(); i += 2)
            out.replies.emplace_back(f[i], f[i + 1]);
        return out;
    }

    // Turn one complete reply into a verdict. Empty when the entry has to count as unfinished.
    static std::optional<verdict::Outcome> settleOne(const string &entry, const string &text, const string &stamp,
                                                     const std::optional<string> &identity,
                                                     const verdict::Policy &policy) {
        const bool cached = text == "CACHED " + entry + "\n";
        const int rc = cached ? 0 : batchCode(text, entry);
        if (auto why = batchError(text, entry); !why.empty())
            return errorOutcome(entry, why, policy);
        // Only proofs depend on the exact inputs; counterexamples stand without them.
        if (rc == 0 && !identity)
            return std::nullopt;
        InputProof proof(identity.value_or(""), entry);
        if (cached) {
            string qualifier;
            if (!proof.known(&qualifier) || (policy.failOnVacuous && qualifier.empty()))
                return std::nullopt;
            return verdict::passOutcome(entry, "llvm", true, qualifier, policy);
        }
        auto report = text.substr(text.find('\n') + 1);
        std::optional<verdict::Outcome> outcome;
        try {
            outcome = settleReply(rc, report, entry, stamp, proof, policy);
        } catch (const std::exception &e) {
            // The verdict stands without its cache record; the next run verifies the entry again.
            std::cerr << "tmc: cannot cache the result of " << entry << ": " << e.what() << '\n';
            outcome = settleReply(rc, report, entry, stamp, proof, policy, false);
        }
        return outcome ? outcome : errorOutcome(entry, "verifier error", policy);
    }

    // The helper renames complete replies into place, so an empty or missing file means the entry was still running.
    // A problem with one entry leaves that entry unfinished and never affects the others.
    void settleFinished(const std::vector<string> &plan, const verdict::Policy &policy,
                        std::vector<verdict::Outcome> &done) const {
        auto attempt = [](const string &what, auto &&action) {
            try {
                action();
                return true;
            } catch (const std::exception &e) {
                std::cerr << "tmc: cannot recover " << what << ": " << e.what() << '\n';
                return false;
            }
        };
        std::map<string, long> open;
        for (auto &entry : plan)
            ++open[entry];
        for (auto &outcome : done)
            --open[outcome.record.entry];
        std::vector<std::pair<string, string>> finished;
        std::set<string> unsuccessful; // A proof of these entries must not hide another reply about them.
        for (auto &reply : replies) {
            const auto &entry = reply.first, &path = reply.second;
            std::error_code ec;
            if (!fs::exists(path, ec) || !fs::file_size(path, ec) || ec)
                continue;
            string text;
            if (!attempt(entry, [&] { text = read_file(path); })) {
                unsuccessful.insert(entry);
                continue;
            }
            if (text != "CACHED " + entry + "\n" && batchCode(text, entry))
                unsuccessful.insert(entry);
            finished.emplace_back(entry, std::move(text));
        }
        if (finished.empty())
            return;
        std::optional<string> identity;
        attempt("proofs", [&] {
            auto inputs = inputPrefix(stamp);
            for (auto &path : bitcode)
                inputs += digest(read_file(path));
            identity = std::move(inputs);
        });
        for (auto &reply : finished) {
            const auto &entry = reply.first, &text = reply.second;
            bool success = text == "CACHED " + entry + "\n" || batchCode(text, entry) == 0;
            if (open[entry] <= 0 || (success && unsuccessful.count(entry)))
                continue;
            std::optional<verdict::Outcome> outcome;
            attempt(entry, [&] { outcome = settleOne(entry, text, stamp, identity, policy); });
            if (!outcome)
                continue;
            --open[entry];
            done.push_back(std::move(*outcome));
        }
    }
};

// Optional collaborators of drive(); the defaults suit nested runs that must not report anything themselves.
struct DriveHooks {
    verdict::Journal *journal = nullptr;
    // Explain why the CBMC fallback is unavailable, if it is. Called at most once, when an entry needs the fallback.
    string (*fallbackProblem)() = nullptr;
};

// Fix the declaration location so temporary header paths do not perturb debug info.
inline int drive(const std::vector<fs::path> &sources, const std::vector<string> &flags,
                 const std::vector<string> &entries, const string &bound, bool stats, const fs::path &bin,
                 const string &library = {}, std::vector<string> *deferred = nullptr, bool allowBatch = true,
                 bool unsignedOverflow = false,
                 const verdict::Policy &policy = {},
                 std::vector<verdict::Record> *records = nullptr,
                 const DriveHooks &hooks = {}) {
    if (sources.empty() || entries.empty())
        return 2;
    fs::create_directories(".tmc");
    Temp decl(".tmc", ".h"), log(".tmc");
    decl.write("#line 1 \"<tmc.h>\"\n"
               "void __CPROVER_assert(_Bool, const char *);\n"
               "void __CPROVER_atomic_begin(void);\n"
               "void __CPROVER_atomic_end(void);\n"
               "void __CPROVER_assume(_Bool);\n"
               "_Bool __CPROVER_r_ok(const void *, unsigned long);\n"
               "_Bool __CPROVER_w_ok(const void *, unsigned long);\n"
               "unsigned long __CPROVER_OBJECT_SIZE(const void *);\n"
               "unsigned long __CPROVER_POINTER_OFFSET(const void *);\n"
               "_Bool __CPROVER_same_object(const void *, const void *);\n"
               "_Bool __CPROVER_SAME_OBJECT(const void *, const void *);\n"
               "_Bool __CPROVER_live_object(const void *);\n"
               "_Bool __CPROVER_LIVE_OBJECT(const void *);\n"
               "void __CPROVER_havoc_object(void *);\n"
               "void __CPROVER_havoc_slice(void *, unsigned long);\n"
               "_Bool __CPROVER_is_fresh(const void *, unsigned long);\n"
               "void __CPROVER_precondition(_Bool, const char *);\n"
               "void __tmc_assigns_begin(void);\n"
               "void __tmc_assigns_allow(const void *, unsigned long);\n"
               "void __tmc_assigns_allow_whole(const void *);\n"
               "void __tmc_assigns_end(void);\n"
               "_Bool __tmc_unsupported_quantifier(void);\n"
               "int __CPROVER_nondet_int(void);\n"
               "unsigned int __CPROVER_nondet_uint(void);\n"
               "long __CPROVER_nondet_long(void);\n"
               "unsigned long __CPROVER_nondet_ulong(void);\n"
               "long long __CPROVER_nondet_llong(void);\n"
               "unsigned long long __CPROVER_nondet_ullong(void);\n");

    std::vector<std::unique_ptr<Temp>> rewrittenTemps;
    std::vector<fs::path> effectiveSources;
    std::vector<string> perFileQuoteDir;
    bool anyRewritten = false;
    effectiveSources.reserve(sources.size());
    perFileQuoteDir.reserve(sources.size());
    for (const auto &srcPath : sources) {
        if (!fs::exists(srcPath)) {
            effectiveSources.push_back(srcPath);
            perFileQuoteDir.push_back("");
            continue;
        }
        auto text = read_file(srcPath);
        auto absDir = fs::absolute(srcPath).parent_path();
        auto [rewritten, changed] = rewriteCproverContracts(text, absDir.string());
        if (changed) {
            anyRewritten = true;
            fs::create_directories(".tmc/rw");
            auto t = std::make_unique<Temp>(".tmc/rw", ".c");
            t->write("#line 1 \"" + fs::absolute(srcPath).string() + "\"\n" + rewritten);
            effectiveSources.push_back(t->path);
            perFileQuoteDir.push_back(absDir.string());
            rewrittenTemps.push_back(std::move(t));
        } else {
            effectiveSources.push_back(srcPath);
            perFileQuoteDir.push_back("");
        }
    }

    auto clang = fs::path(LLVM_ROOT) / "bin/clang";
    auto mode = getenv("TMC_CLANG");
    bool combined = allowBatch && !(anyRewritten && sources.size() > 1) && fs::exists(bin/"tmc-clang") &&
                    (!mode || string_view(mode) != "external") && !getenv("CCC_OVERRIDE_OPTIONS");
    auto engine = bin / (combined ? "tmc-clang" : "tmc-ir");
    // Run the O1 frontend to emit lifetime markers while disabling LLVM optimization passes.
    string sanitize = unsignedOverflow
        ? "-fsanitize=array-bounds,signed-integer-overflow,unsigned-integer-overflow,shift,integer-divide-by-zero,vla-bound"
        : "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero,vla-bound";
    std::vector<string> options{clang, "-emit-llvm", "-c", "-O1", "-Xclang", "-disable-llvm-passes",
                                "-D__CPROVER__=1", "-ffp-contract=off", "-fno-builtin", "-fno-discard-value-names", "-gline-tables-only",
                                sanitize,
                                "-fsanitize-trap=all", "-include", fs::absolute(decl.path)};
#ifdef __APPLE__
    bool parallelSdk = combined && (!mode || string_view(mode)!="serial");
    string sdk;
    if (!parallelSdk) {
        if (run({"/usr/bin/xcrun", "--show-sdk-path"}, log.path))
            throw runtime_error("cannot locate macOS SDK");
        sdk = sdkPath(read_file(log.path));
        if (sdk.empty())
            throw runtime_error("missing macOS SDK path");
    }
    options.insert(options.end(), {"-isysroot", sdk});
#endif
    auto baseOptions=options;
    if (combined && anyRewritten && !perFileQuoteDir.empty() && !perFileQuoteDir[0].empty()) {
        options.push_back("-iquote");
        options.push_back(perFileQuoteDir[0]);
    }
    options.insert(options.end(), flags.begin(), flags.end());

    // Compile each translation unit once and share the verified bitcode across all entry points.
    std::vector<std::unique_ptr<Temp>> bitcode;
    // The supervisor recovers unreported results from these files, so they must outlive the last journal record.
    std::vector<std::unique_ptr<Temp>> replies;
    const auto stamp = engineStamp(engine, bound);
    string identity = inputPrefix(stamp);
    std::vector<std::pair<int,string>> results;
    std::set<string> unsuccessful;
    auto record = [&](const fs::path &path) {
        auto data = read_file(path);
        // On Darwin, bitcode begins with an LLVM wrapper header.
        if (data.compare(0, 4, "BC\xc0\xde") != 0 && data.compare(0, 4, "\xde\xc0\x17\x0b") != 0)
            throw runtime_error("missing LLVM bitcode");
        identity += digest(data);
    };
    if (combined) {
        std::unique_ptr<Temp> summary;
        auto count = sources.size();
        auto optionCount = std::to_string(options.size());
        if (!library.empty()) {
            // Pass only common options without -D or -I to the final summary unit.
            summary = std::make_unique<Temp>(".tmc",".c");
            summary->write(library);
            ++count;
            optionCount = "pal:" + std::to_string(baseOptions.size()) + ":" + optionCount;
        }
        if (stats)
            std::cerr << "clang batch units=" << count << " entries=" << entries.size() << '\n';
        std::vector<string> command{engine, bound, stats ? "1" : "0", optionCount,
                                    std::to_string(count)};
        command.insert(command.end(),options.begin(),options.end());
        for (size_t i=0; i<count; ++i) {
            const auto &source = i<effectiveSources.size() ? effectiveSources[i] : summary->path;
            bitcode.push_back(std::make_unique<Temp>(".tmc", ".bc"));
            command.insert(command.end(),{fs::absolute(source),bitcode.back()->path});
        }
        for (auto &entry : entries) {
            replies.push_back(std::make_unique<Temp>(".tmc"));
            command.insert(command.end(),{entry,replies.back()->path});
        }
        if (hooks.journal && hooks.journal->active()) {
            Batch plan{stamp, {}, {}};
            for (auto &bc : bitcode)
                plan.bitcode.push_back(bc->path);
            for (size_t i=0; i<entries.size(); ++i)
                plan.replies.emplace_back(entries[i],replies[i]->path);
            hooks.journal->append("batch",plan.encode());
        }
        bool success;
#ifdef __APPLE__
        if (parallelSdk) {
            command[4] = "+" + command[4];
            success = compileWithSdk(command,log.path);
        } else
#endif
            success = run(command,log.path)==0;
        if (!success) {
            std::cerr << "tmc: clang batch failed\n";
            return 2;
        }
        for (auto &bc : bitcode)
            record(bc->path);
        // Validate all replies before publishing so a partial invalid reply never leaves earlier entries marked passed.
        for (size_t i=0; i<entries.size(); ++i) {
            auto text = read_file(replies[i]->path);
            if (text=="CACHED "+entries[i]+"\n" && InputProof(identity,entries[i]).known()) {
                // Re-verify before publishing so a missing cache record never marks an unchecked entry as passed.
                results.emplace_back(0,"");
                continue;
            }
            int rc = batchCode(text,entries[i]);
            auto report = text.substr(text.find('\n')+1);
            auto copy = report;
            if (auto why = batchError(text,entries[i]); !why.empty()) {
                unsuccessful.insert(entries[i]);
                results.emplace_back(2,std::move(why));
                continue;
            }
            if (rc==2 || (rc==0 && !acceptSlice(copy,stamp,entries[i],false))) {
                std::cerr << "tmc: invalid result for " << entries[i] << '\n';
                return 2;
            }
            if (rc)
                unsuccessful.insert(entries[i]);
            results.emplace_back(rc,std::move(report));
        }
    }
    // Link in input order regardless of completion order; reap children before temporary files on failure.
    constexpr size_t batch = 4;
    for (size_t start = 0; !combined && start < effectiveSources.size(); start += batch) {
        std::vector<std::unique_ptr<Child>> jobs;
        std::vector<std::unique_ptr<Temp>> diagnostics;
        for (size_t i = start; i < effectiveSources.size() && i < start + batch; ++i) {
            bitcode.push_back(std::make_unique<Temp>(".tmc", ".bc"));
            auto cmd = baseOptions;
            if (!perFileQuoteDir[i].empty()) {
                cmd.push_back("-iquote");
                cmd.push_back(perFileQuoteDir[i]);
            }
            cmd.insert(cmd.end(), flags.begin(), flags.end());
            // Clang drops static functions that nothing references. With several units, another one could then provide
            // the entry in place of a static function of the same name; the PAL summaries form such a unit as well.
            if (effectiveSources.size() > 1 || !library.empty())
                cmd.insert(cmd.end(), {"-Xclang", "-femit-all-decls"});
            cmd.insert(cmd.end(), {"-o", bitcode.back()->path, "-x", "c", fs::absolute(effectiveSources[i])});
            diagnostics.push_back(std::make_unique<Temp>(".tmc"));
            jobs.push_back(std::make_unique<Child>(cmd, "/dev/null", "", Streams{-1, -1, diagnostics.back()->path}));
        }
        for (size_t i = 0; i < jobs.size(); ++i) {
            bool failed = jobs[i]->finish() != 0;
            std::cerr << presentDiagnostics(read_file(diagnostics[i]->path), failed);
            if (failed) {
                std::cerr << "tmc: clang failed for " << sources[start + i] << '\n';
                return 2;
            }
            record(bitcode[start+i]->path);
        }
    }

    if(!combined && !library.empty()) {
        // Compile in a separate translation unit so caller macros cannot alter verified summaries.
        Temp text(".tmc",".c");
        text.write(library);
        auto bc=std::make_unique<Temp>(".tmc",".bc");
        baseOptions.insert(baseOptions.end(),{"-o",bc->path,"-x","c","-"});
        if(run(baseOptions,log.path,text.path)) return 2;
        identity+="summary"+digest(read_file(bc->path));
        bitcode.push_back(std::move(bc));
    }

    verdict::Policy effective = policy;
    effective.unwindBound = static_cast<unsigned>(std::stoul(bound));
    verdict::Reporter reporter{effective, records, hooks.journal};
    int status = 0;
    std::optional<string> fallback;
    bool explained = false;
    std::vector<std::pair<string,string>> undecided; // Entries left to the fallback, with their replies.
    for (size_t index=0; index<entries.size(); ++index) {
        const auto &entry = entries[index];
        InputProof proof(identity,entry);
        // Prevent a passing reply for the same entry from hiding a counterexample or unknown result in another.
        if (combined && results[index].first==0 && unsuccessful.count(entry))
            continue;
        string cachedQual;
        if ((!combined || results[index].first==0) && proof.known(&cachedQual) &&
            !(policy.failOnVacuous && cachedQual.empty())) {
            auto hit = verdict::passOutcome(entry, "llvm", true, cachedQual, effective);
            status = verdict::mergeStatus(status, hit.status);
            reporter.finish(hit, std::cout);
            continue;
        }
        int rc;
        string report;
        if (combined) {
            rc = results[index].first;
            report = std::move(results[index].second);
        } else {
            std::vector<string> cmd{engine, bound, stats ? "1" : "0", entry};
            for (auto &bc : bitcode)
                cmd.push_back(bc->path);
            rc = run(cmd, log.path);
            report = read_file(log.path);
        }
        if (rc==124 && deferred && !fallback)
            fallback = hooks.fallbackProblem ? hooks.fallbackProblem() : string();
        if (rc==124 && deferred && fallback->empty()) {
            std::cerr << "tmc: CBMC fallback for " << entry << " after " << report;
            deferred->push_back(entry);
            undecided.emplace_back(entry, report);
            continue;
        }
        std::optional<verdict::Outcome> outcome;
        if (combined && rc==2) {
            outcome = errorOutcome(entry, report, effective);
        } else if (!(outcome = settleReply(rc, report, entry, stamp, proof, effective))) {
            std::cerr << "tmc-ir: error checking " << entry << " (exit " << rc << ")\n" << report;
            outcome = errorOutcome(entry, "verifier exited with status " + std::to_string(rc), effective);
        }
        if (rc==124 && deferred && !explained) {
            std::cerr << "tmc: " << *fallback << "; skipping the CBMC fallback and keeping "
                         "UNKNOWN results (install it, or pass --engine independent to silence this note)\n";
            explained = true;
        }
        status = verdict::mergeStatus(status, outcome->status);
        reporter.finish(*outcome, std::cout);
    }
    // The caller does not start the fallback after an error, so these entries keep what is known about them.
    for (auto &[entry, report] : undecided)
        if (status==2)
            reporter.finish(*settleReply(124, report, entry, stamp, InputProof(identity,entry), effective), std::cout);
    return status;
}
} // namespace ir
