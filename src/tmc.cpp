#include "contract.hpp"
#include "native.hpp"
#include "budget.hpp"
#include "watchdog.hpp"
#include "backend.hpp"
#include "ir_driver.hpp"
#include "progress.hpp"
#include "verdict_json.hpp"
#include <algorithm>
#include <cctype>
#include <optional>

static std::optional<unsigned> parseTimeoutMs(const string &val) {
    if (val.empty() || val.size() > 9 || (val.size() > 1 && val[0] == '0') ||
        val.find_first_not_of("0123456789") != string::npos)
        return std::nullopt;
    return static_cast<unsigned>(std::stoul(val));
}

static void help() {
    std::cout <<
        "tmc - targeted model checker for C\n"
        "\n"
        "Usage:\n"
        "  tmc [options] FILE.c [FUNCTION ...]\n"
        "  tmc [--timeout-ms N] --cbmc [CBMC options and files ...]\n"
        "\n"
        "Options must precede FILE.c. Without FUNCTION, main is verified.\n"
        "\n"
        "Engines:\n"
        "  --engine NAME              auto (default), native, llvm, independent, cbmc, or smt\n"
        "                             auto falls back to CBMC for UNKNOWN entries when cbmc is installed;\n"
        "                             independent never uses CBMC\n"
        "  --cbmc ...                 Pass all remaining arguments directly to cbmc\n"
        "\n"
        "Input:\n"
        "  --function NAME            Add an entry function (repeatable; same as a positional FUNCTION)\n"
        "  --unit FILE.c              Link an additional C source file (repeatable)\n"
        "  --pal MODULE.c             Add a PAL-verified module for substitution (repeatable)\n"
        "  -IPATH, -DNAME[=VALUE]     Preprocessor flags (no space after -I or -D)\n"
        "\n"
        "Bounds and budgets:\n"
        "  --unwind N                 Loop and recursion bound (default 8)\n"
        "  --induct                   Try inductive proofs for loops, arrays, and grids\n"
        "  --timeout-ms N             Wall-clock budget for the whole run; finished entries are kept\n"
        "  --indep-timeout-ms N       Per-entry budget of the independent engine (0 = unlimited)\n"
        "  --max-steps N              Instruction limit per entry (default 250000)\n"
        "  --max-paths N              Pending path limit per entry (default 2048)\n"
        "  --max-objects N            Memory object limit per entry (default 65536)\n"
        "  --max-spurious-wakeups N   Limit spurious condition-variable wakeups per thread (default unlimited;\n"
        "                             LLVM engine only); proofs then assume no thread sees more than N\n"
        "  --object-bits N            Object bits forwarded to CBMC (1..63)\n"
        "\n"
        "Checks:\n"
        "  --unsigned-overflow-check  Report unsigned integer wraparound as FAIL\n"
        "  --strict-subobject-bounds  Also narrow bounds of initial struct members (LLVM engine only)\n"
        "  --fail-on-vacuous          Report vacuous proofs as FAIL\n"
        "  --unwind-as-unknown        Report an exhausted unwind bound as UNKNOWN instead of FAIL\n"
        "\n"
        "CBMC backend:\n"
        "  --interval                 Run goto-instrument interval analysis\n"
        "  --loop-contracts           Apply loop contracts with goto-instrument\n"
        "  --full                     Disable caching and substitution\n"
        "\n"
        "Output:\n"
        "  --json                     Print a JSON report on stdout\n"
        "  --stats                    Print solver and cache statistics on stderr\n"
        "  --version                  Print the version and exit\n"
        "  --help                     Print this help and exit\n"
        "\n"
        "Exit codes (highest precedence first):\n"
        "  2    Invalid arguments, compilation error, or tool failure\n"
        "  10   FAIL: at least one entry has a counterexample\n"
        "  124  UNKNOWN: unsupported construct or exhausted budget\n"
        "  0    PASS or HIT (cached pass) for every entry\n";
}

static verdict::Policy scanPolicy(int argc, char **argv) {
    verdict::Policy p;
    p.maxSpuriousWakeups = ir::maxSpuriousWakeups();
    for (int i = 1; i < argc && argv[i][0] == '-'; ++i) {
        string opt = argv[i];
        if (opt == "--cbmc")
            break;
        if (opt == "--json") {
            p.json = true;
        } else if (opt == "--induct") {
            p.induct = true;
        } else if (opt == "--fail-on-vacuous") {
            p.failOnVacuous = true;
        } else if (opt == "--unwind-as-unknown") {
            p.unwindAsUnknown = true;
        } else if (opt == "--unwind" && i + 1 < argc && argv[i + 1][0] != '-') {
            string v = argv[++i];
            if (!v.empty() && v.size() <= 9 && v[0] != '0' &&
                v.find_first_not_of("0123456789") == string::npos)
                p.unwindBound = static_cast<unsigned>(std::stoul(v));
        } else if (opt == "--max-spurious-wakeups" && i + 1 < argc && argv[i + 1][0] != '-') {
            if (auto limit = parseTimeoutMs(argv[++i]))
                p.maxSpuriousWakeups = *limit;
        } else if ((opt == "--engine" || opt == "--pal" || opt == "--unit" || opt == "--function" ||
                    opt == "--object-bits" || opt == "--indep-timeout-ms" || opt == "--timeout-ms" ||
                    opt == "--max-steps" || opt == "--max-paths" || opt == "--max-objects") &&
                   i + 1 < argc && argv[i + 1][0] != '-') {
            ++i;
        }
    }
    return p;
}

static void emitJsonDone(const verdict::Policy &policy, int exitCode,
                         const std::vector<verdict::Record> &records, string_view err = {}) {
    string payload = verdict::formatJson(policy, exitCode, records, err);
    if (const char *outFile = std::getenv("TMC_JSON_OUT_FILE"); outFile && *outFile) {
        publish(fs::path(outFile), std::to_string(exitCode) + "\n" + payload);
        return;
    }
    std::cout.write(payload.data(), static_cast<std::streamsize>(payload.size()));
    std::cout.flush();
}

static int failArg(const verdict::Policy &policy, string_view msg) {
    if (policy.json)
        emitJsonDone(policy, 2, {}, msg);
    else
        std::cerr << "tmc: " << msg << "\nusage: tmc [options] FILE.c [FUNCTION ...] (see tmc --help)\n";
    return 2;
}

// Explain why a parsed command line cannot run; empty when it is acceptable.
static string invalidCombination(const string &engine, const Backend &backend, bool strictSubobject,
                                 bool limitSpurious) {
    bool cbmcOnly = backend.full || backend.needs_goto();
    if (engine != "auto" && engine != "native" && engine != "llvm" && engine != "independent" && engine != "cbmc" &&
        engine != "smt")
        return "invalid --engine: " + engine + " (expected auto, native, llvm, independent, cbmc, or smt)";
    if ((engine == "llvm" || engine == "independent") && cbmcOnly)
        return "--full, --interval, and --loop-contracts need the CBMC backend and cannot be used with --engine " + engine;
    if (backend.full && (engine == "native" || backend.smt || backend.needs_goto()))
        return "--full cannot be combined with --engine native, --engine smt, --interval, or --loop-contracts";
    if (strictSubobject && (cbmcOnly || engine == "cbmc" || engine == "native" || backend.smt))
        return "strict subobject bounds (--strict-subobject-bounds or TMC_STRICT_SUBOBJECT_BOUNDS) need the LLVM engine";
    if (limitSpurious && (cbmcOnly || engine == "cbmc" || engine == "native" || backend.smt))
        return "--max-spurious-wakeups (or TMC_MAX_SPURIOUS_WAKEUPS) needs the LLVM engine";
    return {};
}

// CBMC and its SAT solver are optional; explain why the automatic fallback cannot run, or return nothing if it can.
static string fallbackProblem() {
    for (const char *tool : {"cbmc", "cadical"}) {
        try {
            program(tool);
        } catch (const std::exception &) {
            return string(tool) + " not found in PATH";
        }
    }
    return cbmcProblem(program("cbmc"));
}

static void reorderRecords(std::vector<verdict::Record> &records, const std::vector<string> &order) {
    if (records.size() <= 1)
        return;
    std::vector<verdict::Record> sorted;
    sorted.reserve(records.size());
    std::vector<bool> used(records.size(), false);
    for (const auto &name : order) {
        for (size_t j = 0; j < records.size(); ++j) {
            if (!used[j] && records[j].entry == name) {
                used[j] = true;
                sorted.push_back(std::move(records[j]));
                break;
            }
        }
    }
    for (size_t j = 0; j < records.size(); ++j)
        if (!used[j])
            sorted.push_back(std::move(records[j]));
    records = std::move(sorted);
}

static int worker(int argc, char **argv) {
    verdict::Policy policy = scanPolicy(argc, argv);
    std::vector<verdict::Record> records;
    std::vector<string> origEntries;
    verdict::Journal journal;
    try {
    journal.openFromEnvironment();
    string engine = "auto";
    bool stats = false, induct = false, strictSubobject = false;
    Backend backend;
    bool &full = backend.full;
    std::vector<string> entries;
    std::vector<fs::path> modules;
    string bound = "8";
    std::optional<unsigned> indepTimeoutMs;
    int i = 1;
    while (i < argc && argv[i][0] == '-') {
        string option = argv[i++];
        if (option == "--full")
            full = true;
        else if (option == "--pal" && i < argc)
            modules.emplace_back(argv[i++]);
        else if (option == "--interval")
            backend.intervals = true;
        else if (option == "--loop-contracts")
            backend.contracts = true;
        else if (option == "--unsigned-overflow-check")
            backend.unsignedOverflow = true;
        else if (option == "--strict-subobject-bounds") {
            strictSubobject = true;
        } else if (option == "--object-bits" && i < argc) {
            string val = argv[i++];
            if (val.empty() || val.size() > 2 || val[0] == '0' ||
                val.find_first_not_of("0123456789") != string::npos)
                return failArg(policy, "invalid --object-bits: " + val + " (expected 1..63)");
            unsigned long parsed = std::stoul(val);
            if (parsed == 0 || parsed >= 64)
                return failArg(policy, "invalid --object-bits: " + val + " (expected 1..63)");
            backend.objectBits = val;
        } else if (option == "--indep-timeout-ms" && i < argc) {
            string val = argv[i++];
            auto parsed = parseTimeoutMs(val);
            if (!parsed)
                return failArg(policy, "invalid --indep-timeout-ms: " + val + " (expected 0..999999999)");
            indepTimeoutMs = *parsed;
        } else if (option == "--max-spurious-wakeups" && i < argc) {
            string val = argv[i++];
            auto parsed = parseTimeoutMs(val);
            if (!parsed)
                return failArg(policy, "invalid --max-spurious-wakeups: " + val + " (expected 0..999999999)");
            policy.maxSpuriousWakeups = *parsed;
            if (setenv("TMC_MAX_SPURIOUS_WAKEUPS", std::to_string(*parsed).c_str(), 1))
                throw runtime_error("setenv");
        } else if (option == "--unit" && i < argc)
            backend.units.emplace_back(argv[i++]);
        else if (option == "--function" && i < argc)
            entries.emplace_back(argv[i++]);
        else if (option.size() > 2 && (option.substr(0, 2) == "-D" || option.substr(0, 2) == "-I"))
            backend.flags.push_back(option);
        else if (option == "--stats")
            stats = true;
        else if (option == "--induct")
            induct = true;
        else if (option == "--json")
            policy.json = true;
        else if (option == "--fail-on-vacuous")
            policy.failOnVacuous = true;
        else if (option == "--unwind-as-unknown")
            policy.unwindAsUnknown = true;
        else if (option == "--engine" && i < argc)
            engine = argv[i++];
        else if (option == "--timeout-ms" && i < argc)
            ++i;
        else if (option == "--cbmc" && (i == 2 || (i == 4 && string(argv[1]) == "--timeout-ms"))) {
            string path = program("cbmc");
            argv[i - 1] = path.data();
            execv(path.c_str(), argv + i - 1);
            throw runtime_error("cannot execute cbmc");
        } else if (option == "--unwind") {
            if (i >= argc || argv[i][0] == '-')
                return failArg(policy, "missing --unwind value");
            bound = argv[i++];
        } else if (option == "--max-steps" || option == "--max-paths" || option == "--max-objects") {
            if (i >= argc || argv[i][0] == '-')
                return failArg(policy, "missing " + option + " value");
            string val = argv[i++];
            errno = 0;
            char *end = nullptr;
            unsigned long long parsed = std::strtoull(val.c_str(), &end, 10);
            if (val.empty() || !std::all_of(val.begin(), val.end(), [](unsigned char c) { return std::isdigit(c); }) ||
                errno != 0 || end != val.c_str() + val.size() || parsed == 0)
                return failArg(policy, "invalid " + option + ": " + val + " (expected a positive integer)");
            const char *envName = option == "--max-steps" ? "TMC_MAX_STEPS"
                                : option == "--max-paths" ? "TMC_MAX_PATHS" : "TMC_MAX_OBJECTS";
            setenv(envName, std::to_string(parsed).c_str(), 1);
        } else if (option == "--version") {
            std::cout << "tmc 0.12.0\n";
            return 0;
        } else {
            if (option == "--help") {
                help();
                return 0;
            }
            if (option == "-I" || option == "-D")
                return failArg(policy, "option " + option + " needs its value attached, as in " +
                                           (option == "-I" ? "-Iinclude" : "-DNAME=VALUE"));
            return failArg(policy, "invalid option: " + option);
        }
    }
    backend.smt = engine == "smt";
    bool irEnabled = engine == "llvm" || engine == "independent";
    bool effectiveStrict = strictSubobject || ir::strictSubobjectBoundsEnabled();
    // The limit applies no matter whether an option or the environment set it; only the LLVM engine honors it.
    bool limitSpurious = policy.maxSpuriousWakeups.has_value();
    if (auto why = invalidCombination(engine, backend, effectiveStrict, limitSpurious); !why.empty())
        return failArg(policy, why);
    if (bound.empty() || bound.size() > 9 || bound[0] == '0' || bound.find_first_not_of("0123456789") != string::npos)
        return failArg(policy, "invalid --unwind: " + bound + " (expected 1..999999999)");
    if (i == argc)
        return failArg(policy, "missing input file");
    if (strictSubobject) {
        if (setenv("TMC_STRICT_SUBOBJECT_BOUNDS", "1", 1))
            throw runtime_error("setenv");
    }
    if (policy.failOnVacuous) {
        if (setenv("TMC_REQUIRE_QUALIFIER", "1", 1))
            throw runtime_error("setenv");
    } else {
        unsetenv("TMC_REQUIRE_QUALIFIER");
    }
    policy.unwindBound = static_cast<unsigned>(std::stoul(bound));
    policy.induct = induct;
    fs::path src = argv[i++];
    if (src.extension() != ".c")
        throw runtime_error("expected .c input: " + src.string());
    for (int at = i; at < argc; ++at)
        if (argv[at][0] == '-')
            return failArg(policy, "option " + string(argv[at]) + " must be placed before the input file " + src.string());
    for (const auto *files : {&backend.units, &modules})
        for (const auto &path : *files)
            if (!fs::exists(path))
                throw runtime_error("cannot open file: " + path.string());
    if (!fs::exists(src))
        throw runtime_error("cannot open file: " + src.string());
    entries.insert(entries.end(), argv + i, argv + argc);
    if (entries.empty())
        entries.push_back("main");
    for (auto &name : entries)
        if (name.empty() || !std::all_of(name.begin(), name.end(),
                                         [](unsigned char c) { return std::isalnum(c) || c == '_'; }))
            throw runtime_error("invalid entry point: " + name);
    origEntries = entries;
    journal.append("plan", entries);

    auto self = string(argv[0]).find('/') == string::npos ? program(argv[0]) : fs::canonical(argv[0]);
    if (setenv("TMC_PARENT_PID", std::to_string(getpid()).c_str(), 1))
        throw runtime_error("setenv");
    fs::create_directories(".tmc");
    if (indepTimeoutMs) {
        if (setenv("TMC_INDEP_TIMEOUT_MS", std::to_string(*indepTimeoutMs).c_str(), 1))
            throw runtime_error("setenv");
    } else {
        const char *env = getenv("TMC_INDEP_TIMEOUT_MS");
        bool validEnv = env && parseTimeoutMs(env).has_value();
        if (!validEnv) {
            if (engine == "auto") {
                if (setenv("TMC_INDEP_TIMEOUT_MS", "10000", 1))
                    throw runtime_error("setenv");
            } else {
                unsetenv("TMC_INDEP_TIMEOUT_MS");
            }
        }
    }
    if (!full && !effectiveStrict && engine != "llvm" && engine != "cbmc" && !backend.required() && modules.empty()) {
        try {
            journal.append("stage", {"native"});
            int rc = native::check(read_file(src), entries, policy.unwindBound, induct, stats, self, policy,
                                   policy.json ? &records : nullptr, &journal);
            if (policy.json)
                emitJsonDone(policy, rc, records);
            return rc;
        } catch (const native::Unsupported &) {
            records.clear();
            if (stats)
                std::cerr << "native: unsupported translation unit or inconclusive solver\n";
        }
    }
    if (engine == "native") {
        if (policy.json) {
            for (const auto &entry : entries)
                records.push_back({entry, "UNKNOWN", "native", false, "none", "unknown",
                                   "unsupported", policy.unwindBound, "unsupported translation unit or inconclusive solver"});
            emitJsonDone(policy, 124, records);
        } else {
            std::cerr << "UNKNOWN native\n";
        }
        return 124;
    }
    bool attemptIR = irEnabled || (engine=="auto" && !full && !backend.needs_goto());
    auto library=pal_contract::library(modules,full,self.parent_path(),attemptIR,stats,policy.json);
    int status=0;
    if(attemptIR) {
        journal.append("stage", {"llvm"});
        if(induct || stats) std::cerr<<(induct ? "llvm: induction with bounded fallback, unwind=" : "llvm: bounded verification, unwind=")<<bound<<'\n';
        auto sources=backend.units;
        sources.insert(sources.begin(),src);
        std::vector<string> deferred;
        bool noFallback = irEnabled || effectiveStrict || limitSpurious;
        status=ir::drive(sources,backend.flags,entries,induct ? bound+"i" : bound,stats,self.parent_path(),library,
                         noFallback?nullptr:&deferred,true,backend.unsignedOverflow,policy,
                         policy.json ? &records : nullptr,
                         {&journal, fallbackProblem});
        if(noFallback || deferred.empty() || status==2) {
            if (policy.json) {
                reorderRecords(records, origEntries);
                emitJsonDone(policy, status, records, status == 2 ? "ir verification error" : "");
            }
            return status;
        }
        entries=std::move(deferred);
    }
    if (stats || induct)
        std::cerr << "cbmc: bounded verification, unwind=" << bound << '\n';
    Temp log(".tmc");
    backend.prepare(src, library, self.parent_path(), bound);
    auto base = full ? string() : "tmc2" + digest(read_file(self)) + digest(backend.identity);
    string cbmcEngine = backend.smt ? "smt" : "cbmc";
    string cbmcQual = "bounded, unwind=" + bound;
    journal.append("stage", {cbmcEngine});
    verdict::Reporter reporter{policy, policy.json ? &records : nullptr, &journal};

    for (auto &entry : entries) {
        auto key = digest(base + entry);
        auto file = fs::path(".tmc") / (key + ".ok");
        auto marker = digest("success:" + key);
        if (!full && fs::exists(file) && read_file(file) == marker) {
            reporter.finish(verdict::passOutcome(entry, cbmcEngine, true, cbmcQual, policy), std::cout);
            continue;
        }
        int rc = backend.verify(entry, bound, log.path);
        string report = read_file(log.path);
        if (rc == 0 && report.find("VERIFICATION SUCCESSFUL") != string::npos) {
            if (!full)
                publish(file, marker);
            reporter.finish(verdict::passOutcome(entry, cbmcEngine, false, cbmcQual, policy), std::cout);
        } else {
            bool failure = rc == 10 && report.find("VERIFICATION FAILED") != string::npos;
            if (!failure) {
                if (policy.json) {
                    records.push_back({entry, "ERROR", cbmcEngine, false, "none", "unknown",
                                       "tool_error", policy.unwindBound, report});
                    reorderRecords(records, origEntries);
                    emitJsonDone(policy, 2, records, "cbmc verification error");
                } else {
                    std::cout << "ERROR " << entry << '\n' << report;
                }
                return 2;
            }
            string reason = verdict::classifyCbmcFailReason(report);
            bool asUnknown = verdict::isUnwindingReason(reason) && policy.unwindAsUnknown;
            verdict::Outcome outcome;
            outcome.status = asUnknown ? 124 : 10;
            outcome.record = {entry, asUnknown ? "UNKNOWN" : "FAIL", cbmcEngine, false,
                              "none", "reachable", reason, policy.unwindBound, report};
            outcome.text = asUnknown ? "UNKNOWN " + entry + " (unwinding assertion)\n" : "FAIL " + entry + '\n' + report;
            status = verdict::mergeStatus(status, outcome.status);
            reporter.finish(outcome, std::cout);
        }
    }
    if (policy.json) {
        reorderRecords(records, origEntries);
        emitJsonDone(policy, status, records);
    }
    return status;
} catch (const std::exception &e) {
    if (policy.json) {
        reorderRecords(records, origEntries);
        emitJsonDone(policy, 2, records, e.what());
    } else {
        std::cerr << "tmc: " << e.what() << '\n';
    }
    return 2;
}
}

// Combine what the stopped worker finished with UNKNOWN for the rest.
static int reportTimeout(const verdict::Policy &policy, const fs::path &progressFile) {
    if (policy.failOnVacuous)
        setenv("TMC_REQUIRE_QUALIFIER", "1", 1);
    const char *what = "global timeout exceeded";
    progress::Settled settled;
    try {
        settled = progress::settleAfterTimeout(progressFile, policy);
    } catch (const std::exception &e) {
        std::cerr << "tmc: cannot recover finished entries: " << e.what() << '\n';
        settled = {};
    }
    if (policy.json) {
        std::vector<verdict::Record> records;
        for (auto &outcome : settled.outcomes)
            records.push_back(outcome.record);
        verdict::emitJson(std::cout, policy, settled.status, records, what);
        return settled.status;
    }
    for (size_t i = 0; i < settled.outcomes.size(); ++i)
        if (!settled.printed[i])
            std::cout << settled.outcomes[i].text;
    std::cout.flush();
    return settled.status;
}

int main(int argc, char **argv) {
    unsetenv(verdict::Journal::variable);
    unsetenv("TMC_TEMP");
    unsetenv("TMC_PARENT_PID");
    unsetenv("TMC_LIFETIME_FD");
    unsetenv("TMC_JSON_OUT_FILE");
    unsetenv("TMC_REQUIRE_QUALIFIER");
    verdict::Policy prePolicy = scanPolicy(argc, argv);
    unsigned timeout = 0;
    bool passthrough = false;
    for (int i = 1; i < argc && argv[i][0] == '-'; ++i) {
        string opt = argv[i];
        if (opt == "--cbmc") {
            passthrough = true;
            break;
        }
        if (opt == "--version" || opt == "--help") {
            passthrough = true;
            continue;
        }
        if (opt == "--engine" || opt == "--pal" || opt == "--unit" || opt == "--function" ||
            opt == "--unwind" || opt == "--object-bits" || opt == "--indep-timeout-ms" ||
            opt == "--max-steps" || opt == "--max-paths" || opt == "--max-objects" ||
            opt == "--max-spurious-wakeups") {
            if (i + 1 >= argc || argv[i + 1][0] == '-')
                return failArg(prePolicy, "missing " + opt + " value");
            ++i;
            continue;
        }
        if (opt != "--timeout-ms")
            continue;
        if (++i >= argc)
            return failArg(prePolicy, "missing --timeout-ms value");
        string value = argv[i];
        if (value.empty() || value.size() > 9 || value[0] == '0' ||
            value.find_first_not_of("0123456789") != string::npos || timeout)
            return failArg(prePolicy, timeout ? "--timeout-ms given more than once"
                                              : "invalid --timeout-ms: " + value + " (expected 1..999999999)");
        timeout = std::stoul(value);
    }
    if (passthrough)
        return worker(argc, argv);
    auto runSupervised = [&](unsigned limit, const fs::path &outFile, const fs::path &progressFile) {
        if (prePolicy.json && !outFile.empty())
            setenv("TMC_JSON_OUT_FILE", outFile.c_str(), 1);
        bool timedOut = false;
        int rc = supervised(limit, argc, argv, worker, true, &timedOut);
        if (timedOut)
            return reportTimeout(prePolicy, progressFile);
        if (prePolicy.json && !outFile.empty()) {
            std::error_code dec;
            string payload;
            bool ok = false;
            try {
                if (fs::exists(outFile, dec)) {
                    string raw = read_file(outFile);
                    auto nl = raw.find('\n');
                    if (nl != string::npos && raw.substr(0, nl) == std::to_string(rc) && nl + 1 < raw.size()) {
                        payload = raw.substr(nl + 1);
                        ok = true;
                    }
                }
            } catch (...) {
                ok = false;
            }
            fs::remove(outFile, dec);
            if (ok) {
                std::cout.write(payload.data(), static_cast<std::streamsize>(payload.size()));
                std::cout.flush();
            } else {
                verdict::emitJson(std::cout, prePolicy, rc, {}, "worker terminated abnormally");
            }
        }
        return rc;
    };
    if (!timeout) {
        if (!prePolicy.json)
            return supervised(0, argc, argv, worker, true);
        std::error_code tec;
        auto tmpDir = fs::temp_directory_path(tec);
        if (tec) {
            verdict::emitJson(std::cout, prePolicy, 2, {}, "temp directory unavailable");
            return 2;
        }
        string runDir = (tmpDir / "tmc-json.XXXXXX").string();
        if (!mkdtemp(runDir.data())) {
            verdict::emitJson(std::cout, prePolicy, 2, {}, "mkdtemp failed");
            return 2;
        }
        int rc = runSupervised(0, fs::path(runDir) / "json.out", {});
        fs::remove_all(runDir, tec);
        return rc;
    }
    // Ensure the supervisor cleans up only this run's scratch directory even if the child dies by signal.
    std::error_code ec;
    fs::create_directories(".tmc", ec);
    if (ec) {
        if (prePolicy.json)
            verdict::emitJson(std::cout, prePolicy, 2, {}, ".tmc: " + ec.message());
        else
            std::cerr << "tmc: .tmc: " << ec.message() << '\n';
        return 2;
    }
    auto scratch = fs::absolute(".tmc/run.XXXXXX", ec).string();
    if (ec || !mkdtemp(scratch.data())) {
        string msg = ".tmc/run: " + (ec ? ec.message() : std::error_code(errno, std::generic_category()).message());
        if (prePolicy.json)
            verdict::emitJson(std::cout, prePolicy, 2, {}, msg);
        else
            std::cerr << "tmc: " << msg << '\n';
        return 2;
    }
    int rc = 2;
    auto progressFile = fs::path(scratch) / "progress";
    bool envOk = !setenv(verdict::Journal::variable, progressFile.c_str(), 1) && !setenv("TMC_TEMP", scratch.c_str(), 1) && !setenv("TMPDIR", scratch.c_str(), 1);
    if (envOk && !tmc_watchdog::parseTimeoutMs(getenv("TMC_HELPER_TIMEOUT_MS"))) {
        unsigned helperLimit = timeout <= tmc_watchdog::maxTimeoutMs - 5000 ? timeout + 5000 : tmc_watchdog::maxTimeoutMs;
        envOk = !setenv("TMC_HELPER_TIMEOUT_MS", std::to_string(helperLimit).c_str(), 1);
    }
    if (envOk)
        rc = runSupervised(timeout, prePolicy.json ? fs::path(scratch) / "json.out" : fs::path{}, progressFile);
    else if (prePolicy.json)
        verdict::emitJson(std::cout, prePolicy, 2, {}, "setenv failed");
    else
        std::perror("tmc: setenv");
    fs::remove_all(scratch, ec);
    if (ec)
        std::cerr << "Cannot remove temporary directory: " << scratch << '\n';
    return rc;
}
