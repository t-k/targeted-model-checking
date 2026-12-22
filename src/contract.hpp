#pragma once
#include "backend.hpp"
#include "common.hpp"
#include "generated/TmcCore.h"
#include "ir_driver.hpp"
#include "pal_parser.hpp"
#include "pulse_cache.hpp"
#include <deque>
#include <optional>
#include <set>

struct ProofKeys {
    string pulse, backend;
    fs::path prepared;
    std::optional<bool> checked;
};

static ProofKeys proof_dependencies(const fs::path &bin,bool independent) {
    if (!getenv("PAL_ROOT") && !getenv("HOME"))
        throw runtime_error("missing PAL_ROOT");
    fs::path root = getenv("PAL_ROOT") ? string(getenv("PAL_ROOT"))
                                       : string(getenv("HOME")) + "/.local/share/toolchains/pal";
    auto environment = pal_contract::environmentKey(root);
    std::set<fs::path> files{root/"test/include/pal.h", program("pal"), bin/"tmc-prove", bin/"tmc"};
    string hashes = environment;
    for (auto &file : files)
        hashes += digest(file.string()) + digest(read_file(file));
    auto engine = independent ? bin/"tmc-ir" : program("cbmc");
    string backend = digest(engine.string()) + digest(read_file(engine));
    if (independent)
        backend += digest(read_file(fs::path(LLVM_ROOT)/"bin/clang"));
    auto recipe = bin/"tmc-prepare-pal";
    fs::path prepared;
    if (fs::is_regular_file(recipe)) {
        auto recipeHash = digest(read_file(recipe));
        prepared = bin/"pal-checked"/digest(environment + recipeHash);
        hashes += recipeHash;
    }
    return {digest(hashes), digest(backend), prepared, {}};
}

namespace pal_contract {
struct Proof {
    Module module;
    fs::path record, pulseRecord;
    string expected, pulseExpected;
    // Ensure the child is reaped before temporary inputs and logs are deleted, even on exceptions.
    std::optional<Temp> generated, log;
    std::optional<Child> child;
    bool reused = false;

    void start(const fs::path &script, const string &source, ProofKeys &keys) {
        Temp input(".tmc",".c");
        input.write(source);
        generated.emplace(".tmc",".fst");
        log.emplace(".tmc");
        if (run({"/bin/sh",script,"translate",input.path,module.name,
                 std::to_string(module.conditions.size()),generated->path},log->path)) {
            std::cerr << read_file(log->path);
            throw runtime_error("PAL proof failed");
        }
        auto text = read_file(generated->path);
        if (text.empty())
            throw runtime_error("missing generated Pulse module");
        auto key = digest("pulse1" + keys.pulse + digest(module.name) + digest(text));
        pulseRecord = fs::path(".tmc") / (key + ".pulse");
        pulseExpected = digest("verified:" + key);
        reused = fs::exists(pulseRecord) && read_file(pulseRecord)==pulseExpected;
        if (reused)
            return;
        if (!keys.checked)
            keys.checked = checkedLibrary(keys.prepared);
        std::vector<string> command{"/bin/sh",script,"verify",generated->path,module.name};
        if (*keys.checked)
            command.push_back(keys.prepared);
        child.emplace(command,log->path);
    }

    void finish(const fs::path &bin, bool independent, bool quiet = false) {
        std::ostream &diag = quiet ? std::cerr : std::cout;
        if (!generated) {
            diag << "PAL HIT " << module.name << '\n';
            return;
        }
        if (reused)
            diag << "PULSE HIT " << module.name << '\n';
        bool verified = child && child->finish()==0;
        if (child && !verified) {
            std::cerr << read_file(log->path);
            throw runtime_error("PAL proof failed");
        }
        // Independently of PAL translation, also check equivalence of the expression actually linked.
        Temp miter(".tmc", independent ? ".c" : ".i");
        miter.write(module.equivalence());
        bool equivalent = false;
        if (independent) {
            // Do not let user independent-engine timeouts abort internal PAL equivalence checks.
            struct TimeoutSuspend {
                bool had = false;
                string saved;
                TimeoutSuspend() {
                    if (const char *v = std::getenv("TMC_INDEP_TIMEOUT_MS")) {
                        had = true;
                        saved = v;
                        unsetenv("TMC_INDEP_TIMEOUT_MS");
                    }
                }
                ~TimeoutSuspend() {
                    if (had)
                        setenv("TMC_INDEP_TIMEOUT_MS", saved.c_str(), 1);
                }
            } suspend;
            verdict::Policy quietPolicy;
            quietPolicy.json = quiet;
            equivalent = ir::drive({miter.path},{},{"tmc_compare"},"8",false,bin,{},nullptr,false,false,quietPolicy)==0;
        } else {
            auto cbmcPath = program("cbmc");
            {
                Temp ver(".tmc");
                if (run({cbmcPath, "--version"}, ver.path))
                    throw runtime_error("failed to query cbmc version");
                auto vtext = read_file(ver.path);
                if (!cbmcVersionSupported(vtext))
                    throw runtime_error("cbmc 6.11 or newer is required");
            }
            equivalent = run({cbmcPath, miter.path, "--function", "tmc_compare"}, log->path)==0 &&
                         read_file(log->path).find("VERIFICATION SUCCESSFUL") != string::npos;
        }
        auto publication = TmcCore_palPublish(reused,verified,equivalent);
        if (!publication) {
            if (!independent)
                std::cerr << read_file(log->path);
            throw runtime_error(independent ? "LLVM equivalence proof failed" : "CBMC equivalence proof failed");
        }
        if (publication==2)
            publish(pulseRecord, pulseExpected);
        publish(record, expected);
        diag << "PROVED " << module.name << '\n';
    }
};

inline string library(const std::vector<fs::path> &paths, bool full, const fs::path &bin,
                      bool independent, bool stats, bool quiet = false) {
    if (paths.empty())
        return {};
    std::set<string> names;
    string out = typedefs();
    ProofKeys keys;
    auto script = bin / "tmc-prove";
    std::deque<Proof> pending;
    size_t running = 0, peak = 0;
    auto finish = [&] {
        auto &job = pending.front();
        if (job.child)
            --running;
        job.finish(bin,independent,quiet);
        pending.pop_front();
    };
    for (auto &path : paths) {
        auto source = read_file(path);
        if (fs::exists(path.parent_path() / "pal.h") || fs::exists(".tmc/pal.h") || source.size() > 65536)
            throw runtime_error("unsupported PAL module");
        auto module = Parser(source).parse();
        if (!names.insert(module.name).second)
            throw runtime_error("duplicate PAL function: " + module.name);
        out += module.function(module.name,!full,true);
        if (full)
            continue;
        if (keys.pulse.empty())
            keys = proof_dependencies(bin,independent);
        auto key = digest("pal2" + digest(source) + keys.pulse + keys.backend);
        auto &job = pending.emplace_back();
        job.module = std::move(module);
        job.record = fs::path(".tmc") / (key + ".pal");
        job.expected = digest("proved:" + key);
        if (fs::exists(job.record) && read_file(job.record)==job.expected)
            continue;
        // PAL inputs are mutually independent; check equivalence and publish proof records in the specified order.
        while (running>=4)
            finish();
        job.start(script,source,keys);
        if (job.child)
            peak = std::max(peak,++running);
    }
    if (stats && keys.checked.value_or(false))
        std::cerr << "pal dependencies=checked\n";
    if (stats && !full)
        std::cerr << "pal workers=" << peak << '\n';
    while (!pending.empty())
        finish();
    return out;
}
} // namespace pal_contract
