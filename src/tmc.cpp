#include "contract.hpp"
#include "native.hpp"
#include "budget.hpp"
#include "watchdog.hpp"
#include "backend.hpp"
#include "ir_driver.hpp"
#include <algorithm>
#include <cctype>
#include <optional>

static std::optional<unsigned> parseTimeoutMs(const string &val) {
    if (val.empty() || val.size() > 9 || (val.size() > 1 && val[0] == '0') ||
        val.find_first_not_of("0123456789") != string::npos)
        return std::nullopt;
    return static_cast<unsigned>(std::stoul(val));
}

static void usage() {
    std::cerr
        << "usage: tmc [--timeout-ms N] [--indep-timeout-ms N] [--engine auto|native|llvm|independent|cbmc|smt] [--interval] "
           "[--loop-contracts] [--unsigned-overflow-check] [--strict-subobject-bounds] [--object-bits N] [--unit FILE.c] [--stats] [--induct] [--full] [--pal MODULE.c] "
           "[--unwind N] [--max-steps N] [--max-paths N] [--max-objects N] FILE.c [FUNCTION ...]\n";
}

static int worker(int argc, char **argv) try {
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
                val.find_first_not_of("0123456789") != string::npos) {
                usage();
                return 2;
            }
            unsigned long parsed = std::stoul(val);
            if (parsed == 0 || parsed >= 64) {
                usage();
                return 2;
            }
            backend.objectBits = val;
        } else if (option == "--indep-timeout-ms" && i < argc) {
            auto parsed = parseTimeoutMs(argv[i++]);
            if (!parsed) {
                usage();
                return 2;
            }
            indepTimeoutMs = *parsed;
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
        else if (option == "--engine" && i < argc)
            engine = argv[i++];
        else if (option == "--timeout-ms" && i < argc)
            ++i;
        else if (option == "--cbmc" && (i == 2 || (i == 4 && string(argv[1]) == "--timeout-ms"))) {
            string path = program("cbmc");
            argv[i - 1] = path.data();
            execv(path.c_str(), argv + i - 1);
            throw runtime_error("cannot execute cbmc");
        } else if (option == "--unwind" && i < argc)
            bound = argv[i++];
        else if ((option == "--max-steps" || option == "--max-paths" || option == "--max-objects") && i < argc) {
            string val = argv[i++];
            errno = 0;
            char *end = nullptr;
            unsigned long long parsed = std::strtoull(val.c_str(), &end, 10);
            if (val.empty() || !std::all_of(val.begin(), val.end(), [](unsigned char c) { return std::isdigit(c); }) ||
                errno != 0 || end != val.c_str() + val.size() || parsed == 0) {
                usage();
                return 2;
            }
            const char *envName = option == "--max-steps" ? "TMC_MAX_STEPS"
                                : option == "--max-paths" ? "TMC_MAX_PATHS" : "TMC_MAX_OBJECTS";
            setenv(envName, std::to_string(parsed).c_str(), 1);
        } else if (option == "--version") {
            std::cout << "tmc 0.8.0\n";
            return 0;
        } else {
            usage();
            return option == "--help" ? 0 : 2;
        }
    }
    backend.smt = engine == "smt";
    bool irEnabled = engine == "llvm" || engine == "independent";
    bool effectiveStrict = strictSubobject || ir::strictSubobjectBoundsEnabled();
    if ((irEnabled && (full || backend.needs_goto())) ||
        (!irEnabled && engine != "auto" && engine != "native" && engine != "cbmc" && !backend.smt) ||
        (full && (engine == "native" || backend.smt || backend.needs_goto())) ||
        (effectiveStrict && (full || engine == "cbmc" || engine == "native" || backend.smt || backend.needs_goto())) ||
        i == argc ||
        bound.empty() || bound.size() > 9 || bound[0] == '0' ||
        bound.find_first_not_of("0123456789") != string::npos) {
        usage();
        return 2;
    }
    if (strictSubobject) {
        if (setenv("TMC_STRICT_SUBOBJECT_BOUNDS", "1", 1))
            throw runtime_error("setenv");
    }
    fs::path src = argv[i++];
    if (src.extension() != ".c")
        throw runtime_error("expected .c input");
    entries.insert(entries.end(), argv + i, argv + argc);
    if (entries.empty())
        entries.push_back("main");
    for (auto &name : entries)
        if (name.empty() || !std::all_of(name.begin(), name.end(),
                                         [](unsigned char c) { return std::isalnum(c) || c == '_'; }))
            throw runtime_error("invalid entry point");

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
            return native::check(read_file(src), entries, std::stoul(bound), induct, stats, self);
        } catch (const native::Unsupported &) {
            if (stats)
                std::cerr << "native: unsupported translation unit or inconclusive solver\n";
        }
    }
    if (engine == "native") {
        std::cerr << "UNKNOWN native\n";
        return 124;
    }
    bool attemptIR = irEnabled || (engine=="auto" && !full && !backend.needs_goto());
    auto library=pal_contract::library(modules,full,self.parent_path(),attemptIR,stats);
    int status=0;
    if(attemptIR) {
        if(induct || stats) std::cerr<<(induct ? "llvm: induction with bounded fallback, unwind=" : "llvm: bounded verification, unwind=")<<bound<<'\n';
        auto sources=backend.units;
        sources.insert(sources.begin(),src);
        std::vector<string> deferred;
        bool noFallback = irEnabled || effectiveStrict;
        status=ir::drive(sources,backend.flags,entries,induct ? bound+"i" : bound,stats,self.parent_path(),library,
                         noFallback?nullptr:&deferred,true,backend.unsignedOverflow);
        if(noFallback || deferred.empty() || status==2) return status;
        entries=std::move(deferred);
    }
    if (stats || induct)
        std::cerr << "cbmc: bounded verification, unwind=" << bound << '\n';
    Temp log(".tmc");
    backend.prepare(src, library, self.parent_path(), bound);
    auto base = full ? string() : "tmc2" + digest(read_file(self)) + digest(backend.identity);

    for (auto &entry : entries) {
        auto key = digest(base + entry);
        auto file = fs::path(".tmc") / (key + ".ok");
        auto marker = digest("success:" + key);
        if (!full && fs::exists(file) && read_file(file) == marker) {
            std::cout << "HIT " << entry << " (bounded, unwind=" << bound << ")\n";
            continue;
        }
        int rc = backend.verify(entry, bound, log.path);
        string report = read_file(log.path);
        if (rc == 0 && report.find("VERIFICATION SUCCESSFUL") != string::npos) {
            if (!full)
                publish(file, marker);
            std::cout << "PASS " << entry << " (bounded, unwind=" << bound << ")\n";
        } else {
            bool failure = rc == 10 && report.find("VERIFICATION FAILED") != string::npos;
            std::cout << (failure ? "FAIL " : "ERROR ") << entry << '\n' << report;
            if (!failure)
                return 2;
            status = 10;
        }
    }
    return status;
} catch (const std::exception &e) {
    std::cerr << "tmc: " << e.what() << '\n';
    return 2;
}

int main(int argc, char **argv) {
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
            opt == "--max-steps" || opt == "--max-paths" || opt == "--max-objects") {
            ++i;
            continue;
        }
        if (opt != "--timeout-ms")
            continue;
        if (++i >= argc) {
            usage();
            return 2;
        }
        string value = argv[i];
        if (value.empty() || value.size() > 9 || value[0] == '0' ||
            value.find_first_not_of("0123456789") != string::npos || timeout) {
            usage();
            return 2;
        }
        timeout = std::stoul(value);
    }
    unsetenv("TMC_TEMP");
    unsetenv("TMC_PARENT_PID");
    unsetenv("TMC_LIFETIME_FD");
    if (!timeout) {
        if (passthrough)
            return worker(argc, argv);
        return supervised(0, argc, argv, worker, true);
    }
    // Ensure the supervisor cleans up only this run's scratch directory even if the child dies by signal.
    std::error_code ec;
    fs::create_directories(".tmc", ec);
    if (ec) {
        std::cerr << "tmc: .tmc: " << ec.message() << '\n';
        return 2;
    }
    auto scratch = fs::absolute(".tmc/run.XXXXXX", ec).string();
    if (ec || !mkdtemp(scratch.data())) {
        std::cerr << "tmc: .tmc/run: " << (ec ? ec.message() :
            std::error_code(errno, std::generic_category()).message()) << '\n';
        return 2;
    }
    int rc = 2;
    bool envOk = !setenv("TMC_TEMP", scratch.c_str(), 1) && !setenv("TMPDIR", scratch.c_str(), 1);
    if (envOk && !tmc_watchdog::parseTimeoutMs(getenv("TMC_HELPER_TIMEOUT_MS"))) {
        unsigned helperLimit = timeout <= tmc_watchdog::maxTimeoutMs - 5000 ? timeout + 5000 : tmc_watchdog::maxTimeoutMs;
        envOk = !setenv("TMC_HELPER_TIMEOUT_MS", std::to_string(helperLimit).c_str(), 1);
    }
    if (envOk)
        rc = supervised(timeout, argc, argv, worker, true);
    else
        std::perror("tmc: setenv");
    fs::remove_all(scratch, ec);
    if (ec)
        std::cerr << "Cannot remove temporary directory: " << scratch << '\n';
    return rc;
}
