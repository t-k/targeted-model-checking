#pragma once
#include "common.hpp"
#include <cctype>
#include <memory>

inline bool cbmcVersionSupported(string_view output, unsigned minMajor = 6, unsigned minMinor = 11) {
    size_t i = 0;
    while (i < output.size() && !std::isdigit(static_cast<unsigned char>(output[i])))
        ++i;
    if (i >= output.size())
        return false;
    unsigned long major = 0, minor = 0;
    while (i < output.size() && std::isdigit(static_cast<unsigned char>(output[i]))) {
        major = major * 10 + static_cast<unsigned long>(output[i++] - '0');
        if (major > 100000)
            return false;
    }
    if (i >= output.size() || output[i++] != '.')
        return false;
    if (i >= output.size() || !std::isdigit(static_cast<unsigned char>(output[i])))
        return false;
    while (i < output.size() && std::isdigit(static_cast<unsigned char>(output[i]))) {
        minor = minor * 10 + static_cast<unsigned long>(output[i++] - '0');
        if (minor > 100000)
            return false;
    }
    return major > minMajor || (major == minMajor && minor >= minMinor);
}

// Explain why this cbmc cannot serve as a backend; empty when it can.
inline string cbmcProblem(const fs::path &cbmc) {
    Temp version(".tmc");
    if (run({cbmc, "--version"}, version.path))
        return "failed to query cbmc version";
    auto text = read_file(version.path);
    if (cbmcVersionSupported(text))
        return {};
    return "cbmc 6.11 or newer is required (got: " + text.substr(0, text.find('\n')) + ")";
}

struct Backend {
    bool intervals = false, contracts = false, smt = false, full = false, unsignedOverflow = false;
    string objectBits;
    std::vector<string> flags;
    std::vector<fs::path> units;
    std::vector<std::unique_ptr<Temp>> files;
    std::vector<string> inputs;
    string identity;
    fs::path cbmc, compiler, instrument, sat;

    bool needs_goto() const { return intervals || contracts; }
    bool required() const { return needs_goto() || smt || unsignedOverflow || !units.empty() || !flags.empty(); }

    void prepare(const fs::path &src, const string &library, const fs::path &bin, const string &bound) {
        cbmc = program("cbmc");
        if (auto why = cbmcProblem(cbmc); !why.empty())
            throw runtime_error(why);
        units.insert(units.begin(), src);
        for (const auto &path : units) {
            if (path.extension() != ".c")
                throw runtime_error("expected .c input");
            auto file = std::make_unique<Temp>(".tmc", ".i");
            std::vector<string> cmd{cbmc, "--verbosity", "0", "--preprocess"};
            cmd.insert(cmd.end(), flags.begin(), flags.end());
            cmd.push_back(fs::absolute(path));
            if (run(cmd, file->path))
                throw runtime_error("preprocessing failed");
            auto data = read_file(file->path);
            if (data.empty() || data[0] != '#')
                throw runtime_error("unexpected preprocessor output");
            identity += digest(data);
            inputs.push_back(file->path);
            files.push_back(std::move(file));
        }
        if (!library.empty()) {
            auto file = std::make_unique<Temp>(".tmc", ".i");
            file->write(library);
            inputs.push_back(file->path);
            files.push_back(std::move(file));
        }
        if (full)
            return;
        identity += digest(library) + digest(bound) + digest(read_file(cbmc));
        if (unsignedOverflow)
            identity += "uovf";
        if (!objectBits.empty())
            identity += "objbits" + digest(objectBits);
        if (needs_goto()) {
            compiler = program("goto-cc");
            instrument = program("goto-instrument");
            identity += digest(read_file(compiler)) + digest(read_file(instrument));
            identity += intervals ? "interval" : "plain";
            identity += contracts ? "contracts" : "bounded";
        }
        if (smt) {
            identity += "smt" + digest(read_file(program("z3")));
        } else {
            sat = bin / "tmc-sat";
            identity += "sat" + digest(read_file(sat)) + digest(read_file(program("cadical")));
        }
    }

    std::vector<string> transform(const string &entry, const fs::path &log) {
        if (!needs_goto())
            return inputs;
        auto stage = [&](std::vector<string> cmd) {
            auto file = std::make_unique<Temp>(".tmc", ".goto");
            cmd.push_back(file->path);
            if (run(cmd, log)) {
                std::cerr << read_file(log);
                throw runtime_error("GOTO transformation failed");
            }
            auto result = file->path;
            files.push_back(std::move(file));
            return result;
        };
        std::vector<string> cc{compiler, "--function", entry};
        cc.insert(cc.end(), inputs.begin(), inputs.end());
        cc.push_back("-o");
        auto ir = stage(cc);
        if (contracts)
            ir = stage({instrument, "--apply-loop-contracts", ir});
        if (intervals)
            ir = stage({instrument, "--interval-analysis", ir});
        return {ir};
    }

    int verify(const string &entry, const string &bound, const fs::path &log) {
        std::vector<string> cmd{cbmc,
                                "--function",
                                entry,
                                "--unwind",
                                bound,
                                "--unwinding-assertions",
                                "--slice-formula",
                                "--trace"};
        if (unsignedOverflow)
            cmd.push_back("--unsigned-overflow-check");
        if (!objectBits.empty())
            cmd.insert(cmd.end(), {"--object-bits", objectBits});
        auto retained = files.size();
        auto args = transform(entry, log);
        cmd.insert(cmd.end(), args.begin(), args.end());
        if (smt) {
            cmd.insert(cmd.end(), {"--incremental-smt2-solver", "z3 -in -smt2"});
        } else if (!full) {
            auto slot = fs::absolute(units.front()).string() + ":" + entry;
            if (setenv("TMC_SLOT", slot.c_str(), 1))
                throw runtime_error("setenv");
            cmd.insert(cmd.end(), {"--external-sat-solver", sat});
        }
        int rc = run(cmd, log);
        files.resize(retained);
        return rc;
    }
};
