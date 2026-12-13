#pragma once
#include "common.hpp"
#include "ir_driver.hpp"
#include "pal_parser.hpp"
#include <deque>
#include <optional>
#include <set>

static string proof_dependencies(const fs::path &bin,bool independent) {
    if (!getenv("PAL_ROOT") && !getenv("HOME"))
        throw runtime_error("missing PAL_ROOT");
    fs::path root = getenv("PAL_ROOT") ? string(getenv("PAL_ROOT"))
                                       : string(getenv("HOME")) + "/.local/share/toolchains/pal";
    std::set<fs::path> files{root / "test/include/pal.h", program("pal"), program("fstar.exe"),
                             independent ? bin/"tmc-ir" : program("cbmc")};
    if(independent) files.insert(fs::path(LLVM_ROOT)/"bin/clang");
    for (auto &f : fs::recursive_directory_iterator(root / "pulse"))
        if (f.is_regular_file())
            files.insert(f.path());
    Temp version(".tmc");
    if (run({program("fstar.exe"), "--version"}, version.path))
        throw runtime_error("F* version");
    string hashes = digest(read_file(version.path));
    for (auto &file : files)
        hashes += digest(file.string()) + digest(read_file(file));
    return digest(hashes);
}

namespace pal_contract {
struct Proof {
    Module module;
    fs::path record;
    string expected;
    // 例外時にも子の回収が入力とログの削除より先になるようにする。
    std::optional<Temp> input, log;
    std::optional<Child> child;

    void finish(const fs::path &bin, bool independent) {
        if (!child) {
            std::cout << "PAL HIT " << module.name << '\n';
            return;
        }
        if (child->finish()) {
            std::cerr << read_file(log->path);
            throw runtime_error("PAL proof failed");
        }
        // PALの翻訳と独立に、実際にリンクする式の等価性も検査する。
        Temp miter(".tmc", independent ? ".c" : ".i");
        miter.write(module.equivalence());
        if (independent) {
            if (ir::drive({miter.path},{},{"tmc_compare"},"8",false,bin,{},nullptr,false))
                throw runtime_error("LLVM equivalence proof failed");
        } else if (run({program("cbmc"), miter.path, "--function", "tmc_compare"}, log->path) ||
                   read_file(log->path).find("VERIFICATION SUCCESSFUL") == string::npos) {
            std::cerr << read_file(log->path);
            throw runtime_error("CBMC equivalence proof failed");
        }
        publish(record, expected);
        std::cout << "PROVED " << module.name << '\n';
    }
};

inline string library(const std::vector<fs::path> &paths, bool full, const fs::path &bin,
                      bool independent, bool stats) {
    if (paths.empty())
        return {};
    std::set<string> names;
    string out = typedefs(), dependencies;
    auto script = bin / "tmc-prove";
    std::deque<Proof> pending;
    size_t running = 0, peak = 0;
    auto finish = [&] {
        auto &job = pending.front();
        if (job.child)
            --running;
        job.finish(bin,independent);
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
        if (dependencies.empty())
            dependencies = digest(read_file(script)) + digest(read_file(bin / "tmc")) +
                           proof_dependencies(bin,independent);
        auto key = digest("pal1" + digest(source) + dependencies);
        auto &job = pending.emplace_back();
        job.module = std::move(module);
        job.record = fs::path(".tmc") / (key + ".pal");
        job.expected = digest("proved:" + key);
        if (fs::exists(job.record) && read_file(job.record)==job.expected)
            continue;
        // PALの入力は互いに独立。等価性の検査と証明記録の公開は指定順に行う。
        while (running>=4)
            finish();
        job.input.emplace(".tmc",".c").write(source);
        job.log.emplace(".tmc");
        job.child.emplace(std::vector<string>{"/bin/sh",script,job.input->path,job.module.name,
                          std::to_string(job.module.conditions.size())},job.log->path);
        peak = std::max(peak,++running);
    }
    if (stats && !full)
        std::cerr << "pal workers=" << peak << '\n';
    while (!pending.empty())
        finish();
    return out;
}
} // namespace pal_contract
