#pragma once
#include "ir_cache.hpp"
#include <memory>
#include <z3.h>

namespace ir {

// パスの異なる一時ヘッダがデバッグ情報を変えないよう、宣言の出所を固定する。
inline int drive(const std::vector<fs::path> &sources, const std::vector<string> &flags,
                 const std::vector<string> &entries, const string &bound, bool stats, const fs::path &bin,
                 const string &library = {}, std::vector<string> *deferred = nullptr) {
    if (sources.empty() || entries.empty())
        return 2;
    fs::create_directories(".tmc");
    Temp decl(".tmc", ".h"), log(".tmc");
    decl.write("#line 1 \"<tmc.h>\"\n"
               "void __CPROVER_assert(_Bool, const char *);\n"
               "void __CPROVER_atomic_begin(void);\n"
               "void __CPROVER_atomic_end(void);\n"
               "void __CPROVER_assume(_Bool);\n");

    auto clang = fs::path(LLVM_ROOT) / "bin/clang";
    auto engine = bin / "tmc-ir";
    // 寿命マーカーを得るためにO1のフロントエンドを使い、LLVMの最適化パスは無効にする。
    std::vector<string> options{clang, "-emit-llvm", "-c", "-O1", "-Xclang", "-disable-llvm-passes",
                                "-D__CPROVER__=1", "-ffp-contract=off", "-fno-builtin", "-fno-discard-value-names", "-gline-tables-only",
                                "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero",
                                "-fsanitize-trap=all", "-include", fs::absolute(decl.path)};
#ifdef __APPLE__
    if (run({"/usr/bin/xcrun", "--show-sdk-path"}, log.path))
        throw runtime_error("cannot locate macOS SDK");
    auto sdk = read_file(log.path);
    while (!sdk.empty() && (sdk.back() == '\n' || sdk.back() == '\r'))
        sdk.pop_back();
    if (sdk.empty())
        throw runtime_error("missing macOS SDK path");
    options.insert(options.end(), {"-isysroot", sdk});
#endif
    auto baseOptions=options;
    options.insert(options.end(), flags.begin(), flags.end());

    // 各翻訳単位を一度だけコンパイルし、照合したビットコードそのものを全入口で共有する。
    std::vector<std::unique_ptr<Temp>> bitcode;
    string identity = "tmc-ir-v1" + digest(read_file(engine)) + digest(Z3_get_full_version()) + digest(bound);
    // 終了順によらず入力順でリンクする。途中で失敗した場合も一時ファイルより先に子を回収する。
    constexpr size_t batch = 4;
    for (size_t start = 0; start < sources.size(); start += batch) {
        std::vector<std::unique_ptr<Child>> jobs;
        for (size_t i = start; i < sources.size() && i < start + batch; ++i) {
            bitcode.push_back(std::make_unique<Temp>(".tmc", ".bc"));
            auto cmd = options;
            cmd.insert(cmd.end(), {"-o", bitcode.back()->path, "-x", "c", fs::absolute(sources[i])});
            jobs.push_back(std::make_unique<Child>(cmd, "/dev/null"));
        }
        for (size_t i = 0; i < jobs.size(); ++i) {
            if (jobs[i]->finish()) {
                std::cerr << "tmc: clang failed for " << sources[start + i] << '\n';
                return 2;
            }
            auto data = read_file(bitcode[start + i]->path);
            // Darwinではビットコードの先頭にLLVMのラッパーヘッダが付く。
            if (data.compare(0, 4, "BC\xc0\xde") != 0 && data.compare(0, 4, "\xde\xc0\x17\x0b") != 0)
                throw runtime_error("missing LLVM bitcode");
            identity += digest(data);
        }
    }

    if(!library.empty()) {
        // 呼び出し側のマクロで検証済みの要約が変わらないように別の翻訳単位にする。
        Temp text(".tmc",".c");
        text.write(library);
        auto bc=std::make_unique<Temp>(".tmc",".bc");
        baseOptions.insert(baseOptions.end(),{"-o",bc->path,"-x","c","-"});
        if(run(baseOptions,log.path,text.path)) return 2;
        identity+="summary"+digest(read_file(bc->path));
        bitcode.push_back(std::move(bc));
    }

    int status = 0;
    for (auto &entry : entries) {
        auto key = digest(identity + digest(entry));
        auto file = fs::path(".tmc") / (key + ".ir");
        auto marker = digest("pass:" + key);
        if (fs::exists(file) && read_file(file) == marker) {
            std::cout << "HIT " << entry << '\n';
            continue;
        }
        std::vector<string> cmd{engine, bound, stats ? "1" : "0", entry};
        for (auto &bc : bitcode)
            cmd.push_back(bc->path);
        int rc = run(cmd, log.path);
        string report = read_file(log.path);
        if (rc == 0 && acceptSlice(report, engine, bound, entry)) {
            publish(file, marker);
        } else if (rc == 10 && report.rfind("FAIL " + entry + "\n", 0) == 0) {
            if (!status)
                status = 10;
        } else if (rc==124 && deferred) {
            std::cerr << "tmc: CBMC fallback for " << entry << " after " << report;
            deferred->push_back(entry);
            continue;
        } else if (rc == 124) {
            status = 124;
        } else {
            std::cerr << "tmc-ir: error checking " << entry << " (exit " << rc << ")\n" << report;
            return 2;
        }
        std::cout << report;
    }
    return status;
}
} // namespace ir
