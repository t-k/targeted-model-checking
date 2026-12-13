#pragma once
#include "ir_cache.hpp"
#include "ir_batch.hpp"
#include "ir_identity.hpp"
#include <memory>
#include <fcntl.h>
#include <set>
#include <z3.h>

namespace ir {

#ifdef __APPLE__
// SDKの標準出力を直接ヘルパーに渡す。両方が正常終了するまで結果は採用しない。
inline bool compileWithSdk(const std::vector<string> &command, const fs::path &log) {
    struct Pipe {
        int fd[2] = {-1,-1};
        ~Pipe() { for (int f : fd) if (f>=0) close(f); }
    } channel;
    if (pipe(channel.fd))
        throw runtime_error("SDK pipe");
    auto &[reader,writer] = channel.fd;
    for (int &fd : channel.fd) {
        // 呼び出し側が標準入力などを閉じていても、転送用の記述子と重ねない。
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

// パスの異なる一時ヘッダがデバッグ情報を変えないよう、宣言の出所を固定する。
inline int drive(const std::vector<fs::path> &sources, const std::vector<string> &flags,
                 const std::vector<string> &entries, const string &bound, bool stats, const fs::path &bin,
                 const string &library = {}, std::vector<string> *deferred = nullptr, bool allowBatch = true) {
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
               "_Bool __CPROVER_LIVE_OBJECT(const void *);\n");

    auto clang = fs::path(LLVM_ROOT) / "bin/clang";
    auto mode = getenv("TMC_CLANG");
    bool combined = allowBatch && fs::exists(bin/"tmc-clang") &&
                    (!mode || string_view(mode) != "external") && !getenv("CCC_OVERRIDE_OPTIONS");
    auto engine = bin / (combined ? "tmc-clang" : "tmc-ir");
    // 寿命マーカーを得るためにO1のフロントエンドを使い、LLVMの最適化パスは無効にする。
    std::vector<string> options{clang, "-emit-llvm", "-c", "-O1", "-Xclang", "-disable-llvm-passes",
                                "-D__CPROVER__=1", "-ffp-contract=off", "-fno-builtin", "-fno-discard-value-names", "-gline-tables-only",
                                "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero,vla-bound",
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
    options.insert(options.end(), flags.begin(), flags.end());

    // 各翻訳単位を一度だけコンパイルし、照合したビットコードそのものを全入口で共有する。
    std::vector<std::unique_ptr<Temp>> bitcode;
    const auto stamp = engineStamp(engine,bound);
    string identity = inputPrefix(stamp);
    std::vector<std::pair<int,string>> results;
    std::set<string> unsuccessful;
    auto record = [&](const fs::path &path) {
        auto data = read_file(path);
        // Darwinではビットコードの先頭にLLVMのラッパーヘッダが付く。
        if (data.compare(0, 4, "BC\xc0\xde") != 0 && data.compare(0, 4, "\xde\xc0\x17\x0b") != 0)
            throw runtime_error("missing LLVM bitcode");
        identity += digest(data);
    };
    if (combined) {
        std::unique_ptr<Temp> summary;
        auto count = sources.size();
        auto optionCount = std::to_string(options.size());
        if (!library.empty()) {
            // 最後の要約には-Dや-Iを含まない共通オプションだけを渡す。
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
            const auto &source = i<sources.size() ? sources[i] : summary->path;
            bitcode.push_back(std::make_unique<Temp>(".tmc", ".bc"));
            command.insert(command.end(),{fs::absolute(source),bitcode.back()->path});
        }
        std::vector<std::unique_ptr<Temp>> replies;
        for (auto &entry : entries) {
            replies.push_back(std::make_unique<Temp>(".tmc"));
            command.insert(command.end(),{entry,replies.back()->path});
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
        // 全応答を確認してから公開する。途中の不正な応答で先頭だけが成功として残らないようにする。
        for (size_t i=0; i<entries.size(); ++i) {
            auto text = read_file(replies[i]->path);
            if (text=="CACHED "+entries[i]+"\n" && InputProof(identity,entries[i]).known()) {
                // 公開前にも再照合する。記録が消えた場合に未検査の入口を成功にしない。
                results.emplace_back(0,"");
                continue;
            }
            int rc = batchCode(text,entries[i]);
            auto report = text.substr(text.find('\n')+1);
            auto copy = report;
            if (rc==2 || (rc==0 && !acceptSlice(copy,stamp,entries[i],false))) {
                std::cerr << "tmc: invalid result for " << entries[i] << '\n';
                return 2;
            }
            if (rc)
                unsuccessful.insert(entries[i]);
            results.emplace_back(rc,std::move(report));
        }
    }
    // 終了順によらず入力順でリンクする。途中で失敗した場合も一時ファイルより先に子を回収する。
    constexpr size_t batch = 4;
    for (size_t start = 0; !combined && start < sources.size(); start += batch) {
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
            record(bitcode[start+i]->path);
        }
    }

    if(!combined && !library.empty()) {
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
    for (size_t index=0; index<entries.size(); ++index) {
        const auto &entry = entries[index];
        InputProof proof(identity,entry);
        // 同じ入口の成功が別の応答の反例や不明を隠さないようにする。
        if (combined && results[index].first==0 && unsuccessful.count(entry))
            continue;
        if ((!combined || results[index].first==0) && proof.known()) {
            std::cout << "HIT " << entry << '\n';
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
        if (rc == 0 && acceptSlice(report, stamp, entry)) {
            publish(proof.file, proof.marker);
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
