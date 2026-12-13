#pragma once
#include "common.hpp"
#include <set>

namespace pal_contract {
// tools/prepare_pal.pyと同じ順序でF*の版、実行ファイル、ライブラリ全体を識別する。
inline string environmentKey(const fs::path &root) {
    auto fstar = program("fstar.exe");
    std::set<string> files{fstar.string()};
    for (auto &f : fs::recursive_directory_iterator(fs::absolute(root / "pulse")))
        if (f.is_regular_file())
            files.insert(f.path().string());
    Temp version(".tmc");
    if (run({fstar,"--version"},version.path))
        throw runtime_error("F* version");
    string hashes = digest(read_file(version.path));
    for (auto &file : files)
        hashes += digest(file) + digest(read_file(file));
    return digest(hashes);
}

// 事前検証は任意。不完全な記録は通常のF*検証へ戻す。
inline bool checkedLibrary(const fs::path &dir) {
    try {
        if (dir.empty() || !fs::is_directory(dir) || fs::is_symlink(dir) || !fs::is_regular_file(dir/"complete"))
            return false;
        std::set<string> files;
        for (auto &item : fs::directory_iterator(dir)) {
            auto name = item.path().filename().string();
            if (item.is_symlink() || !item.is_regular_file())
                return false;
            if (name=="complete")
                continue;
            if (name.rfind("Pulse.Lib.C.Palow.",0)!=0 || item.path().extension()!=".checked")
                return false;
            files.insert(name);
        }
        string hashes = dir.filename().string();
        for (auto &file : files)
            hashes += digest(file) + digest(read_file(dir/file));
        return !files.empty() && read_file(dir/"complete")==digest(hashes);
    } catch (const fs::filesystem_error &) {
        return false;
    } catch (const std::ios_base::failure &) {
        return false;
    }
}
} // namespace pal_contract
