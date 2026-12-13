#pragma once
#include "common.hpp"
#include <set>

namespace pal_contract {
// Fingerprint the F* version, binary, and entire library in the same order as tools/prepare_pal.py.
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

// Pre-verification is optional; incomplete cache entries fall back to normal F* verification.
inline bool checkedLibrary(const fs::path &dir) {
    try {
        if (fs::is_symlink(dir))
            return false;
        std::set<string> files;
        for (auto &item : fs::directory_iterator(dir)) {
            auto name = item.path().filename().string();
            if (!fs::is_regular_file(item.symlink_status()))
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
