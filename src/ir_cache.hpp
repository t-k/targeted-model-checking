#pragma once
#include "common.hpp"
#include <z3.h>

namespace ir {
inline string sliceKey(const fs::path &engine, const string &bound, const string &entry,
                       const string &fingerprint) {
    return digest("slice-v1" + digest(read_file(engine)) + digest(Z3_get_full_version()) +
                  digest(bound) + digest(entry) + fingerprint);
}

inline bool knownSlice(const string &key) {
    auto path = fs::path(".tmc") / (key + ".slice");
    return fs::exists(path) && read_file(path) == digest("pass:" + key);
}

// 検証器の正常終了を確認したドライバだけが結果を公開する。
inline bool acceptSlice(string &report, const fs::path &engine, const string &bound, const string &entry,
                        bool commit = true) {
    auto split = report.find('\n');
    if (split == string::npos)
        return false;
    auto verdict = report.substr(0, split);
    bool hit = verdict == "HIT " + entry;
    if (!hit && verdict != "PASS " + entry)
        return false;
    auto suffix = report.substr(split + 1);
    if (suffix.size() != 65 || suffix.back() != '\n')
        return false;
    suffix.pop_back();
    if (suffix.find_first_not_of("0123456789abcdef") != string::npos)
        return false;
    if (hit) {
        if (!knownSlice(sliceKey(engine, bound, entry, suffix)))
            return false;
    } else if (commit) {
        auto key = sliceKey(engine, bound, entry, suffix);
        publish(fs::path(".tmc") / (key + ".slice"), digest("pass:" + key));
    }
    report.resize(split + 1);
    return true;
}
} // namespace ir
