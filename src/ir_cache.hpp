#pragma once
#include "ir_identity.hpp"
#include "generated/TmcCore.h"

namespace ir {
inline string sliceKey(const string &stamp, const string &entry,
                       const string &fingerprint) {
    return digest("slice-v1" + stamp + digest(entry) + fingerprint);
}

inline bool knownSlice(const string &key) {
    auto path = fs::path(".tmc") / (key + ".slice");
    return fs::exists(path) && read_file(path) == digest("pass:" + key);
}

// Only the driver publishes results after confirming the verifier exited cleanly.
inline bool acceptSlice(string &report, const string &stamp, const string &entry,
                        bool commit = true) {
    auto split = report.find('\n');
    if (split == string::npos)
        return false;
    auto verdict = report.substr(0, split);
    bool hit = verdict == "HIT " + entry;
    bool pass = verdict == "PASS " + entry;
    auto suffix = report.substr(split + 1);
    if (suffix.size() != 65 || suffix.back() != '\n')
        return false;
    suffix.pop_back();
    if (suffix.find_first_not_of("0123456789abcdef") != string::npos)
        return false;
    auto key = sliceKey(stamp, entry, suffix);
    auto decision = TmcCore_receipt(pass,hit,hit && knownSlice(key),commit);
    if (!decision)
        return false;
    if (decision==2) {
        publish(fs::path(".tmc") / (key + ".slice"), digest("pass:" + key));
    }
    report.resize(split + 1);
    return true;
}
} // namespace ir
