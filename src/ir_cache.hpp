#pragma once
#include "ir_identity.hpp"
#include "generated/TmcCore.h"

namespace ir {
inline string sliceKey(const string &stamp, const string &entry,
                       const string &fingerprint) {
    return digest("slice-v1" + stamp + digest(entry) + fingerprint);
}

// TMC_SHARED_CACHE is an optional trusted read-only directory of precomputed slice markers.
// Valid shared markers are copied into local .tmc so parent verification never fails if the shared directory changes.
inline bool knownSlice(const string &key) {
    auto expected = digest("pass:" + key);
    auto path = fs::path(".tmc") / (key + ".slice");
    if (fs::exists(path) && read_file(path) == expected)
        return true;
    if (const char *shared = getenv("TMC_SHARED_CACHE"); shared && *shared) {
        try {
            auto sp = fs::path(shared) / (key + ".slice");
            if (fs::exists(sp) && read_file(sp) == expected) {
                publish(path, expected);
                return true;
            }
        } catch (...) {
            return false;
        }
    }
    return false;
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
