#pragma once
#include "common.hpp"
#include <z3.h>

namespace ir {
inline string engineStamp(const fs::path &engine, const string &bound) {
    string full = bound;
    for (const char *envKey : {"TMC_MAX_STEPS", "TMC_MAX_PATHS", "TMC_MAX_OBJECTS"})
        if (const char *ev = std::getenv(envKey); ev && *ev)
            full += ":" + string(envKey) + "=" + ev;
    return digest(read_file(engine)) + digest(Z3_get_full_version()) + digest(full);
}

inline string inputPrefix(const string &stamp) { return "tmc-ir-v1" + stamp; }

// Keep separate pass records per entry point even for the same sequence of translation units.
struct InputProof {
    fs::path file;
    string marker;

    InputProof(const string &identity, const string &entry) {
        auto key = digest(identity + digest(entry));
        file = fs::path(".tmc") / (key + ".ir");
        marker = digest("pass:" + key);
    }

    bool known() const { return fs::exists(file) && read_file(file) == marker; }
};
} // namespace ir
