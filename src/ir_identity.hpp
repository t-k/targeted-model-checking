#pragma once
#include "common.hpp"
#include <cerrno>
#include <cstdlib>
#include <z3.h>

namespace ir {
inline size_t parseEnvLimit(const char *name, size_t fallback) {
    if (const char *v = std::getenv(name); v && *v) {
        errno = 0;
        char *end = nullptr;
        unsigned long long parsed = std::strtoull(v, &end, 10);
        if (errno == 0 && end != v && *end == '\0' && parsed > 0)
            return static_cast<size_t>(parsed);
    }
    return fallback;
}

inline bool strictSubobjectBoundsEnabled() {
    const char *ev = std::getenv("TMC_STRICT_SUBOBJECT_BOUNDS");
    return ev && string_view(ev) == "1";
}

inline string engineStamp(const fs::path &engine, const string &bound) {
    // Serialize parsed numeric limits and flags canonically so raw env delimiters cannot collide cache keys.
    string full = bound
        + ":steps=" + std::to_string(parseEnvLimit("TMC_MAX_STEPS", 250000))
        + ":paths=" + std::to_string(parseEnvLimit("TMC_MAX_PATHS", 2048))
        + ":objects=" + std::to_string(parseEnvLimit("TMC_MAX_OBJECTS", 65536))
        + ":strict_subobject=" + (strictSubobjectBoundsEnabled() ? "1" : "0");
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
