#pragma once
#include "common.hpp"
#include "ir_batch.hpp"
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

// Encode/decode an authenticated cache marker with an optional verdict qualifier.
inline string formatProofMarker(const string &tag, const string &key, const string &qualifier = {}) {
    if (qualifier.empty())
        return digest(tag + ":" + key);
    return digest(tag + ":" + key + ":" + qualifier) + "\n" + qualifier + "\n";
}

inline bool matchProofMarker(const string &content, const string &tag, const string &key,
                             string *qualifierOut = nullptr) {
    if (content == digest(tag + ":" + key)) {
        const char *req = std::getenv("TMC_REQUIRE_QUALIFIER");
        if (req && string_view(req) == "1")
            return false;
        if (qualifierOut)
            qualifierOut->clear();
        return true;
    }
    auto nl = content.find('\n');
    if (nl == string::npos || content.size() <= nl + 2 || content.back() != '\n')
        return false;
    auto mac = content.substr(0, nl);
    auto qual = content.substr(nl + 1, content.size() - nl - 2);
    if (!validVerdictQualifier(qual))
        return false;
    if (mac != digest(tag + ":" + key + ":" + qual))
        return false;
    if (qualifierOut)
        *qualifierOut = std::move(qual);
    return true;
}

// Keep separate pass records per entry point even for the same sequence of translation units.
struct InputProof {
    fs::path file;
    string key;
    string marker;

    InputProof(const string &identity, const string &entry) {
        key = digest(identity + digest(entry));
        file = fs::path(".tmc") / (key + ".ir");
        marker = formatProofMarker("pass", key);
    }

    bool known(string *qualifierOut = nullptr) const {
        return fs::exists(file) && matchProofMarker(read_file(file), "pass", key, qualifierOut);
    }

    void save(const string &qualifier = {}) const {
        publish(file, formatProofMarker("pass", key, qualifier));
    }
};
} // namespace ir
