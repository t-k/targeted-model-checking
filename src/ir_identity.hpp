#pragma once
#include "common.hpp"
#include "ir_batch.hpp"
#include <cerrno>
#include <cstdlib>
#include <optional>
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

// Parse an unsigned setting for which zero is meaningful; unset or malformed values yield the fallback.
inline std::optional<unsigned> parseEnvCount(const char *name, std::optional<unsigned> fallback) {
    const char *v = std::getenv(name);
    if (!v || !*v)
        return fallback;
    string s(v);
    if (s.size() > 9 || (s.size() > 1 && s[0] == '0') || s.find_first_not_of("0123456789") != string::npos)
        return fallback;
    return static_cast<unsigned>(std::stoul(s));
}

// Most spurious condition-variable wakeups explored per thread; unlimited when unset.
inline std::optional<unsigned> maxSpuriousWakeups() {
    return parseEnvCount("TMC_MAX_SPURIOUS_WAKEUPS", std::nullopt);
}

// Z3 resource units granted to one query and to all inductive summaries of one entry (0 = unlimited).
// Unlike a wall-clock limit, these give the same verdict on every machine.
inline unsigned queryRlimit() { return *parseEnvCount("TMC_QUERY_RLIMIT", 400000000u); }
inline unsigned inductRlimit() { return *parseEnvCount("TMC_INDUCT_RLIMIT", 4000000u); }

inline string engineStamp(const fs::path &engine, const string &bound) {
    // Serialize parsed numeric limits and flags canonically so raw env delimiters cannot collide cache keys.
    string full = bound
        + ":steps=" + std::to_string(parseEnvLimit("TMC_MAX_STEPS", 250000))
        + ":paths=" + std::to_string(parseEnvLimit("TMC_MAX_PATHS", 2048))
        + ":objects=" + std::to_string(parseEnvLimit("TMC_MAX_OBJECTS", 65536))
        + ":query=" + std::to_string(queryRlimit())
        + ":induct=" + std::to_string(inductRlimit())
        + ":spurious=" + (maxSpuriousWakeups() ? std::to_string(*maxSpuriousWakeups()) : "unlimited")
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
