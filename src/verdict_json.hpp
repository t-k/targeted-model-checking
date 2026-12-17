#pragma once
#include <cstdint>
#include <cstdio>
#include <ostream>
#include <string>
#include <string_view>
#include <vector>

namespace verdict {

struct Policy {
    bool json = false;
    bool failOnVacuous = false;
    bool unwindAsUnknown = false;
    unsigned unwindBound = 8;
    bool induct = false;
};

struct Record {
    std::string entry;
    std::string verdict;      // "PASS" | "HIT" | "FAIL" | "UNKNOWN" | "ERROR"
    std::string engine;       // "native" | "llvm" | "cbmc" | "smt"
    bool cached = false;
    std::string proofMethod;  // "inductive" | "bounded" | "none"
    std::string reachability; // "reachable" | "vacuous" | "unchecked" | "unknown"
    std::string reason;       // canonical machine-readable reason
    unsigned unwindBound = 8;
    std::string detail;       // optional trace or diagnostic message
};

inline std::string jsonEscape(std::string_view s) {
    std::string out;
    out.reserve(s.size() + 8);
    auto appendControl = [&](unsigned char c) {
        switch (c) {
        case '"': out += "\\\""; break;
        case '\\': out += "\\\\"; break;
        case '\b': out += "\\b"; break;
        case '\f': out += "\\f"; break;
        case '\n': out += "\\n"; break;
        case '\r': out += "\\r"; break;
        case '\t': out += "\\t"; break;
        default:
            if (c < 0x20) {
                char buf[7];
                std::snprintf(buf, sizeof(buf), "\\u%04x", static_cast<unsigned>(c));
                out += buf;
            } else {
                out.push_back(static_cast<char>(c));
            }
            break;
        }
    };
    size_t i = 0;
    while (i < s.size()) {
        unsigned char b0 = static_cast<unsigned char>(s[i]);
        if (b0 < 0x80) {
            appendControl(b0);
            ++i;
            continue;
        }
        // Validate multi-byte UTF-8 sequences; replace invalid bytes with U+FFFD.
        size_t len = 0;
        uint32_t cp = 0;
        if ((b0 & 0xE0) == 0xC0 && i + 1 < s.size()) {
            unsigned char b1 = static_cast<unsigned char>(s[i + 1]);
            if ((b1 & 0xC0) == 0x80) {
                cp = ((b0 & 0x1Fu) << 6) | (b1 & 0x3Fu);
                if (cp >= 0x80)
                    len = 2;
            }
        } else if ((b0 & 0xF0) == 0xE0 && i + 2 < s.size()) {
            unsigned char b1 = static_cast<unsigned char>(s[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(s[i + 2]);
            if ((b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80) {
                cp = ((b0 & 0x0Fu) << 12) | ((b1 & 0x3Fu) << 6) | (b2 & 0x3Fu);
                if (cp >= 0x800 && !(cp >= 0xD800 && cp <= 0xDFFF))
                    len = 3;
            }
        } else if ((b0 & 0xF8) == 0xF0 && i + 3 < s.size()) {
            unsigned char b1 = static_cast<unsigned char>(s[i + 1]);
            unsigned char b2 = static_cast<unsigned char>(s[i + 2]);
            unsigned char b3 = static_cast<unsigned char>(s[i + 3]);
            if ((b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80) {
                cp = ((b0 & 0x07u) << 18) | ((b1 & 0x3Fu) << 12) | ((b2 & 0x3Fu) << 6) | (b3 & 0x3Fu);
                if (cp >= 0x10000 && cp <= 0x10FFFF)
                    len = 4;
            }
        }
        if (len > 0) {
            out.append(s.data() + i, len);
            i += len;
        } else {
            out += "\\ufffd";
            ++i;
        }
    }
    return out;
}

inline bool isUnwindingReason(std::string_view reason) {
    return reason == "unwinding_assertion" || reason == "recursion_bound";
}

inline Record makePassRecord(const std::string &entry, const std::string &engine, bool cached,
                             std::string_view qualifier, unsigned unwindBound, bool failOnVacuous) {
    Record rec;
    rec.entry = entry;
    rec.engine = engine;
    rec.cached = cached;
    rec.unwindBound = unwindBound;
    if (qualifier == "vacuous") {
        rec.verdict = failOnVacuous ? "FAIL" : (cached ? "HIT" : "PASS");
        rec.proofMethod = "none";
        rec.reachability = "vacuous";
        rec.reason = "vacuous_assumptions";
    } else if (qualifier == "inductive") {
        rec.verdict = cached ? "HIT" : "PASS";
        rec.proofMethod = "inductive";
        rec.reachability = (engine == "cbmc" || engine == "smt") ? "unchecked" : "reachable";
        rec.reason = "proved_inductive";
    } else {
        rec.verdict = cached ? "HIT" : "PASS";
        rec.proofMethod = "bounded";
        rec.reachability = (engine == "cbmc" || engine == "smt" || qualifier.empty()) ? "unchecked" : "reachable";
        rec.reason = "bounded_safe";
    }
    return rec;
}

// Parse the 3rd line (`why`) of an IR FAIL report:
//   FAIL <entry>\nTrace for <entry>\n<why>\n...
inline std::string classifyIrFailReason(std::string_view report) {
    auto nl1 = report.find('\n');
    if (nl1 == std::string_view::npos)
        return "counterexample";
    auto nl2 = report.find('\n', nl1 + 1);
    if (nl2 == std::string_view::npos)
        return "counterexample";
    auto nl3 = report.find('\n', nl2 + 1);
    auto why = report.substr(nl2 + 1, nl3 == std::string_view::npos ? std::string_view::npos : nl3 - nl2 - 1);
    if (!why.empty() && why.back() == '\r')
        why.remove_suffix(1);
    if (why == "unwinding assertion")
        return "unwinding_assertion";
    if (why == "recursion bound")
        return "recursion_bound";
    if (why == "assertion")
        return "assertion_violation";
    if (why == "data race")
        return "data_race";
    if (why == "deadlock")
        return "deadlock";
    return "ub_or_memory_violation";
}

inline std::string extractIrUnknownDetail(std::string_view report, std::string_view entry) {
    std::string prefix = "UNKNOWN ";
    prefix += entry;
    prefix += " (";
    if (report.size() >= prefix.size() + 2 && report.substr(0, prefix.size()) == prefix) {
        auto end = report.rfind(')');
        if (end != std::string_view::npos && end >= prefix.size())
            return std::string(report.substr(prefix.size(), end - prefix.size()));
    }
    return std::string(report);
}

inline std::string classifyIrUnknownReason(std::string_view detail) {
    if (detail.find("timeout") != std::string_view::npos)
        return "timeout";
    if (detail.find("limit") != std::string_view::npos || detail.find("budget") != std::string_view::npos)
        return "resource_limit";
    if (detail.find("unsupported") != std::string_view::npos ||
        detail.find("external:") != std::string_view::npos ||
        detail.find("instruction:") != std::string_view::npos)
        return "unsupported";
    return "unknown";
}

// Return true iff CBMC's results section reports at least one `: FAILURE` and every
// failing property is an unwinding/recursion bound assertion (never hiding real counterexamples).
inline bool isCbmcUnwindingOnly(std::string_view report) {
    size_t pos = report.find("** Results:");
    if (pos == std::string_view::npos)
        pos = 0;
    size_t failures = 0;
    while (pos < report.size()) {
        size_t end = report.find('\n', pos);
        if (end == std::string_view::npos)
            end = report.size();
        std::string_view line = report.substr(pos, end - pos);
        if (!line.empty() && line.back() == '\r')
            line.remove_suffix(1);
        pos = end + 1;
        constexpr std::string_view suffix = ": FAILURE";
        if (line.size() < suffix.size() || line.substr(line.size() - suffix.size()) != suffix)
            continue;
        ++failures;
        size_t start = line.find_first_not_of(" \t");
        if (start == std::string_view::npos || line[start] != '[')
            return false;
        size_t close = line.find(']', start + 1);
        if (close == std::string_view::npos)
            return false;
        auto propId = line.substr(start + 1, close - start - 1);
        bool unwindProp = propId.find(".unwind.") != std::string_view::npos ||
                          propId.find(".recursion") != std::string_view::npos;
        if (!unwindProp || line.find("unwinding assertion", close) == std::string_view::npos)
            return false;
    }
    return failures > 0;
}

inline std::string classifyCbmcFailReason(std::string_view report) {
    if (isCbmcUnwindingOnly(report))
        return "unwinding_assertion";
    size_t pos = report.find("** Results:");
    if (pos == std::string_view::npos)
        pos = 0;
    while (pos < report.size()) {
        size_t end = report.find('\n', pos);
        if (end == std::string_view::npos)
            end = report.size();
        std::string_view line = report.substr(pos, end - pos);
        if (!line.empty() && line.back() == '\r')
            line.remove_suffix(1);
        pos = end + 1;
        constexpr std::string_view suffix = ": FAILURE";
        if (line.size() >= suffix.size() && line.substr(line.size() - suffix.size()) == suffix &&
            line.find(".assertion.") != std::string_view::npos)
            return "assertion_violation";
    }
    return "counterexample";
}

inline std::string formatJson(const Policy &policy, int exitCode,
                              const std::vector<Record> &records, std::string_view errorMsg = {}) {
    std::string buf;
    buf.reserve(256 + records.size() * 192);
    buf += "{\"version\":1";
    buf += ",\"exit_code\":" + std::to_string(exitCode);
    buf += ",\"unwind_bound\":" + std::to_string(policy.unwindBound);
    buf += ",\"induct\":";
    buf += (policy.induct ? "true" : "false");
    buf += ",\"fail_on_vacuous\":";
    buf += (policy.failOnVacuous ? "true" : "false");
    buf += ",\"unwind_as_unknown\":";
    buf += (policy.unwindAsUnknown ? "true" : "false");
    if (!errorMsg.empty()) {
        buf += ",\"error\":\"";
        buf += jsonEscape(errorMsg);
        buf += '"';
    }
    buf += ",\"entries\":[";
    for (size_t i = 0; i < records.size(); ++i) {
        const auto &r = records[i];
        if (i)
            buf += ',';
        buf += "{\"entry\":\"" + jsonEscape(r.entry) + '"';
        buf += ",\"verdict\":\"" + jsonEscape(r.verdict) + '"';
        buf += ",\"engine\":\"" + jsonEscape(r.engine) + '"';
        buf += ",\"cached\":";
        buf += (r.cached ? "true" : "false");
        buf += ",\"proof_method\":\"" + jsonEscape(r.proofMethod) + '"';
        buf += ",\"reachability\":\"" + jsonEscape(r.reachability) + '"';
        buf += ",\"reason\":\"" + jsonEscape(r.reason) + '"';
        buf += ",\"unwind_bound\":" + std::to_string(r.unwindBound);
        if (!r.detail.empty()) {
            buf += ",\"detail\":\"";
            buf += jsonEscape(r.detail);
            buf += '"';
        }
        buf += '}';
    }
    buf += "]}\n";
    return buf;
}

inline void emitJson(std::ostream &out, const Policy &policy, int exitCode,
                     const std::vector<Record> &records, std::string_view errorMsg = {}) {
    std::string buf = formatJson(policy, exitCode, records, errorMsg);
    out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
    out.flush();
}

} // namespace verdict
