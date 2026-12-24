#pragma once
#include <fcntl.h>
#include <unistd.h>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <optional>
#include <ostream>
#include <stdexcept>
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
    std::optional<unsigned> maxSpuriousWakeups; // unlimited when empty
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

// Across entries: error (2) > FAIL (10) > UNKNOWN (124) > PASS (0).
inline int mergeStatus(int a, int b) {
    auto rank = [](int status) { return status == 2 ? 3 : status == 10 ? 2 : status == 124 ? 1 : 0; };
    return rank(b) > rank(a) ? b : a;
}

// A finished entry: its contribution to the exit code, its JSON record, and its text report.
struct Outcome {
    int status = 0;
    Record record;
    std::string text;

    std::vector<std::string> encode() const {
        return {std::to_string(status), record.entry, record.verdict, record.engine, record.cached ? "1" : "0",
                record.proofMethod, record.reachability, record.reason, std::to_string(record.unwindBound),
                record.detail, text};
    }
    static std::optional<Outcome> decode(const std::vector<std::string> &f) {
        if (f.size() != 11)
            return std::nullopt;
        Outcome out;
        out.status = std::atoi(f[0].c_str());
        out.record = {f[1], f[2], f[3], f[4] == "1", f[5], f[6], f[7],
                      static_cast<unsigned>(std::strtoul(f[8].c_str(), nullptr, 10)), f[9]};
        out.text = f[10];
        return out;
    }
};

// Append-only event log written by the worker and read by its supervisor after a global timeout.
// Length-prefixed framing lets the reader ignore an event cut short when the worker is killed.
class Journal {
    int fd = -1;

    static std::string field(const std::string &value) { return std::to_string(value.size()) + ":" + value; }
    static std::optional<std::string> take(const std::string &data, size_t &pos) {
        auto colon = data.find(':', pos);
        if (colon == std::string::npos || colon == pos || colon - pos > 12 ||
            data.find_first_not_of("0123456789", pos) != colon)
            return std::nullopt;
        auto size = std::stoull(data.substr(pos, colon - pos));
        if (size > data.size() - colon - 1)
            return std::nullopt;
        pos = colon + 1 + size;
        return data.substr(colon + 1, size);
    }

  public:
    static constexpr const char *variable = "TMC_PROGRESS_FILE";

    Journal() = default;
    Journal(const Journal &) = delete;
    Journal &operator=(const Journal &) = delete;
    ~Journal() {
        if (fd >= 0)
            ::close(fd);
    }
    // Journaling is active only when the supervisor enforces a global deadline.
    void openFromEnvironment() {
        const char *path = std::getenv(variable);
        if (!path || !*path)
            return;
        fd = ::open(path, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0600);
        if (fd < 0)
            throw std::runtime_error("cannot open progress file");
    }
    bool active() const { return fd >= 0; }
    void append(const std::string &tag, const std::vector<std::string> &values) const {
        if (!active())
            return;
        auto body = field(tag);
        for (const auto &value : values)
            body += field(value);
        auto frame = field(body);
        for (size_t at = 0; at < frame.size();) {
            auto n = ::write(fd, frame.data() + at, frame.size() - at);
            if (n < 0 && errno == EINTR)
                continue;
            if (n <= 0)
                throw std::runtime_error("cannot write progress file");
            at += static_cast<size_t>(n);
        }
    }
    static std::vector<std::vector<std::string>> read(const std::string &path) {
        std::ifstream in(path, std::ios::binary);
        std::string data((std::istreambuf_iterator<char>(in)), {});
        std::vector<std::vector<std::string>> events;
        size_t pos = 0;
        while (auto body = take(data, pos)) {
            std::vector<std::string> values;
            size_t at = 0;
            while (auto value = take(*body, at))
                values.push_back(std::move(*value));
            if (at != body->size() || values.empty())
                break;
            events.push_back(std::move(values));
        }
        return events;
    }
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

// Vacuity and the spurious-wakeup limit are independent properties of one proof.
inline bool isVacuous(std::string_view qualifier) {
    return qualifier.substr(0, qualifier.find(',')) == "vacuous";
}

inline Record makePassRecord(const std::string &entry, const std::string &engine, bool cached,
                             std::string_view qualifier, unsigned unwindBound, bool failOnVacuous) {
    Record rec;
    rec.entry = entry;
    rec.engine = engine;
    rec.cached = cached;
    rec.unwindBound = unwindBound;
    if (isVacuous(qualifier)) {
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
    constexpr std::string_view limited = "spurious-wakeups<=";
    if (auto at = qualifier.find(limited); at != std::string_view::npos)
        rec.detail = "spurious condition-variable wakeups explored up to " +
                     std::string(qualifier.substr(at + limited.size())) + " per thread";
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
    if (why == "deadlock" || why == "thread deadlock" || why == "rwlock self deadlock")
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
    // Symbol names in these messages may themselves contain words such as "limit" or "timeout".
    for (std::string_view prefix : {"external:", "unresolved global:", "unsupported"})
        if (detail.substr(0, prefix.size()) == prefix)
            return "unsupported";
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
    buf += ",\"max_spurious_wakeups\":";
    buf += policy.maxSpuriousWakeups ? std::to_string(*policy.maxSpuriousWakeups) : "null";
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

// Publish finished entries to the selected output, the JSON record list, and the timeout journal.
struct Reporter {
    const Policy &policy;
    std::vector<Record> *records = nullptr;
    Journal *journal = nullptr;

    void note(const Outcome &outcome) const {
        if (journal)
            journal->append("done", outcome.encode());
    }
    void show(const Outcome &outcome, std::ostream &out) const {
        if (records)
            records->push_back(outcome.record);
        if (!policy.json)
            out << outcome.text;
        if (journal && journal->active()) {
            out.flush();
            journal->append("printed", {outcome.record.entry});
        }
    }
    void finish(const Outcome &outcome, std::ostream &out) const {
        note(outcome);
        show(outcome, out);
    }
};

inline Outcome passOutcome(const std::string &entry, const std::string &engine, bool cached,
                           const std::string &qualifier, const Policy &policy) {
    Outcome out;
    out.record = makePassRecord(entry, engine, cached, qualifier, policy.unwindBound, policy.failOnVacuous);
    if (isVacuous(qualifier) && policy.failOnVacuous && engine != "cbmc" && engine != "smt") {
        out.status = 10;
        out.text = "FAIL " + entry + " (" + qualifier + ")\n";
    } else {
        out.text = (cached ? "HIT " : "PASS ") + entry + (qualifier.empty() ? "" : " (" + qualifier + ")") + "\n";
    }
    return out;
}

inline void emitJson(std::ostream &out, const Policy &policy, int exitCode,
                     const std::vector<Record> &records, std::string_view errorMsg = {}) {
    std::string buf = formatJson(policy, exitCode, records, errorMsg);
    out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
    out.flush();
}

} // namespace verdict
