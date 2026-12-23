#pragma once
#include <string>
#include <algorithm>

namespace ir {
inline unsigned workers(unsigned units, bool serial) {
    if (serial)
        return 1;
    return std::min(units,4u);
}

inline std::string sdkPath(std::string path) {
    if (!path.empty() && path.back()=='\n')
        path.pop_back();
    if (!path.empty() && path.back()=='\r')
        path.pop_back();
    if (path.empty() || path.front()!='/' || path.find_first_of("\r\n\0",0,3)!=std::string::npos)
        return {};
    return path;
}

// Validate canonical verdict qualifiers: `inductive`, `vacuous`, or `bounded, unwind=<N>`.
inline bool canonicalNumber(const std::string &num, bool allowZero) {
    return !num.empty() && num.size() <= 9 && (num[0] != '0' || (allowZero && num.size() == 1)) &&
           num.find_first_not_of("0123456789") == std::string::npos;
}
// Accept `inductive`, `vacuous`, and `bounded, unwind=N`, the latter optionally limited by `, spurious-wakeups<=K`.
inline bool validVerdictQualifier(const std::string &qual) {
    if (qual == "inductive" || qual == "vacuous")
        return true;
    const std::string prefix = "bounded, unwind=";
    if (qual.rfind(prefix, 0) != 0)
        return false;
    const std::string limited = ", spurious-wakeups<=";
    auto split = qual.find(limited, prefix.size());
    if (split != std::string::npos && !canonicalNumber(qual.substr(split + limited.size()), true))
        return false;
    return canonicalNumber(qual.substr(prefix.size(), split == std::string::npos ? split : split - prefix.size()), false);
}

// Parse an optional parenthesized verdict qualifier ` (<qual>)` at the end of a verdict line.
inline bool parseVerdictLine(const std::string &line, const std::string &prefix,
                             std::string *qualifierOut = nullptr) {
    if (line == prefix) {
        if (qualifierOut)
            qualifierOut->clear();
        return true;
    }
    if (line.rfind(prefix + " (", 0) == 0 && line.size() > prefix.size() + 3 && line.back() == ')') {
        auto qual = line.substr(prefix.size() + 2, line.size() - prefix.size() - 3);
        if (validVerdictQualifier(qual)) {
            if (qualifierOut)
                *qualifierOut = std::move(qual);
            return true;
        }
    }
    return false;
}

// Fingerprints following a pass/hit reply are verified by the shared acceptSlice helper.
inline int batchCode(const std::string &text, const std::string &name) {
    if (text.rfind("0\n", 0) == 0) {
        auto end = text.find('\n', 2);
        if (end != std::string::npos) {
            auto line = text.substr(2, end - 2);
            if (parseVerdictLine(line, "PASS " + name) || parseVerdictLine(line, "HIT " + name))
                return 0;
        }
    }
    auto fail = "10\nFAIL "+name+"\nTrace for "+name+"\n";
    if (text.rfind(fail,0)==0 && text.size()!=fail.size() && text.back()=='\n' && text[fail.size()]!='\n')
        return 10;
    auto unknown = "124\nUNKNOWN "+name+" (";
    if (text.rfind(unknown,0)==0 && text.size()>unknown.size()+2 && text.compare(text.size()-2,2,")\n")==0)
        return 124;
    return 2;
}
} // namespace ir
