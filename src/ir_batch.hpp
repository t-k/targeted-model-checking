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

inline bool canonicalNumber(const std::string &num, bool allowZero) {
    return !num.empty() && num.size() <= 9 && (num[0] != '0' || (allowZero && num.size() == 1)) &&
           num.find_first_not_of("0123456789") == std::string::npos;
}
// Accept `inductive`, `vacuous`, and `bounded, unwind=N`. The latter two may carry `, spurious-wakeups<=K` when the
// verdict depends on that limit.
inline bool validVerdictQualifier(const std::string &qual) {
    const std::string limited = ", spurious-wakeups<=", bounded = "bounded, unwind=";
    auto split = qual.find(limited);
    if (split != std::string::npos && !canonicalNumber(qual.substr(split + limited.size()), true))
        return false;
    auto method = qual.substr(0, split);
    if (method == "inductive")
        return split == std::string::npos;
    return method == "vacuous" ||
           (method.rfind(bounded, 0) == 0 && canonicalNumber(method.substr(bounded.size()), false));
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

// The reply about an entry that the verifier could not decide because of a failure of its own.
inline std::string errorLine(const std::string &name, const std::string &why) {
    return "ERROR " + name + " (" + why + ")\n";
}
// The reason in such a reply, or an empty string for any other text.
inline std::string batchError(const std::string &text, const std::string &name) {
    auto prefix = "2\nERROR " + name + " (";
    if (text.rfind(prefix, 0) != 0 || text.size() < prefix.size() + 3 || text.compare(text.size() - 2, 2, ")\n") != 0)
        return {};
    auto why = text.substr(prefix.size(), text.size() - prefix.size() - 2);
    return why.find('\n') == std::string::npos ? why : std::string();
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
