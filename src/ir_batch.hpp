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

// Fingerprints following a pass/hit reply are verified by the shared acceptSlice helper.
inline int batchCode(const std::string &text, const std::string &name) {
    if (text.rfind("0\nPASS "+name+"\n",0)==0 || text.rfind("0\nHIT "+name+"\n",0)==0)
        return 0;
    auto fail = "10\nFAIL "+name+"\nTrace for "+name+"\n";
    if (text.rfind(fail,0)==0 && text.size()!=fail.size() && text.back()=='\n' && text[fail.size()]!='\n')
        return 10;
    auto unknown = "124\nUNKNOWN "+name+" (";
    if (text.rfind(unknown,0)==0 && text.size()>unknown.size()+2 && text.compare(text.size()-2,2,")\n")==0)
        return 124;
    return 2;
}
} // namespace ir
