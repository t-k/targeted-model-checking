#pragma once
#include <string>

namespace ir {
// 成功応答に続く指紋は共通のacceptSliceで照合する。
inline int batchCode(const std::string &text, const std::string &name) {
    if (text.rfind("0\nPASS "+name+"\n",0)==0 || text.rfind("0\nHIT "+name+"\n",0)==0)
        return 0;
    auto fail = "10\nFAIL "+name+"\nTrace for "+name+"\n";
    if (text.rfind(fail,0)==0 && text.size()>fail.size()+1 && text.back()=='\n' && text[fail.size()]!='\n')
        return 10;
    auto unknown = "124\nUNKNOWN "+name+" (";
    if (text.rfind(unknown,0)==0 && text.size()>unknown.size()+2 && text.compare(text.size()-2,2,")\n")==0)
        return 124;
    return 2;
}
} // namespace ir
