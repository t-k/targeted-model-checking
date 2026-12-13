#pragma once
#include <string>

namespace ir {
// 成功応答に続く指紋は共通のacceptSliceで照合する。
inline int batchCode(const std::string &text, const std::string &name) {
    if (text.rfind("0\nPASS "+name+"\n",0)==0 || text.rfind("0\nHIT "+name+"\n",0)==0)
        return 0;
    if (text.rfind("10\nFAIL "+name+"\nTrace for "+name+"\n",0)==0)
        return 10;
    if (text.rfind("124\nUNKNOWN "+name+" (",0)==0 && text.back()=='\n')
        return 124;
    return 2;
}
} // namespace ir
