#pragma once
#include <cstdint>
#include <vector>

namespace ir {
// 通知先がなければ空の操作。signalでは待機者の選び方を全て残す。
inline std::vector<uint32_t> wakeChoices(uint32_t mask, bool broadcast) {
    if (broadcast || !mask)
        return {mask};
    std::vector<uint32_t> choices;
    for (unsigned i=0;i<32;++i) {
        uint32_t one = uint32_t{1} << i;
        if (mask & one)
            choices.push_back(one);
    }
    return choices;
}
}
