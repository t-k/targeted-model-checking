#pragma once
#include <cstdint>
#include <vector>

namespace ir {
// No-op if there are no waiters; for signal, preserve all choices of which waiter to wake.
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
