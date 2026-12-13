#pragma once
#include "generated/TmcCore.h"
#include <cstdint>
#include <cassert>

namespace native {
struct Inverse {
    unsigned shift;
    uint32_t factor, mask;
};

// 偶数の刻みから2の因子を除き、残った奇数の逆元をF*で証明した5段ニュートン法で求める。
inline Inverse inverse(uint32_t step) {
    assert(step);
    unsigned shift = __builtin_ctz(step);
    uint32_t odd = step >> shift;
    return {shift, TmcCore_oddInverse(odd), UINT32_MAX >> shift};
}
} // namespace native
