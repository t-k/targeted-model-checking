#pragma once
#include <cstdint>
#include <cassert>

namespace native {
struct Inverse {
    unsigned shift;
    uint32_t factor, mask;
};

// 偶数の刻みから2の因子を除き、残った奇数の逆元を1ビットから32ビットまで倍精度化する。
inline Inverse inverse(uint32_t step) {
    assert(step);
    unsigned shift = __builtin_ctz(step);
    uint32_t odd = step >> shift;
    uint32_t factor = 1;
    // 誤差は反復ごとに二乗されるため、奇数なら高々5回で一致する。
    while (odd * factor != 1u)
        factor *= 2u - odd * factor;
    return {shift, factor, UINT32_MAX >> shift};
}
} // namespace native
