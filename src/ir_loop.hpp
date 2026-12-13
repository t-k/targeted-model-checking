#pragma once
#include <cstdint>

namespace ir {
// 領域番号とオフセットからなる物理位置を比較する。異なる幅の重なりは受け付けない。
inline bool separate(uint64_t a, unsigned n, uint64_t b, unsigned m) {
    using Wide = unsigned __int128;
    return Wide(a)+n <= b || Wide(b)+m <= a;
}

// 奇数aの逆元を2の冪を法として求める。各更新で誤差1-a*xが二乗される。
inline uint64_t inverseOdd(uint64_t a) {
    auto refine = [a](uint64_t x) { return x * (2 - a*x); };
    auto eight = refine(refine(refine(1)));
    return refine(refine(refine(eight)));
}
} // namespace ir
