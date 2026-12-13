#pragma once
#include <cstdint>

namespace ir {
// 領域番号とオフセットからなる物理位置を比較する。異なる幅の重なりは受け付けない。
inline bool separate(uint64_t a, unsigned n, uint64_t b, unsigned m) {
    using Wide = unsigned __int128;
    return Wide(a)+n <= b || Wide(b)+m <= a;
}
} // namespace ir
