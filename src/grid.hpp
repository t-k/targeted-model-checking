#pragma once
#include <cstdint>
#include <cstddef>
#include <limits>

namespace native {
// 次元の積とバイト数の両方がホストのオブジェクト長に収まる場合だけ受理する。
inline bool fitsArray(uint64_t elements, uint32_t extent) {
    return extent != 0 && elements <= uint64_t(std::numeric_limits<std::ptrdiff_t>::max()) / 4 / extent;
}
} // namespace native
