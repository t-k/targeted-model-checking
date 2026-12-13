#pragma once
#include "generated/TmcCore.h"
#include <cstdint>

namespace native {
// 次元の積とバイト数の両方がホストのオブジェクト長に収まる場合だけ受理する。
inline bool fitsArray(uint64_t elements, uint32_t extent) {
    return TmcCore_fitsArray(elements, extent);
}
} // namespace native
