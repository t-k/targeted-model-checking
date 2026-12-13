#pragma once
#include "generated/TmcCore.h"
#include <cstdint>

namespace native {
// Accept only when both the dimension product and total byte count fit in the host object length.
inline bool fitsArray(uint64_t elements, uint32_t extent) {
    return TmcCore_fitsArray(elements, extent);
}
} // namespace native
