#pragma once
#include "generated/TmcCore.h"
#include <cstdint>
#include <cassert>

namespace native {
struct Inverse {
    unsigned shift;
    uint32_t factor, mask;
};

// Strip factors of 2 from an even step and compute the odd inverse via 5-step Newton iteration proved in F*.
inline Inverse inverse(uint32_t step) {
    assert(step);
    unsigned shift = __builtin_ctz(step);
    uint32_t odd = step >> shift;
    return {shift, TmcCore_oddInverse(odd), UINT32_MAX >> shift};
}
} // namespace native
