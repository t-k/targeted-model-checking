#pragma once
#include "generated/TmcCore.h"
#include <cstdint>

namespace ir {
// Compare physical locations by region ID and offset; partial overlaps of differing widths are rejected.
inline bool separate(uint64_t a, unsigned n, uint64_t b, unsigned m) {
    return TmcCore_separate(a,n,b,m);
}

// Compute the modular inverse of odd a modulo a power of 2; each step squares the error 1 - a*x.
inline uint64_t inverseOdd(uint64_t a) {
    auto refine = [a](uint64_t x) { return x * (2 - a*x); };
    auto eight = refine(refine(refine(1)));
    return refine(refine(refine(eight)));
}
} // namespace ir
