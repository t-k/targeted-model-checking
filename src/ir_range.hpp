#pragma once
#include "generated/TmcCore.h"
#include <algorithm>
#include <cstdint>

namespace ir {
struct Bounds {
    uint64_t lo, hi;
};

// Flip the sign bit to map signed order into unsigned order.
// An interval straddling the sign boundary splits when flipped, so return the full range.
inline Bounds signedOrder(Bounds a, unsigned bits) {
    uint64_t sign = uint64_t(1) << (bits-1);
    if (a.lo < sign && a.hi >= sign)
        return {0, sign | (sign-1)};
    return {a.lo ^ sign, a.hi ^ sign};
}

struct Magnitude {
    bool negative;
    uint64_t magnitude;
};

inline Magnitude splitMagnitude(uint64_t value, uint64_t bias) {
    bool negative = value<bias;
    return {negative,negative ? bias-value : value-bias};
}

// For signed values, shift zero to bias; product extrema lie at one of the four corners.
inline bool rangeFits(char op, Bounds a, Bounds b, unsigned bits, bool sign) {
    uint64_t limit = UINT64_MAX >> (64-bits);
    uint64_t bias = sign ? uint64_t(1) << (bits-1) : 0;
    auto step = [&](uint64_t base, uint64_t delta, bool subtract) {
        auto d = splitMagnitude(delta,bias);
        return TmcCore_offsetFits(base,d.magnitude,limit,d.negative!=subtract);
    };
    if (op=='+')
        return step(a.lo,b.lo,false) && step(a.hi,b.hi,false);
    if (op=='-')
        return step(a.lo,b.hi,true) && step(a.hi,b.lo,true);
    auto corner = [&](uint64_t x, uint64_t y) {
        auto left = splitMagnitude(x,bias);
        auto right = splitMagnitude(y,bias);
        return TmcCore_productFits(left.magnitude,right.magnitude,
                                   left.negative!=right.negative ? bias : limit-bias);
    };
    return op=='*' && corner(a.lo,b.lo) && corner(a.lo,b.hi) && corner(a.hi,b.lo) && corner(a.hi,b.hi);
}

// Compute while preserving signed-order intervals; 64-bit products fit in signed 128-bit integers.
inline Bounds signedArithmetic(char op, Bounds a, Bounds b, unsigned bits) {
    using Wide = __int128;
    Wide bias = Wide(1) << (bits-1);
    auto value = [&](uint64_t x, uint64_t y) {
        Wide u = x-bias, v = y-bias;
        return (op=='+' ? u+v : op=='-' ? u-v : u*v) + bias;
    };
    auto limits = std::minmax({value(a.lo,b.lo),value(a.lo,b.hi),value(a.hi,b.lo),value(a.hi,b.hi)});
    if (limits.first<0 || limits.second>=2*bias)
        return {0,UINT64_MAX >> (64-bits)};
    return {uint64_t(limits.first),uint64_t(limits.second)};
}

// 1-to-64-bit unsigned arithmetic; endpoints apply only when the entire interval wraps the same number of times.
inline Bounds arithmeticRange(char op, Bounds a, Bounds b, unsigned bits) {
    using Wide = unsigned __int128;
    Wide modulus = Wide(1) << bits;
    uint64_t mask = modulus - 1;
    // Also treat Z3 normalizing subtraction as multiplication by all-ones as negation.
    if (op == '*' && (a.lo == mask || b.lo == mask)) {
        b = a.lo == mask ? b : a;
        a = {0,0};
        op = '-';
    }
    Wide lo, hi;
    if (op == '+') {
        lo = Wide(a.lo) + b.lo;
        hi = Wide(a.hi) + b.hi;
    } else if (op == '-') {
        lo = modulus + a.lo - b.hi;
        hi = modulus + a.hi - b.lo;
    } else {
        lo = Wide(a.lo) * b.lo;
        hi = Wide(a.hi) * b.hi;
    }
    if ((lo >> bits) != (hi >> bits))
        return {0,mask};
    return {uint64_t(lo) & mask, uint64_t(hi) & mask};
}
} // namespace ir
