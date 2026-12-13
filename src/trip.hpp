#pragma once
#include <z3++.h>
#include <cstdint>

namespace native {
struct Trip {
    z3::expr count, safe;
};

// Step is a positive constant; reject this trip count if the final update wraps in 32 bits.
inline Trip trip(const z3::expr &start, const z3::expr &end, bool up, bool inclusive, uint32_t step) {
    auto &ctx = start.ctx();
    auto low = up ? start : end;
    auto high = up ? end : start;
    auto zero = ctx.bv_val(0, 32);
    if (step == 1 && !inclusive && z3::eq(low, zero))
        return {high, ctx.bool_val(true)};
    if (step == 1 && !inclusive)
        return {z3::ite(z3::ult(low, high), high - low, zero).simplify(), ctx.bool_val(true)};
    auto stride = ctx.bv_val(step, 64);
    auto gap = z3::zext(high, 32) - z3::zext(low, 32);
    auto count =
        z3::ite(z3::ule(low, high), z3::udiv(gap + stride - (inclusive ? 0 : 1), stride), ctx.bv_val(0, 64));
    auto room = up ? ~start : start;
    return {count.extract(31, 0).simplify(), z3::ule(count * stride, z3::zext(room, 32)).simplify()};
}

// Preserve bit 32 of the product before dividing by 2, then truncate only the final result to 32 bits.
inline z3::expr triangle(const z3::expr &k) {
    auto wide = z3::zext(k, 1);
    return (wide * (wide - 1)).extract(32, 1).simplify();
}
} // namespace native
