#pragma once
#include "ir_memory.hpp"
#include <llvm/ADT/FloatingPointMode.h>
#include <llvm/IR/Instructions.h>

namespace ir {
// Preserve raw bit patterns for stores, copies, and sign operations; delegate only numeric comparisons and arithmetic to FP theory.
inline z3::sort fpSort(z3::context &ctx, unsigned w) {
    need(w == 32 || w == 64, "floating-point format");
    return w == 32 ? ctx.fpa_sort<32>() : ctx.fpa_sort<64>();
}
inline z3::expr fp(const z3::expr &v) {
    return v.mk_from_ieee_bv(fpSort(v.ctx(), width(v)));
}
inline z3::expr fpBits(const z3::expr &x) {
    auto &ctx = x.ctx();
    auto raw = x.mk_to_ieee_bv();
    auto w = width(raw);
    // SMT has a single canonical NaN; leave the sign and payload of computed quiet NaNs unconstrained.
    auto fraction = w == 32 ? 23u : 52u;
    auto arbitrary = z3::expr(ctx, Z3_mk_fresh_const(ctx, "nan", ctx.bv_sort(fraction)));
    auto nan = z3::concat(arbitrary.extract(fraction-1, fraction-1),
                          z3::concat(ctx.bv_val(-1, w-fraction), arbitrary.extract(fraction-2, 0)));
    return z3::ite(x.mk_is_nan(), nan, raw);
}
inline z3::expr fpCompare(llvm::CmpInst::Predicate p, const z3::expr &a, const z3::expr &b) {
    // LLVM predicates encode unordered, less, greater, and equal truth values in 4 bits.
    using C = llvm::CmpInst;
    auto v = a.ctx().bool_val(false);
    if (p & C::FCMP_UNO)
        v = v || a.mk_is_nan() || b.mk_is_nan();
    if (p & C::FCMP_OLT)
        v = v || a < b;
    if (p & C::FCMP_OGT)
        v = v || a > b;
    if (p & C::FCMP_OEQ)
        v = v || z3::fp_eq(a,b);
    return bit(v);
}
inline z3::expr fpClass(const z3::expr &x, unsigned mask) {
    using namespace llvm;
    auto w = width(x);
    auto value = fp(x);
    auto neg = x.extract(w-1,w-1) != 0;
    auto quiet = w == 32 ? 22 : 51;
    auto yes = x.ctx().bool_val(false);
    auto add = [&](unsigned cls, const z3::expr &test) {
        if (mask & cls)
            yes = yes || test;
    };
    add(fcSNan, value.mk_is_nan() && x.extract(quiet,quiet) == 0);
    add(fcQNan, value.mk_is_nan() && x.extract(quiet,quiet) != 0);
    add(fcNegInf, neg && value.mk_is_inf());
    add(fcPosInf, !neg && value.mk_is_inf());
    add(fcNegZero, neg && value.mk_is_zero());
    add(fcPosZero, !neg && value.mk_is_zero());
    add(fcNegNormal, neg && value.mk_is_normal());
    add(fcPosNormal, !neg && value.mk_is_normal());
    add(fcNegSubnormal, neg && value.mk_is_subnormal());
    add(fcPosSubnormal, !neg && value.mk_is_subnormal());
    return bit(yes);
}

template<class Verify>
z3::expr fpCast(unsigned op, const z3::expr &x, unsigned w, Verify verify) {
    using I = llvm::Instruction;
    auto &ctx = x.ctx();
    switch (op) {
    // Integer-to-float casts never produce NaN; avoid branching so the original term can be recovered across memory.
    case I::SIToFP: return z3::sbv_to_fpa(x, fpSort(ctx,w)).mk_to_ieee_bv();
    case I::UIToFP: return z3::ubv_to_fpa(x, fpSort(ctx,w)).mk_to_ieee_bv();
    case I::FPTrunc:
    case I::FPExt: return fpBits(z3::fpa_to_fpa(fp(x), fpSort(ctx,w)));
    case I::FPToSI:
    case I::FPToUI: {
        bool sign = op == I::FPToSI;
        auto value = fp(x);
        auto rtz = z3::expr(ctx, Z3_mk_fpa_rtz(ctx));
        auto truncated = z3::expr(ctx, Z3_mk_fpa_round_to_integral(ctx, rtz, value));
        // Check range after truncation toward zero; e.g., converting -0.75 to unsigned yields 0.
        auto power = z3::shl(ctx.bv_val(1,w+1), w-unsigned(sign));
        auto upper = z3::ubv_to_fpa(power, value.get_sort());
        auto lower = sign ? -upper : fp(ctx.bv_val(0,width(x)));
        verify(!value.mk_is_nan() && !value.mk_is_inf() && truncated >= lower && truncated < upper,
               "float to integer out of range");
        return z3::expr(ctx, sign ? Z3_mk_fpa_to_sbv(ctx,rtz,value,w)
                                  : Z3_mk_fpa_to_ubv(ctx,rtz,value,w));
    }
    default: throw std::domain_error("unsupported floating-point cast");
    }
}
} // namespace ir
