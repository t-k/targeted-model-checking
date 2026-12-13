#pragma once
#include "ir_intervals.hpp"
#include <llvm/IR/InstrTypes.h>
#include <llvm/IR/Instruction.h>
#include <llvm/IR/Intrinsics.h>
#include <z3++.h>
#include <functional>
#include <stdexcept>
#include <string>
#include <utility>

namespace ir {
namespace math {
inline unsigned width(const z3::expr &a, const z3::expr &b) {
    if (&a.ctx() != &b.ctx() || !a.is_bv() || !b.is_bv() ||
        a.get_sort().bv_size() != b.get_sort().bv_size())
        throw std::domain_error("incompatible integer operands");
    return a.get_sort().bv_size();
}

inline z3::expr bit(const z3::expr &predicate) {
    auto &ctx = predicate.ctx();
    return z3::ite(predicate, ctx.bv_val(1, 1), ctx.bv_val(0, 1));
}

inline z3::expr arithmetic(unsigned op, const z3::expr &a, const z3::expr &b) {
    switch (op) {
    case llvm::Instruction::Add:
        return a + b;
    case llvm::Instruction::Sub:
        return a - b;
    case llvm::Instruction::Mul:
        return a * b;
    default:
        throw std::domain_error("unsupported arithmetic");
    }
}

// Widen add/sub by 1 bit and multiply by the original bit width, then compare with the widened result.
inline z3::expr fits(unsigned op, const z3::expr &a, const z3::expr &b, const z3::expr &result,
                     bool sign) {
    auto bits = a.get_sort().bv_size();
    if (!(a.is_numeral() && b.is_numeral())) {
        Intervals intervals;
        auto left = intervals.bounds(a,sign);
        auto right = intervals.bounds(b,sign);
        char kind = op==llvm::Instruction::Add ? '+' : op==llvm::Instruction::Sub ? '-' : '*';
        if (left && right && rangeFits(kind,*left,*right,bits,sign))
            return a.ctx().bool_val(true);
    }
    unsigned extra = op == llvm::Instruction::Mul ? a.get_sort().bv_size() : 1;
    auto extend = [&](const z3::expr &v) { return sign ? z3::sext(v, extra) : z3::zext(v, extra); };
    return arithmetic(op, extend(a), extend(b)) == extend(result);
}
} // namespace math

inline z3::expr compare(unsigned predicate, const z3::expr &a, const z3::expr &b) {
    math::width(a, b);
    using P = llvm::CmpInst;
    switch (predicate) {
    case P::ICMP_EQ:
        return math::bit(a == b);
    case P::ICMP_NE:
        return math::bit(a != b);
    case P::ICMP_UGT:
        return math::bit(z3::ugt(a, b));
    case P::ICMP_UGE:
        return math::bit(z3::uge(a, b));
    case P::ICMP_ULT:
        return math::bit(z3::ult(a, b));
    case P::ICMP_ULE:
        return math::bit(z3::ule(a, b));
    case P::ICMP_SGT:
        return math::bit(z3::sgt(a, b));
    case P::ICMP_SGE:
        return math::bit(z3::sge(a, b));
    case P::ICMP_SLT:
        return math::bit(z3::slt(a, b));
    case P::ICMP_SLE:
        return math::bit(z3::sle(a, b));
    default:
        throw std::domain_error("unsupported integer predicate");
    }
}

// with.overflow returns the wrapped value and overflow flag; leave violation checks to instructions inspecting the flag.
inline std::pair<z3::expr, z3::expr> overflow(unsigned intrinsic, const z3::expr &a, const z3::expr &b) {
    math::width(a, b);
    using I = llvm::Instruction;
    namespace Intr = llvm::Intrinsic;
    auto result = [&](unsigned op, bool sign) {
        auto low = math::arithmetic(op, a, b);
        return std::make_pair(low, math::bit(!math::fits(op, a, b, low, sign)));
    };
    switch (intrinsic) {
    case Intr::sadd_with_overflow:
        return result(I::Add, true);
    case Intr::uadd_with_overflow:
        return result(I::Add, false);
    case Intr::ssub_with_overflow:
        return result(I::Sub, true);
    case Intr::usub_with_overflow:
        return result(I::Sub, false);
    case Intr::smul_with_overflow:
        return result(I::Mul, true);
    case Intr::umul_with_overflow:
        return result(I::Mul, false);
    default:
        throw std::domain_error("unsupported overflow intrinsic");
    }
}

inline z3::expr binary(unsigned opcode, const z3::expr &a, const z3::expr &b, bool nsw, bool nuw,
                       const std::function<void(z3::expr, std::string)> &verify) {
    using I = llvm::Instruction;
    unsigned w = math::width(a, b);
    auto &ctx = a.ctx();
    if ((nsw || nuw) && opcode != I::Add && opcode != I::Sub && opcode != I::Mul && opcode != I::Shl)
        throw std::domain_error("invalid no-wrap flag");
    switch (opcode) {
    case I::Add:
    case I::Sub:
    case I::Mul: {
        auto v = math::arithmetic(opcode, a, b);
        if (nsw)
            verify(math::fits(opcode, a, b, v, true), "signed overflow");
        if (nuw)
            verify(math::fits(opcode, a, b, v, false), "unsigned overflow");
        return v;
    }
    case I::And:
        return a & b;
    case I::Or:
        return a | b;
    case I::Xor:
        return a ^ b;
    case I::UDiv:
    case I::URem:
    case I::SDiv:
    case I::SRem: {
        verify(b != ctx.bv_val(0, w), "division by zero");
        if (opcode == I::UDiv)
            return z3::udiv(a, b);
        if (opcode == I::URem)
            return z3::urem(a, b);
        auto minimum = z3::shl(ctx.bv_val(1, w), ctx.bv_val(w - 1, w));
        verify(a != minimum || b != ctx.bv_val(-1, w), "signed division overflow");
        return opcode == I::SDiv ? a / b : z3::srem(a, b);
    }
    case I::LShr:
    case I::AShr:
    case I::Shl: {
        verify(z3::ult(b, ctx.bv_val(w, w)), "shift range");
        if (opcode == I::LShr)
            return z3::lshr(a, b);
        if (opcode == I::AShr)
            return z3::ashr(a, b);
        auto v = z3::shl(a, b);
        if (nsw)
            verify(z3::ashr(v, b) == a, "signed shift overflow");
        if (nuw)
            verify(z3::lshr(v, b) == a, "unsigned shift overflow");
        return v;
    }
    default:
        throw std::domain_error("unsupported integer opcode");
    }
}
} // namespace ir
