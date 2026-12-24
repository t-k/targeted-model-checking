#pragma once
#include "ir_range.hpp"
#include <optional>
#include <unordered_map>
#include <z3++.h>

namespace ir {
// Cache intervals by AST node ID only while operands stay live; traverse shared parts of merged paths once.
struct Intervals {
    std::unordered_map<uint64_t, Bounds> known;
    const std::unordered_map<uint64_t, Bounds> *names = nullptr; // Bounds of opaque constants, under the same keys.
    unsigned budget = 512;
    std::optional<Bounds> bounds(const z3::expr &x, bool sign = false, unsigned depth = 128) {
        if (!depth || !budget || !x.is_app() || !x.is_bv() || x.get_sort().bv_size() > 64)
            return {};
        // Distinguish signed and unsigned queries on the same subexpression.
        uint64_t key = (uint64_t(x.id())<<1) | sign;
        auto found = known.find(key);
        if (found != known.end())
            return found->second;
        if (names)
            if (auto it = names->find(key); it != names->end())
                return it->second;
        --budget;
        auto result = evaluate(x, depth-1,sign);
        if (result)
            known.emplace(key, *result);
        return result;
    }
    std::optional<Bounds> evaluate(const z3::expr &x, unsigned depth, bool sign) {
        auto bits = x.get_sort().bv_size();
        auto kind = x.decl().decl_kind();
        bool arithmetic = kind==Z3_OP_BADD || kind==Z3_OP_BSUB || kind==Z3_OP_BMUL;
        if (sign && kind!=Z3_OP_ITE && !arithmetic) {
            auto raw = evaluate(x,depth,false);
            if (!raw)
                return {};
            return signedOrder(*raw,bits);
        }
        uint64_t n;
        if (x.is_numeral_u64(n))
            return Bounds{n,n};
        Bounds full{0,UINT64_MAX >> (64-bits)};
        if (kind == Z3_OP_ITE) {
            auto yes = bounds(x.arg(1),sign,depth);
            auto no = bounds(x.arg(2),sign,depth);
            if (!yes || !no)
                return {};
            return Bounds{std::min(yes->lo,no->lo), std::max(yes->hi,no->hi)};
        }
        if (kind == Z3_OP_ZERO_EXT)
            return bounds(x.arg(0),false,depth);
        if ((kind == Z3_OP_BUREM || kind == Z3_OP_BUREM_I) &&
            x.arg(1).is_numeral_u64(n) && n)
            return Bounds{0,n-1};
        if (kind == Z3_OP_BLSHR && x.arg(1).is_numeral_u64(n))
            return Bounds{0,n < bits ? full.hi >> n : 0};
        // Even for unknown subexpressions, the bit-width upper bound remains useful for concat and bitmasks.
        if (!arithmetic && kind != Z3_OP_CONCAT && kind != Z3_OP_BAND)
            return full;
        auto result = bounds(x.arg(0),sign,depth);
        for (unsigned i=1; result && i<x.num_args(); ++i) {
            auto arg = x.arg(i);
            auto operand = bounds(arg,sign,depth);
            if (!operand)
                return {};
            if (kind == Z3_OP_CONCAT) {
                result = Bounds{(result->lo << arg.get_sort().bv_size()) | operand->lo,
                                (result->hi << arg.get_sort().bv_size()) | operand->hi};
            } else if (kind == Z3_OP_BAND) {
                result = Bounds{0,std::min(result->hi,operand->hi)};
            } else {
                char op = kind==Z3_OP_BADD ? '+' : kind==Z3_OP_BSUB ? '-' : '*';
                result = sign ? signedArithmetic(op,*result,*operand,bits)
                              : arithmeticRange(op,*result,*operand,bits);
            }
        }
        return result;
    }
};
} // namespace ir
