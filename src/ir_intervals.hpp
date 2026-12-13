#pragma once
#include "ir_range.hpp"
#include <optional>
#include <unordered_map>
#include <z3++.h>

namespace ir {
// 演算の両辺が生きている間だけAST番号から区間を引く。合流した経路の共通部分は一度だけたどる。
struct Intervals {
    std::unordered_map<unsigned, Bounds> known;
    unsigned budget = 512;
    std::optional<Bounds> bounds(const z3::expr &x, unsigned depth = 128) {
        if (!depth || !budget || !x.is_app() || !x.is_bv() || x.get_sort().bv_size() > 64)
            return {};
        auto found = known.find(x.id());
        if (found != known.end())
            return found->second;
        --budget;
        auto result = evaluate(x, depth-1);
        if (result)
            known.emplace(x.id(), *result);
        return result;
    }
    std::optional<Bounds> evaluate(const z3::expr &x, unsigned depth) {
        uint64_t n;
        if (x.is_numeral_u64(n))
            return Bounds{n,n};
        auto kind = x.decl().decl_kind();
        auto bits = x.get_sort().bv_size();
        Bounds full{0,UINT64_MAX >> (64-bits)};
        if (kind == Z3_OP_ITE) {
            auto yes = bounds(x.arg(1),depth);
            auto no = bounds(x.arg(2),depth);
            if (!yes || !no)
                return {};
            return Bounds{std::min(yes->lo,no->lo), std::max(yes->hi,no->hi)};
        }
        if (kind == Z3_OP_ZERO_EXT)
            return bounds(x.arg(0),depth);
        if ((kind == Z3_OP_BUREM || kind == Z3_OP_BUREM_I) &&
            x.arg(1).is_numeral_u64(n) && n)
            return Bounds{0,n-1};
        if (kind == Z3_OP_BLSHR && x.arg(1).is_numeral_u64(n))
            return Bounds{0,n < bits ? full.hi >> n : 0};
        // 未知の部分式でも、そのビット幅の上限は連結やマスクに利用できる。
        if (kind != Z3_OP_BADD && kind != Z3_OP_BSUB && kind != Z3_OP_BMUL &&
            kind != Z3_OP_CONCAT && kind != Z3_OP_BAND)
            return full;
        auto result = bounds(x.arg(0),depth);
        for (unsigned i=1; result && i<x.num_args(); ++i) {
            auto arg = x.arg(i);
            auto operand = bounds(arg,depth);
            if (!operand)
                return {};
            if (kind == Z3_OP_CONCAT) {
                result = Bounds{(result->lo << arg.get_sort().bv_size()) | operand->lo,
                                (result->hi << arg.get_sort().bv_size()) | operand->hi};
            } else if (kind == Z3_OP_BAND) {
                result = Bounds{0,std::min(result->hi,operand->hi)};
            } else {
                result = arithmeticRange(kind == Z3_OP_BADD ? '+' : kind == Z3_OP_BSUB ? '-' : '*',
                                         *result,*operand,bits);
            }
        }
        return result;
    }
};
} // namespace ir
