#pragma once
#include "generated/TmcCore.h"
#include <z3++.h>
#include <chrono>
#include <optional>
#include <vector>
#include <unordered_set>
#include <unordered_map>

namespace ir {
// Map identical subexpressions to the same integer within a query; preserve only value bounds for unsupported subterms.
class Linear {
    using E=z3::expr;
    z3::context &ctx;
    std::unordered_map<unsigned,E> cache;
    std::unordered_map<unsigned,E> powers;
    unsigned remaining;
    E power(unsigned n) {
        auto it = powers.find(n);
        if (it != powers.end())
            return it->second;
        return powers.emplace(n, z3::bv2int(z3::shl(ctx.bv_val(1,n+1),static_cast<int>(n)),false).simplify()).first->second;
    }
    E signedValue(E value,unsigned w) {
        return z3::ite(value<power(w-1),value,value-power(w));
    }
    E coefficient(const E &x) {
        auto bits=x.get_sort().bv_size();
        uint64_t n;
        if (bits<=64 && x.is_numeral_u64(n)) {
            auto magnitude=TmcCore_negMagnitude(n,UINT64_MAX>>(64-bits));
            return magnitude ? -ctx.int_val(magnitude) : ctx.int_val(n);
        }
        return z3::bv2int(x,true).simplify();
    }
    E opaque(const E &x) {
        auto sort=x.is_bool()?ctx.bool_sort():ctx.int_sort();
        E v(ctx,Z3_mk_fresh_const(ctx,"linear",sort));
        if (x.is_bv())
            bounds.push_back(v>=0 && v<power(x.get_sort().bv_size()));
        return v;
    }
    E evaluate(const E &x,unsigned depth) {
        if (!x.is_app() || (!x.is_bv() && !x.is_bool()))
            throw Skip{};
        auto kind=x.decl().decl_kind();
        auto w=x.is_bv()?x.get_sort().bv_size():0;
        // Also support the extra 1-bit extension LLVM adds when checking 128-bit arithmetic.
        if (w>129 || x.num_args()>remaining)
            throw Skip{};
        remaining-=x.num_args();
        auto arg=[&](unsigned i){return translate(x.arg(i),depth+1);};
        auto sign=[&](unsigned i){return signedValue(arg(i),x.arg(i).get_sort().bv_size());};
        switch (kind) {
        case Z3_OP_TRUE: case Z3_OP_FALSE: return x;
        case Z3_OP_BNUM: return z3::bv2int(x,false).simplify();
        case Z3_OP_ITE: return z3::ite(arg(0),arg(1),arg(2));
        case Z3_OP_NOT: return !arg(0);
        case Z3_OP_EQ: return arg(0)==arg(1);
        case Z3_OP_DISTINCT: if (x.num_args()==2) return arg(0)!=arg(1); break;
        case Z3_OP_AND: case Z3_OP_OR: {
            z3::expr_vector values(ctx);
            for (unsigned i=0;i<x.num_args();++i) values.push_back(arg(i));
            return kind==Z3_OP_AND?z3::mk_and(values):z3::mk_or(values);
        }
        case Z3_OP_ULT: return arg(0)<arg(1);
        case Z3_OP_ULEQ: return arg(0)<=arg(1);
        case Z3_OP_UGT: return arg(0)>arg(1);
        case Z3_OP_UGEQ: return arg(0)>=arg(1);
        case Z3_OP_SLT: return sign(0)<sign(1);
        case Z3_OP_SLEQ: return sign(0)<=sign(1);
        case Z3_OP_SGT: return sign(0)>sign(1);
        case Z3_OP_SGEQ: return sign(0)>=sign(1);
        case Z3_OP_ZERO_EXT: return arg(0);
        case Z3_OP_SIGN_EXT: return z3::mod(sign(0),power(w));
        case Z3_OP_BNOT: return power(w)-1-arg(0);
        case Z3_OP_BNEG: return z3::mod(-arg(0),power(w));
        case Z3_OP_BSUB: return z3::mod(arg(0)-arg(1),power(w));
        case Z3_OP_BADD: {
            auto sum=arg(0);
            for (unsigned i=1;i<x.num_args();++i) sum=sum+arg(i);
            return z3::mod(sum,power(w));
        }
        case Z3_OP_BMUL:
            if (x.num_args()==2 && x.arg(0).is_numeral())
                return z3::mod(coefficient(x.arg(0))*arg(1),power(w));
            if (x.num_args()==2 && x.arg(1).is_numeral())
                return z3::mod(coefficient(x.arg(1))*arg(0),power(w));
            break;
        case Z3_OP_CONCAT: {
            auto val=arg(0);
            for (unsigned i=1;i<x.num_args();++i)
                val=val*power(x.arg(i).get_sort().bv_size())+arg(i);
            return val;
        }
        case Z3_OP_EXTRACT:
            return z3::mod(arg(0)/power(x.lo()),power(w));
        default: break;
        }
        return opaque(x);
    }
public:
    struct Skip {};
    z3::expr_vector bounds;
    explicit Linear(z3::context &c,unsigned budget=512):ctx(c),remaining(budget),bounds(c){}
    E translate(const E &x,unsigned depth=0) {
        if (depth>96) throw Skip{};
        auto known=cache.find(x.id());
        if (known!=cache.end()) return known->second;
        auto result=evaluate(x,depth);
        // Tie byte concatenations to a shared integer via equality instead of expanding them into every comparison.
        if (x.is_bv() && x.decl().decl_kind()==Z3_OP_CONCAT && x.get_sort().bv_size()%32==0 &&
            x.arg(x.num_args()-1).get_sort().bv_size()==8) {
            auto word=opaque(x);
            bounds.push_back(word==result);
            result=word;
        }
        return cache.emplace(x.id(),result).first->second;
    }
};

// Restrict to formulas with multiple wide additions/subtractions from branch joins; use the original check otherwise.
inline bool linearCandidate(const z3::expr &goal) {
    std::vector<z3::expr> nodes{goal};
    std::unordered_set<unsigned> seen;
    unsigned adds=0;
    bool constantProduct=false;
    for (size_t i=0;i<nodes.size();++i) {
        auto x=nodes.at(i);
        if (!seen.insert(x.id()).second || !x.is_app()) continue;
        auto kind=x.decl().decl_kind();
        if ((kind==Z3_OP_BADD || kind==Z3_OP_BSUB) && x.get_sort().bv_size()>=32) ++adds;
        if (kind==Z3_OP_BMUL && x.num_args()==2 && (x.arg(0).is_numeral() || x.arg(1).is_numeral())) constantProduct=true;
        if (adds>=2 && constantProduct) return true;
        if (x.num_args()>512-nodes.size()) return false;
        for (unsigned j=0;j<x.num_args();++j) nodes.push_back(x.arg(j));
    }
    return false;
}

// The resource units that all solvers of the context of `solver` have consumed so far; wraps around.
inline uint32_t resourceCount(const z3::solver &solver) {
    auto stats = solver.statistics();
    for (unsigned i = 0; i < stats.size(); ++i)
        if (stats.is_uint(i) && stats.key(i) == "rlimit count")
            return stats.uint_value(i);
    return 0;
}

// Models of the relaxed formula may violate original array or unsupported operations; accept only unsat results.
// Whatever the result, the units that the check consumes are added to `spent`.
inline bool linearUnsat(const z3::expr &goal,
                        std::optional<std::chrono::steady_clock::time_point> deadline = std::nullopt,
                        bool *timedOut = nullptr, unsigned units = 1500000u, uint64_t *spent = nullptr) {
    try {
        Linear lift(goal.ctx());
        auto formula=lift.translate(goal);

        z3::solver solver(goal.ctx(),"QF_LIA");
        solver.set("arith.solver",2u);
        solver.set("rlimit",units);
        solver.add(lift.bounds);
        solver.add(formula.simplify());
        if (deadline) {
            auto now = std::chrono::steady_clock::now();
            if (now >= *deadline) {
                if (timedOut)
                    *timedOut = true;
                return false;
            }
            auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(*deadline - now).count();
            solver.set("timeout", rem > 0 ? static_cast<unsigned>(rem) : 1u);
        }
        // Ask this solver for the counter: creating another one would change the order of later terms and with it how the
        // remaining solvers search.
        const auto before = spent ? resourceCount(solver) : 0;
        auto res = solver.check();
        if (spent)
            *spent += uint32_t(resourceCount(solver) - before);
        if (res == z3::unknown && deadline && solver.reason_unknown().find("timeout") != std::string::npos) {
            if (timedOut)
                *timedOut = true;
        }
        return res == z3::unsat;
    } catch (const Linear::Skip &) {
        return false;
    }
}
} // namespace ir
