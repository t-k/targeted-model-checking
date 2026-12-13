#pragma once
#include <z3++.h>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>

namespace ir {
// In large post-join formulas, drive all referenced input bits together to 0 or 1.
// Masks only pick candidate models; if the original formula is not satisfied, fall back to full SMT.
inline std::optional<z3::model> endpointModel(
    const z3::expr &goal, const std::map<std::string,z3::expr> &inputs) {
    if (inputs.empty() || inputs.size() > 8)
        return {};
    std::map<unsigned,uint64_t> masks;
    for (auto &[name,x] : inputs) {
        if (!x.is_bv() || x.get_sort().bv_size() > 64)
            return {};
        masks.emplace(x.id(),0);
    }
    std::vector<z3::expr> work{goal};
    std::unordered_set<unsigned> seen;
    unsigned budget = 4096;
    while (!work.empty()) {
        auto term = work.back();
        work.pop_back();
        if (!seen.insert(term.id()).second)
            continue;
        if (!term.is_app() || term.num_args() > budget)
            return {};
        budget -= term.num_args();
        auto input = masks.find(term.id());
        if (input != masks.end()) {
            input->second = UINT64_MAX >> (64-term.get_sort().bv_size());
            continue;
        }
        auto decl = term.decl();
        if (decl.decl_kind() == Z3_OP_EXTRACT) {
            auto source = masks.find(term.arg(0).id());
            if (source != masks.end()) {
                unsigned hi = Z3_get_decl_int_parameter(goal.ctx(),decl,0);
                unsigned lo = Z3_get_decl_int_parameter(goal.ctx(),decl,1);
                source->second |= (UINT64_MAX >> (63-hi+lo)) << lo;
                continue;
            }
        }
        for (unsigned i=0; i<term.num_args(); ++i)
            work.push_back(term.arg(i));
    }
    for (bool ones : {true,false}) {
        z3::model candidate(goal.ctx());
        for (auto &[name,x] : inputs) {
            auto symbol = x.decl();
            auto value = goal.ctx().bv_val(ones ? masks.at(x.id()) : 0, x.get_sort().bv_size());
            candidate.add_const_interp(symbol,value);
        }
        if (candidate.eval(goal,false).is_true())
            return candidate;
    }
    return {};
}
} // namespace ir
