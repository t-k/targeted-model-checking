#pragma once
#include "generated/TmcCore.h"
#include <z3++.h>
#include <optional>
#include <unordered_set>
#include <vector>

namespace ir {
inline bool unsignedQuotient(const z3::expr &x) {
    if (!x.is_app())
        return false;
    auto kind = x.decl().decl_kind();
    return kind==Z3_OP_BUDIV || kind==Z3_OP_BUDIV_I;
}

// x <= n/d を x*d <= n へ変換する。比較は符号なしで、乗算前に幅を倍にする。
inline z3::expr ordered(const z3::expr &a, const z3::expr &b, bool strict) {
    bool left = unsignedQuotient(a);
    auto &q = left ? a : b;
    if (left==unsignedQuotient(b) || q.arg(1).is_numeral())
        return strict ? z3::ult(a,b) : z3::ule(a,b);
    auto &x = left ? b : a;
    unsigned width = x.get_sort().bv_size();
    bool step = TmcCore_quotientStep(left,strict);
    auto lower = z3::zext(x,width);
    if (step)
        lower = lower+1;
    auto fits = z3::ule(lower*z3::zext(q.arg(1),width),z3::zext(q.arg(0),width));
    // Z3の符号なしゼロ除算は最大値を返す。Cのゼロ除算は元の除算位置で別に検査する。
    if (step)
        fits = (x != x.ctx().bv_val(-1,width)) && fits;
    return left ? !fits : fits;
}

// 同じ商の比較を別々の積にすると推移律の検査が重くなる。
// 積を含む式で商の比較が一つに決まるときだけ、その比較を置き換える。
inline z3::expr reduceQuotient(z3::expr goal, unsigned budget=512) {
    std::vector<z3::expr> pending{goal};
    std::unordered_set<unsigned> seen;
    std::optional<z3::expr> comparison;
    bool product=false;
    for (size_t cursor=0; cursor<pending.size(); ++cursor) {
        auto node=pending.at(cursor);
        if (!seen.insert(node.id()).second || !node.is_app())
            continue;
        auto kind=node.decl().decl_kind();
        if (kind==Z3_OP_BMUL)
            product=true;
        bool reverse=kind==Z3_OP_UGEQ || kind==Z3_OP_UGT;
        if (reverse || kind==Z3_OP_ULEQ || kind==Z3_OP_ULT) {
            auto a=node.arg(0), b=node.arg(1);
            if (unsignedQuotient(a) || unsignedQuotient(b)) {
                if (comparison)
                    return goal;
                comparison=node;
            }
        }
        if (node.num_args()>budget)
            return goal;
        budget-=node.num_args();
        for (unsigned i=0; i<node.num_args(); ++i)
            pending.push_back(node.arg(i));
    }
    if (!product || !comparison)
        return goal;
    auto &cmp=comparison.value();
    auto kind=cmp.decl().decl_kind();
    auto a=cmp.arg(0), b=cmp.arg(1);
    if (kind==Z3_OP_UGEQ || kind==Z3_OP_UGT)
        std::swap(a,b);
    z3::expr_vector from(goal.ctx()), to(goal.ctx());
    from.push_back(cmp);
    to.push_back(ordered(a,b,kind==Z3_OP_ULT || kind==Z3_OP_UGT));
    return goal.substitute(from,to);
}
} // namespace ir
