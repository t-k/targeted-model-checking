#pragma once
#include "generated/TmcCore.h"
#include <z3++.h>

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
} // namespace ir
