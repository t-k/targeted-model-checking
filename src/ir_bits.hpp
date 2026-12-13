#pragma once
#include <llvm/IR/Intrinsics.h>
#include <z3++.h>
#include <functional>
#include <stdexcept>
#include <string>

namespace ir {

// Z3 bit-vector semantics for LLVM bit-manipulation, saturating arithmetic, min/max, and abs intrinsics.
inline z3::expr bitIntrinsic(unsigned id, const std::vector<z3::expr> &a,
                             const std::function<void(z3::expr, std::string)> &check,
                             bool used = true) {
    namespace Intr = llvm::Intrinsic;
    auto &c = a.at(0).ctx();
    auto x = a[0];
    unsigned w = x.get_sort().bv_size();
    switch (id) {
    case Intr::bswap: {
        if (w % 16 != 0 || w == 0)
            throw std::domain_error("bswap width");
        unsigned bytes = w / 8;
        z3::expr res = x.extract(7, 0);
        for (unsigned i = 1; i < bytes; ++i)
            res = z3::concat(res, x.extract(i * 8 + 7, i * 8));
        return res.simplify();
    }
    case Intr::bitreverse: {
        z3::expr res = x.extract(0, 0);
        for (unsigned i = 1; i < w; ++i)
            res = z3::concat(res, x.extract(i, i));
        return res.simplify();
    }
    case Intr::ctpop: {
        z3::expr sum = c.bv_val(0, w);
        for (unsigned i = 0; i < w; ++i)
            sum = sum + z3::zext(x.extract(i, i), w - 1);
        return sum.simplify();
    }
    case Intr::ctlz: {
        if (a.size() != 2)
            throw std::domain_error("ctlz signature");
        auto zeroPoison = a[1] != 0;
        if (used)
            check(!(zeroPoison && x == 0), "ctlz of zero");
        z3::expr res = c.bv_val(w, w);
        for (unsigned i = 0; i < w; ++i)
            res = z3::ite(x.extract(i, i) == 1, c.bv_val(w - 1 - i, w), res);
        return res.simplify();
    }
    case Intr::cttz: {
        if (a.size() != 2)
            throw std::domain_error("cttz signature");
        auto zeroPoison = a[1] != 0;
        if (used)
            check(!(zeroPoison && x == 0), "cttz of zero");
        z3::expr res = c.bv_val(w, w);
        for (unsigned i = w; i > 0; --i)
            res = z3::ite(x.extract(i - 1, i - 1) == 1, c.bv_val(i - 1, w), res);
        return res.simplify();
    }
    case Intr::fshl:
    case Intr::fshr: {
        if (a.size() != 3)
            throw std::domain_error("funnel shift signature");
        auto y = a[1];
        auto shift = z3::urem(a[2], c.bv_val(w, w));
        auto wide = z3::concat(x, y);
        auto sw = z3::zext(shift, w);
        if (id == Intr::fshl)
            return z3::shl(wide, sw).extract(2 * w - 1, w).simplify();
        return z3::lshr(wide, sw).extract(w - 1, 0).simplify();
    }
    case Intr::abs: {
        if (a.size() != 2)
            throw std::domain_error("abs signature");
        auto minVal = z3::shl(c.bv_val(1, w), c.bv_val(w - 1, w));
        auto minPoison = a[1] != 0;
        if (used)
            check(!(minPoison && x == minVal), "abs of INT_MIN");
        return z3::ite(z3::slt(x, c.bv_val(0, w)), -x, x).simplify();
    }
    case Intr::smax:
        return z3::ite(z3::sgt(x, a.at(1)), x, a.at(1)).simplify();
    case Intr::smin:
        return z3::ite(z3::slt(x, a.at(1)), x, a.at(1)).simplify();
    case Intr::umax:
        return z3::ite(z3::ugt(x, a.at(1)), x, a.at(1)).simplify();
    case Intr::umin:
        return z3::ite(z3::ult(x, a.at(1)), x, a.at(1)).simplify();
    case Intr::uadd_sat: {
        auto sum = z3::zext(x, 1) + z3::zext(a.at(1), 1);
        auto maxv = ~c.bv_val(0, w);
        return z3::ite(sum.extract(w, w) == 1, maxv, sum.extract(w - 1, 0)).simplify();
    }
    case Intr::usub_sat: {
        auto y = a.at(1);
        return z3::ite(z3::ult(x, y), c.bv_val(0, w), x - y).simplify();
    }
    case Intr::sadd_sat: {
        auto sum = z3::sext(x, 1) + z3::sext(a.at(1), 1);
        auto minv = z3::shl(c.bv_val(1, w), c.bv_val(w - 1, w));
        auto maxv = ~minv;
        auto smin = z3::sext(minv, 1), smax = z3::sext(maxv, 1);
        return z3::ite(z3::sgt(sum, smax), maxv,
                       z3::ite(z3::slt(sum, smin), minv, sum.extract(w - 1, 0))).simplify();
    }
    case Intr::ssub_sat: {
        auto diff = z3::sext(x, 1) - z3::sext(a.at(1), 1);
        auto minv = z3::shl(c.bv_val(1, w), c.bv_val(w - 1, w));
        auto maxv = ~minv;
        auto smin = z3::sext(minv, 1), smax = z3::sext(maxv, 1);
        return z3::ite(z3::sgt(diff, smax), maxv,
                       z3::ite(z3::slt(diff, smin), minv, diff.extract(w - 1, 0))).simplify();
    }
    default:
        throw std::domain_error("unsupported bit intrinsic");
    }
}

} // namespace ir
