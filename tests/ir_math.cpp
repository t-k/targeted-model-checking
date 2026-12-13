#include "ir_math.hpp"
#include <llvm/ADT/APInt.h>
#include <llvm/ADT/SmallString.h>
#include <cassert>
#include <fstream>
#include <iostream>

using llvm::APInt;
using I = llvm::Instruction;
using P = llvm::CmpInst;
namespace Intr = llvm::Intrinsic;

static z3::expr bits(z3::context &ctx, const APInt &v) {
    llvm::SmallString<48> digits;
    v.toStringUnsigned(digits);
    return ctx.bv_val(digits.c_str(), v.getBitWidth());
}

static void check(z3::context &ctx, const APInt &x, const APInt &y) {
    auto a = bits(ctx, x), b = bits(ctx, y);
    auto expect = [&](const z3::expr &actual, const APInt &want) {
        assert(actual.is_bv() && actual.get_sort().bv_size() == want.getBitWidth());
        assert((actual == bits(ctx, want)).simplify().is_true());
    };
    auto binary = [&](unsigned op, const APInt &want, bool safe = true, bool nsw = false,
                      bool nuw = false) {
        bool ok = true;
        auto actual = ir::binary(op, a, b, nsw, nuw, [&](z3::expr pred, const std::string &reason) {
            assert(!reason.empty() && pred.is_bool());
            ok &= pred.simplify().is_true();
        });
        assert(ok == safe);
        if (safe)
            expect(actual, want);
    };
    auto checked = [&](unsigned op, unsigned sid, unsigned uid, const APInt &want, bool so, bool uo) {
        binary(op, want);
        binary(op, want, !so, true, false);
        binary(op, want, !uo, false, true);
        binary(op, want, !so && !uo, true, true);
        for (auto id : {sid, uid}) {
            auto result = ir::overflow(id, a, b);
            expect(result.first, want);
            expect(result.second, APInt(1, id == sid ? so : uo));
        }
    };
    bool so, uo;
    auto sum = x.sadd_ov(y, so);
    (void)x.uadd_ov(y, uo);
    checked(I::Add, Intr::sadd_with_overflow, Intr::uadd_with_overflow, sum, so, uo);
    auto diff = x.ssub_ov(y, so);
    (void)x.usub_ov(y, uo);
    checked(I::Sub, Intr::ssub_with_overflow, Intr::usub_with_overflow, diff, so, uo);
    auto prod = x.smul_ov(y, so);
    (void)x.umul_ov(y, uo);
    checked(I::Mul, Intr::smul_with_overflow, Intr::umul_with_overflow, prod, so, uo);
    binary(I::And, x & y);
    binary(I::Or, x | y);
    binary(I::Xor, x ^ y);
    bool usafe = !y.isZero(), ssafe = usafe && !(x.isMinSignedValue() && y.isAllOnes());
    binary(I::UDiv, usafe ? x.udiv(y) : x, usafe);
    binary(I::URem, usafe ? x.urem(y) : x, usafe);
    binary(I::SDiv, ssafe ? x.sdiv(y) : x, ssafe);
    binary(I::SRem, ssafe ? x.srem(y) : x, ssafe);
    bool valid = y.ult(x.getBitWidth());
    binary(I::LShr, valid ? x.lshr(y) : x, valid);
    binary(I::AShr, valid ? x.ashr(y) : x, valid);
    binary(I::Shl, valid ? x.shl(y) : x, valid);
    if (valid) {
        auto shifted = x.sshl_ov(y, so);
        (void)x.ushl_ov(y, uo);
        binary(I::Shl, shifted, !so, true, false);
        binary(I::Shl, shifted, !uo, false, true);
        binary(I::Shl, shifted, !so && !uo, true, true);
    }
    auto cmp = [&](unsigned pred, bool value) { expect(ir::compare(pred, a, b), APInt(1, value)); };
    cmp(P::ICMP_EQ, x == y);
    cmp(P::ICMP_NE, x != y);
    cmp(P::ICMP_SLT, x.slt(y));
    cmp(P::ICMP_SLE, x.sle(y));
    cmp(P::ICMP_SGT, x.sgt(y));
    cmp(P::ICMP_SGE, x.sge(y));
    cmp(P::ICMP_ULT, x.ult(y));
    cmp(P::ICMP_ULE, x.ule(y));
    cmp(P::ICMP_UGT, x.ugt(y));
    cmp(P::ICMP_UGE, x.uge(y));
}

static APInt sample(unsigned w, const std::string &name) {
    if (name == "zero")
        return APInt(w, 0);
    if (name == "one")
        return APInt(w, 1);
    if (name == "umax")
        return APInt::getMaxValue(w);
    if (name == "smin")
        return APInt::getSignedMinValue(w);
    if (name == "smax")
        return APInt::getSignedMaxValue(w);
    if (name == "width")
        return APInt(w, w);
    assert(name == "top");
    return APInt(w, w - 1);
}

// Even when intervals are inconclusive, return the same verdict as the original widening operation across all inputs.
static void symbolic(z3::context &ctx) {
    for (auto w : {8u,32u,64u,128u}) {
        auto x=ctx.bv_const("symbol",w);
        auto one=ctx.bv_val(1,w);
        auto small=x & ctx.bv_val(7,w);
        for (auto op : {I::Add,I::Sub,I::Mul})
            for (bool sign : {false,true}) {
                auto checked=[&](z3::expr a,z3::expr b) {
                    return ir::math::fits(op,a,b,ir::math::arithmetic(op,a,b),sign);
                };
                assert(checked(small+one,one).is_true()==(w<=64));
                assert(checked(ctx.bv_val(9,w),small).is_true()==(w<=64));
                auto other=ctx.bv_val(2,w);
                auto exact=checked(x,other);
                assert(!exact.is_true());
                auto extend=[&](z3::expr n){return sign ? z3::sext(n,w) : z3::zext(n,w);};
                auto wide=ir::math::arithmetic(op,extend(x),extend(other));
                auto low=ir::math::arithmetic(op,x,other);
                z3::solver solver(ctx);
                solver.add(exact!=(wide==extend(low)));
                assert(solver.check()==z3::unsat);
            }
    }
    auto input=ctx.bv_const("branch",8);
    auto v=z3::ite(input==0,ctx.bv_val(-1,8),ctx.bv_val(1,8));
    ir::Intervals mixed;
    auto negative=mixed.bounds(v,true);
    auto raw=mixed.bounds(v);
    assert(negative && negative->lo==127 && negative->hi==129);
    assert(raw && raw->lo==1 && raw->hi==255);
    auto checkRange=[&](const z3::expr &term,unsigned lo,unsigned hi) {
        auto r=ir::Intervals{}.bounds(term,true);
        assert(r && r->lo==lo && r->hi==hi);
    };
    checkRange(v+2,129,131);
    checkRange(2-v,129,131);
    checkRange(v*3,125,131);
    checkRange(v+127,0,255);
    checkRange(z3::concat(ctx.bv_val(0,8),v),32769,33023);
    checkRange(z3::zext(v,8),32769,33023);
    auto q=input & 1;
    auto near=q+126;
    auto two=ctx.bv_val(2,8);
    assert(!ir::math::fits(I::Add,near,two,near+two,true).is_true());
    assert(ir::math::fits(I::Sub,near,two,near-two,true).is_true());
    assert(!ir::math::fits(I::Sub,q,two,q-two,false).is_true());
    assert(ir::math::fits(I::Mul,q,two,q*two,false).is_true());
    auto x=ctx.bv_const("deep",32);
    auto y=x&7;
    ir::Intervals limited;
    limited.budget=1;
    assert(!limited.bounds(y));
    for (unsigned i=0;i<130;++i)
        y=y+1;
    assert(!ir::Intervals{}.bounds(y));
    auto one=ctx.bv_val(1,32);
    assert(!ir::math::fits(I::Add,y,one,y+one,true).is_true());
}

int main(int argc, char **argv) {
    z3::context ctx;
    symbolic(ctx);
    for (unsigned w : {1u, 4u})
        for (unsigned a = 0; a < (1u << w); ++a)
            for (unsigned b = 0; b < (1u << w); ++b)
                check(ctx, APInt(w, a), APInt(w, b));
    for (unsigned w : {8u, 16u, 32u, 64u, 128u})
        for (auto a : {"zero", "one", "umax", "smin", "smax", "width", "top"})
            for (auto b : {"zero", "one", "umax", "smin", "smax", "width", "top"})
                check(ctx, sample(w, a), sample(w, b));
    if (argc == 2) {
        std::ifstream table(argv[1]);
        std::string header, a, b;
        unsigned w, rows = 0;
        std::getline(table, header);
        assert(header == "Width\tA\tB");
        while (table >> w >> a >> b) {
            check(ctx, sample(w, a), sample(w, b));
            ++rows;
        }
        assert(table.eof() && rows);
        std::cout << rows << " PICT rows passed\n";
    }
    auto reject = [](auto f) {
        try {
            f();
        } catch (const std::domain_error &) {
            return;
        }
        assert(false);
    };
    auto a = ctx.bv_const("a", 8);
    reject([&] { ir::compare(P::FCMP_FALSE, a, a); });
    reject([&] { ir::overflow(Intr::abs, a, a); });
    reject([&] { ir::binary(I::FAdd, a, a, false, false, {}); });
    reject([&] { ir::compare(P::ICMP_EQ, a, ctx.bv_val(0, 16)); });
    reject([&] { ir::compare(P::ICMP_EQ, ctx.bool_val(false), ctx.bool_val(true)); });
    reject([&] { ir::binary(I::And, a, a, true, false, {}); });
    reject([&] { ir::binary(I::Xor, a, a, false, true, {}); });
    z3::context foreign;
    reject([&] { ir::compare(P::ICMP_EQ, a, foreign.bv_val(0, 8)); });
    std::cout << "LLVM APInt comparison passed (505 operand pairs)\n";
}
