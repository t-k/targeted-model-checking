#include "quotient.hpp"
#include <cassert>

int main() {
    z3::context ctx;
    for (unsigned w : {1u,3u,5u,8u,16u,32u,64u,128u}) {
        auto x=ctx.bv_const("x",w), n=ctx.bv_const("n",w), d=ctx.bv_const("d",w);
        auto q=z3::udiv(n,d);
        for (bool left : {false,true})
            for (bool strict : {false,true}) {
                auto a=left ? q : x, b=left ? x : q;
                auto expected=strict ? z3::ult(a,b) : z3::ule(a,b);
                auto actual=ir::ordered(a,b,strict);
                assert(actual.to_string().find("bvudiv")==std::string::npos);
                if (w<=5) {
                    z3::solver s(ctx);
                    s.add(actual!=expected);
                    assert(s.check()==z3::unsat);
                }
                auto zero=ctx.bv_val(0,w), one=ctx.bv_val(1,w), max=~zero;
                for (auto limit : {zero,one,max})
                    for (auto divisor : {zero,one,max})
                        for (auto threshold : {zero,one,max}) {
                            z3::expr_vector from(ctx),to(ctx);
                            from.push_back(n); to.push_back(limit);
                            from.push_back(d); to.push_back(divisor);
                            from.push_back(x); to.push_back(threshold);
                            auto same=actual==expected;
                            assert(same.substitute(from,to).simplify().is_true());
                        }
            }
        assert(!ir::unsignedQuotient(z3::expr(ctx,Z3_mk_bound(ctx,0,x.get_sort()))));
        auto variable=z3::udiv(ctx.bv_val(1,w),d);
        assert(ir::ordered(x,variable,true).to_string().find("bvudiv")==std::string::npos);
        if (w==32)
            assert(ir::unsignedQuotient(q.simplify()));
        auto product=z3::ule(x*d,n);
        auto simple=z3::ule(x,q);
        auto shared=product && simple && z3::ult(n,q);
        assert(z3::eq(ir::reduceQuotient(simple),simple));
        assert(z3::eq(ir::reduceQuotient(shared),shared));
        assert(z3::eq(ir::reduceQuotient(product),product));
        auto goal=product && simple;
        assert(z3::eq(ir::reduceQuotient(goal,9),goal));
        assert(!z3::eq(ir::reduceQuotient(goal,10),goal));
        auto bound=z3::expr(ctx,Z3_mk_bound(ctx,0,x.get_sort()));
        assert(z3::eq(ir::reduceQuotient(bound),bound));
        for (auto test : {simple,z3::ult(x,q),z3::uge(x,q),z3::ugt(x,q),z3::ult(q,x)}) {
            auto original=(product==test) && test;
            auto reduced=ir::reduceQuotient(original);
            assert(reduced.to_string().find("bvudiv")==std::string::npos);
            if (w<=5) {
                z3::solver solver(ctx);
                solver.add(original!=reduced);
                assert(solver.check()==z3::unsat);
            }
        }
        // Keep expressions unchanged when already comparing constant divisions or two quotients.
        auto c=z3::udiv(n,ctx.bv_val(1,w));
        assert(z3::eq(ir::ordered(x,c,true),z3::ult(x,c)));
        assert(z3::eq(ir::ordered(c,x,false),z3::ule(c,x)));
        assert(z3::eq(ir::ordered(q,z3::udiv(x,d),true),z3::ult(q,z3::udiv(x,d))));
        assert(z3::eq(ir::ordered(x,n,false),z3::ule(x,n)));
        assert(z3::eq(ir::ordered(n,x,true),z3::ult(n,x)));
    }
}
