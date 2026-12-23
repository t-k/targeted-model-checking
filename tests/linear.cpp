#include "linear.hpp"
#include <cassert>
#include <iostream>

int main(int argc, char **argv) {
    z3::context ctx;
    for (int i=1;i<argc;++i) {
        auto goal=ctx.parse_file(argv[i])[0];
        std::cout<<argv[i]<<" "<<ir::linearUnsat(goal)<<std::endl;
    }
    for (unsigned w : {1u,2u,3u}) {
        auto x=ctx.bv_const("x",w), y=ctx.bv_const("y",w);
        auto q=z3::concat(x,y);
        for (auto term : {x+y,x-y,-x,x*3,3*x,~x,z3::zext(x,3),z3::sext(x,3),
                          q,q.extract(w,1),z3::ite(x<y,x,y),x<=y,x<y,x>=y,x>y,
                          z3::ule(x,y),z3::ult(x,y),z3::uge(x,y),z3::ugt(x,y),x==y,
                          !(x==y),x!=y,(x<y)&&(x!=y),(x>y)||(x==y)}) {
            ir::Linear lift(ctx);
            auto result=lift.translate(term);
            for (unsigned a=0;a<(1u<<w);++a)
                for (unsigned b=0;b<(1u<<w);++b) {
                    z3::expr_vector from(ctx),to(ctx);
                    from.push_back(x); to.push_back(ctx.bv_val(a,w));
                    from.push_back(y); to.push_back(ctx.bv_val(b,w));
                    auto value=term.substitute(from,to).simplify();
                    if (value.is_bv()) value=z3::bv2int(value,false);
                    auto ix=lift.translate(x),iy=lift.translate(y),ia=ctx.int_val(a),ib=ctx.int_val(b);
                    from.set(0,ix); to.set(0,ia);
                    from.set(1,iy); to.set(1,ib);
                    assert((result.substitute(from,to)==value).simplify().is_true());
                }
        }
    }
    auto a=ctx.bv_const("a",32), b=ctx.bv_const("b",32), c=ctx.bv_const("c",32);
    auto x=z3::concat(a,b);
    auto minus=ctx.bv_val(-1,32);
    auto two=(a+minus*b)==(a+minus*c);
    assert(ir::linearCandidate(two));
    auto small=a.extract(30,0);
    auto scaled=[](z3::expr v) { return v+2*v==v+3*v; };
    assert(!ir::linearCandidate(scaled(small)));
    assert(ir::linearCandidate(scaled(a)));
    z3::expr_vector edge(ctx);
    edge.push_back(two);
    // Reaches 512 nodes after traversing the root, equality, two additions, and the first addition's argument.
    for (unsigned i=0;i<504;++i) edge.push_back(ctx.bool_val(true));
    assert(ir::linearCandidate(z3::mk_and(edge)));
    edge.push_back(ctx.bool_val(true));
    assert(!ir::linearCandidate(z3::mk_and(edge)));
    assert(!ir::linearCandidate(a+b==a+c));
    assert(!ir::linearCandidate(a+minus*b==a));
    assert(!ir::linearCandidate(a*b==b*c));
    assert(ir::linearUnsat(two && b!=c));
    // The caller learns what a check consumed whether or not it succeeded.
    for (auto &goal : {two && b!=c, two && b==c}) {
        uint64_t spent=7;
        ir::linearUnsat(goal,std::nullopt,nullptr,1500000u,&spent);
        assert(spent>7 && spent<1500000u);
    }
    assert(!ir::linearUnsat(two && b==c));
    assert(ir::linearUnsat(x.extract(31,0)!=b));
    assert(ir::linearUnsat(x.extract(63,32)!=a));
    assert(!ir::linearUnsat(x.extract(63,32)!=b));
    assert(!ir::linearUnsat((a*b)!=c));
    assert(ir::linearUnsat((a*b)!=(a*b)));
    assert(!ir::linearUnsat(z3::forall(a,a!=a)));
    assert(!ir::linearUnsat(ctx.int_const("i")==0));
    auto extended=ctx.bv_const("extended",129);
    auto beyond=ctx.bv_const("beyond",130);
    assert(ir::linearUnsat(extended!=extended));
    assert(!ir::linearUnsat(beyond!=beyond));
    assert(ir::linearUnsat(extended*ctx.bv_val(-1,129)!=-extended));
    auto wide=z3::zext(x,64);
    assert(ir::linearUnsat(wide*ctx.bv_val(-1,128)!=-wide));
    auto deep=a;
    for (unsigned i=0;i<98;++i) deep=~deep;
    assert(!ir::linearUnsat(deep!=deep));
    z3::expr_vector many(ctx);
    for (unsigned i=0;i<513;++i) many.push_back(ctx.bool_val(false));
    assert(!ir::linearCandidate(z3::mk_and(many)));
    assert(!ir::linearUnsat(z3::mk_and(many)));
    ir::Linear lift(ctx);
    auto packed=lift.translate(z3::concat(a.extract(23,0),b.extract(7,0)));
    assert(packed.is_const());
    assert(lift.bounds.size()==4);
    for (unsigned w : {32u,64u}) {
        auto hi=ctx.bv_const("high",w-8), lo=ctx.bv_const("low",8);
        ir::Linear word(ctx);
        auto value=word.translate(z3::concat(hi,lo));
        uint64_t max=UINT64_MAX>>(64-w);
        for (uint64_t n : {uint64_t(0),uint64_t(0x12345678),max}) {
            z3::solver check(ctx);
            check.add(word.bounds);
            check.add(word.translate(hi)==ctx.int_val(n>>8));
            check.add(word.translate(lo)==ctx.int_val(n&255));
            check.push();
            check.add(value==ctx.int_val(n));
            assert(check.check()==z3::sat);
            check.pop();
            check.add(value!=ctx.int_val(n));
            assert(check.check()==z3::unsat);
        }
    }
}
