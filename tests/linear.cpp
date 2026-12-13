#include "linear.hpp"
#include <cassert>
#include <fstream>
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
        for (auto term : {x+y,x-y,-x,x*3,~x,z3::zext(x,3),z3::sext(x,3),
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
}
