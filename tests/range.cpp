#include "ir_range.hpp"
#include <cassert>

int main() {
    using namespace ir;
    for (uint64_t a=0; a<16; ++a)
        for (uint64_t b=a; b<16; ++b)
            for (uint64_t c=0; c<16; ++c)
                for (uint64_t d=c; d<16; ++d)
                    for (char op : {'+', '-', '*'}) {
                        auto r = arithmeticRange(op, {a,b}, {c,d}, 4);
                        for (bool sign : {false,true}) {
                            auto biased=[&](int x){return sign && x>=8 ? x-16 : x;};
                            bool safe=true;
                            for (int x=a;x<=int(b);++x)
                                for (int y=c;y<=int(d);++y) {
                                    int u=biased(x),v=biased(y);
                                    int z=op=='+' ? u+v : op=='-' ? u-v : u*v;
                                    safe &= z>=(sign ? -8 : 0) && z<=(sign ? 7 : 15);
                                }
                            Bounds l{a,b},r{c,d};
                            bool fits=rangeFits(op,sign ? signedOrder(l,4) : l,sign ? signedOrder(r,4) : r,4,sign);
                            assert(!fits || safe);
                            if (!sign || ((a>=8 || b<8) && (c>=8 || d<8)))
                                assert(fits==safe);
                        }
                        auto signedResult=signedArithmetic(op,{a,b},{c,d},4);
                        bool all=true;
                        int minimum=15,maximum=0;
                        for (int x=a;x<=int(b);++x)
                            for (int y=c;y<=int(d);++y) {
                                int z=op=='+' ? x+y-8 : op=='-' ? x-y+8 : (x-8)*(y-8)+8;
                                all &= z>=0 && z<16;
                                minimum=std::min(minimum,z);
                                maximum=std::max(maximum,z);
                            }
                        assert(rangeFits(op,{a,b},{c,d},4,true)==all);
                        assert(signedResult.lo==(all ? unsigned(minimum) : 0));
                        assert(signedResult.hi==(all ? unsigned(maximum) : 15));
                        uint64_t low=15, high=0;
                        for (auto x=a; x<=b; ++x)
                            for (auto y=c; y<=d; ++y) {
                                auto z = (op=='+' ? x+y : op=='-' ? x-y : x*y) & 15;
                                low = std::min(low,z);
                                high = std::max(high,z);
                            }
                        assert((r.lo==low && r.hi==high) || (r.lo==0 && r.hi==15));
                        if (op!='*' || b*d<16 || a==15 || c==15)
                            assert(r.lo==low && r.hi==high);
                    }
    for (unsigned bits=1; bits<=8; ++bits) {
        uint64_t sign=1ull<<(bits-1);
        for (uint64_t v=0; v<sign*2; ++v) {
            auto n=splitMagnitude(v,sign);
            assert(n.negative==(v<sign));
            assert(n.magnitude==(v<sign ? sign-v : v-sign));
            auto u=splitMagnitude(v,0);
            assert(!u.negative && u.magnitude==v);
        }
        for (uint64_t a=0; a<sign*2; ++a)
            for (uint64_t b=a; b<sign*2; ++b) {
                auto r=signedOrder({a,b},bits);
                assert(r.lo==((a<sign && b>=sign) ? 0 : (a^sign)));
                assert(r.hi==((a<sign && b>=sign) ? sign*2-1 : (b^sign)));
            }
    }
    auto neg=signedOrder({1ull<<63,UINT64_MAX},64);
    assert(neg.lo==0 && neg.hi==INT64_MAX);
    assert(!rangeFits('?',{0,0},{1,1},64,false));
    constexpr auto m = UINT64_MAX;
    constexpr uint64_t top=uint64_t(1)<<63;
    assert(rangeFits('+',{top,m-1},{top+1,top+1},64,true));
    assert(!rangeFits('+',{top,m},{top+1,top+1},64,true));
    assert(!rangeFits('-',{0,0},{top+1,top+1},64,true));
    assert(rangeFits('*',{0,0},{top+1,top+1},64,true));
    assert(!rangeFits('*',{0,0},{top-1,top-1},64,true));
    assert(!rangeFits('*',{m,m},{2,2},64,false));
    assert(rangeFits('*',{0,m},{top,top},64,true));
    assert(!rangeFits('+',{0,m},{1,1},64,false));
    auto sum = arithmeticRange('+',{m-1,m},{2,2},64);
    assert(sum.lo==0 && sum.hi==1);
    auto product = arithmeticRange('*',{m,m},{1,2},64);
    assert(product.lo==m-1 && product.hi==m);
    auto mixed = arithmeticRange('*',{m-1,m},{m-2,m-1},64);
    assert(mixed.lo==0 && mixed.hi==m);
}
