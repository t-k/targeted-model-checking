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
    constexpr auto m = UINT64_MAX;
    auto sum = arithmeticRange('+',{m-1,m},{2,2},64);
    assert(sum.lo==0 && sum.hi==1);
    auto product = arithmeticRange('*',{m,m},{1,2},64);
    assert(product.lo==m-1 && product.hi==m);
    auto mixed = arithmeticRange('*',{m-1,m},{m-2,m-1},64);
    assert(mixed.lo==0 && mixed.hi==m);
}
