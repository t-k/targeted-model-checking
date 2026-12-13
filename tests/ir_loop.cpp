#include "ir_loop.hpp"
#include <cassert>

int main() {
    for (uint64_t a=1; a<65536; a+=2) {
        assert(ir::inverseOdd(a)*a==1);
        assert(ir::inverseOdd(-a)*(-a)==1);
    }
    assert(ir::inverseOdd(0x8000000000000001ull)==0x8000000000000001ull);
    for (unsigned a=0; a<20; ++a)
        for (unsigned b=0; b<20; ++b)
            for (unsigned n=1; n<=16; ++n)
                for (unsigned m=1; m<=16; ++m) {
                    bool overlap=false;
                    for (unsigned i=0; i<n; ++i)
                        for (unsigned j=0; j<m; ++j)
                            overlap |= a+i == b+j;
                    assert(ir::separate(a,n,b,m)==!overlap);
                }
    assert(ir::separate(UINT64_MAX,1,UINT64_MAX-4,4));
    assert(!ir::separate(UINT64_MAX-4,5,UINT64_MAX,1));
}
