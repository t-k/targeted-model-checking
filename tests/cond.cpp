#include "ir_cond.hpp"
#include <cassert>
#include <set>

int main() {
    for (unsigned mask=0;mask<16;++mask) {
        for (bool all : {false,true}) {
            std::set<uint32_t> expected;
            if (all || !mask)
                expected.insert(mask);
            else
                for (unsigned i=0;i<4;++i)
                    if (mask & (1u<<i))
                        expected.insert(1u<<i);
            auto actual=ir::wakeChoices(mask,all);
            assert(actual.size()==expected.size());
            assert(std::set<uint32_t>(actual.begin(),actual.end())==expected);
        }
    }
    auto high=ir::wakeChoices(0x80000001u,false);
    assert(high.size()==2 && high[0]==1 && high[1]==0x80000000u);
}
