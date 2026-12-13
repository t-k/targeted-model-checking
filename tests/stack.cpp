#include "ir_stack.hpp"
#include <cassert>

int main() {
    for (uint64_t count=0;count<8;++count) {
        for (uint64_t mark=0;mark<=10;++mark) {
            std::vector<unsigned> local,released;
            for (unsigned i=0;i<count;++i) local.push_back(i*2+1);
            auto saved=local;
            auto ok=ir::restoreStack(local,mark,[&](unsigned i){released.push_back(i);});
            assert(ok==(mark>0 && mark<=count+1));
            auto keep=ok?mark-1:count;
            assert(local.size()==keep && released.size()==count-keep);
            for (unsigned i=0;i<keep;++i) assert(local[i]==saved[i]);
            for (unsigned i=0;i<released.size();++i) assert(released[i]==saved[count-1-i]);
        }
    }
    std::vector<unsigned> outer{1,3}, child{1};
    auto copied=outer;
    assert(ir::restoreStack(copied,1,[](unsigned){}));
    assert(copied.empty() && outer.size()==2 && child.size()==1);
    assert(!ir::restoreStack(outer,UINT64_MAX,[](unsigned){assert(false);}));
}
