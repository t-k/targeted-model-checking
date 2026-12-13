#include "ir_race.hpp"
#include <cassert>

int main() {
    for (unsigned offset=0;offset<=5;++offset)
        for (int write=0;write<=1;++write)
            for (int second=0;second<=1;++second)
                for (int atomic=0;atomic<=1;++atomic)
                    for (int other=0;other<=1;++other) {
                        ir::Races r;
                        ir::Clock a,b;
                        assert(r.access(a,0,10,4,!write,write,atomic));
                        bool ordered = offset>=4 || !(write || second) || (atomic && other);
                        assert(r.access(b,1,10+offset,1,!second,second,other)==ordered);
                    }
    assert(ir::conflicts(3,5,true,false,0,4,6,false,false,1,3,2));
    assert(!ir::conflicts(3,5,true,false,0,5,6,false,false,1,3,2));
    assert(!ir::conflicts(3,5,true,false,0,4,6,false,false,1,3,3));
    assert(!ir::conflicts(3,5,true,false,0,4,6,false,false,0,3,2));
    ir::Clock a,b,c;
    ir::Races r;
    assert(r.access(a,0,1,4,false,true,false));
    assert(r.access(a,0,8,4,false,true,true));
    assert(r.access(b,1,8,4,true,false,true));
    assert(r.access(b,1,1,4,true,false,false));
    assert(r.access(c,2,12,4,true,false,true));
    assert(!r.access(c,2,1,4,true,false,false));
    assert(r.access(a,0,20,4,false,true,false));
    assert(!r.access(b,1,20,4,true,false,false));
    assert(r.access(a,0,20,0,true,false,false));
    ir::Clock d;
    d.acquire(b);
    assert(r.access(d,3,1,4,true,false,false));
    assert(!r.access(d,3,20,4,true,false,false));
}
