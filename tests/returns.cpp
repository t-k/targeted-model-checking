#include "ir_return.hpp"
#include <cassert>

int main() {
    using ir::canCombine;
    assert(ir::laterExit(0,1,0));
    assert(ir::laterExit(2,5,0));
    assert(!ir::laterExit(2,2,0));
    assert(!ir::laterExit(3,2,0));
    assert(!ir::laterExit(0,1,9));
    assert(canCombine(1,1,1,2,2));
    assert(canCombine(2,2,1,0,0));
    assert(!canCombine(0,0,1,2,2));
    assert(!canCombine(1,2,1,2,2));
    assert(!canCombine(2,1,1,2,2));
    assert(!canCombine(1,1,2,2,2));
    assert(!canCombine(1,1,0,2,2));
    assert(!canCombine(1,1,1,2,3));
    assert(!canCombine(1,1,1,3,2));
}
