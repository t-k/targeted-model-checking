#include <initializer_list>
#include "ir_forward.hpp"
#include <cassert>

int main() {
    for (bool address : {true,false})
        for (bool stored : {true,false})
            for (bool loaded : {true,false})
                for (unsigned n : {1,4,8})
                    for (unsigned m : {1,4,8}) {
                        bool expected=address && n==m && stored==loaded;
                        assert(ir::canForward(address,n,m,stored,loaded)==expected);
                    }
}
