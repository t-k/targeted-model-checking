#include "ir_batch.hpp"
#include <cassert>

int main() {
    using ir::batchCode;
    assert(batchCode("0\nPASS x\n","x")==0);
    assert(batchCode("0\nHIT x\n","x")==0);
    assert(batchCode("10\nFAIL x\nTrace for x\n","x")==10);
    assert(batchCode("124\nUNKNOWN x (reason)\n","x")==124);
    for (auto data : {"", "0", "00\nPASS x\n", "0\nPASS y\n", "10\nFAIL x\n", "10\nFAIL xy\nTrace for xy\n",
                      "1\nPASS x\n", "124\nUNKNOWN xy (reason)\n", "124\nUNKNOWN x", "0\nFAIL x\n"})
        assert(batchCode(data,"x")==2);
}
