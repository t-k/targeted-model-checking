#include "ir_batch.hpp"
#include <cassert>

int main() {
    using ir::batchCode;
    for (unsigned i=1; i<32; ++i) {
        assert(ir::workers(i,true)==1);
        assert(ir::workers(i,false)==(i>4?4:i));
    }
    assert(ir::sdkPath("/SDK path/Mac.sdk\r\n")=="/SDK path/Mac.sdk");
    assert(ir::sdkPath("/SDK\n")=="/SDK");
    for (auto value : {"", "\n","relative","/one\n/two","/one\r/two"})
        assert(ir::sdkPath(value).empty());
    assert(ir::sdkPath(std::string("/one\0/two",9)).empty());
    assert(batchCode("0\nPASS x\n","x")==0);
    assert(batchCode("0\nHIT x\n","x")==0);
    assert(batchCode("0\nPASS x (inductive)\n","x")==0);
    assert(batchCode("0\nPASS x (bounded, unwind=8)\n","x")==0);
    assert(batchCode("0\nPASS x (bounded, unwind=8, spurious-wakeups<=0)\n","x")==0);
    assert(batchCode("0\nHIT x (bounded, unwind=8, spurious-wakeups<=12)\n","x")==0);
    assert(batchCode("0\nPASS x (vacuous)\n","x")==0);
    assert(batchCode("0\nHIT x (vacuous)\n","x")==0);
    assert(batchCode("10\nFAIL x\nTrace for x\nreason\n","x")==10);
    assert(batchCode("124\nUNKNOWN x (reason)\n","x")==124);
    assert(batchCode("10\nFAIL x\nTrace for x\nx\n","x")==10);
    assert(batchCode("124\nUNKNOWN x (x)\n","x")==124);
    for (auto data : {"", "0", "00\nPASS x\n", "0\nPASS y\n", "0\nPASS x ()\n", "0\nPASS x (a\n",
                      "0\nPASS x (a)b\n", "0\nPASS x (a(b))\n", "0\nHIT x ()\n",
                      "0\nPASS x (garbage)\n", "0\nPASS x (bounded, unwind=0)\n", "0\nPASS x (bounded, unwind=abc)\n",
                      "0\nPASS x (bounded, unwind=8, spurious-wakeups<=)\n",
                      "0\nPASS x (bounded, unwind=8, spurious-wakeups<=01)\n",
                      "0\nPASS x (bounded, unwind=8, spurious-wakeups<=1, spurious-wakeups<=1)\n",
                      "0\nPASS x (bounded, unwind=, spurious-wakeups<=1)\n",
                      "0\nPASS x (bounded, unwind=8 spurious-wakeups<=1)\n",
                      "0\nPASS x (inductive, spurious-wakeups<=1)\n",
                      "10\nFAIL x\n", "10\nFAIL xy\nTrace for xy\n",
                      "1\nPASS x\n", "124\nUNKNOWN xy (reason)\n", "124\nUNKNOWN x", "124\nUNKNOWN x ()\n",
                      "124\nUNKNOWN x (y\n", "124\nUNKNOWN x (y)x", "124\nUNKNOWN x (y)",
                      "10\nFAIL x\nTrace for x\n", "10\nFAIL x\nTrace for x\n\n",
                      "10\nFAIL x\nTrace for x\nxy", "0\nFAIL x\n"})
        assert(batchCode(data,"x")==2);
}
