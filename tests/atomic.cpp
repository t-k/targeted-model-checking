#include "ir_atomic.hpp"
#include <cassert>

int main() {
    using R = llvm::AtomicRMWInst;
    z3::context ctx;
    for (unsigned x : {0,1,2,127,128,254,255}) {
        for (unsigned y : {0,1,2,127,128,254,255}) {
            auto expect = [&](R::BinOp op, unsigned value) {
                auto result = ir::update(op,ctx.bv_val(x,8),ctx.bv_val(y,8));
                assert(ir::concrete(result)==(value&255));
            };
            expect(R::Xchg,y);
            expect(R::Add,x+y);
            expect(R::Sub,x-y);
            expect(R::And,x&y);
            expect(R::Nand,~(x&y));
            expect(R::Or,x|y);
            expect(R::Xor,x^y);
            expect(R::Max,std::max(int8_t(x),int8_t(y)));
            expect(R::Min,std::min(int8_t(x),int8_t(y)));
            expect(R::UMax,std::max(x,y));
            expect(R::UMin,std::min(x,y));
        }
    }
    for (auto order : {llvm::AtomicOrdering::Monotonic,llvm::AtomicOrdering::SequentiallyConsistent})
        for (auto scope : {llvm::SyncScope::System,llvm::SyncScope::SingleThread}) {
            bool accepted = true;
            try { ir::sequential(order,scope); }
            catch (const std::domain_error &) { accepted=false; }
            assert(accepted==(order==llvm::AtomicOrdering::SequentiallyConsistent &&
                              scope==llvm::SyncScope::System));
        }
}
