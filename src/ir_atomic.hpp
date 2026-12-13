#pragma once
#include "ir_memory.hpp"
#include <llvm/IR/Instructions.h>

namespace ir {
inline void sequential(llvm::AtomicOrdering order, llvm::SyncScope::ID scope) {
    need(order == llvm::AtomicOrdering::SequentiallyConsistent && scope == llvm::SyncScope::System,
         "unsupported atomic ordering or scope");
}

inline void supportedOrder(llvm::AtomicOrdering order, llvm::SyncScope::ID scope) {
    using O = llvm::AtomicOrdering;
    need(scope == llvm::SyncScope::System &&
         (order == O::Monotonic || order == O::Acquire || order == O::Release ||
          order == O::AcquireRelease || order == O::SequentiallyConsistent),
         "unsupported atomic ordering or scope");
}

inline bool isAcquireOrder(llvm::AtomicOrdering order) {
    using O = llvm::AtomicOrdering;
    return order == O::Acquire || order == O::AcquireRelease || order == O::SequentiallyConsistent;
}

inline bool isReleaseOrder(llvm::AtomicOrdering order) {
    using O = llvm::AtomicOrdering;
    return order == O::Release || order == O::AcquireRelease || order == O::SequentiallyConsistent;
}

inline z3::expr update(llvm::AtomicRMWInst::BinOp op, const z3::expr &a, const z3::expr &b) {
    using R = llvm::AtomicRMWInst;
    switch (op) {
    case R::Xchg: return b;
    case R::Add: return a+b;
    case R::Sub: return a-b;
    case R::And: return a&b;
    case R::Nand: return ~(a&b);
    case R::Or: return a|b;
    case R::Xor: return a^b;
    case R::Max: return z3::ite(a>b,a,b);
    case R::Min: return z3::ite(a<b,a,b);
    case R::UMax: return z3::ite(z3::ugt(a,b),a,b);
    case R::UMin: return z3::ite(z3::ult(a,b),a,b);
    default: throw std::domain_error("unsupported atomic operation");
    }
}
} // namespace ir
