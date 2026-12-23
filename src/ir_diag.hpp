#pragma once
#include <llvm/IR/DebugInfoMetadata.h>
#include <llvm/IR/InstrTypes.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <optional>
#include <string>
#include <vector>

namespace ir {
// Clang attaches trap locations as line 0 inlined into the checked expression; walk outward to a real line.
inline const llvm::DILocation *numberedLocation(const llvm::DebugLoc &loc) {
    for (const llvm::DILocation *at = loc.get(); at; at = at->getInlinedAt())
        if (at->getLine())
            return at;
    return nullptr;
}

inline const llvm::DILocation *lastNumberedLocation(const llvm::Instruction *at) {
    for (; at; at = at->getPrevNode())
        if (auto *loc = numberedLocation(at->getDebugLoc()))
            return loc;
    return nullptr;
}

// Traps merged across several checks carry no usable line, so prefer the branch that reached the trap.
inline const llvm::DILocation *sourceLocation(const llvm::Instruction &at, const llvm::BasicBlock *origin) {
    if (!at.getDebugLoc())
        return nullptr;
    auto *call = llvm::dyn_cast<llvm::IntrinsicInst>(&at);
    bool trap = call && call->getIntrinsicID() == llvm::Intrinsic::ubsantrap;
    if (trap && origin)
        if (auto *loc = lastNumberedLocation(origin->getTerminator()))
            return loc;
    if (auto *loc = lastNumberedLocation(&at))
        return loc;
    return origin ? lastNumberedLocation(origin->getTerminator()) : nullptr;
}

// SanitizerHandler numbers do not encode signedness; recover it from the overflow intrinsic guarding the trap.
inline std::optional<bool> checkedOverflowIsSigned(const llvm::BasicBlock *origin) {
    auto *branch = origin ? llvm::dyn_cast<llvm::BranchInst>(origin->getTerminator()) : nullptr;
    if (!branch || !branch->isConditional())
        return std::nullopt;
    std::vector<const llvm::Value *> work{branch->getCondition()};
    for (size_t i = 0; i < work.size() && i < 32; ++i) {
        if (auto *checked = llvm::dyn_cast<llvm::WithOverflowInst>(work[i]))
            return checked->isSigned();
        if (auto *inst = llvm::dyn_cast<llvm::Instruction>(work[i]))
            work.insert(work.end(), inst->value_op_begin(), inst->value_op_end());
    }
    return std::nullopt;
}

// Describe a trap using the SanitizerHandler numbering of Clang 22 (clang/lib/CodeGen/SanitizerHandler.h).
inline std::string ubsanReason(uint64_t handler, const llvm::BasicBlock *origin) {
    static constexpr const char *names[] = {
        "integer overflow in addition", "unreachable code reached", "control flow integrity violation",
        "division by zero or signed overflow in division/remainder", "invalid dynamic type",
        "floating-point conversion overflow", "function type mismatch", "lossy implicit conversion",
        "invalid builtin argument", "invalid Objective-C cast", "load of invalid value",
        "missing return value", "integer overflow in multiplication", "integer overflow in negation",
        "null passed to nonnull parameter", "null returned from nonnull function",
        "null passed to nonnull attribute parameter", "null returned from returns_nonnull function",
        "out-of-bounds index", "pointer arithmetic overflow", "invalid shift",
        "integer overflow in subtraction", "misaligned or null pointer access",
        "alignment assumption violated", "non-positive variable length array bound", "bounds safety violation"};
    auto suffix = " (UBSan " + std::to_string(handler) + ")";
    if (handler >= std::size(names))
        return "undefined behavior" + suffix;
    std::string what = names[handler];
    if (handler == 0 || handler == 12 || handler == 13 || handler == 21) {
        auto isSigned = checkedOverflowIsSigned(origin);
        // Unsigned wraparound is well defined in C; report it only as the opted-in check it is.
        if (isSigned && !*isSigned)
            return "unsigned " + what + suffix;
        if (isSigned)
            what = "signed " + what;
    }
    return "undefined behavior: " + what + suffix;
}
} // namespace ir
