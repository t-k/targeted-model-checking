#pragma once
#include "generated/TmcCore.h"
#include <llvm/IR/IntrinsicInst.h>
#include <vector>

namespace ir {
// Never expose stacksave results as observable addresses; pass them only to stackrestore in the same function.
inline bool isStackRestore(const llvm::User *use) {
    auto *call=llvm::dyn_cast<llvm::IntrinsicInst>(use);
    return call && call->getIntrinsicID()==llvm::Intrinsic::stackrestore;
}

inline bool restoreUses(const llvm::Value &value) {
    for (auto *use : value.users())
        if (!isStackRestore(use))
            return false;
    return true;
}

inline bool privateStackSlot(const llvm::Value *p) {
    auto *slot=llvm::dyn_cast<llvm::AllocaInst>(p);
    if (!slot || !slot->isStaticAlloca() || !slot->getAllocatedType()->isPointerTy())
        return false;
    bool stored=false;
    for (auto *use : slot->users()) {
        if (auto *load=llvm::dyn_cast<llvm::LoadInst>(use)) {
            if (!load->getType()->isPointerTy() || !restoreUses(*load))
                return false;
        } else if (auto *store=llvm::dyn_cast<llvm::StoreInst>(use)) {
            auto *save=llvm::dyn_cast<llvm::IntrinsicInst>(store->getValueOperand());
            if (!save)
                return false;
            if (save->getIntrinsicID()!=llvm::Intrinsic::stacksave)
                return false;
            stored=true;
        } else {
            return false;
        }
    }
    return stored;
}

inline bool privateStackSave(const llvm::CallInst &save) {
    for (auto *use : save.users()) {
        if (isStackRestore(use))
            continue;
        auto *store=llvm::dyn_cast<llvm::StoreInst>(use);
        if (!store)
            return false;
        // When stored into a private alloca, the save value appears only as the stored operand.
        if (!privateStackSlot(store->getPointerOperand()))
            return false;
    }
    return true;
}

inline bool savedStackValue(const llvm::Value *value) {
    if (auto *load=llvm::dyn_cast<llvm::LoadInst>(value))
        return privateStackSlot(load->getPointerOperand());
    auto *save=llvm::dyn_cast<llvm::IntrinsicInst>(value);
    return save && save->getIntrinsicID()==llvm::Intrinsic::stacksave;
}

// Never reuse locals indices after restore so reallocations at the same depth stay distinct.
inline uint64_t stackToken(const std::vector<unsigned> &active) {
    uint64_t stamp=active.empty()?0:uint64_t(active.back())+1;
    return (stamp<<32) | (active.size()+1);
}

// Release only dynamic frame allocations in LIFO order; region IDs are never reused.
template<class Release>
bool restoreStack(std::vector<unsigned> &active,uint64_t token,Release release) {
    auto depth=TmcCore_stackDepth(uint32_t(token),active.size());
    if (depth==UINT64_MAX)
        return false;
    if (!TmcCore_stackMatches(depth,token>>32,depth?active.at(depth-1):0))
        return false;
    while (active.size()>depth) {
        release(active.back());
        active.pop_back();
    }
    return true;
}
} // namespace ir
