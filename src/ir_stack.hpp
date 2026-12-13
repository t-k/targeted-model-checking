#pragma once
#include "generated/TmcCore.h"
#include <llvm/IR/IntrinsicInst.h>
#include <vector>

namespace ir {
// 保存値はアドレスとして観測させず、同じ関数の復元命令にだけ渡す。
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
        // 宛先が専用のallocaなら、この命令で使われたsaveは書き込む値に限られる。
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

// localsの添字は復元後も再利用しない。同じ深さに再確保しても保存位置を区別できる。
inline uint64_t stackToken(const std::vector<unsigned> &active) {
    uint64_t stamp=active.empty()?0:uint64_t(active.back())+1;
    return (stamp<<32) | (active.size()+1);
}

// フレーム内の動的な割り当てだけを逆順に廃棄する。領域番号は再利用しない。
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
