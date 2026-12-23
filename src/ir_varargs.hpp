#pragma once
#include <llvm/ADT/StringRef.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/DataLayout.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Metadata.h>
#include <llvm/IR/Operator.h>
#include <algorithm>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

// Recover what C type a variadic argument had, and what C type a va_arg asks for, from Clang's lowering.
//
// The ABIs split small aggregates into scalars and pass large ones through pointers, so the IR type of an argument does
// not tell "one struct of two longs" from "two longs". Clang leaves three marks that do: scalars are `noundef` while the
// pieces of a coerced aggregate are not, the second register of a pair is loaded through a GEP over a literal struct
// type, and accesses that the source spells out carry !tbaa while those made up by the lowering do not.
namespace ir::varargs {

enum Kind : unsigned { Integer, Floating, Pointer, Aggregate, Indirect, Complex };

// One eight-byte slot of the argument area.
struct Slot {
    unsigned kind = Integer, width = 0; // The width of scalars in bits.
    uint64_t bytes = 8;                 // Size of the whole argument in the area; zero for its later slots.
    uint64_t low = 0, high = 0;         // Possible sizes of the C object behind an aggregate or complex argument.
    bool certain = true;                // Whether the marks above settle that a scalar is one.
    // Which eight-byte parts are floating point, or whether all members share one floating-point type; -1 if unknown.
    int floating = -1;
};

// Whether the program itself spells out an access, rather than the lowering of an argument.
inline bool spelled(const llvm::Instruction &access) { return access.getMetadata(llvm::LLVMContext::MD_tbaa); }

inline bool floating(const llvm::Type *ty) { return ty->isFloatTy() || ty->isDoubleTy(); }

// The base pointer and element index of a GEP over an unnamed struct of two elements, as used for register pairs.
struct Half {
    const llvm::Value *base;
    llvm::StructType *pair;
    uint64_t index;
};
inline std::optional<Half> half(const llvm::Value *pointer) {
    auto *gep = llvm::dyn_cast<llvm::GEPOperator>(pointer);
    if (!gep || gep->getNumIndices() != 2)
        return std::nullopt;
    auto *pair = llvm::dyn_cast<llvm::StructType>(gep->getSourceElementType());
    auto *first = llvm::dyn_cast<llvm::ConstantInt>(gep->getOperand(1));
    auto *second = llvm::dyn_cast<llvm::ConstantInt>(gep->getOperand(2));
    if (!pair || !pair->isLiteral() || pair->getNumElements() != 2 || !first || !first->isZero() || !second)
        return std::nullopt;
    return Half{gep->getPointerOperand(), pair, second->getZExtValue()};
}

// Clang loads an aggregate in place if it is at least as large as the coerced type; otherwise it first copies the
// aggregate to a temporary of that type, and the length of the copy is the size of the aggregate.
inline std::optional<uint64_t> copiedSize(const llvm::Value *pointer) {
    auto *slot = llvm::dyn_cast<llvm::AllocaInst>(pointer->stripPointerCasts());
    if (!slot)
        return std::nullopt;
    if (auto *named = llvm::dyn_cast<llvm::StructType>(slot->getAllocatedType()); named && !named->isLiteral())
        return std::nullopt;
    for (auto *user : slot->users())
        if (auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(user); copy && copy->getRawDest() == slot)
            if (auto *size = llvm::dyn_cast<llvm::ConstantInt>(copy->getLength()))
                return size->getZExtValue();
    return std::nullopt;
}

// The slots of the variadic argument at `index`; both registers of a pair are described at the first one.
inline std::vector<Slot> classify(const llvm::CallBase &call, unsigned index, const llvm::DataLayout &layout) {
    using namespace llvm;
    auto *value = call.getArgOperand(index);
    auto *ty = value->getType();
    auto attributes = call.getAttributes();
    const bool scalar = attributes.hasParamAttr(index, Attribute::NoUndef);
    auto spread = [&](Slot slot, uint64_t bytes) {
        std::vector<Slot> slots(std::max<uint64_t>(1, (bytes + 7) / 8), slot);
        for (auto &each : slots)
            each.bytes = 0;
        slots.front().bytes = slots.size() * 8;
        return slots;
    };
    if (attributes.hasParamAttr(index, Attribute::ByVal)) {
        uint64_t size = layout.getTypeAllocSize(call.getParamByValType(index)).getFixedValue();
        return spread({Aggregate, 0, 8, size, size}, size);
    }
    if (ty->isPointerTy() && attributes.hasParamAttr(index, Attribute::DeadOnReturn)) {
        auto *copy = dyn_cast<AllocaInst>(value);
        uint64_t size = copy ? layout.getTypeAllocSize(copy->getAllocatedType()).getFixedValue() : 0;
        return {{Indirect, 0, 8, copy ? size : 1, copy ? size : UINT64_MAX}};
    }
    auto *load = dyn_cast<LoadInst>(value);
    if (ty->isAggregateType()) {
        uint64_t size = layout.getTypeAllocSize(ty).getFixedValue();
        auto *array = dyn_cast<ArrayType>(ty);
        Slot slot{scalar ? Complex : Aggregate, 0, 8, size, size};
        slot.floating = array && floating(array->getElementType());
        if (auto exact = load && !scalar ? copiedSize(load->getPointerOperand()) : std::nullopt)
            slot.low = slot.high = *exact;
        return spread(slot, size);
    }
    const unsigned kind = ty->isPointerTy() ? Pointer : ty->isFloatingPointTy() ? Floating : Integer;
    const unsigned width = ty->isPointerTy() ? 128 : unsigned(ty->getPrimitiveSizeInBits());
    // An aggregate in one register is as large as what is loaded, except for padding up to a larger alignment.
    auto single = [&](const LoadInst &from) -> Slot {
        uint64_t size = (layout.getTypeSizeInBits(from.getType()).getFixedValue() + 7) / 8;
        auto exact = copiedSize(from.getPointerOperand());
        return {Aggregate, 0, 8, exact.value_or(size), exact.value_or(from.getAlign().value() > size ? 8 : size), true,
                int(floating(from.getType()))};
    };
    if (!load || spelled(*load)) {
        // AAPCS64 widens an aggregate that holds a single small integer.
        auto *wide = scalar ? nullptr : dyn_cast<ZExtInst>(value);
        if (auto *narrow = wide ? dyn_cast<LoadInst>(wide->getOperand(0)) : nullptr; narrow && !spelled(*narrow))
            return {single(*narrow)};
        return {{kind, width, 8, 0, 0, scalar || load}};
    }
    if (index + 1 < call.arg_size())
        if (auto *next = dyn_cast<LoadInst>(call.getArgOperand(index + 1)); next && !spelled(*next))
            if (auto second = half(next->getPointerOperand());
                second && second->index == 1 && second->pair->getElementType(0) == ty &&
                second->base->stripPointerCasts() == load->getPointerOperand()->stripPointerCasts()) {
                Slot slot{scalar ? Complex : Aggregate, 0, 8, 16, 16};
                if (auto exact = scalar ? std::nullopt : copiedSize(second->base))
                    slot.low = slot.high = *exact;
                slot.floating = int(floating(ty)) | int(floating(next->getType())) << 1;
                return spread(slot, 16);
            }
    if (!scalar)
        return {single(*load)};
    // Only a complex value is assembled in an unnamed struct before it is passed in one register.
    auto *slot = dyn_cast<AllocaInst>(load->getPointerOperand()->stripPointerCasts());
    auto *parts = slot ? dyn_cast<StructType>(slot->getAllocatedType()) : nullptr;
    uint64_t size = parts ? layout.getTypeAllocSize(parts).getFixedValue() : 0;
    if (parts && parts->isLiteral() && size <= 8)
        return {{Complex, 0, 8, size, size}};
    return {{kind, width}};
}

// What a va_arg expression does with the argument it reaches.
struct Request {
    unsigned kind = Integer, width = 0;
    std::optional<uint64_t> size; // Size of the aggregate or complex type, if anything is read.
    int floating = -1;            // As in Slot.
    const llvm::Value *argument = nullptr;
};

// The members of a copied object as !tbaa.struct lists them, summarized as in Slot::floating. Character types also stand
// for unions, whose members remain unknown.
inline int floatingMembers(const llvm::MemCpyInst &copy, uint64_t size, bool perRegister) {
    auto *members = copy.getMetadata(llvm::LLVMContext::MD_tbaa_struct);
    if (!members || !size || members->getNumOperands() % 3 || (perRegister && size > 16))
        return -1;
    int parts = (1 << ((size + 7) / 8 & 31)) - 1;
    llvm::StringRef common;
    bool homogeneous = true;
    for (unsigned i = 0; i < members->getNumOperands(); i += 3) {
        auto *offset = llvm::mdconst::dyn_extract<llvm::ConstantInt>(members->getOperand(i));
        auto *length = llvm::mdconst::dyn_extract<llvm::ConstantInt>(members->getOperand(i + 1));
        auto *tag = llvm::dyn_cast<llvm::MDNode>(members->getOperand(i + 2));
        auto *type = tag && tag->getNumOperands() > 1 ? llvm::dyn_cast<llvm::MDNode>(tag->getOperand(1)) : nullptr;
        auto *name = type && type->getNumOperands() ? llvm::dyn_cast<llvm::MDString>(type->getOperand(0)) : nullptr;
        if (!offset || !length || !length->getZExtValue() || !name || name->getString() == "omnipotent char")
            return -1;
        bool real = name->getString() == "float" || name->getString() == "double";
        homogeneous = homogeneous && real && (common.empty() || common == name->getString());
        common = name->getString();
        uint64_t from = offset->getZExtValue() / 8, to = (offset->getZExtValue() + length->getZExtValue() - 1) / 8;
        for (uint64_t part = from; perRegister && !real && part <= to; ++part)
            parts &= ~(1 << part);
    }
    return perRegister ? parts : homogeneous && size <= 4 * (common == "float" ? 4u : 8u);
}

// Every way in which Clang reads from the argument area: a scalar load, the load of the pointer to a large aggregate,
// the load of one half of a complex value, and the copy of an aggregate.
inline std::optional<Request> requested(const llvm::Instruction &access, const llvm::DataLayout &layout,
                                        bool perRegister) {
    using namespace llvm;
    auto direct = [](const Value *pointer) { return isa<PHINode>(pointer) || isa<LoadInst>(pointer); };
    if (auto *copy = dyn_cast<MemCpyInst>(&access)) {
        auto *size = dyn_cast<ConstantInt>(copy->getLength());
        if (!size || !direct(copy->getRawSource()))
            return std::nullopt;
        uint64_t bytes = size->getZExtValue();
        return Request{Aggregate, 0, bytes, floatingMembers(*copy, bytes, perRegister), copy->getRawSource()};
    }
    auto *load = dyn_cast<LoadInst>(&access);
    if (!load)
        return std::nullopt;
    auto *pointer = load->getPointerOperand();
    auto *ty = load->getType();
    if (auto part = spelled(*load) ? std::nullopt : half(pointer);
        part && direct(part->base) && part->pair->getElementType(0) == part->pair->getElementType(1))
        return Request{Complex, 0, layout.getTypeAllocSize(part->pair).getFixedValue(), -1, part->base};
    if (!direct(pointer))
        return std::nullopt;
    if (ty->isPointerTy() && !spelled(*load)) {
        for (auto *user : load->users())
            if (auto *copy = dyn_cast<MemCpyInst>(user); copy && copy->getRawSource() == load)
                if (auto *size = dyn_cast<ConstantInt>(copy->getLength()))
                    return Request{Indirect, 0, size->getZExtValue(), -1, pointer};
        return Request{Indirect, 0, std::nullopt, -1, pointer};
    }
    unsigned kind = ty->isPointerTy() ? Pointer : ty->isFloatingPointTy() ? Floating : Integer;
    return Request{kind, ty->isPointerTy() ? 128 : unsigned(ty->getPrimitiveSizeInBits()), std::nullopt, -1, pointer};
}

// Whether a va_arg only advances the list: Clang drops the copy, but never the load of a scalar.
inline bool discarded(const llvm::GEPOperator &advance) {
    auto *cursor = llvm::dyn_cast<llvm::LoadInst>(advance.getPointerOperand());
    return cursor && llvm::all_of(cursor->users(), [&](const llvm::User *user) {
        return user == &advance || (llvm::isa<llvm::PHINode>(user) && user->use_empty());
    });
}

enum class Match { No, Unknown, Yes };

inline Match match(const Slot &slot, const Request &request) {
    if (!slot.bytes)
        return Match::No;
    if (request.kind <= Pointer) {
        // Without optimization no access is marked, so a pair of scalars looks like a complex value.
        if (slot.kind == Complex)
            return Match::Unknown;
        return slot.kind == request.kind && (slot.kind == Pointer || slot.width == request.width) ? Match::Yes : Match::No;
    }
    if (slot.kind != request.kind) {
        bool unsettled = slot.kind <= Pointer && !slot.certain;
        bool unmarked = request.kind == Indirect && slot.kind == Pointer && !request.size;
        return unsettled || unmarked ? Match::Unknown : Match::No;
    }
    if (request.size && (*request.size < slot.low || *request.size > slot.high))
        return Match::No;
    if (request.floating >= 0 && slot.floating >= 0 && request.floating != slot.floating)
        return Match::No;
    return !request.size || slot.low == slot.high ? Match::Yes : Match::Unknown;
}
}
