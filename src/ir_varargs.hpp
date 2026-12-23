#pragma once
#include <llvm/ADT/SmallVector.h>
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

inline bool isUnion(const llvm::StructType *type) { return type->hasName() && type->getName().starts_with("union."); }

// The struct types that an object may have according to the variable or member it lives in.
struct Object {
    llvm::SmallVector<const llvm::StructType *, 2> types;
    bool settled = false; // Whether the object certainly has one of `types`; a member of a union could have any type.
    bool scalar = false;  // Whether it is declared as a scalar.
};

// One eight-byte slot of the argument area.
struct Slot {
    unsigned kind = Integer, width = 0; // The width of scalars, and of aggregates that may be scalars, in bits.
    uint64_t bytes = 8;                 // Size of the whole argument in the area; zero for its later slots.
    uint64_t low = 0, high = 0;         // Possible sizes of the C object behind an aggregate or complex argument; if
                                        // they differ, `low` is the likely one, or zero if there is none.
    bool certain = true;                // Whether the marks above settle that a scalar or an aggregate is one.
    // Which eight-byte parts are floating point, or whether all members share one floating-point type; -1 if unknown.
    int floating = -1;
    Object object = {};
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

// The object of `low` to `high` bytes at `pointer`. Members at offset zero share the address of what encloses them, and
// C lets a program convert between pointers to the two, so every struct of a fitting size on the way down counts.
inline Object objectAt(const llvm::Value *pointer, uint64_t low, uint64_t high, const llvm::DataLayout &layout) {
    using namespace llvm;
    // Clang descends from an argument to the part it loads through GEPs of this name, which no C identifier can have.
    const StructType *argument = nullptr;
    while (auto *gep = dyn_cast<GetElementPtrInst>(pointer)) {
        auto *outer = dyn_cast<StructType>(gep->getSourceElementType());
        if (!outer || !gep->getName().starts_with("coerce.dive"))
            break;
        argument = outer;
        pointer = gep->getPointerOperand();
    }
    if (argument)
        return {{argument}, true, false};
    Type *type = nullptr;
    if (auto *gep = dyn_cast<GEPOperator>(pointer))
        type = gep->getResultElementType();
    else if (auto *variable = dyn_cast<AllocaInst>(pointer))
        type = variable->getAllocatedType();
    else if (auto *global = dyn_cast<GlobalVariable>(pointer))
        type = global->getValueType();
    Object object;
    object.scalar = type && type->isSingleValueType();
    bool ambiguous = false;
    while (type && type->isSized()) {
        uint64_t size = layout.getTypeAllocSize(type).getFixedValue();
        if (size < low)
            break;
        auto *members = dyn_cast<StructType>(type);
        ambiguous = ambiguous || (members && (members->isLiteral() || isUnion(members)));
        if (members && !members->isLiteral() && size <= high)
            object.types.push_back(members);
        type = isa<StructType, ArrayType>(type) && type->getNumContainedTypes() ? type->getContainedType(0) : nullptr;
    }
    object.settled = !object.types.empty() && !ambiguous;
    return object;
}

// Clang loads an aggregate in place if it is at least as large as the coerced type; otherwise it first copies the
// aggregate to a temporary of that type, and the length of the copy is the size of the aggregate.
struct Copied {
    const llvm::Value *source;
    uint64_t size;
};
inline std::optional<Copied> copied(const llvm::Value *pointer) {
    auto *slot = llvm::dyn_cast<llvm::AllocaInst>(pointer->stripPointerCasts());
    if (!slot)
        return std::nullopt;
    if (auto *named = llvm::dyn_cast<llvm::StructType>(slot->getAllocatedType()); named && !named->isLiteral())
        return std::nullopt;
    for (auto *user : slot->users())
        if (auto *copy = llvm::dyn_cast<llvm::MemCpyInst>(user); copy && copy->getRawDest() == slot)
            if (auto *size = llvm::dyn_cast<llvm::ConstantInt>(copy->getLength()))
                return Copied{copy->getRawSource(), size->getZExtValue()};
    return std::nullopt;
}

// Whether a load starts at the second eight-byte part of an aggregate because the first part holds no named member.
inline bool skipsHead(const llvm::Value *pointer) {
    auto *gep = llvm::dyn_cast<llvm::GEPOperator>(pointer);
    auto *offset = gep && gep->getNumIndices() == 1 ? llvm::dyn_cast<llvm::ConstantInt>(gep->getOperand(1)) : nullptr;
    return offset && gep->getSourceElementType()->isIntegerTy(8) && offset->equalsInt(8);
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
        auto *type = call.getParamByValType(index);
        uint64_t size = layout.getTypeAllocSize(type).getFixedValue();
        Slot slot{Aggregate, 0, 8, size, size};
        if (auto *members = dyn_cast<StructType>(type))
            slot.object = {{members}, true, false};
        return spread(slot, size);
    }
    if (ty->isPointerTy() && attributes.hasParamAttr(index, Attribute::DeadOnReturn)) {
        auto *copy = dyn_cast<AllocaInst>(value);
        uint64_t size = copy ? layout.getTypeAllocSize(copy->getAllocatedType()).getFixedValue() : 0;
        Slot slot{Indirect, 0, 8, size, copy ? size : UINT64_MAX};
        // Clang makes this copy itself, so its type is that of the argument.
        if (auto *members = copy ? dyn_cast<StructType>(copy->getAllocatedType()) : nullptr)
            slot.object = {{members}, true, false};
        return {slot};
    }
    auto *load = dyn_cast<LoadInst>(value);
    // Describe an aggregate of `size` bytes in registers unless a copy to a temporary shows that it is smaller.
    auto describe = [&](Slot &slot, const Value *pointer, uint64_t size) {
        auto copy = copied(pointer);
        slot.low = slot.high = copy ? copy->size : size;
        slot.object = objectAt(copy ? copy->source : pointer, slot.low, slot.high, layout);
    };
    if (ty->isAggregateType()) {
        uint64_t size = layout.getTypeAllocSize(ty).getFixedValue();
        auto *array = dyn_cast<ArrayType>(ty);
        Slot slot{scalar ? Complex : Aggregate, 0, 8, size, size};
        slot.floating = array && floating(array->getElementType());
        if (load && !scalar)
            describe(slot, load->getPointerOperand(), size);
        return spread(slot, size);
    }
    const unsigned kind = ty->isPointerTy() ? Pointer : ty->isFloatingPointTy() ? Floating : Integer;
    const unsigned width = ty->isPointerTy() ? 128 : unsigned(ty->getPrimitiveSizeInBits());
    // The marks tell scalars from aggregates only if whatever produced the call sets them.
    const bool marked = any_of(seq(0u, unsigned(call.arg_size())),
                               [&](unsigned i) { return attributes.hasParamAttr(i, Attribute::NoUndef); });
    // An aggregate in one register is as large as what is loaded, plus any tail that the ABI does not pass: padding up to
    // a larger alignment or unnamed bit-fields. Only the type of the object or a copy settles that.
    auto single = [&](const LoadInst &from) -> Slot {
        auto *pointer = from.getPointerOperand();
        const uint64_t size = (layout.getTypeSizeInBits(from.getType()).getFixedValue() + 7) / 8;
        Slot slot{Aggregate, 0, 8, size, std::max<uint64_t>(size, 8), true, int(floating(from.getType()))};
        if (copied(pointer)) {
            describe(slot, pointer, size);
            return slot;
        }
        if (skipsHead(pointer)) {
            slot.high = 16;
            return slot;
        }
        slot.object = objectAt(pointer, size, 16, layout);
        const auto &types = slot.object.types;
        if (types.empty() && (slot.object.scalar || !marked))
            return {kind, width, 8, 0, 0, false};
        slot.width = width;
        slot.certain = !types.empty();
        SmallVector<uint64_t, 2> sizes;
        for (auto *type : types)
            sizes.push_back(layout.getTypeAllocSize(const_cast<StructType *>(type)).getFixedValue());
        if (slot.object.settled && all_equal(sizes))
            slot.low = slot.high = sizes.front();
        return slot;
    };
    if (!load || spelled(*load)) {
        // AAPCS64 widens an aggregate that holds a single small integer.
        auto *wide = scalar ? nullptr : dyn_cast<ZExtInst>(value);
        if (auto *narrow = wide ? dyn_cast<LoadInst>(wide->getOperand(0)) : nullptr; narrow && !spelled(*narrow))
            return {single(*narrow)};
        // A constant is a scalar too, but the result of a call may be an aggregate that fits one register.
        return {{kind, width, 8, 0, 0, scalar || load || isa<Constant>(value)}};
    }
    if (index + 1 < call.arg_size())
        if (auto *next = dyn_cast<LoadInst>(call.getArgOperand(index + 1)); next && !spelled(*next))
            if (auto second = half(next->getPointerOperand());
                second && second->index == 1 && second->pair->getElementType(0) == ty &&
                second->base->stripPointerCasts() == load->getPointerOperand()->stripPointerCasts()) {
                Slot slot{scalar ? Complex : Aggregate, 0, 8, 16, 16};
                if (!scalar)
                    describe(slot, second->base, 16);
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
    Object object = {};                    // What the aggregate is copied to.
    const llvm::MDNode *members = nullptr; // The members of the aggregate as !tbaa.struct lists them.
};

// One entry of !tbaa.struct.
struct Member {
    uint64_t offset, length;
    llvm::StringRef type;
};
inline std::optional<llvm::SmallVector<Member, 8>> membersOf(const llvm::MDNode *list) {
    if (!list || list->getNumOperands() % 3)
        return std::nullopt;
    llvm::SmallVector<Member, 8> members;
    for (unsigned i = 0; i < list->getNumOperands(); i += 3) {
        auto *offset = llvm::mdconst::dyn_extract<llvm::ConstantInt>(list->getOperand(i));
        auto *length = llvm::mdconst::dyn_extract<llvm::ConstantInt>(list->getOperand(i + 1));
        auto *tag = llvm::dyn_cast<llvm::MDNode>(list->getOperand(i + 2));
        auto *type = tag && tag->getNumOperands() > 1 ? llvm::dyn_cast<llvm::MDNode>(tag->getOperand(1)) : nullptr;
        auto *name = type && type->getNumOperands() ? llvm::dyn_cast<llvm::MDString>(type->getOperand(0)) : nullptr;
        if (!offset || !length || !length->getZExtValue() || !name)
            return std::nullopt;
        members.push_back({offset->getZExtValue(), length->getZExtValue(), name->getString()});
    }
    return members;
}

// The members of a copied object summarized as in Slot::floating. Character types also stand for arrays and unions, whose
// members remain unknown.
inline int floatingMembers(const llvm::MDNode *list, uint64_t size, bool perRegister) {
    auto members = membersOf(list);
    if (!members || members->empty() || !size || (perRegister && size > 16))
        return -1;
    int real = 0, other = 0;
    uint64_t total = 0;
    llvm::StringRef common = members->front().type;
    bool homogeneous = common == "float" || common == "double";
    for (auto &[offset, length, type] : *members) {
        if (type == "omnipotent char")
            return -1;
        homogeneous = homogeneous && type == common;
        total += length;
        for (uint64_t part = offset / 8; perRegister && part <= (offset + length - 1) / 8; ++part)
            (type == "float" || type == "double" ? real : other) |= 1 << part;
    }
    // A part without members has no register class to compare.
    if (perRegister)
        return (real | other) == (1 << (size + 7) / 8) - 1 ? real & ~other : -1;
    // AAPCS64 does not treat an aggregate with padding as homogeneous.
    if (homogeneous && total != size)
        return -1;
    return homogeneous && size <= 4 * (common == "float" ? 4u : 8u);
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
        auto *members = copy->getMetadata(LLVMContext::MD_tbaa_struct);
        return Request{Aggregate, 0, bytes, floatingMembers(members, bytes, perRegister), copy->getRawSource(),
                       objectAt(copy->getRawDest(), bytes, bytes, layout), members};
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
                if (auto *size = dyn_cast<ConstantInt>(copy->getLength())) {
                    uint64_t bytes = size->getZExtValue();
                    return Request{Indirect, 0, bytes, -1, pointer, objectAt(copy->getRawDest(), bytes, bytes, layout),
                                   copy->getMetadata(LLVMContext::MD_tbaa_struct)};
                }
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

// Whether a va_arg that moves the list by `bytes` skips exactly the argument at `slot`. The ABI may not pass a part
// without named members, which the callee skips all the same; the arguments after it are then misplaced in this model.
inline Match advances(const Slot &slot, uint64_t bytes) {
    if (slot.bytes == bytes)
        return Match::Yes;
    return slot.kind == Aggregate && bytes > slot.bytes && slot.bytes && bytes < slot.high + 8 ? Match::Unknown : Match::No;
}

// Whether two types have the same members. Linking renames equal structs of different units, so names do not count.
inline bool alike(const llvm::Type *a, const llvm::Type *b) {
    using namespace llvm;
    if (a == b)
        return true;
    if (auto *x = dyn_cast<ArrayType>(a), *y = dyn_cast<ArrayType>(b); x && y)
        return x->getNumElements() == y->getNumElements() && alike(x->getElementType(), y->getElementType());
    auto *x = dyn_cast<StructType>(a), *y = dyn_cast<StructType>(b);
    return x && y && !x->isOpaque() && !y->isOpaque() && x->isPacked() == y->isPacked() && isUnion(x) == isUnion(y) &&
           equal(x->elements(), y->elements(), [](auto *l, auto *r) { return alike(l, r); });
}

// Compare the members that a copy lists with a type. Arrays, unions, and enumerations are all listed as characters.
inline Match compareMembers(const llvm::StructType *whole, const llvm::MDNode *list, const llvm::DataLayout &layout) {
    using namespace llvm;
    auto members = membersOf(list);
    if (!members || members->empty())
        return Match::Unknown;
    auto result = Match::Yes;
    for (auto &[at, length, name] : *members) {
        Type *type = const_cast<StructType *>(whole);
        uint64_t offset = at;
        while (isa<StructType, ArrayType>(type) && offset < layout.getTypeAllocSize(type).getFixedValue()) {
            if (auto *outer = dyn_cast<StructType>(type)) {
                if (isUnion(outer))
                    return Match::Unknown;
                auto *fields = layout.getStructLayout(outer);
                auto field = fields->getElementContainingOffset(offset);
                offset -= fields->getElementOffset(field).getFixedValue();
                type = outer->getElementType(field);
            } else {
                type = type->getArrayElementType();
                offset %= std::max<uint64_t>(1, layout.getTypeAllocSize(type).getFixedValue());
            }
        }
        const bool pointer = name == "any pointer" || (name.size() > 1 && name[0] == 'p' && isDigit(name[1]));
        if (name == "omnipotent char") {
            if (length != 1 || offset || !type->isIntegerTy(8))
                result = Match::Unknown;
        } else if (offset || layout.getTypeStoreSize(type).getFixedValue() != length || pointer != type->isPointerTy() ||
                   (name == "float" || name == "double") != floating(type)) {
            return Match::No;
        }
    }
    return result;
}

inline Match match(const Slot &slot, const Request &request, const llvm::DataLayout &layout) {
    if (!slot.bytes)
        return Match::No;
    if (request.kind <= Pointer) {
        // Without optimization no access is marked, so a pair of scalars looks like a complex value.
        if (slot.kind == Complex)
            return Match::Unknown;
        // Only the missing marks suggest that this argument is an aggregate.
        if (slot.kind == Aggregate && !slot.certain && slot.width == request.width &&
            (slot.floating == 1) == (request.kind == Floating))
            return Match::Unknown;
        if (slot.kind != request.kind || (slot.kind != Pointer && slot.width != request.width))
            return Match::No;
        return slot.certain ? Match::Yes : Match::Unknown;
    }
    if (slot.kind != request.kind) {
        bool pointer = slot.kind == Pointer || (slot.kind == Aggregate && !slot.certain && slot.width == 128);
        bool unsettled = slot.kind <= Pointer && !slot.certain;
        bool unmarked = request.kind == Indirect && pointer && !request.size;
        return unsettled || unmarked ? Match::Unknown : Match::No;
    }
    if (request.size && (*request.size < slot.low || *request.size > slot.high))
        return Match::No;
    const auto &passed = slot.object, &wanted = request.object;
    if (request.size && llvm::none_of(passed.types, [&](auto *type) {
            return llvm::any_of(wanted.types, [&](auto *other) { return alike(type, other); });
        })) {
        if (passed.settled && wanted.settled)
            return Match::No;
        if (request.floating >= 0 && slot.floating >= 0 && request.floating != slot.floating)
            return Match::No;
        // The registers of an aggregate passed in memory do not tell its members apart, but its type does.
        if (slot.floating < 0 && passed.settled)
            if (auto members = compareMembers(passed.types.front(), request.members, layout); members != Match::Yes)
                return members;
    }
    // Without further evidence an aggregate is exactly as large as what the call passes.
    return !request.size || *request.size == slot.low ? Match::Yes : Match::Unknown;
}
}
