#pragma once
#include <llvm/IR/Constants.h>
#include <llvm/IR/Instructions.h>
#include <llvm/IR/Module.h>
#include <functional>
#include <string>
#include <vector>

// Character classification of the "C" locale, which every program starts in; setlocale is not modeled.
namespace ctype {
inline bool upper(int c) { return c >= 'A' && c <= 'Z'; }
inline bool lower(int c) { return c >= 'a' && c <= 'z'; }
inline bool digit(int c) { return c >= '0' && c <= '9'; }
inline bool alpha(int c) { return upper(c) || lower(c); }
inline bool alnum(int c) { return alpha(c) || digit(c); }
inline bool xdigit(int c) { return digit(c) || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'); }
inline bool blank(int c) { return c == ' ' || c == '\t'; }
inline bool space(int c) { return c == ' ' || (c >= '\t' && c <= '\r'); }
inline bool print(int c) { return c >= ' ' && c <= '~'; }
inline bool graph(int c) { return c > ' ' && c <= '~'; }
inline bool cntrl(int c) { return (c >= 0 && c < ' ') || c == 127; }
inline bool punct(int c) { return graph(c) && !alnum(c); }
inline int tolower(int c) { return upper(c) ? c + 32 : c; }
inline int toupper(int c) { return lower(c) ? c - 32 : c; }

// The predicate behind a classification function, or null for any other name.
inline bool (*predicate(llvm::StringRef name))(int) {
    static const std::pair<const char *, bool (*)(int)> all[] = {
        {"isupper", upper}, {"islower", lower}, {"isdigit", digit}, {"isalpha", alpha}, {"isalnum", alnum},
        {"isxdigit", xdigit}, {"isblank", blank}, {"isspace", space}, {"isprint", print}, {"isgraph", graph},
        {"iscntrl", cntrl}, {"ispunct", punct}};
    for (auto &[known, test] : all)
        if (name == known)
            return test;
    return nullptr;
}

// glibc's <ctype.h> reads tables through these functions, for indices from -128 to 255. Each returns the address of a
// pointer to the entry for 0. The bits are those of a little-endian target, the only byte order that is supported.
inline int classBits(int c) {
    return upper(c) << 8 | lower(c) << 9 | alpha(c) << 10 | digit(c) << 11 | xdigit(c) << 12 | space(c) << 13 |
           print(c) << 14 | graph(c) << 15 | blank(c) << 0 | cntrl(c) << 1 | punct(c) << 2 | alnum(c) << 3;
}
// Negative characters other than EOF map to themselves as unsigned characters.
inline int mapped(int c, int (*map)(int)) { return c < -1 ? c + 256 : map(c); }

// Replace the calls of glibc's table functions by constants, so that they neither split paths nor stop a merge.
inline void provideTables(llvm::Module &module) {
    using namespace llvm;
    auto &ctx = module.getContext();
    auto provide = [&](const char *name, unsigned width, const std::function<int(int)> &entry) {
        auto *f = module.getFunction(name);
        if (!f || !f->isDeclaration() || !f->getReturnType()->isPointerTy() || !f->arg_empty())
            return;
        SmallVector<CallInst *> calls;
        for (auto *user : f->users())
            if (auto *call = dyn_cast<CallInst>(user); call && call->getCalledFunction() == f && call->arg_empty())
                calls.push_back(call);
        if (calls.empty())
            return;
        auto *element = IntegerType::get(ctx, width);
        std::vector<Constant *> values;
        for (int c = -128; c < 256; ++c)
            values.push_back(ConstantInt::get(element, static_cast<uint64_t>(entry(c)), true, true));
        auto *type = ArrayType::get(element, values.size());
        auto constant = [&](Type *ty, Constant *init, const char *suffix) {
            auto *global = new GlobalVariable(module, ty, true, GlobalValue::PrivateLinkage, init, std::string(name) + suffix);
            global->setAlignment(module.getDataLayout().getABITypeAlign(ty));
            return global;
        };
        auto *table = constant(type, ConstantArray::get(type, values), ".table");
        auto *zero = ConstantExpr::getInBoundsGetElementPtr(element, static_cast<Constant *>(table),
                                                            ConstantInt::get(Type::getInt64Ty(ctx), 128));
        auto *pointer = constant(zero->getType(), zero, ".pointer");
        for (auto *call : calls) {
            call->replaceAllUsesWith(pointer);
            call->eraseFromParent();
        }
    };
    provide("__ctype_b_loc", 16, classBits);
    provide("__ctype_tolower_loc", 32, [](int c) { return mapped(c, tolower); });
    provide("__ctype_toupper_loc", 32, [](int c) { return mapped(c, toupper); });
}
} // namespace ctype
