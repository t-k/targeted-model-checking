#pragma once
#include <clang/AST/ASTConsumer.h>
#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/Decl.h>
#include <clang/AST/Expr.h>
#include <clang/AST/GlobalDecl.h>
#include <clang/AST/Stmt.h>
#include <clang/AST/Type.h>
#include <clang/Basic/Builtins.h>
#include <clang/Basic/Diagnostic.h>
#include <clang/CodeGen/CodeGenAction.h>
#include <clang/CodeGen/ModuleBuilder.h>
#include <clang/Frontend/CompilerInstance.h>
#include <clang/Frontend/MultiplexConsumer.h>
#include <llvm/ADT/SmallPtrSet.h>
#include <algorithm>
#include <memory>
#include <string>
#include <vector>

namespace tmc {

// Only where a VLA row decays to a pointer, pass the row byte size fixed at declaration time.
// Translation units without such decays leave the AST and bitcode completely untouched.
class RowBoundsRewriter {
    clang::ASTContext &ctx;
    clang::FunctionDecl *helper = nullptr;
    clang::FunctionDecl *freezeHelper = nullptr;
    clang::FunctionDecl *volatileHelper = nullptr;
    llvm::SmallPtrSet<const clang::Stmt *, 32> visited;
    llvm::SmallPtrSet<const clang::Type *, 32> visitedTypes;

    static bool isReservedAsmLabel(llvm::StringRef label) {
        return label == "__tmc.row" || label == "\01__tmc.row" ||
               label == "__tmc.freeze" || label == "\01__tmc.freeze" ||
               label == "__tmc.volatile" || label == "\01__tmc.volatile";
    }

    void checkDecl(const clang::Decl *d) {
        if (!d)
            return;
        if (const auto *attr = d->getAttr<clang::AsmLabelAttr>()) {
            if (isReservedAsmLabel(attr->getLabel())) {
                auto &diag = ctx.getDiagnostics();
                unsigned id = diag.getCustomDiagID(
                    clang::DiagnosticsEngine::Error,
                    "reserved verification symbol '%0' cannot be declared in user code");
                diag.Report(attr->getLocation(), id) << attr->getLabel();
            }
        }
    }

    clang::FunctionDecl *rowHelper() {
        if (helper)
            return helper;
        auto sizeTy = ctx.getSizeType();
        clang::QualType params[2] = {ctx.VoidPtrTy, sizeTy};
        clang::FunctionProtoType::ExtProtoInfo epi;
        auto fnTy = ctx.getFunctionType(ctx.VoidPtrTy, params, epi);
        auto *fd = clang::FunctionDecl::Create(
            ctx, ctx.getTranslationUnitDecl(), clang::SourceLocation(), clang::SourceLocation(),
            clang::DeclarationName(&ctx.Idents.get("__tmc_row")), fnTy, nullptr, clang::SC_Extern);
        clang::ParmVarDecl *p0 = clang::ParmVarDecl::Create(
            ctx, fd, clang::SourceLocation(), clang::SourceLocation(), nullptr, ctx.VoidPtrTy,
            nullptr, clang::SC_None, nullptr);
        clang::ParmVarDecl *p1 = clang::ParmVarDecl::Create(
            ctx, fd, clang::SourceLocation(), clang::SourceLocation(), nullptr, sizeTy,
            nullptr, clang::SC_None, nullptr);
        fd->setParams({p0, p1});
        // Use a symbol name not expressible as a normal C identifier to avoid colliding with user definitions.
        fd->addAttr(clang::AsmLabelAttr::CreateImplicit(ctx, "__tmc.row"));
        helper = fd;
        return helper;
    }

    clang::FunctionDecl *markerHelper(clang::FunctionDecl *&slot, const char *cName, const char *asmName) {
        if (slot)
            return slot;
        clang::QualType constVoidPtr = ctx.getPointerType(ctx.VoidTy.withConst());
        clang::QualType params[1] = {constVoidPtr};
        clang::FunctionProtoType::ExtProtoInfo epi;
        auto fnTy = ctx.getFunctionType(ctx.VoidTy, params, epi);
        auto *fd = clang::FunctionDecl::Create(
            ctx, ctx.getTranslationUnitDecl(), clang::SourceLocation(), clang::SourceLocation(),
            clang::DeclarationName(&ctx.Idents.get(cName)), fnTy, nullptr, clang::SC_Extern);
        clang::ParmVarDecl *p0 = clang::ParmVarDecl::Create(
            ctx, fd, clang::SourceLocation(), clang::SourceLocation(), nullptr, constVoidPtr,
            nullptr, clang::SC_None, nullptr);
        fd->setParams({p0});
        fd->addAttr(clang::AsmLabelAttr::CreateImplicit(ctx, asmName));
        slot = fd;
        return slot;
    }

    clang::Stmt *makeMarkerCall(clang::VarDecl *vd, clang::FunctionDecl *fd) {
        auto loc = vd->getLocation();
        clang::QualType varTy = vd->getType();
        auto *varRef = clang::DeclRefExpr::Create(
            ctx, clang::NestedNameSpecifierLoc(), clang::SourceLocation(), vd, false, loc,
            varTy.getNonReferenceType(), clang::VK_LValue);
        auto *addr = clang::UnaryOperator::Create(
            ctx, varRef, clang::UO_AddrOf, ctx.getPointerType(varTy), clang::VK_PRValue,
            clang::OK_Ordinary, loc, false, clang::FPOptionsOverride());
        clang::QualType constVoidPtr = ctx.getPointerType(ctx.VoidTy.withConst());
        clang::Expr *argPtr = addr;
        if (!ctx.hasSameType(addr->getType(), constVoidPtr)) {
            argPtr = clang::ImplicitCastExpr::Create(
                ctx, constVoidPtr, clang::CK_BitCast, addr, nullptr, clang::VK_PRValue,
                clang::FPOptionsOverride());
        }
        auto *fnRef = clang::DeclRefExpr::Create(
            ctx, clang::NestedNameSpecifierLoc(), clang::SourceLocation(), fd, false, loc,
            fd->getType(), clang::VK_LValue);
        auto *fnPtr = clang::ImplicitCastExpr::Create(
            ctx, ctx.getPointerType(fd->getType()), clang::CK_FunctionToPointerDecay, fnRef,
            nullptr, clang::VK_PRValue, clang::FPOptionsOverride());
        clang::Expr *args[1] = {argPtr};
        return clang::CallExpr::Create(
            ctx, fnPtr, args, ctx.VoidTy, clang::VK_PRValue, loc, clang::FPOptionsOverride());
    }

    static bool isVlaRowDecay(const clang::ImplicitCastExpr *cast) {
        if (!cast || cast->getCastKind() != clang::CK_ArrayToPointerDecay)
            return false;
        const auto *sub = cast->getSubExpr();
        if (!sub)
            return false;
        auto ty = sub->getType();
        if (!ty->isArrayType() || !ty->isVariablyModifiedType())
            return false;
        // Array variables already carry full allocation bounds, so narrow only subobject rows.
        return !llvm::isa<clang::DeclRefExpr>(sub->IgnoreParens());
    }

    clang::Expr *wrapDecay(clang::ImplicitCastExpr *decay) {
        auto arrayTy = decay->getSubExpr()->getType();
        auto resultTy = decay->getType();
        auto loc = decay->getExprLoc();
        auto *fd = rowHelper();
        clang::Expr *argPtr = decay;
        if (!ctx.hasSameUnqualifiedType(resultTy, ctx.VoidPtrTy)) {
            argPtr = clang::ImplicitCastExpr::Create(
                ctx, ctx.VoidPtrTy, clang::CK_BitCast, decay, nullptr, clang::VK_PRValue,
                clang::FPOptionsOverride());
        }
        // Emit sizeof on the type rather than an expression to extract the declaration-time VLA size without side effects.
        auto *argSize = new (ctx) clang::UnaryExprOrTypeTraitExpr(
            clang::UETT_SizeOf, ctx.getTrivialTypeSourceInfo(arrayTy, loc), ctx.getSizeType(),
            loc, loc);
        auto *fnRef = clang::DeclRefExpr::Create(
            ctx, clang::NestedNameSpecifierLoc(), clang::SourceLocation(), fd, false, loc,
            fd->getType(), clang::VK_LValue);
        auto *fnPtr = clang::ImplicitCastExpr::Create(
            ctx, ctx.getPointerType(fd->getType()), clang::CK_FunctionToPointerDecay, fnRef,
            nullptr, clang::VK_PRValue, clang::FPOptionsOverride());
        clang::Expr *args[2] = {argPtr, argSize};
        auto *call = clang::CallExpr::Create(
            ctx, fnPtr, args, ctx.VoidPtrTy, clang::VK_PRValue, loc, clang::FPOptionsOverride());
        if (ctx.hasSameUnqualifiedType(resultTy, ctx.VoidPtrTy))
            return call;
        return clang::ImplicitCastExpr::Create(
            ctx, resultTy, clang::CK_BitCast, call, nullptr, clang::VK_PRValue,
            clang::FPOptionsOverride());
    }

    void rewriteType(clang::QualType ty) {
        while (!ty.isNull()) {
            const clang::Type *ptr = ty.getTypePtr();
            if (!visitedTypes.insert(ptr).second)
                break;
            if (const auto *vla = llvm::dyn_cast<clang::VariableArrayType>(ptr)) {
                rewrite(vla->getSizeExpr());
                ty = vla->getElementType();
            } else if (const auto *arr = llvm::dyn_cast<clang::ArrayType>(ptr)) {
                ty = arr->getElementType();
            } else if (const auto *p = llvm::dyn_cast<clang::PointerType>(ptr)) {
                ty = p->getPointeeType();
            } else if (const auto *toExpr = llvm::dyn_cast<clang::TypeOfExprType>(ptr)) {
                if (auto *e = toExpr->getUnderlyingExpr()) {
                    if (e->getType()->isVariablyModifiedType())
                        rewrite(e);
                    rewriteType(e->getType());
                }
                break;
            } else if (const auto *toType = llvm::dyn_cast<clang::TypeOfType>(ptr)) {
                ty = toType->getUnmodifiedType();
            } else if (const auto *paren = llvm::dyn_cast<clang::ParenType>(ptr)) {
                ty = paren->getInnerType();
            } else if (const auto *attr = llvm::dyn_cast<clang::AttributedType>(ptr)) {
                ty = attr->getModifiedType();
            } else if (const auto *adj = llvm::dyn_cast<clang::AdjustedType>(ptr)) {
                rewriteType(adj->getOriginalType());
                ty = adj->getAdjustedType();
            } else if (const auto *td = llvm::dyn_cast<clang::TypedefType>(ptr)) {
                ty = td->desugar();
            } else if (const auto *fn = llvm::dyn_cast<clang::FunctionProtoType>(ptr)) {
                rewriteType(fn->getReturnType());
                for (auto param : fn->param_types())
                    rewriteType(param);
                break;
            } else {
                break;
            }
        }
    }

    // The first argument to __builtin_(dynamic_)object_size must preserve its original pointer provenance.
    // Do not wrap ArrayToPointerDecay along pointer-provenance paths; rewrite only evaluated subexpressions such as indices and conditions.
    void rewriteObjectSizeArg(clang::Expr *arg) {
        if (!arg || !visited.insert(arg).second)
            return;
        if (auto *paren = llvm::dyn_cast<clang::ParenExpr>(arg)) {
            rewriteObjectSizeArg(paren->getSubExpr());
            return;
        }
        if (auto *cast = llvm::dyn_cast<clang::CastExpr>(arg)) {
            if (auto *ec = llvm::dyn_cast<clang::ExplicitCastExpr>(cast))
                rewriteType(ec->getTypeAsWritten());
            auto kind = cast->getCastKind();
            if (kind == clang::CK_ArrayToPointerDecay || kind == clang::CK_BitCast ||
                kind == clang::CK_NoOp) {
                rewriteObjectSizeArg(cast->getSubExpr());
                return;
            }
            for (clang::Stmt *&child : cast->children())
                child = rewrite(child);
            return;
        }
        if (auto *sub = llvm::dyn_cast<clang::ArraySubscriptExpr>(arg)) {
            auto *base = sub->getBase();
            auto *idx = sub->getIdx();
            for (clang::Stmt *&child : sub->children()) {
                if (child == base)
                    rewriteObjectSizeArg(base);
                else if (child == idx)
                    child = rewrite(idx);
            }
            return;
        }
        if (auto *bin = llvm::dyn_cast<clang::BinaryOperator>(arg)) {
            auto op = bin->getOpcode();
            if (op == clang::BO_Add || op == clang::BO_Sub) {
                if (bin->getLHS()->getType()->isPointerType()) {
                    rewriteObjectSizeArg(bin->getLHS());
                    bin->setRHS(llvm::cast<clang::Expr>(rewrite(bin->getRHS())));
                } else if (bin->getRHS()->getType()->isPointerType()) {
                    bin->setLHS(llvm::cast<clang::Expr>(rewrite(bin->getLHS())));
                    rewriteObjectSizeArg(bin->getRHS());
                } else {
                    bin->setLHS(llvm::cast<clang::Expr>(rewrite(bin->getLHS())));
                    bin->setRHS(llvm::cast<clang::Expr>(rewrite(bin->getRHS())));
                }
                return;
            }
            if (op == clang::BO_Comma) {
                bin->setLHS(llvm::cast<clang::Expr>(rewrite(bin->getLHS())));
                rewriteObjectSizeArg(bin->getRHS());
                return;
            }
        }
        if (auto *cond = llvm::dyn_cast<clang::ConditionalOperator>(arg)) {
            for (clang::Stmt *&child : cond->children()) {
                if (child == cond->getCond())
                    child = rewrite(child);
                else if (auto *branch = llvm::dyn_cast_or_null<clang::Expr>(child))
                    rewriteObjectSizeArg(branch);
            }
            return;
        }
        if (auto *bcond = llvm::dyn_cast<clang::BinaryConditionalOperator>(arg)) {
            rewriteObjectSizeArg(bcond->getCommon());
            rewriteObjectSizeArg(bcond->getFalseExpr());
            return;
        }
        if (auto *gen = llvm::dyn_cast<clang::GenericSelectionExpr>(arg)) {
            if (!gen->isResultDependent())
                rewriteObjectSizeArg(gen->getResultExpr());
            return;
        }
        if (auto *uo = llvm::dyn_cast<clang::UnaryOperator>(arg)) {
            auto op = uo->getOpcode();
            if (op == clang::UO_AddrOf || op == clang::UO_Deref || op == clang::UO_Extension) {
                rewriteObjectSizeArg(uo->getSubExpr());
                return;
            }
        }
        for (clang::Stmt *&child : arg->children())
            child = rewrite(child);
    }

    clang::Stmt *rewrite(clang::Stmt *s) {
        if (!s || !visited.insert(s).second)
            return s;
        if (auto *u = llvm::dyn_cast<clang::UnaryExprOrTypeTraitExpr>(s)) {
            // In C, sizeof on a VLA type or VLA expression is evaluated, so traverse only those operands.
            if (u->getKind() == clang::UETT_SizeOf) {
                if (u->isArgumentType()) {
                    auto argTy = u->getArgumentType();
                    if (argTy->isVariablyModifiedType())
                        rewriteType(argTy);
                } else if (auto *argExpr = u->getArgumentExpr()) {
                    if (argExpr->getType()->isVariablyModifiedType()) {
                        for (clang::Stmt *&child : u->children())
                            child = rewrite(child);
                    }
                }
            }
            return s;
        }
        if (auto *gen = llvm::dyn_cast<clang::GenericSelectionExpr>(s)) {
            if (!gen->isResultDependent()) {
                for (clang::Stmt *&child : gen->children()) {
                    if (child == gen->getResultExpr())
                        child = rewrite(child);
                }
            }
            return s;
        }
        if (auto *cs = llvm::dyn_cast<clang::CompoundStmt>(s)) {
            std::vector<clang::Stmt *> out;
            out.reserve(cs->size());
            bool changed = false;
            auto unwrapDeclStmt = [](clang::Stmt *st) -> clang::DeclStmt * {
                while (st) {
                    if (auto *ds = llvm::dyn_cast<clang::DeclStmt>(st))
                        return ds;
                    if (auto *ls = llvm::dyn_cast<clang::LabelStmt>(st))
                        st = ls->getSubStmt();
                    else if (auto *sc = llvm::dyn_cast<clang::SwitchCase>(st))
                        st = sc->getSubStmt();
                    else
                        break;
                }
                return nullptr;
            };
            for (clang::Stmt *item : cs->body()) {
                clang::Stmt *rewritten = rewrite(item);
                if (rewritten != item)
                    changed = true;
                clang::DeclStmt *ds = unwrapDeclStmt(rewritten);
                out.push_back(rewritten);
                if (ds) {
                    for (clang::Decl *d : ds->decls()) {
                        auto *vd = llvm::dyn_cast<clang::VarDecl>(d);
                        if (!vd || !vd->hasLocalStorage() || vd->isStaticLocal())
                            continue;
                        clang::QualType ty = vd->getType();
                        if (ty.isConstant(ctx)) {
                            out.push_back(makeMarkerCall(
                                vd, markerHelper(freezeHelper, "__tmc_freeze", "__tmc.freeze")));
                            changed = true;
                        }
                        if (ty.isVolatileQualified() || ctx.getBaseElementType(ty).isVolatileQualified()) {
                            out.push_back(makeMarkerCall(
                                vd, markerHelper(volatileHelper, "__tmc_volatile", "__tmc.volatile")));
                            changed = true;
                        }
                    }
                }
            }
            if (!changed)
                return cs;
            return clang::CompoundStmt::Create(ctx, out, cs->getStoredFPFeaturesOrDefault(),
                                               cs->getLBracLoc(), cs->getRBracLoc());
        }
        if (auto *fs = llvm::dyn_cast<clang::ForStmt>(s)) {
            for (clang::Stmt *&child : fs->children())
                child = rewrite(child);
            if (auto *ds = llvm::dyn_cast_or_null<clang::DeclStmt>(fs->getInit())) {
                std::vector<clang::Stmt *> prefix;
                for (clang::Decl *d : ds->decls()) {
                    auto *vd = llvm::dyn_cast<clang::VarDecl>(d);
                    if (!vd || !vd->hasLocalStorage() || vd->isStaticLocal())
                        continue;
                    clang::QualType ty = vd->getType();
                    if (ty.isConstant(ctx))
                        prefix.push_back(makeMarkerCall(
                            vd, markerHelper(freezeHelper, "__tmc_freeze", "__tmc.freeze")));
                    if (ty.isVolatileQualified() || ctx.getBaseElementType(ty).isVolatileQualified())
                        prefix.push_back(makeMarkerCall(
                            vd, markerHelper(volatileHelper, "__tmc_volatile", "__tmc.volatile")));
                }
                if (!prefix.empty() && fs->getBody()) {
                    prefix.push_back(fs->getBody());
                    fs->setBody(clang::CompoundStmt::Create(
                        ctx, prefix, clang::FPOptionsOverride(),
                        fs->getBody()->getBeginLoc(), fs->getBody()->getEndLoc()));
                }
            }
            return fs;
        }
        if (auto *declStmt = llvm::dyn_cast<clang::DeclStmt>(s)) {
            for (clang::Decl *d : declStmt->decls()) {
                checkDecl(d);
                if (auto *vd = llvm::dyn_cast<clang::VarDecl>(d)) {
                    rewriteType(vd->getType());
                    if (auto *init = vd->getInit())
                        vd->setInit(llvm::cast<clang::Expr>(rewrite(init)));
                } else if (auto *td = llvm::dyn_cast<clang::TypedefNameDecl>(d)) {
                    rewriteType(td->getUnderlyingType());
                }
            }
            return s;
        }
        if (auto *ec = llvm::dyn_cast<clang::ExplicitCastExpr>(s)) {
            rewriteType(ec->getTypeAsWritten());
        } else if (auto *cl = llvm::dyn_cast<clang::CompoundLiteralExpr>(s)) {
            rewriteType(cl->getType());
        } else if (auto *call = llvm::dyn_cast<clang::CallExpr>(s)) {
            unsigned bid = call->getBuiltinCallee();
            if ((bid == clang::Builtin::BI__builtin_object_size ||
                 bid == clang::Builtin::BI__builtin_dynamic_object_size) &&
                call->getNumArgs() >= 1) {
                rewriteObjectSizeArg(call->getArg(0));
                for (unsigned i = 1; i < call->getNumArgs(); ++i)
                    call->setArg(i, llvm::cast<clang::Expr>(rewrite(call->getArg(i))));
                return s;
            }
        }
        for (clang::Stmt *&child : s->children())
            child = rewrite(child);
        if (auto *cast = llvm::dyn_cast<clang::ImplicitCastExpr>(s)) {
            if (isVlaRowDecay(cast))
                return wrapDecay(cast);
        }
        return s;
    }

  public:
    explicit RowBoundsRewriter(clang::ASTContext &context) : ctx(context) {}

    void processTopLevel(clang::Decl *d) {
        checkDecl(d);
        if (auto *fd = llvm::dyn_cast<clang::FunctionDecl>(d)) {
            for (clang::ParmVarDecl *param : fd->parameters())
                rewriteType(param->getType());
            if (fd->hasBody()) {
                if (auto *body = fd->getBody()) {
                    clang::Stmt *rewritten = rewrite(body);
                    std::vector<clang::Stmt *> paramMarkers;
                    for (clang::ParmVarDecl *param : fd->parameters()) {
                        if (!param->getIdentifier())
                            continue;
                        clang::QualType ty = param->getType();
                        if (ty.isConstant(ctx))
                            paramMarkers.push_back(makeMarkerCall(
                                param, markerHelper(freezeHelper, "__tmc_freeze", "__tmc.freeze")));
                        if (ty.isVolatileQualified() || ctx.getBaseElementType(ty).isVolatileQualified())
                            paramMarkers.push_back(makeMarkerCall(
                                param, markerHelper(volatileHelper, "__tmc_volatile", "__tmc.volatile")));
                    }
                    if (!paramMarkers.empty()) {
                        if (auto *cs = llvm::dyn_cast<clang::CompoundStmt>(rewritten)) {
                            std::vector<clang::Stmt *> out;
                            out.reserve(paramMarkers.size() + cs->size());
                            out.insert(out.end(), paramMarkers.begin(), paramMarkers.end());
                            for (clang::Stmt *st : cs->body())
                                out.push_back(st);
                            rewritten = clang::CompoundStmt::Create(
                                ctx, out, cs->getStoredFPFeaturesOrDefault(),
                                cs->getLBracLoc(), cs->getRBracLoc());
                        }
                    }
                    fd->setBody(rewritten);
                }
            }
        }
    }
};

class RowBoundsConsumer : public clang::ASTConsumer {
    std::unique_ptr<RowBoundsRewriter> rewriter;
    const std::vector<std::string> &entries;
    clang::CodeGenerator *codegen;

  public:
    RowBoundsConsumer(const std::vector<std::string> &names, clang::CodeGenerator *generator)
        : entries(names), codegen(generator) {}
    // Clang drops static functions nobody references; request the ones selected as verification entries.
    void HandleTranslationUnit(clang::ASTContext &ctx) override {
        if (!codegen || ctx.getDiagnostics().hasErrorOccurred())
            return;
        for (clang::Decl *d : ctx.getTranslationUnitDecl()->decls()) {
            auto *fd = llvm::dyn_cast<clang::FunctionDecl>(d);
            if (fd && fd->isThisDeclarationADefinition() && fd->getIdentifier() &&
                fd->getFormalLinkage() == clang::Linkage::Internal &&
                std::find(entries.begin(), entries.end(), fd->getName()) != entries.end())
                codegen->GetAddrOfGlobal(clang::GlobalDecl(fd), false);
        }
    }
    void Initialize(clang::ASTContext &ctx) override {
        rewriter = std::make_unique<RowBoundsRewriter>(ctx);
    }
    bool HandleTopLevelDecl(clang::DeclGroupRef group) override {
        if (!rewriter)
            return true;
        for (clang::Decl *d : group)
            rewriter->processTopLevel(d);
        return true;
    }
    void HandleInlineFunctionDefinition(clang::FunctionDecl *fd) override {
        if (rewriter)
            rewriter->processTopLevel(fd);
    }
};

class RowEmitBCAction : public clang::EmitBCAction {
    std::vector<std::string> entries;

  public:
    explicit RowEmitBCAction(std::vector<std::string> names) : entries(std::move(names)) {}

  protected:
    std::unique_ptr<clang::ASTConsumer> CreateASTConsumer(clang::CompilerInstance &ci,
                                                          llvm::StringRef inFile) override {
        auto codegen = clang::EmitBCAction::CreateASTConsumer(ci, inFile);
        if (!codegen)
            return nullptr;
        std::vector<std::unique_ptr<clang::ASTConsumer>> consumers;
        consumers.push_back(std::make_unique<RowBoundsConsumer>(entries, getCodeGenerator()));
        consumers.push_back(std::move(codegen));
        return std::make_unique<clang::MultiplexConsumer>(std::move(consumers));
    }
};

} // namespace tmc
