#include "linear.hpp"
#include "quotient.hpp"
#include "ir_entry.hpp"
#include "ir_loop.hpp"
#include "ir_math.hpp"
#include "ir_atomic.hpp"
#include "ir_threads.hpp"
#include "ir_state.hpp"
#include "ir_stack.hpp"
#include "ir_return.hpp"
#include "ir_intervals.hpp"
#include "ir_define.hpp"
#include "ir_split.hpp"
#include "ir_witness.hpp"
#include "ir_bits.hpp"
#include "ir_float.hpp"
#include "ir_cache.hpp"
#include "ir_diag.hpp"
#include <llvm/Bitcode/BitcodeWriter.h>
#include <llvm/IR/DebugInfo.h>
#include <llvm/Transforms/IPO/GlobalDCE.h>
#include <llvm/Transforms/IPO/Internalize.h>
#include <llvm/Transforms/Utils/Cloning.h>
#include "ir_memory.hpp"
#include "ir_varargs.hpp"
#include "ir_ctype.hpp"
#include "ir_format.hpp"
#include <llvm/Analysis/LoopInfo.h>
#include <llvm/Analysis/MemoryBuiltins.h>
#include <llvm/IR/Constants.h>
#include <llvm/IR/Dominators.h>
#include <llvm/IR/IntrinsicInst.h>
#include <llvm/IR/Module.h>
#include <llvm/IR/Operator.h>
#include <llvm/IR/Verifier.h>
#include <llvm/IRReader/IRReader.h>
#include <llvm/Linker/Linker.h>
#include <llvm/Support/SaveAndRestore.h>
#include <llvm/Support/SourceMgr.h>
#include <chrono>
#include <iostream>
#include <mutex>
#include <pthread.h>
#include <map>
#include <optional>
#include <random>
#include <sstream>
#include <unordered_map>

namespace ir {
using namespace llvm;
using std::string;
using z3::expr;

static std::mutex diagMutex;

static void writeDiag(const std::string &msg) {
    if (msg.empty())
        return;
    std::lock_guard<std::mutex> lock(diagMutex);
    std::cerr << msg;
}

struct Frame {
    const Function *function;
    const Instruction *pc;
    const CallInst *caller;
    const BasicBlock *origin = nullptr; // Predecessor of the current block, used only for diagnostics.
    std::map<const Value *, expr> values;
    std::map<const Value *, std::map<unsigned, expr>> aggPtrs;
    std::set<const Value *> undefValues;
    std::map<const Value *, std::vector<bool>> undefBits;
    std::map<const BasicBlock *, unsigned> iterations;
    std::vector<expr> locals;
    std::vector<unsigned> dynamicLocals;
    std::optional<expr> varargs;
    std::optional<uint64_t> onceFinish;
    uint64_t invocation = 0, syncAtEntry = 0;

    Frame(const Function *f, const CallInst *call)
        : function(f), pc(&f->getEntryBlock().front()), caller(call) {}
};

struct AssignsScope {
    size_t baseObject = 0;
    std::vector<std::pair<expr, expr>> allowed;
};

struct JumpTarget {
    uint64_t invocation = 0;
    size_t frameDepth = 0, dynamicLocalCount = 0;
    std::vector<expr> savedDynamicLocals;
    std::vector<std::pair<expr, uint64_t>> savedLocals;
    const CallInst *callSite = nullptr;
    const Instruction *resumePc = nullptr;
    std::map<const Value *, expr> values;
    std::map<const Value *, std::map<unsigned, expr>> aggPtrs;
    std::set<const Value *> undefValues;
    std::map<const Value *, std::vector<bool>> undefBits;
};

struct State {
    Threads<Frame> threads;
    bool reschedule = false, exited = false;
    uint64_t syncEpoch = 0, parked = 0;
    Memory mem;
    std::vector<Frame> frames;
    std::map<uint64_t, std::vector<varargs::Slot>> varargTypes;
    std::vector<AssignsScope> assignsScopes;
    std::map<uint64_t, JumpTarget> jumpBufs;
    std::vector<std::pair<expr, expr>> freshRegions;
    expr guard;
    std::vector<std::pair<expr,expr>> fixed;
    explicit State(z3::context &ctx) : guard(ctx.bool_val(true)) {}
};

struct Failure {
    string reason;
};
struct Infeasible {};
struct Timeout : std::domain_error {
    Timeout() : std::domain_error("independent timeout") {}
};
static unsigned envTimeoutMs(const char *name) {
    if (const char *v = std::getenv(name); v && *v) {
        string s(v);
        if (s == "0")
            return 0;
        if (s.size() <= 9 && s[0] != '0' && s.find_first_not_of("0123456789") == string::npos)
            return static_cast<unsigned>(std::stoul(s));
    }
    return 0;
}

// Casts between pointers and integers record facts about the object in the memory state, even on an unreachable edge.
static bool castsAddress(const Value *value, unsigned depth = 16) {
    if (auto *op = dyn_cast<Operator>(value)) {
        auto code = op->getOpcode();
        if (code==Instruction::PtrToInt || code==Instruction::IntToPtr || code==Instruction::PtrToAddr)
            return true;
    }
    auto *user = dyn_cast<User>(value);
    if (!user || isa<GlobalValue>(value))
        return false;
    return !depth || llvm::any_of(user->operands(), [&](const Use &operand) {
        return isa<Constant>(operand) && castsAddress(operand, depth-1);
    });
}
class Machine {
    z3::context ctx;
    z3::solver solver{ctx};
    z3::solver fastSolver{ctx};
    std::optional<z3::model> lastModel;
    // Resource accounting for one query and for all inductive summaries of this entry.
    const unsigned queryCap = queryRlimit(), inductCap = inductRlimit();
    bool summarizing = false;
    uint64_t summaryUnits = 0;
    uint32_t summaryStart = 0;
    size_t summarySteps = 0;
    unsigned summaryStepStart = 0;
    unsigned summaryFallbacks = 0;
    std::set<const BasicBlock *> unsummarized; // Headers of loops denied a summary by the budget.
    std::chrono::steady_clock::time_point summaryDeadline{};
    std::chrono::steady_clock::duration slowestQuery{}, summaryTime{};
    string slowestAt = "-";
    struct QueryTimer {
        Machine &machine;
        std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
        ~QueryTimer() {
            auto spent = std::chrono::steady_clock::now() - start;
            if (spent <= machine.slowestQuery)
                return;
            machine.slowestQuery = spent;
            auto *loc = machine.current ? sourceLocation(*machine.current, nullptr) : nullptr;
            machine.slowestAt = loc ? loc->getFilename().str() + ":" + std::to_string(loc->getLine()) : "-";
        }
    };
    // Cumulative over the context (modulo 2^32), so differences measure the work of the checks in between.
    uint64_t summarySpent() const {
        return summaryUnits + (summarizing ? uint32_t(resourceCount(fastSolver) - summaryStart) : 0);
    }
    size_t summaryStepCap() const { return maxSteps/4; }
    bool summaryExhausted() const {
        return (inductCap && summaryUnits >= inductCap) || summarySteps >= summaryStepCap() ||
               (indepTimeoutMs && summaryTime >= std::chrono::milliseconds(indepTimeoutMs/4));
    }
    // Charge everything a summary attempt does, successful or not, to the entry's induction budget.
    struct SummaryScope {
        Machine &m;
        std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
        explicit SummaryScope(Machine &machine) : m(machine) {
            m.summaryStart = resourceCount(m.fastSolver);
            m.summaryStepStart = m.steps;
            m.summaryDeadline = start + std::chrono::milliseconds(m.indepTimeoutMs/4) - m.summaryTime;
            m.summarizing = true;
        }
        SummaryScope(const SummaryScope &) = delete;
        ~SummaryScope() {
            m.summaryUnits = m.summarySpent();
            m.summaryTime += std::chrono::steady_clock::now() - start;
            m.summarizing = false;
        }
    };
    // Units left for the summary attempt in progress; gives up the attempt when none are.
    std::optional<uint64_t> summaryBudget() const {
        if (!summarizing || !inductCap)
            return std::nullopt;
        auto spent = summarySpent();
        need(spent < inductCap, "induction budget");
        return inductCap - spent;
    }
    // Resource limits of the incremental solvers; anything that exceeds them goes to a one-shot solver.
    static constexpr unsigned fastUnits = 25000, nonlinearUnits = 4000000;
    uint64_t querySpent = 0; // Units consumed by the inconclusive checks of the current query.
    // Units for the next check: at most `units` (0 = no limit of its own) and never more than what the current query and
    // the summary attempt in progress have left. Zero means unlimited.
    unsigned allowance(unsigned units) const {
        uint64_t cap = units;
        auto restrict = [&](uint64_t left) { cap = cap ? std::min(cap, left) : left; };
        if (queryCap) {
            need(querySpent < queryCap, queryExhausted);
            restrict(queryCap - querySpent);
        }
        if (auto left = summaryBudget())
            restrict(*left);
        return static_cast<unsigned>(cap);
    }
    // Apply the allowance and the remaining time to a solver before each of its checks.
    unsigned grant(z3::solver &sol, unsigned units) {
        const auto cap = allowance(units);
        // Setting a parameter is not free, and the incremental solvers almost always keep the same limit.
        unsigned *current = &sol == &fastSolver ? &fastGrant : &sol == &solver ? &nonlinearGrant : nullptr;
        if (!current || *current != cap)
            sol.set("rlimit", cap);
        if (current)
            *current = cap;
        applyTimeout(sol);
        return cap;
    }
    unsigned fastGrant = 0, nonlinearGrant = 0; // Limits currently set on fastSolver and solver.
    static constexpr const char *queryExhausted = "query budget; raise TMC_QUERY_RLIMIT";
    // Check a goal that needs more than the incremental attempts, but never without a bound.
    z3::check_result boundedCheck(z3::solver &sol) {
        const auto cap = grant(sol, 0);
        // The counter belongs to the context, so any of its solvers reports it.
        const auto before = resourceCount(fastSolver);
        auto result = sol.check();
        if (result == z3::unknown) {
            checkTimeout(sol);
            // Depending on the tactic, Z3 names an exhausted limit "canceled" or "unknown"; the consumed units are reliable.
            bool exhausted = cap && uint32_t(resourceCount(sol) - before) >= cap;
            need(false, !exhausted ? "inconclusive solver" : summarizing ? "induction budget" : queryExhausted);
        }
        return result;
    }
    State s{ctx};
    std::vector<State> pending;
    const DataLayout &layout;
    std::map<const GlobalVariable *, expr> globals;
    Visibility visibility;
    std::map<const GlobalVariable *, size_t> tlsSlots;
    std::vector<const GlobalVariable *> tlsVariables;
    std::map<const Function *, std::unique_ptr<LoopInfo>> loops;
    std::map<string, expr> inputs;
    std::map<std::pair<unsigned,unsigned>,expr> wakeInputs;
    std::vector<Function *> targets;
    std::map<const Function *, expr> code;
    const Instruction *current = nullptr;
    unsigned bound, steps = 0, queries = 0, paths = 0, joins = 0;
    bool stats, induct, sampling = false;
    unsigned summaries = 0, exits = 0, completedPaths = 0, feasibleChecks = 0;
    std::vector<expr> deferredAssertGuards;
    bool usedBoundedUnwind = false;
    std::optional<expr> ordinal;
    using Writes = std::vector<std::pair<expr,expr>>;
    Writes *writes = nullptr;
    bool summarize(const BranchInst &branch);
    uint64_t calls = 0, returns = 0, ranges = 0;
    bool pointerHandles = false, combineReturns = true;
    // Clang itself lowers va_arg where va_list is a struct (AAPCS64, SysV x86-64). va_start then publishes a list whose
    // register areas are already exhausted, so every argument is read from the same contiguous area as the pointer ABI.
    struct VaListAbi {
        bool aggregate = false, supported = true;
        bool perRegister = false; // Each eight-byte part of a small aggregate has a register class of its own.
        unsigned size = 8, cursor = 0;
        std::vector<std::pair<unsigned, uint32_t>> exhausted; // Register offsets that select the stack area.
        std::vector<unsigned> saveAreas;                      // Unused register save area pointers.
    } vaList;
    static VaListAbi vaListAbi(const Triple &target) {
        VaListAbi abi;
        if (target.getArch() == Triple::UnknownArch || (target.isAArch64() && target.isOSDarwin()))
            return abi;
        abi.aggregate = true;
        if (target.isAArch64() && !target.isOSWindows()) {
            abi.size = 32;
            abi.exhausted = {{24, 0}, {28, 0}};
            abi.saveAreas = {8, 16};
        } else if (target.getArch() == Triple::x86_64 && !target.isOSWindows()) {
            abi.size = 24;
            abi.perRegister = true;
            abi.cursor = 8;
            abi.exhausted = {{0, 48}, {4, 176}};
            abi.saveAreas = {16};
        } else {
            abi.supported = false;
        }
        return abi;
    }
    expr offsetPointer(const expr &p, uint64_t offset) {
        return z3::concat(p.extract(127, 32), (p.extract(31, 0) + bv(offset, 32)).simplify()).simplify();
    }
    void checkVaList(const expr &list, bool read, bool write) {
        need(vaList.supported, "unsupported va_list ABI for this target");
        check(s.mem.valid(list, vaList.size, 8, write), "invalid va_list");
        if (s.threads.workers.size() > 1)
            access(list, vaList.size, read, write, false);
    }
    expr vaCursor(const expr &list) {
        auto cursor = s.mem.load(offsetPointer(list, vaList.cursor), 8, true, [&](auto cond, auto why) { limit(cond, why); });
        checkReadable(list);
        return cursor;
    }
    // An ended list keeps its argument area but points past every possible size, so any later read is out of bounds.
    void endVaList(const expr &list) {
        writeMem(offsetPointer(list, vaList.cursor),
                 z3::concat(vaCursor(list).extract(127, 32), bv(0xfffffff0u, 32)).simplify(), true);
    }
    expr inVarargArea(const expr &p) {
        auto inside = ctx.bool_val(false);
        s.mem.eachRegion(p, [&](unsigned i, const expr &match) {
            if (s.varargTypes.count(uint64_t(i + 1)))
                inside = inside || match;
        });
        return inside.simplify();
    }
    // The condition under which `p` points to a slot recorded at the call site that satisfies `accepts`.
    template<class Accepts> expr atSlot(const expr &p, Accepts accepts) {
        auto off = p.extract(31, 0).simplify();
        auto matches = ctx.bool_val(false);
        s.mem.eachRegion(p, [&](unsigned i, const expr &match) {
            auto it = s.varargTypes.find(uint64_t(i + 1));
            if (it == s.varargTypes.end())
                return;
            for (size_t idx = 0; idx < it->second.size(); ++idx)
                if (accepts(it->second[idx]))
                    matches = matches || (match && off == bv(idx * 8, 32));
        });
        return matches.simplify();
    }
    void checkVaRequest(const expr &p, const varargs::Request &request) {
        auto inside = inVarargArea(p);
        if (inside.is_false())
            return;
        using varargs::Match;
        check(!inside || atSlot(p, [&](auto &slot) { return match(slot, request, layout) != Match::No; }), "va_arg type mismatch");
        limit(!inside || atSlot(p, [&](auto &slot) { return match(slot, request, layout) == Match::Yes; }),
              "va_arg of an aggregate whose size or type the call does not show");
    }
    // Clang's lowering advances the stack cursor by the size of the argument before reading it.
    void checkVaAdvance(const GEPOperator &gep) {
        if (s.varargTypes.empty() || !gep.getSourceElementType()->isIntegerTy(8) || gep.getNumIndices() != 1)
            return;
        auto *step = dyn_cast<ConstantInt>(gep.getOperand(1));
        if (!step || step->getValue().getSignificantBits() > 32 || !step->getValue().isStrictlyPositive())
            return;
        auto p = eval(gep.getPointerOperand());
        auto inside = inVarargArea(p);
        if (inside.is_false())
            return;
        uint64_t bytes = step->getZExtValue();
        using varargs::Match;
        auto partly = atSlot(p, [&](auto &slot) { return advances(slot, bytes) == Match::Unknown; });
        limit(!inside || !partly, "va_arg of an aggregate that the call passes only in part");
        check(!inside || s.mem.valid(p, unsigned(bytes), 1, false), "va_arg out of bounds");
        if (bytes % 8)
            return; // Rounding up for an over-aligned type; the ptrmask that follows is not supported.
        check(!inside || atSlot(p, [&](auto &slot) { return advances(slot, bytes) == Match::Yes; }), "va_arg type mismatch");
        if (varargs::discarded(gep))
            checkVaRequest(p, {varargs::Aggregate, 0, std::nullopt, -1, nullptr});
    }
    void checkVaRead(const Instruction &access) {
        if (s.varargTypes.empty())
            return;
        if (auto request = varargs::requested(access, layout, vaList.perRegister))
            checkVaRequest(eval(request->argument), *request);
    }
    Seen seen{envLimit(Seen::variable, Seen::defaultWords)};
    const std::optional<unsigned> spuriousLimit = maxSpuriousWakeups();
    bool spuriousPruned = false;
    unsigned alternatives = 0, revisits = 0, acquireSplits = 0;
    uint64_t scanBytes = 0, scanSummaries = 0;
    unsigned forwarded = 0, fixedCount = 0, roundTrips = 0;
    struct ExactConversion {
        expr encoded, original;
        bool isSigned;
    };
    std::map<unsigned, ExactConversion> conversions;
    Frame &frame() { return s.frames.back(); }
    expr bv(uint64_t n, unsigned bits = 64) { return ctx.bv_val(n, bits); }
    unsigned bits(Type *t) {
        if (t->isPointerTy() && t->getPointerAddressSpace() == 0)
            return 128;
        if (t->isFloatTy() || t->isDoubleTy())
            return t->isFloatTy() ? 32 : 64;
        if (t->isIntegerTy() && t->getIntegerBitWidth() <= 128)
            return t->getIntegerBitWidth();
        if (auto *st = dyn_cast<StructType>(t)) {
            need(st->getNumElements() > 0, "empty struct value");
            unsigned total = 0;
            for (unsigned i = 0; i < st->getNumElements(); ++i) {
                unsigned fw = bits(st->getElementType(i));
                need(total + fw <= 2048, "large aggregate value");
                total += fw;
            }
            return total;
        }
        if (auto *arr = dyn_cast<ArrayType>(t)) {
            auto n = arr->getNumElements();
            need(n > 0 && n <= 256, "aggregate array length");
            unsigned ew = bits(arr->getElementType());
            need(n * ew <= 2048, "large aggregate value");
            return unsigned(n * ew);
        }
        throw std::domain_error("non-integer scalar");
    }
    std::pair<unsigned, Type *> aggregateSlice(Type *ty, ArrayRef<unsigned> indices) {
        unsigned offset = 0;
        for (unsigned idx : indices) {
            if (auto *st = dyn_cast<StructType>(ty)) {
                need(idx < st->getNumElements(), "aggregate struct index");
                for (unsigned i = 0; i < idx; ++i)
                    offset += bits(st->getElementType(i));
                ty = st->getElementType(idx);
            } else if (auto *arr = dyn_cast<ArrayType>(ty)) {
                need(idx < arr->getNumElements(), "aggregate array index");
                offset += idx * bits(arr->getElementType());
                ty = arr->getElementType();
            } else {
                throw std::domain_error("invalid aggregate index");
            }
        }
        return {offset, ty};
    }
    uint64_t sizeOf(Type *t) {
        need(t->isSized() && !layout.getTypeAllocSize(t).isScalable(), "unsized type");
        return layout.getTypeAllocSize(t).getFixedValue();
    }
    expr fresh(string name, unsigned w) {
        name += "." + std::to_string(inputs.size());
        auto x = ctx.bv_const(name.c_str(), w);
        inputs.emplace(name, x);
        return x;
    }
    // Check whether an input appears only through the same remainder across the whole query including path conditions.
    // Replacing x % d with x under x < d ensures any satisfying model also satisfies the original formula.
    std::vector<expr> remainders;
    unsigned residues = 0, linear = 0, linearAttempts = 0;
    uint64_t linearUnits = 0; // Units consumed by the linear attempts of all queries.
    bool wideSubtraction = false;
    expr representative(expr goal) {
        for (auto &rem : remainders) {
            auto x = rem.arg(0);
            z3::expr_vector from(ctx), to(ctx);
            from.push_back(rem);
            to.push_back(expr(ctx, Z3_mk_fresh_const(ctx, "residue", x.get_sort())));
            auto probe = goal.substitute(from, to);
            if (z3::eq(probe, goal))
                continue;
            from.set(0, x);
            if (!z3::eq(probe, probe.substitute(from, to)))
                continue;
            from.set(0, rem);
            to.set(0, x);
            goal = goal.substitute(from, to) && z3::ult(x, rem.arg(1));
            ++residues;
        }
        return goal;
    }
    // Sound over-approximation for symbolic-divisor unsigned remainder (proved in proof/Memory.lean::uremRelaxation):
    // replace each distinct urem(x, d) with a fresh variable r constrained by r <= x && (d == 0 || r < d).
    bool uremRelaxedUnsat(expr goal, bool &hasNonlinear) {
        std::vector<expr> nodes{goal};
        std::unordered_set<unsigned> seen;
        z3::expr_vector from(ctx), to(ctx), side(ctx);
        for (size_t i = 0; i < nodes.size(); ++i) {
            auto x = nodes[i];
            if (!seen.insert(x.id()).second || !x.is_app())
                continue;
            auto kind = x.decl().decl_kind();
            if (kind == Z3_OP_BUDIV || kind == Z3_OP_BUDIV_I || kind == Z3_OP_BSDIV || kind == Z3_OP_BSDIV_I ||
                kind == Z3_OP_BUREM || kind == Z3_OP_BUREM_I || kind == Z3_OP_BSREM || kind == Z3_OP_BSREM_I ||
                (kind == Z3_OP_BMUL && x.num_args() == 2 && !x.arg(0).is_numeral() && !x.arg(1).is_numeral()))
                hasNonlinear = true;
            if ((kind == Z3_OP_BUREM || kind == Z3_OP_BUREM_I) && x.num_args() == 2 && !x.arg(1).is_numeral()) {
                auto r = expr(ctx, Z3_mk_fresh_const(ctx, "urem", x.get_sort()));
                auto zero = ctx.bv_val(0, x.get_sort().bv_size());
                from.push_back(x);
                to.push_back(r);
                side.push_back(z3::ule(r, x.arg(0)) && (x.arg(1) == zero || z3::ult(r, x.arg(1))));
            }
            if (nodes.size() + x.num_args() > 512) {
                hasNonlinear = true;
                return false;
            }
            for (unsigned j = 0; j < x.num_args(); ++j)
                nodes.push_back(x.arg(j));
        }
        if (from.empty())
            return false;
        auto relaxed = goal.substitute(from, to);
        for (unsigned i = 0; i < side.size(); ++i)
            relaxed = relaxed && side[i];
        z3::expr_vector a(ctx);
        a.push_back(relaxed.simplify());
        const auto units = grant(fastSolver, fastUnits);
        auto res = fastSolver.check(a);
        if (res == z3::unknown) {
            checkTimeout(fastSolver);
            querySpent += units;
        }
        return res == z3::unsat;
    }
    Definitions tables;
    unsigned tableSkips = 0; // Queries decided without looking into any table.
    // Whether the goal has no solution whatever the tables contain. Most bounds checks end here.
    bool impossibleForAnyTable(const expr &goal) {
        z3::expr_vector assumptions(ctx);
        assumptions.push_back(goal);
        const auto units = grant(fastSolver, fastUnits);
        auto result = fastSolver.check(assumptions);
        if (result == z3::unknown) {
            checkTimeout(fastSolver);
            querySpent += units;
        }
        lastModel.reset();
        if (result == z3::sat)
            lastModel = fastSolver.get_model();
        return result == z3::unsat;
    }
    // Try a few concrete inputs. Inverting many lookups is hard, but most inputs satisfy many a condition on the result.
    // Only an input that satisfies the entire goal counts; `lastModel` holds the solution without the tables, if any.
    bool satisfiedBySample(const expr &goal) {
        std::mt19937_64 random(1);
        for (unsigned attempt = lastModel ? 0 : 1; attempt < 6; ++attempt) {
            z3::model candidate(ctx);
            for (auto &[name, x] : inputs) {
                const unsigned bits = x.get_sort().bv_size();
                if (bits > 64 && attempt)
                    return false;
                auto value = attempt ? bv(random() & (UINT64_MAX >> (64 - bits)), bits) : lastModel->eval(x, true);
                auto symbol = x.decl();
                candidate.add_const_interp(symbol, value);
            }
            if (candidate.eval(goal, false).simplify().is_true()) {
                lastModel = candidate;
                return true;
            }
        }
        return false;
    }
    // Discard a path only when unsatisfiability is confirmed.
    bool possible(const expr &guard, bool model = false, bool includeMemAxioms = true) {
        checkDeadline();
        auto g = guard.simplify();
        if (g.is_false())
            return false;
        if (g.is_true() && !model)
            return true;
        if (includeMemAxioms && s.mem.hasIntBase())
            g = (g && s.mem.ptrIntAxioms(ctx)).simplify();
        ++queries;
        querySpent = 0;
        QueryTimer timer{*this};
        if (auto names = tables.closure(g); !names.empty()) {
            if (impossibleForAnyTable(tables.relaxed(g, names))) {
                ++tableSkips;
                return false;
            }
            if (!tables.entangled(names, directLookups).empty() && satisfiedBySample(tables.expand(g)))
                return true;
            return possibleByParts(g);
        }
        return decide(g, model);
    }
    // Selecting directly suits Z3 better for a few lookups in a row; its size multiplies with every further level.
    static constexpr size_t directLookups = 4;
    expr withTables(const expr &g) {
        auto names = tables.closure(g), kept = tables.entangled(names, directLookups);
        std::vector<size_t> selected;
        std::set_difference(names.begin(), names.end(), kept.begin(), kept.end(), std::back_inserter(selected));
        return tables.defined(selected.empty() ? g : tables.expand(g, selected).simplify(), kept);
    }
    // A condition and the unknowns it depends on.
    struct Part {
        expr condition;
        std::vector<expr> unknowns;
    };
    using Solution = std::vector<std::pair<expr, expr>>;
    // Conditions known to have a solution, by term ID. A path keeps the facts it has passed, so they come back with every
    // later query. The term is stored to keep its ID in use.
    std::unordered_map<unsigned, std::pair<expr, Solution>> solutions;
    // Decide a goal on table lookups by the parts that have no unknown in common. Lookups that have nothing to do with
    // each other would otherwise multiply the effort. Every solution found is left in `lastModel`.
    // Unknown arrays do not count as something in common, because nearly every table has one behind its end. A part without
    // a solution settles the goal all the same, but solutions of the parts only do if they satisfy the goal together.
    bool possibleByParts(const expr &g) {
        std::vector<Part> parts;
        bool exact = true;
        for (auto &condition : Alternatives::conjuncts(g)) {
            auto &footprint = tables.footprint(condition);
            parts.push_back({condition, footprint.unknowns});
            exact = exact && footprint.exact;
        }
        auto solution = solve(parts, 4);
        if (!solution)
            return false;
        z3::model merged(ctx);
        for (auto &[unknown, value] : *solution) {
            auto symbol = unknown.decl();
            auto constant = value;
            merged.add_const_interp(symbol, constant);
        }
        if (!exact && !merged.eval(tables.expand(g), false).simplify().is_true())
            return decide(withTables(g), true);
        lastModel = merged;
        return true;
    }
    static std::vector<unsigned> identifiers(const Part &part) {
        std::vector<unsigned> out;
        for (auto &x : part.unknowns)
            out.push_back(x.id());
        return out;
    }
    std::optional<Solution> solve(const std::vector<Part> &parts, unsigned depth) {
        Groups groups;
        for (auto &part : parts)
            groups.add(identifiers(part));
        Solution all;
        for (auto &members : groups.all()) {
            std::vector<Part> group;
            for (auto i : members)
                group.push_back(parts[i]);
            auto solution = solveGroup(group, depth);
            if (!solution)
                return {};
            all.insert(all.end(), solution->begin(), solution->end());
        }
        return all;
    }
    std::optional<Solution> solveGroup(const std::vector<Part> &group, unsigned depth) {
        checkDeadline();
        z3::expr_vector conditions(ctx);
        for (auto &part : group)
            conditions.push_back(part.condition);
        auto goal = group.size() == 1 ? group[0].condition : z3::mk_and(conditions);
        if (auto it = solutions.find(goal.id()); it != solutions.end())
            return it->second.second;
        std::optional<Solution> found;
        if (auto choice = depth ? separableChoice(group) : std::nullopt) {
            found = solveChoice(*choice, depth - 1);
        } else {
            // Together, the parts of a query may use no more than a single check could.
            const auto spent = querySpent;
            const auto before = resourceCount(fastSolver);
            const bool possible = decide(withTables(goal), true);
            querySpent = std::max(querySpent, spent + uint32_t(resourceCount(fastSolver) - before));
            if (possible) {
                found.emplace();
                std::unordered_set<unsigned> seen;
                for (auto &part : group)
                    for (auto &x : part.unknowns)
                        if (seen.insert(x.id()).second)
                            found->emplace_back(x, lastModel->eval(x, true));
            }
        }
        if (found) {
            if (solutions.size() >= 4096)
                solutions.clear();
            solutions.insert_or_assign(goal.id(), std::pair{goal, *found});
        }
        return found;
    }
    // A condition that can be met in several ways, which only it connects with each other.
    struct Choice {
        std::vector<std::vector<Part>> ways; // Each with the conditions from `others` that it depends on.
        std::vector<Part> others;
    };
    std::optional<Choice> separableChoice(const std::vector<Part> &group) {
        for (size_t at = group.size(); at-- > 0;) {
            auto alternatives = Alternatives::of(group[at].condition);
            if (alternatives.size() < 2 || alternatives.size() > 256)
                continue;
            Choice choice;
            Groups groups;
            for (size_t i = 0; i < group.size(); ++i)
                if (i != at) {
                    groups.add(identifiers(group[i]));
                    choice.others.push_back(group[i]);
                }
            std::vector<Part> ways;
            for (auto &way : alternatives) {
                ways.push_back({way, tables.footprint(way).unknowns});
                groups.add(identifiers(ways.back()));
            }
            for (auto &members : groups.all()) {
                std::vector<Part> conditions;
                std::optional<Part> any;
                for (auto i : members) {
                    if (i < choice.others.size()) {
                        conditions.push_back(choice.others[i]);
                        continue;
                    }
                    auto &way = ways[i - choice.others.size()];
                    if (!any) {
                        any = way;
                        continue;
                    }
                    any->condition = any->condition || way.condition;
                    any->unknowns.insert(any->unknowns.end(), way.unknowns.begin(), way.unknowns.end());
                }
                if (!any)
                    continue;
                conditions.push_back(*any);
                choice.ways.push_back(std::move(conditions));
            }
            if (choice.ways.size() > 1)
                return choice;
        }
        return {};
    }
    std::optional<Solution> solveChoice(const Choice &choice, unsigned depth) {
        for (auto &way : choice.ways) {
            auto chosen = solve(way, depth);
            if (!chosen)
                continue;
            // The remaining conditions share nothing with this way, so any solution of theirs goes with it.
            auto rest = solve(choice.others, depth);
            if (!rest)
                return {};
            std::unordered_set<unsigned> fixed;
            for (auto &[unknown, value] : *chosen)
                fixed.insert(unknown.id());
            for (auto &entry : *rest)
                if (fixed.insert(entry.first.id()).second)
                    chosen->push_back(entry);
            return chosen;
        }
        return {};
    }
    bool decide(const expr &g, bool model) {
        auto goal = representative(g);
        // After 4 failed proofs within an entry point, fall back to the original solver check for remaining queries.
        if (wideSubtraction && joins && linearAttempts-linear<4 && linearCandidate(goal)) {
            ++linearAttempts;
            std::optional<std::chrono::steady_clock::time_point> dl;
            if (indepTimeoutMs)
                dl = summarizing ? std::min(deadline, summaryDeadline) : deadline;
            bool linearTimedOut = false;
            const auto before = querySpent;
            const bool proved = linearUnsat(goal, dl, &linearTimedOut, allowance(1500000u), &querySpent);
            linearUnits += querySpent - before;
            if (proved) {
                ++linear;
                return false;
            }
            checkDeadline();
            // Running out of the time for summaries ends the attempt, not the verification of the entry.
            if (linearTimedOut && summarizing)
                throw std::domain_error("induction budget");
            if (linearTimedOut)
                throw Timeout();
        }
        bool hasNonlinear = false;
        if (uremRelaxedUnsat(goal, hasNonlinear))
            return false;
        z3::expr_vector assumptions(ctx);
        assumptions.push_back(goal);
        // Assumptions keep what earlier checks learned but bypass the bit-vector tactics. Whether that solves a
        // multiplication quickly depends on incidental term order, so the attempt is limited like the fast one.
        auto &attempt = hasNonlinear ? solver : fastSolver;
        const auto units = grant(attempt, hasNonlinear ? nonlinearUnits : fastUnits);
        auto result = attempt.check(assumptions);
        if (result == z3::unknown) {
            checkTimeout(attempt);
            querySpent += units;
            z3::solver oneshot(ctx);
            oneshot.add(goal);
            result = boundedCheck(oneshot);
            if (result == z3::sat && model)
                lastModel = oneshot.get_model();
            return result == z3::sat;
        }
        if (result == z3::sat && model)
            lastModel = attempt.get_model();
        return result == z3::sat;
    }
    void check(const expr &condition, const string &why) {
        if (sampling || condition.simplify().is_true())
            return;
        auto goal = s.guard && !condition;
        std::optional<z3::model> candidate;
        if (!s.mem.hasIntBase() && (exits + returns + joins >= 8 || inputs.size() <= 4) && why == "assertion")
            candidate = endpointModel(tables.expand(goal),inputs);
        if (!candidate && !possible(goal, true))
            return;
        auto model = candidate ? *candidate : *lastModel;
        std::ostringstream out;
        out << why << "\n";
        if (ordinal)
            out << "  iteration = " << model.eval(*ordinal,true) << "\n";
        if (current) {
            if (auto *loc = sourceLocation(*current, s.frames.empty() ? nullptr : frame().origin))
                out << loc->getFilename().str() << ":" << loc->getLine() << ":" << loc->getColumn() << "\n";
        }
        if (!s.threads.trace.empty()) {
            out << "  schedule: 0";
            for (auto id : s.threads.trace)
                out << " " << id;
            out << "\n";
        }
        for (auto &f : s.frames)
            out << "  in " << f.function->getName().str() << "\n";
        for (auto &[name, x] : inputs)
            out << "  " << name << " = " << model.eval(x, true) << "\n";
        throw Failure{out.str()};
    }
    void limit(const expr &condition, const string &why) { need(!possible(s.guard && !condition), why); }
    expr address(const GEPOperator &gep) {
        auto p = eval(gep.getPointerOperand());
        auto *ty = gep.getSourceElementType();
        bool flexible = false;
        // Indexing an extern array can retain a zero-length declared type even after linking.
        if (auto *decl = dyn_cast<ArrayType>(ty); decl && !decl->getNumElements()) {
            auto *base = gep.getPointerOperand();
            if (auto *call = dyn_cast<IntrinsicInst>(base);
                call && call->getIntrinsicID()==Intrinsic::threadlocal_address)
                base = call->getArgOperand(0);
            auto *global = dyn_cast<GlobalVariable>(base);
            auto *array = global ? dyn_cast<ArrayType>(global->getValueType()) : nullptr;
            auto *index = gep.getNumIndices() ? dyn_cast<ConstantInt>(gep.getOperand(1)) : nullptr;
            if (array && !global->isDeclaration() && array->getNumElements() &&
                array->getElementType()==decl->getElementType() && index && index->isZero())
                ty = array;
            // When Clang splits member selection and indexing into separate GEPs, the prior GEP already set the bound.
            else if (auto *member = dyn_cast<GEPOperator>(gep.getPointerOperand()))
                flexible = member->getResultElementType() == decl && member->getNumIndices() >= 2 &&
                           index && index->isZero();
        }
        auto move = [&](const expr &amount) {
            p = s.mem.advance(p, amount, [&](auto pred, auto why) { check(pred, why); });
        };
        // Struct members and multi-dimensional array rows cannot access up to the parent's end.
        auto narrow = [&](uint64_t length) {
            need(length <= UINT32_MAX, "subobject size");
            check(s.mem.valid(p, length, 1, false), "subobject outside parent");
            auto begin = p.extract(31, 0);
            p = z3::concat(begin + bv(length, 32), z3::concat(begin, p.extract(63, 0))).simplify();
        };
        bool first = true;
        for (auto &idx : gep.indices()) {
            auto i = eval(idx);
            need(width(i) <= 64, "wide pointer index");
            if (!first) {
                if (auto *st = dyn_cast<StructType>(ty)) {
                    auto field = concrete(i);
                    need(field < st->getNumElements(), "struct index");
                    auto memberOff = layout.getStructLayout(st)->getElementOffset(field);
                    move(bv(memberOff, 128));
                    ty = st->getElementType(field);
                    auto *array = dyn_cast<ArrayType>(ty);
                    flexible = array && !array->getNumElements();
                    if (flexible) {
                        need(field > 0 && field+1 == st->getNumElements(), "non-final zero length array");
                        auto stride = sizeOf(array->getElementType());
                        need(stride <= UINT32_MAX, "large flexible array element");
                        p = Memory::tail(p,stride);
                    } else {
                        auto memberSize = sizeOf(ty);
                        need(memberSize > 0, "empty member");
                        // C11 6.7.2.1p15 permits converting a pointer to a struct's initial member back to the struct.
                        if (strictSubobjectBounds || field != 0 || memberOff != 0) {
                            narrow(memberSize);
                        } else {
                            need(memberSize <= UINT32_MAX, "subobject size");
                            check(s.mem.valid(p, memberSize, 1, false), "subobject outside parent");
                        }
                    }
                    continue;
                }
                auto *array = dyn_cast<ArrayType>(ty);
                need(array && (array->getNumElements() || flexible), "non-array subscript");
                if (!flexible)
                    narrow(sizeOf(ty));
                flexible = false;
                ty = array->getElementType();
            }
            first = false;
            need(sizeOf(ty) <= UINT32_MAX, "large pointer stride");
            move(resize(i, 128, true) * bv(sizeOf(ty), 128));
        }
        return p;
    }
    static bool pointerDifference(const Value *v) {
        auto *sub = dyn_cast<BinaryOperator>(v);
        return sub && sub->getOpcode() == Instruction::Sub && sub->getType()->isIntegerTy(64) &&
               isa<PtrToIntOperator>(sub->getOperand(0)) && isa<PtrToIntOperator>(sub->getOperand(1));
    }
    // Rewrite `value == wanted` over a choice between constants into the condition that selects a matching one, so that a
    // null check leaves the allocation flag itself on the path. Not every Z3 version simplifies this far.
    static std::optional<expr> selects(const expr &value, const expr &wanted, unsigned depth = 8) {
        if (value.is_numeral())
            return value.ctx().bool_val(z3::eq(value,wanted));
        if (!value.is_ite() || !depth)
            return std::nullopt;
        auto yes = selects(value.arg(1),wanted,depth-1);
        auto no = yes ? selects(value.arg(2),wanted,depth-1) : std::nullopt;
        if (!no)
            return std::nullopt;
        auto cond = value.arg(0);
        return ((cond && *yes) || (!cond && *no)).simplify();
    }
    static expr sameAddress(const expr &a, const expr &b) {
        auto x = a.extract(63,0).simplify(), y = b.extract(63,0).simplify();
        if (x.is_numeral())
            std::swap(x,y);
        auto known = y.is_numeral() ? selects(x,y) : std::nullopt;
        return known ? *known : x==y;
    }
    // Simplify a pointer on read with facts the current path already decided; do not carry them past joins.
    // Allocation results depend on one-bit success flags, whose tests differ in shape between Z3 versions.
    expr decided(const expr &value) {
        bool conjunction = s.guard.is_and();
        unsigned count = conjunction ? s.guard.num_args() : 1;
        z3::expr_vector from(ctx), to(ctx);
        for (unsigned i=0; i<count && i<64; ++i) {
            auto fact = conjunction ? s.guard.arg(count-1-i) : s.guard;
            if (value.is_ite()) {
                auto cond = value.arg(0);
                if (z3::eq(fact,cond))
                    return value.arg(1);
                if ((fact.is_not() && z3::eq(fact.arg(0),cond)) ||
                    (cond.is_not() && z3::eq(cond.arg(0),fact)))
                    return value.arg(2);
            }
            bool negated = fact.is_not();
            auto equality = negated ? fact.arg(0) : fact;
            if (!equality.is_eq() || !equality.arg(0).is_bv() || width(equality.arg(0)) != 1)
                continue;
            auto flag = equality.arg(0), known = equality.arg(1);
            if (flag.is_numeral())
                std::swap(flag,known);
            uint64_t n;
            if (!flag.is_const() || flag.is_numeral() || !known.is_numeral_u64(n))
                continue;
            from.push_back(flag);
            to.push_back(bv(negated ? !n : n,1));
        }
        if (from.empty())
            return value;
        auto changed = expr(value).substitute(from,to);
        return z3::eq(changed,value) ? value : changed.simplify();
    }
    // Return the only value the expression can have on this path, if it is unique.
    std::optional<expr> settled(const expr &x) {
        auto value = x.simplify();
        if (value.is_numeral())
            return value;
        if (!possible(s.guard,true))
            throw Infeasible{};
        // The path condition need not mention every table lookup in the value, so the model may not either.
        auto candidate = lastModel->eval(tables.expand(value),true).simplify();
        if (!candidate.is_numeral() || possible(s.guard && value!=candidate))
            return std::nullopt;
        return candidate;
    }
    expr eval(const Value *v) {
        if (auto *i = dyn_cast<ConstantInt>(v)) {
            SmallString<48> digits;
            i->getValue().toStringUnsigned(digits);
            return ctx.bv_val(digits.c_str(), bits(i->getType()));
        }
        if (auto *f = dyn_cast<ConstantFP>(v)) {
            auto raw = f->getValueAPF().bitcastToAPInt();
            auto w = bits(f->getType());
            return bv(raw.getZExtValue(), w);
        }
        if (isa<ConstantPointerNull>(v))
            return bv(0, 128);
        if (isa<ConstantAggregateZero>(v))
            return bv(0, bits(v->getType()));
        if (isa<UndefValue>(v))
            return fresh("undef", bits(v->getType()));
        if (auto *ca = dyn_cast<ConstantAggregate>(v)) {
            auto n = ca->getNumOperands();
            need(n > 0, "empty constant aggregate");
            expr acc = eval(ca->getOperand(0));
            for (unsigned i = 1; i < n; ++i)
                acc = z3::concat(eval(ca->getOperand(i)), acc);
            return acc.simplify();
        }
        if (auto *cds = dyn_cast<ConstantDataSequential>(v)) {
            auto n = cds->getNumElements();
            need(n > 0, "empty constant data");
            expr acc = eval(cds->getElementAsConstant(0));
            for (unsigned i = 1; i < n; ++i)
                acc = z3::concat(eval(cds->getElementAsConstant(i)), acc);
            return acc.simplify();
        }
        if (auto *f = dyn_cast<Function>(v)) {
            need(code.count(f), "unknown function address");
            return code.at(f);
        }
        if (auto *g = dyn_cast<GlobalVariable>(v)) {
            if (g->isThreadLocal()) {
                need(tlsSlots.count(g) && !s.frames.empty(), "unresolved thread-local");
                return s.threads.workers.at(s.threads.active).tls.at(tlsSlots.at(g));
            }
            if (!globals.count(g))
                throw std::domain_error("unresolved global: " + g->getName().str() +
                                        " (declared but not defined; add its source with --unit FILE.c)");
            return globals.at(g);
        }
        if (auto *c = dyn_cast<ConstantExpr>(v)) {
            if (auto *gep = dyn_cast<GEPOperator>(c))
                return address(*gep);
            if (c->getOpcode() == Instruction::PtrToInt)
                return resize(s.mem.ptrToInt(eval(c->getOperand(0)),
                              [&](auto cond, auto why) { limit(cond, why); }), bits(c->getType()));
            if (c->getOpcode() == Instruction::IntToPtr)
                return s.mem.intToPtr(eval(c->getOperand(0)),
                                      [&](auto cond, auto why) { limit(cond, why); });
            throw std::domain_error("unsupported constant expression");
        }
        need(!s.frames.empty() && frame().values.count(v), "unsupported value: " + v->getName().str());
        if (frame().undefValues.count(v))
            return fresh("undef", bits(v->getType()));
        auto value = frame().values.at(v);
        if (v->getType()->isPointerTy() && !value.is_numeral())
            return decided(value);
        return value;
    }
    void initialize(const expr &p, const Constant *v) {
        auto *t = v->getType();
        if (isa<UndefValue>(v))
            return;
        if (t->isIntegerTy() || t->isFloatingPointTy() || t->isPointerTy()) {
            s.mem.write(p, eval(v), t->isPointerTy());
            return;
        }
        if (auto *st = dyn_cast<StructType>(t)) {
            auto *desc = layout.getStructLayout(st);
            for (unsigned i = 0; i < st->getNumElements(); ++i) {
                auto *element = v->getAggregateElement(i);
                need(element, "struct initializer");
                initialize((p + bv(desc->getElementOffset(i), 128)).simplify(), element);
            }
        } else if (auto *a = dyn_cast<ArrayType>(t)) {
            need(a->getNumElements() <= 65536, "initializer budget");
            for (unsigned i = 0; i < a->getNumElements(); ++i) {
                auto *element = v->getAggregateElement(i);
                need(element, "array initializer");
                initialize((p + bv(i * sizeOf(a->getElementType()), 128)).simplify(), element);
            }
        } else
            throw std::domain_error("global type");
    }
    expr allocateGlobal(const GlobalVariable &g) {
        auto n = sizeOf(g.getValueType());
        need(n <= UINT32_MAX, "large global");
        return s.mem.allocate(bv(n), Storage::Global, g.getAlign().valueOrOne().value(),
                              g.getInitializer()->isNullValue());
    }
    void initializeGlobal(const GlobalVariable &g, const expr &p) {
        if (!g.getInitializer()->isNullValue())
            initialize(p, g.getInitializer());
        if (g.isConstant())
            s.mem.sealConstant(p);
    }
    void startTls(unsigned id) {
        auto &slots = s.threads.workers[id].tls;
        slots.reserve(tlsVariables.size());
        for (auto *g : tlsVariables) {
            slots.push_back(allocateGlobal(*g));
            initializeGlobal(*g, slots.back());
        }
    }
    void finishWorker(const expr &result) {
        auto &w = s.threads.workers[s.threads.active];
        for (auto &p : w.tls)
            s.mem.release(p);
        w.tls.clear();
        w.result = result;
    }
    void loadGlobals(Module &m) {
        need(!m.getGlobalVariable("llvm.global_ctors") && !m.getGlobalVariable("llvm.global_dtors"),
             "global constructors or destructors");
        for (auto &g : m.globals()) {
            if (!g.hasInitializer())
                continue;
            need(g.getAddressSpace() == 0, "global storage");
            if (g.isThreadLocal()) {
                visibility.inspectTls(g);
                tlsSlots.emplace(&g, tlsVariables.size());
                tlsVariables.push_back(&g);
            } else
                globals.emplace(&g, allocateGlobal(g));
        }
        for (auto &[g, p] : globals)
            initializeGlobal(*g, p);
        startTls(0);
    }
    expr integerCompare(CmpInst::Predicate pred, const expr &a, const expr &b) {
        if (width(a) > 64 || (a.is_numeral() && b.is_numeral()))
            return compare(pred,a,b);
        Intervals intervals;
        intervals.names = tables.known();
        bool sign = CmpInst::isSigned(pred);
        auto left = intervals.bounds(a,sign);
        auto right = intervals.bounds(b,sign);
        if (!left || !right)
            return compare(pred,a,b);
        auto l = *left, r = *right;
        bool result;
        if (pred == CmpInst::ICMP_EQ || pred == CmpInst::ICMP_NE) {
            bool disjoint = l.hi < r.lo || r.hi < l.lo;
            if (!disjoint && (l.lo != l.hi || r.lo != r.hi))
                return compare(pred,a,b);
            result = disjoint == (pred == CmpInst::ICMP_NE);
        } else {
            if (pred == CmpInst::ICMP_UGT || pred == CmpInst::ICMP_UGE ||
                pred == CmpInst::ICMP_SGT || pred == CmpInst::ICMP_SGE)
                std::swap(l,r);
            auto answer = TmcCore_interval(l.lo,l.hi,r.lo,r.hi,CmpInst::isStrictPredicate(pred));
            if (!answer)
                return compare(pred,a,b);
            result = answer == 1;
        }
        ++ranges;
        return bv(result,1);
    }
    void bind(const Value *v, const expr &e) {
        auto value = e.simplify();
        if (!s.fixed.empty() && !value.is_numeral()) {
            z3::expr_vector from(ctx), to(ctx);
            for (auto &[x, constant] : s.fixed) {
                from.push_back(x);
                to.push_back(constant);
            }
            value = value.substitute(from, to).simplify();
        }
        frame().values.insert_or_assign(v, value);
    }
    void propagate(const Value *condition) {
        auto *cmp = dyn_cast<FCmpInst>(condition);
        if (!cmp || cmp->getPredicate() != CmpInst::FCMP_OEQ)
            return;
        auto x = eval(cmp->getOperand(0)), value = eval(cmp->getOperand(1));
        if (x.is_numeral())
            std::swap(x, value);
        if (!value.is_numeral() || x.is_numeral())
            return;
        // Floating-point numeric equality conflates signed zeros; check bit-pattern uniqueness separately.
        if (!possible(s.guard && x != value)) {
            s.fixed.emplace_back(x, value);
            ++fixedCount;
        }
    }
    void push(Function *f, const CallInst *call, const std::vector<expr> &args,
              const std::vector<std::map<unsigned, expr>> &argPtrs = {}) {
        need(!f->isDeclaration() &&
             (f->isVarArg() ? args.size() >= f->arg_size() : args.size() == f->arg_size()),
             "call signature");
        unsigned depth = 0;
        for (auto &fr : s.frames)
            if (fr.function == f)
                ++depth;
        if (depth > 0)
            usedBoundedUnwind = true;
        check(ctx.bool_val(depth < bound), "recursion bound");
        if (!loops.count(f)) {
            // Reject async labels lowered to ordinary basic blocks instead of letting sequential execution pass them.
            for (auto &block : *f)
                need(!block.getName().starts_with("__CPROVER_ASYNC_"), "asynchronous label");
            DominatorTree tree(*f);
            loops.emplace(f, std::make_unique<LoopInfo>(tree));
        }
        s.frames.emplace_back(f, call);
        frame().invocation = ++calls;
        frame().syncAtEntry = s.syncEpoch;
        for (auto &arg : f->args()) {
            auto idx = arg.getArgNo();
            auto &x = args.at(idx);
            need(width(x) == bits(arg.getType()), "unsupported argument layout");
            bool byval = arg.hasByValAttr();
            bool sret = arg.hasStructRetAttr();
            bool callByval = call && call->getAttributes().hasParamAttr(idx, Attribute::ByVal);
            bool callSret = call && call->getAttributes().hasParamAttr(idx, Attribute::StructRet);
            Type *ty = byval ? arg.getParamByValType() : (sret ? arg.getParamStructRetType() : nullptr);
            uint64_t sz = (ty && ty->isSized()) ? sizeOf(ty) : 0;
            Type *callTy = !call ? nullptr :
                           (callByval ? call->getAttributes().getParamByValType(idx)
                                      : (callSret ? call->getAttributes().getParamStructRetType(idx) : nullptr));
            uint64_t callSz = (callTy && callTy->isSized()) ? sizeOf(callTy) : 0;
            uint32_t layoutKind = TmcCore_argLayout(byval, sret, call != nullptr, callByval, callSret, sz, callSz);
            need(layoutKind < 3, "incompatible argument layout");
            if (layoutKind == 1) {
                unsigned calleeAlign = arg.getParamAlign().valueOrOne().value();
                unsigned callAlign = call ? call->getParamAlign(idx).valueOrOne().value() : 1;
                unsigned align = std::max<unsigned>({1u, calleeAlign, callAlign});
                check(s.mem.valid(x, sz, align, false), "invalid byval read");
                access(x, bv(sz, 64), true, false, false);
                auto copy = s.mem.allocate(bv(sz, 64), Storage::Stack, align);
                frame().locals.push_back(copy);
                checkReadable(x);
                s.mem.transfer(copy, x, bv(sz, 64), false);
                bind(&arg, copy);
            } else if (layoutKind == 2) {
                unsigned calleeAlign = arg.getParamAlign().valueOrOne().value();
                unsigned callAlign = call ? call->getParamAlign(idx).valueOrOne().value() : 1;
                unsigned align = std::max<unsigned>({1u, calleeAlign, callAlign});
                check(s.mem.valid(x, sz, align, true), "invalid sret write");
                bind(&arg, x);
            } else {
                bind(&arg, x);
                if (idx < argPtrs.size() && !argPtrs[idx].empty())
                    frame().aggPtrs.insert_or_assign(&arg, argPtrs[idx]);
            }
        }
        if (f->isVarArg() && call) {
            size_t fixedCount = f->arg_size();
            size_t extra = args.size() - fixedCount;
            uint64_t totalBytes = 0;
            std::vector<uint64_t> argBytes(extra, 8);
            for (size_t k = 0; k < extra; ++k) {
                unsigned ai = unsigned(fixedCount + k);
                auto *argTy = call->getArgOperand(ai)->getType();
                if (call->getAttributes().hasParamAttr(ai, Attribute::ByVal)) {
                    auto *bt = call->getParamByValType(ai);
                    need(bt && bt->isSized(), "vararg byval type");
                    argBytes[k] = ((sizeOf(bt) + 7) / 8) * 8;
                } else if (argTy->isAggregateType()) {
                    argBytes[k] = ((sizeOf(argTy) + 7) / 8) * 8;
                }
                totalBytes += argBytes[k];
            }
            auto base = s.mem.allocate(bv(totalBytes, 64), Storage::Stack, 8);
            frame().locals.push_back(base);
            uint64_t regionId = concrete(base.extract(63, 32));
            auto &types = s.varargTypes[regionId];
            types.clear();
            uint64_t curOff = 0;
            for (size_t k = 0; k < extra; ++k) {
                unsigned ai = unsigned(fixedCount + k);
                auto *argTy = call->getArgOperand(ai)->getType();
                auto slot = z3::concat(base.extract(127, 32), bv(curOff, 32)).simplify();
                if (call->getAttributes().hasParamAttr(ai, Attribute::ByVal)) {
                    auto sz = sizeOf(call->getParamByValType(ai));
                    check(s.mem.valid(args[ai], sz, 1, false), "invalid vararg byval");
                    s.mem.transfer(slot, args[ai], bv(sz, 64), false);
                } else if (argTy->isAggregateType()) {
                    auto padded = resize(args[ai], unsigned(argBytes[k] * 8));
                    for (uint64_t sOff = 0; sOff < argBytes[k]; sOff += 8) {
                        auto chunkSlot = z3::concat(base.extract(127, 32), bv(curOff + sOff, 32)).simplify();
                        bool wrotePtr = false;
                        if (ai < argPtrs.size()) {
                            if (auto pit = argPtrs[ai].find(unsigned(sOff * 8)); pit != argPtrs[ai].end()) {
                                s.mem.write(chunkSlot, pit->second, true);
                                wrotePtr = true;
                            }
                        }
                        if (!wrotePtr)
                            s.mem.write(chunkSlot, padded.extract(unsigned(sOff * 8 + 63), unsigned(sOff * 8)), false);
                    }
                } else {
                    need((argTy->isIntegerTy() || argTy->isFloatingPointTy() || argTy->isPointerTy()) &&
                             (!vaList.aggregate || argTy->isPointerTy() || bits(argTy) <= 64),
                         "unsupported vararg type");
                    bool isPtr = argTy->isPointerTy();
                    s.mem.write(slot, isPtr ? args[ai] : resize(args[ai], 64), isPtr);
                }
                curOff += argBytes[k];
                // The first register of a pair already described the second one.
                if (types.size() * 8 < curOff)
                    for (auto &each : varargs::classify(*call, ai, layout))
                        types.push_back(each);
            }
            frame().varargs = base;
        }
    }
    // Count loop iterations when control reaches a header.
    void countIteration(const BasicBlock *dest, const BasicBlock *from) {
        auto &f = frame();
        auto *loop = loops.at(f.function)->getLoopFor(dest);
        if (loop && loop->getHeader() == dest) {
            auto &count = f.iterations[dest];
            if (!loop->contains(from))
                count = 0;
            else {
                usedBoundedUnwind = true;
                bool more = ++count < bound;
                // A loop that was only unwound for lack of induction budget says nothing about the program.
                if (!more && unsummarized.count(dest))
                    need(!possible(s.guard), "induction budget; raise TMC_INDUCT_RLIMIT or --unwind");
                check(ctx.bool_val(more), "unwinding assertion");
            }
        }
    }
    // All PHIs in the same block read their incoming values simultaneously before updating.
    void enter(const BasicBlock *dest, const BasicBlock *from) {
        auto &f = frame();
        countIteration(dest, from);
        std::map<const Value *, expr> incoming;
        std::map<const Value *, std::map<unsigned, expr>> incomingPtrs;
        for (auto &phi : dest->phis()) {
            auto *inVal = phi.getIncomingValueForBlock(from);
            incoming.emplace(&phi, eval(inVal));
            if (auto it = f.aggPtrs.find(inVal); it != f.aggPtrs.end())
                incomingPtrs.emplace(&phi, it->second);
        }
        for (auto &[v, x] : incoming) {
            bind(v, x);
            if (auto it = incomingPtrs.find(v); it != incomingPtrs.end())
                f.aggPtrs.insert_or_assign(v, std::move(it->second));
            else
                f.aggPtrs.erase(v);
        }
        f.pc = &*dest->getFirstNonPHIIt();
        f.origin = from;
    }
    // When both straight-line arms reach a common join block, check safety separately before merging.
    // Exclude calls, lifetime changes, and loop entries/exits from this fast path.
    bool join(const BranchInst &branch, const expr &cond) {
        if (!s.jumpBufs.empty() || !s.freshRegions.empty())
            return false;
        auto *from = branch.getParent();
        auto *left = branch.getSuccessor(0), *right = branch.getSuccessor(1);
        auto *li = loops.at(frame().function).get();
        auto *loop = li->getLoopFor(from);
        auto compatible = [&](const BasicBlock *block) {
            return block != from && li->getLoopFor(block) == loop && !li->isLoopHeader(block);
        };
        if (left == right || !compatible(left) || !compatible(right))
            return false;
        auto target = [&](const BasicBlock *arm) -> const BasicBlock * {
            auto *br = dyn_cast<BranchInst>(arm->getTerminator());
            if (!br || !br->isUnconditional())
                return nullptr;
            for (auto &inst : *arm)
                // Under concurrency, joined arms must contain neither shared events nor memory writes.
                if (isa<CallBase, AllocaInst>(inst) ||
                    (s.threads.workers.size()>1 && (visibility.sharedEvent(&inst) || inst.mayWriteToMemory())))
                    return nullptr;
            return br->getSuccessor(0);
        };
        auto *a = target(left), *b = target(right);
        auto *end = a == right ? right : b == left ? left : a == b ? a : nullptr;
        if (!end || !compatible(end) || castsOnDeadEdge({{cond, left}, {!cond, right}}, end))
            return false;
        // Do not symbolize results that later require concrete values, such as synchronization object addresses.
        if (s.threads.workers.size()>1) {
            for (auto &phi : end->phis()) {
                const Value *result = &phi;
                while (result->hasOneUse() && isa<CastInst>(*result->user_begin()))
                    result = *result->user_begin();
                if (!result->hasOneUse())
                    return false;
                auto *call = dyn_cast<CallInst>(*result->user_begin());
                if (!call || !call->getCalledFunction() ||
                    call->getCalledFunction()->getName()!="__CPROVER_assert" ||
                    call->arg_empty() || call->getArgOperand(0)!=result)
                    return false;
            }
        }
        auto guard = s.guard;
        auto arm = [&](const BasicBlock *start, const expr &when) {
            s.guard = (guard && when).simplify();
            enter(start, from);
            if (start != end) {
                while (frame().pc->getParent() == start) {
                    need(execute(), "unexpected return during join");
                }
            }
            need(frame().pc->getParent() == end, "invalid branch join");
        };
        // Even if an arm is unreachable, checks carry the path guard and will not report spurious counterexamples.
        auto before = s;
        auto orig = before;
        arm(left, cond);
        auto yes = std::move(s);
        s = std::move(before);
        arm(right, !cond);
        auto mergePhiPtrs = [&](const expr &c, Frame &dst, const Frame &src, const PHINode *phi) {
            auto itD = dst.aggPtrs.find(phi);
            auto itS = src.aggPtrs.find(phi);
            if (itD == dst.aggPtrs.end() && itS == src.aggPtrs.end())
                return true;
            if (itD == dst.aggPtrs.end() || itS == src.aggPtrs.end() ||
                itD->second.size() != itS->second.size())
                return false;
            for (auto &[off, pd] : itD->second) {
                auto ps = itS->second.find(off);
                if (ps == itS->second.end())
                    return false;
                pd = z3::ite(c, ps->second, pd).simplify();
            }
            return true;
        };
        for (auto &phi : end->phis()) {
            if (!mergePhiPtrs(cond, frame(), yes.frames.back(), &phi)) {
                s = std::move(orig);
                return false;
            }
        }
        s.guard = guard;
        s.mem.merge(cond, yes.mem);
        for (auto &phi : end->phis()) {
            auto &no = frame().values.at(&phi);
            no = z3::ite(cond, yes.frames.back().values.at(&phi), no).simplify();
        }
        ++joins;
        return true;
    }
    using Edges = std::vector<std::pair<expr, const BasicBlock *>>;

    // When the only alternate exit is a UBSan trap, verify the continuation guard and follow the normal edge.
    static const CallInst *trap(const BasicBlock *block) {
        if (block->size()!=2 || !isa<UnreachableInst>(block->getTerminator()))
            return nullptr;
        auto *call = dyn_cast<CallInst>(&block->front());
        return call && call->getIntrinsicID()==Intrinsic::ubsantrap &&
               isa<ConstantInt>(call->getArgOperand(0)) ? call : nullptr;
    }
    static const BasicBlock *continuation(const BasicBlock *block) {
        auto *br = dyn_cast<BranchInst>(block->getTerminator());
        if (!br)
            return nullptr;
        if (br->isUnconditional() || trap(br->getSuccessor(1)))
            return br->getSuccessor(0);
        return trap(br->getSuccessor(0)) ? br->getSuccessor(1) : nullptr;
    }
    static bool guarded(const BasicBlock *block) {
        auto *br = dyn_cast<BranchInst>(block->getTerminator());
        return br && br->isConditional() && continuation(block);
    }
    // Verify the condition that keeps a guarded block away from its trap and return the block that follows.
    const BasicBlock *passGuard(const BranchInst &branch) {
        auto cond = eval(branch.getCondition())!=0;
        auto *next = continuation(branch.getParent());
        bool positive = next==branch.getSuccessor(0);
        auto *failure = trap(branch.getSuccessor(positive ? 1 : 0));
        need(next && failure,"invalid arm guard");
        auto code = cast<ConstantInt>(failure->getArgOperand(0))->getZExtValue();
        check(positive ? cond : !cond,ubsanReason(code,branch.getParent()));
        return next;
    }
    static bool armCall(const Instruction &i) {
        auto *call = dyn_cast<CallInst>(&i);
        auto *callee = call ? call->getCalledFunction() : nullptr;
        if (!callee)
            return false;
        auto name = callee->getName();
        name.consume_front("\01_");
        return TmcCore_armCall(callee->isDeclaration(),call->hasOperandBundles(),
                               name=="__CPROVER_assert",name=="__CPROVER_assume",
                               isa<WithOverflowInst>(call),call->arg_size());
    }
    static bool checkedArm(const BasicBlock *block) {
        return guarded(block) || llvm::any_of(*block,armCall);
    }
    // Conditional ways out of a loop in the middle of an arm; see ir_region.inc.
    struct Leaving {
        State state;
        const BasicBlock *dest, *from;
    };
    std::vector<Leaving> *leaving = nullptr; // Where the arm being executed puts the paths that leave the loop.
    static bool leavesLoop(const BasicBlock *block, const Loop *loop);
    const BasicBlock *staysInLoop(const BasicBlock *block);
    const BasicBlock *follow(const BasicBlock *block) {
        auto *next = continuation(block);
        return next ? next : staysInLoop(block);
    }
    bool armLeavesLoop(const BasicBlock *arm);
    const BasicBlock *splitLeaving(const BranchInst &branch);
    void commitLeaving(std::vector<Leaving> &paths);
    // Walk merge candidates along the first arm and take the farthest first intersection with the other arms.
    const BasicBlock *commonEnd(const BasicBlock *from,const Edges &edges) {
        auto &info = *loops.at(frame().function);
        auto *loop = info.getLoopFor(from);
        auto action = [&](const BasicBlock *block,bool end,const BasicBlock *next) {
            bool hazard = !end && llvm::any_of(*block, [](const Instruction &i) {
                if (isa<CallBase>(i))
                    return !armCall(i);
                return isa<AllocaInst,FenceInst>(i) || i.isAtomic() || i.isVolatile();
            });
            return TmcCore_arm(info.getLoopFor(block)==loop,info.isLoopHeader(block),
                               block==from,end,next!=nullptr,hazard);
        };
        std::unordered_map<const BasicBlock *,size_t> chain;
        auto *end = edges.front().second;
        for (auto *block = end; block && action(block,true,nullptr)==2;) {
            if (!chain.emplace(block,chain.size()).second)
                return nullptr;
            auto *next = follow(block);
            if (action(block,false,next)!=1)
                break;
            block = next;
        }
        if (chain.empty())
            return nullptr;
        for (size_t i=1; i<edges.size(); ++i) {
            auto *block = edges[i].second;
            for (size_t n=0; ; ++n) {
                auto found = chain.find(block);
                if (found!=chain.end()) {
                    if (found->second>chain.at(end))
                        end = block;
                    break;
                }
                auto *next = follow(block);
                if (n>=frame().function->size() || action(block,false,next)!=1)
                    return nullptr;
                block = next;
            }
        }
        return end;
    }
    // Whether merging `edges` at `end` would run an address cast although no input takes one of them. The record that the
    // cast leaves would then restrict pointers on the edges that are taken; exploring the edges one by one avoids that.
    bool castsOnDeadEdge(const Edges &edges, const BasicBlock *end) {
        bool casts = llvm::any_of(end->phis(), [](const PHINode &phi) { return castsAddress(&phi); });
        bool leaves = false;
        for (auto &[when, start] : edges)
            for (auto *block = start; block != end; block = follow(block)) {
                casts = casts || llvm::any_of(*block, [](const Instruction &inst) { return castsAddress(&inst); });
                leaves = leaves || !continuation(block);
            }
        // What follows a way out of the loop may turn out to be such an edge as well.
        if (casts && leaves)
            return true;
        return casts && llvm::any_of(edges, [&](const auto &edge) { return !possible(s.guard && edge.first); });
    }
    bool joinArms(const BasicBlock *from, const Edges &edges) {
        if (!combineReturns || s.threads.workers.size()!=1 || sampling || writes ||
            !s.jumpBufs.empty() || !s.freshRegions.empty())
            return false;
        auto *end = commonEnd(from,edges);
        if (!end || castsOnDeadEdge(edges,end))
            return false;
        // Leave exits that merely read and return a value to caller-side return combining.
        if (frame().caller && isa<ReturnInst>(end->getTerminator()) &&
            llvm::all_of(*end, [](const Instruction &i) { return isa<PHINode,LoadInst,ReturnInst>(i); }))
            return false;
        // When arms contain assumptions, restrict subsequent checks to the union of inputs reaching the join.
        auto before = s;
        std::optional<State> merged;
        bool filtered = false;
        std::vector<Leaving> left;
        llvm::SaveAndRestore collecting(leaving, &left);
        for (auto &[when,start] : edges) {
            if (merged || filtered)
                s = before;
            auto incoming = (before.guard && when).simplify();
            s.guard = incoming;
            try {
                enter(start,from);
                while (frame().pc->getParent()!=end)
                    need(execute(true),"unexpected return during arm");
            } catch (const Timeout &) {
                throw;
            } catch (const std::domain_error &) {
                // Abort verification if an unsupported instruction may be reachable or unreachability cannot be proved.
                if (possible(s.guard))
                    throw;
                filtered = true;
                continue;
            } catch (const Infeasible &) {
                filtered = true;
                continue;
            }
            filtered |= !z3::eq(incoming,s.guard);
            if (!merged) {
                merged.emplace(std::move(s));
                continue;
            }
            merged->guard = merged->guard || s.guard;
            for (auto &phi : end->phis()) {
                auto itM = merged->frames.back().aggPtrs.find(&phi);
                auto itC = frame().aggPtrs.find(&phi);
                if (itM == merged->frames.back().aggPtrs.end() && itC == frame().aggPtrs.end())
                    continue;
                if (itM == merged->frames.back().aggPtrs.end() || itC == frame().aggPtrs.end() ||
                    itM->second.size() != itC->second.size()) {
                    s = std::move(before);
                    return false;
                }
                for (auto &[off, pm] : itM->second) {
                    auto pcIt = itC->second.find(off);
                    if (pcIt == itC->second.end()) {
                        s = std::move(before);
                        return false;
                    }
                    pm = z3::ite(when, pcIt->second, pm).simplify();
                }
            }
            merged->mem.merge(when,s.mem);
            for (auto &phi : end->phis()) {
                auto &prior = merged->frames.back().values.at(&phi);
                prior = z3::ite(when,frame().values.at(&phi),prior).simplify();
            }
            ++joins;
        }
        // Nothing can turn the merge down any more.
        commitLeaving(left);
        if (!merged)
            throw Infeasible{};
        s = std::move(*merged);
        s.guard = filtered ? s.guard.simplify() : before.guard;
        // Substitutions learned from floating-point equalities apply only within that arm.
        s.fixed = std::move(before.fixed);
        return true;
    }
    // Side-effect-free blocks that decide one compound condition starting at a branch; see ir_region.inc.
    std::map<const BasicBlock *, std::vector<const BasicBlock *>> decisions;
    const std::vector<const BasicBlock *> &decisionBlocks(const BasicBlock *from);
    struct Arrival {
        const BasicBlock *from;
        expr when;
    };
    using Arrivals = std::vector<Arrival>;
    expr anyArrival(const Arrivals &edges);
    void bindArrivals(const BasicBlock *dest, const Arrivals &edges);
    // Share the same exploration order and path budget across branches and indirect calls.
    bool mergeDecisions(const BranchInst &branch, const expr &cond);
    template<class Transition>
    void forkPath(std::optional<State> &first, const expr &condition, Transition transition) {
        auto guard = (s.guard && condition).simplify();
        if (!possible(guard))
            return;
        State before = s;
        s.guard = guard;
        transition();
        if (!first)
            first.emplace(std::move(s));
        else {
            need(pending.size() < maxPaths, "path budget");
            pending.push_back(std::move(s));
        }
        s = std::move(before);
    }
    void resume(std::optional<State> &first) {
        if (!first)
            throw Infeasible{};
        s = std::move(*first);
    }
    bool compatibleMemory(const State &other) const {
        const auto &a = s.mem.regions(), &b = other.mem.regions();
        if (a.size() != b.size())
            return false;
        for (size_t i=0; i<a.size(); ++i)
            if (a[i].storage != b[i].storage || a[i].alignment != b[i].alignment ||
                a[i].readonly != b[i].readonly || !z3::eq(a[i].size,b[i].size) ||
                !z3::eq(a[i].live,b[i].live))
                return false;
        return true;
    }

    // Merge with an earlier DFS exit of the same loop without mixing outer iteration counts.
    void takeEdge(const BasicBlock *dest, const BasicBlock *from) {
        enter(dest, from);
        combineExit(dest, from, dest->getSinglePredecessor()==from);
    }
    // The latest unexplored state that waits at the same place of the same call. Other ways out of the loop may have been
    // found after it, and states are independent of each other, so it need not be the last one.
    size_t waitingExit() {
        for (size_t i=pending.size(); i-- > 0;) {
            const auto &other = pending[i];
            if (other.parked || other.frames.empty() || other.frames.back().invocation!=frame().invocation)
                break;
            if (other.frames.back().pc==frame().pc)
                return i;
        }
        return pending.size();
    }
    // `complete` tells whether every edge into dest was taken together, so that both sides evaluated the same PHIs.
    void combineExit(const BasicBlock *dest, const BasicBlock *from, bool complete) {
        if (!complete || !combineReturns || pending.empty() || s.threads.workers.size()!=1 ||
            !s.jumpBufs.empty() || !s.freshRegions.empty())
            return;
        const size_t at = waitingExit();
        if (at==pending.size())
            return;
        auto &other = pending[at];
        if (!other.jumpBufs.empty() || !other.freshRegions.empty())
            return;
        auto &prior = other.frames.back();
        if (!canCombine(frame().invocation,prior.invocation,other.threads.workers.size(),
                        s.syncEpoch,other.syncEpoch))
            return;
        auto &info = *loops.at(frame().function);
        auto *loop = info.getLoopFor(from);
        // Even when UBSan splits the header and comparison across blocks, count iterations at the header.
        if (!loop || loop->getParentLoop() || !leavesLoop(dest,loop))
            return;
        auto *header = loop->getHeader();
        if (!prior.iterations.count(header) || !frame().iterations.count(header) ||
            !laterExit(prior.iterations.at(header),frame().iterations.at(header),other.parked) ||
            s.syncEpoch!=frame().syncAtEntry ||
            prior.dynamicLocals!=frame().dynamicLocals ||
            !std::equal(prior.locals.begin(),prior.locals.end(),frame().locals.begin(),frame().locals.end(),
                        [](const expr &a,const expr &b) { return z3::eq(a,b); }) ||
            !compatibleMemory(other))
            return;
        // Skip loop-exit merging if aggregate pointer provenance differs between the two sides.
        for (const auto &[v, slots] : frame().aggPtrs) {
            auto it = prior.aggPtrs.find(v);
            if (it == prior.aggPtrs.end() || it->second.size() != slots.size())
                return;
            for (const auto &[off, _] : slots)
                if (!it->second.count(off))
                    return;
        }
        for (const auto &[v, _] : prior.aggPtrs)
            if (!frame().aggPtrs.count(v))
                return;
        for (auto &[v, slots] : frame().aggPtrs) {
            auto &pslots = prior.aggPtrs.at(v);
            for (auto &[off, p] : slots)
                if (!z3::eq(pslots.at(off), p))
                    p = z3::ite(other.guard, pslots.at(off), p).simplify();
        }
        // Exit PHIs were evaluated in enter; instructions defined on only one side do not dominate the exit.
        auto &values = frame().values;
        for (auto it=values.begin(); it!=values.end();) {
            auto found = prior.values.find(it->first);
            if (found==prior.values.end()) {
                it=values.erase(it);
                continue;
            }
            if (!z3::eq(found->second,it->second))
                it->second = z3::ite(other.guard,found->second,it->second);
            ++it;
        }
        s.mem.merge(other.guard,other.mem);
        s.fixed.clear();
        s.guard = (s.guard || other.guard).simplify();
        pending.erase(pending.begin()+static_cast<std::ptrdiff_t>(at));
        ++exits;
    }
    void choose(const std::vector<std::pair<expr, const BasicBlock *>> &edges) {
        auto *from = current->getParent();
        std::optional<State> first;
        for (auto &[condition, target] : edges) {
            auto *dest = target;
            forkPath(first, condition, [&] { takeEdge(dest, from); });
        }
        resume(first);
    }
    void dispatch(const CallInst &call, const std::vector<expr> &args,
                  const std::vector<std::map<unsigned, expr>> &argPtrs = {}) {
        auto p = eval(call.getCalledOperand());
        check(p != 0, "null function pointer");
        auto covered = ctx.bool_val(false);
        std::optional<State> first;
        for (auto *f : targets) {
            auto match = p == code.at(f);
            forkPath(first, match, [&] {
                need(f->getFunctionType() == call.getFunctionType() &&
                         f->getCallingConv() == call.getCallingConv() && !f->isDeclaration(),
                     "incompatible or external callback");
                covered = covered || match;
                push(f, &call, args, argPtrs);
            });
        }
        limit(covered, "unresolved function pointer");
        resume(first);
    }
    // Park one return below unexplored sibling branches of the same call; if the rest are infeasible, normal search resumes it.
    void collect(uint64_t id, uint64_t epoch, const CallInst *dest, bool hasValue) {
        if (!combineReturns || s.threads.workers.size() != 1 || s.syncEpoch != epoch ||
            !s.jumpBufs.empty() || !s.freshRegions.empty())
            return;
        size_t base = pending.size();
        while (base) {
            const auto &next = pending[base-1];
            if (next.parked || next.frames.empty() ||
                !canCombine(id, next.frames.back().invocation, next.threads.workers.size(), epoch, next.syncEpoch))
                break;
            --base;
        }
        if (base && canCombine(id, pending[base-1].parked, pending[base-1].threads.workers.size(),
                               epoch, pending[base-1].syncEpoch)) {
            auto &other = pending[base-1];
            if (!compatibleMemory(other) || !other.jumpBufs.empty() || !other.freshRegions.empty())
                return;
            // Branch guards are mutually exclusive; do not leak path-specific constant substitutions to the caller.
            s.mem.merge(other.guard, other.mem);
            if (hasValue) {
                auto &value = frame().values.at(dest);
                value = z3::ite(other.guard, other.frames.back().values.at(dest), value).simplify();
                auto itA = frame().aggPtrs.find(dest);
                auto itB = other.frames.back().aggPtrs.find(dest);
                if (itA != frame().aggPtrs.end() || itB != other.frames.back().aggPtrs.end()) {
                    if (itA == frame().aggPtrs.end() || itB == other.frames.back().aggPtrs.end() ||
                        itA->second.size() != itB->second.size())
                        return;
                    for (auto &[off, pa] : itA->second) {
                        auto pb = itB->second.find(off);
                        if (pb == itB->second.end())
                            return;
                        pa = z3::ite(other.guard, pb->second, pa).simplify();
                    }
                }
            }
            s.fixed.clear();
            s.guard = (s.guard || other.guard).simplify();
            ++returns;
            if (base == pending.size()) {
                pending.pop_back();
                return;
            }
            s.parked = id;
            other = std::move(s);
        } else {
            if (base == pending.size() || pending.size() >= maxPaths)
                return;
            s.parked = id;
            pending.insert(pending.begin()+base, std::move(s));
        }
        s = std::move(pending.back());
        pending.pop_back();
    }
    bool schedule();
    void acquireAt(const expr &p, uint64_t size);
    unsigned havocSerial = 0;
    void checkAssigns(const expr &p, const expr &len) {
        if (s.assignsScopes.empty())
            return;
        auto n = resize(len, 64);
        auto pId = p.extract(63, 32).simplify();
        auto pOff = resize(p.extract(31, 0), 64);
        for (const auto &scope : s.assignsScopes) {
            auto ok = n == 0;
            s.mem.eachRegion(p, [&](unsigned i, const expr &match) {
                if (i + 1 > scope.baseObject) {
                    ok = ok || match;
                    return;
                }
                for (const auto &[ap, an] : scope.allowed) {
                    auto aId = ap.extract(63, 32).simplify();
                    auto aOff = resize(ap.extract(31, 0), 64);
                    ok = ok || (match && pId == aId && z3::uge(pOff, aOff) &&
                                z3::ule(pOff + n, aOff + an));
                }
            });
            check(ok.simplify(), "assigns clause violation");
        }
    }
    void access(const expr &p, const expr &size, bool read, bool write, bool atomic,
                bool doAcquire = true, bool doRelease = true, const Clock *releaseClock = nullptr);
    void access(const expr &p, uint64_t n, bool read, bool write, bool atomic,
                bool doAcquire = true, bool doRelease = true, const Clock *releaseClock = nullptr) {
        if (s.threads.workers.size() > 1 && n)
            access(p, bv(n), read, write, atomic, doAcquire, doRelease, releaseClock);
    }
    void pthreadCall(const CallInst &, StringRef, const std::vector<expr> &);
    void limitTimedWakeup(const CallInst &);
    size_t maxSteps = envLimit("TMC_MAX_STEPS", 250000);
    size_t maxPaths = envLimit("TMC_MAX_PATHS", 2048);
    unsigned indepTimeoutMs = envTimeoutMs("TMC_INDEP_TIMEOUT_MS");
    bool strictSubobjectBounds = strictSubobjectBoundsEnabled();
    std::chrono::steady_clock::time_point deadline{};
    void checkDeadline() const {
        if (indepTimeoutMs && std::chrono::steady_clock::now() >= deadline)
            throw Timeout();
    }
    void checkSummaryDeadline() const {
        if (summarizing && indepTimeoutMs && std::chrono::steady_clock::now() >= summaryDeadline)
            throw std::domain_error("induction budget");
    }
    void checkTimeout(const z3::solver &sol) const {
        checkDeadline();
        checkSummaryDeadline();
        if (indepTimeoutMs && sol.reason_unknown().find("timeout") != string::npos)
            throw Timeout();
    }
    unsigned remainingTimeoutMs() const {
        if (!indepTimeoutMs)
            return 0;
        auto now = std::chrono::steady_clock::now();
        if (now >= deadline)
            throw Timeout();
        auto until = summarizing ? std::min(deadline, std::max(now, summaryDeadline)) : deadline;
        auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(until - now).count();
        return rem > 0 ? static_cast<unsigned>(rem) : 1u;
    }
    void applyTimeout(z3::solver &sol) const {
        if (unsigned rem = remainingTimeoutMs())
            sol.set("timeout", rem);
    }
    void consumeStep() {
        need(++steps <= maxSteps, "instruction budget");
        if (summarizing)
            need(summarySteps + (steps - summaryStepStart) <= summaryStepCap(), "induction budget");
        if ((steps & 63) == 0) {
            checkDeadline();
            checkSummaryDeadline();
        }
    }
    expr scan(const CallInst &, StringRef, const std::vector<expr> &);
    bool stdlibCall(const CallInst &, StringRef, const std::vector<expr> &);
    bool ctypeCall(const CallInst &, StringRef, const std::vector<expr> &);
    void external(const CallInst &call, const Function &f, const std::vector<expr> &args);
    bool execute(bool inArm = false);

  public:
    Machine(const DataLayout &dl, unsigned b, bool verbose, bool induction)
        : layout(dl), bound(b), stats(verbose), induct(induction) {
        if (indepTimeoutMs)
            deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds(indepTimeoutMs);
    }
    void run(Module &m, Function *entry) {
        need(layout.isLittleEndian() && layout.getPointerSizeInBits() == 64, "target layout");
        // Assign functions high-bit IDs disjoint from data region IDs.
        for (auto &f : m)
            if (f.hasAddressTaken()) {
                targets.push_back(&f);
                code.emplace(&f, bv((uint64_t(1) << 63) | targets.size(), 128));
            }
        // Identifying synchronization objects and static initializers requires concrete pre-merge values.
        for (auto &f : m) {
            auto name = f.getName();
            name.consume_front("\01_");
            if (name.starts_with("pthread_"))
                combineReturns = false;
        }
        pointerHandles = m.getTargetTriple().isOSDarwin();
        vaList = vaListAbi(m.getTargetTriple());
        loadGlobals(m);
        std::vector<expr> arguments;
        auto hasPointer = [](auto &self, Type *t) -> bool {
            if (t->isPointerTy())
                return true;
            if (auto *st = dyn_cast<StructType>(t)) {
                for (unsigned i = 0; i < st->getNumElements(); ++i)
                    if (self(self, st->getElementType(i)))
                        return true;
            } else if (auto *arr = dyn_cast<ArrayType>(t)) {
                return self(self, arr->getElementType());
            }
            return false;
        };
        for (auto &a : entry->args()) {
            if (a.hasByValAttr()) {
                auto *ty = a.getParamByValType();
                need(ty && ty->isSized() && !hasPointer(hasPointer, ty), "unsupported byval entry argument");
                auto sz = sizeOf(ty);
                need(sz > 0 && sz <= UINT32_MAX, "invalid byval entry size");
                unsigned align = std::max<unsigned>(1, a.getParamAlign().valueOrOne().value());
                arguments.push_back(s.mem.allocate(bv(sz, 64), Storage::Stack, align));
            } else if (a.getType()->isIntegerTy() || a.getType()->isFloatingPointTy() ||
                       (a.getType()->isAggregateType() && !hasPointer(hasPointer, a.getType()))) {
                arguments.push_back(fresh(a.getName().str(), bits(a.getType())));
            } else {
                throw std::domain_error("pointer or aggregate entry argument");
            }
        }
        push(entry, nullptr, arguments);
        for (;;) {
            ++paths;
            // An abandoned path never reached its end, so it says nothing about vacuity.
            bool completed = true;
            try {
                for (;;) {
                    if (s.reschedule) {
                        s.reschedule = false;
                        if (!(completed = schedule()))
                            break;
                    }
                    auto *pc = frame().pc;
                    bool running = execute();
                    if (!running)
                        check(ctx.bool_val(s.threads.atomicOwner!=s.threads.active),"unclosed atomic section");
                    if (s.exited)
                        break;
                    if (!running && s.threads.active == 0) {
                        for (size_t i=1; i<s.threads.workers.size(); ++i)
                            need(s.threads.workers[i].result.has_value(),"entry returned with live threads");
                        break;
                    }
                    if (!running || !s.threads.ready(s.threads.active) ||
                        (s.threads.workers.size()>1 && visibility.sharedEvent(pc)))
                        if (!(completed = schedule()))
                            break;
                }
                if (completed) {
                    ++completedPaths;
                    deferredAssertGuards.clear();
                }
            } catch (const Infeasible &) {
            }
            if (pending.empty())
                break;
            s = std::move(pending.back());
            pending.pop_back();
            s.parked = 0;
        }
        if (completedPaths == 0 && feasibleChecks == 0) {
            for (const auto &g : deferredAssertGuards) {
                if (possible(g, false, false)) {
                    feasibleChecks = 1;
                    break;
                }
            }
            deferredAssertGuards.clear();
        }
        checkDeadline();
    }
    void checkReadable(const expr &p) {
        if (s.mem.hasSetjmpClobbered())
            check(!s.mem.isSetjmpClobbered(p), "read of non-volatile local modified before longjmp");
    }
    void invalidateMo(const expr &p, const expr &len, bool isAtomic) {
        auto &t = s.threads;
        if (t.workers.size() <= 1)
            return;
        auto start = resize(p, 64).simplify();
        auto n = resize(len, 64).simplify();
        uint64_t lo = 0, cnt = 0;
        if (n.is_numeral_u64(cnt) && cnt == 0)
            return;
        bool fixed = start.is_numeral_u64(lo) && n.is_numeral_u64(cnt);
        if (fixed) {
            uint64_t hi = lo + cnt;
            for (auto it = t.moHistory.begin(); it != t.moHistory.end();) {
                uint64_t a = it->first.first, sz = it->first.second;
                if (isAtomic && a == lo && sz == cnt) {
                    ++it;
                    continue;
                }
                if (a < hi && lo < a + sz) {
                    if (isAtomic) {
                        t.moTainted.insert({a, sz});
                        t.moTainted.insert({lo, cnt});
                    }
                    it = t.moHistory.erase(it);
                } else {
                    ++it;
                }
            }
            return;
        }
        auto end = (start + n).simplify();
        for (const auto &[key, _] : t.moHistory) {
            uint64_t a = key.first, sz = key.second;
            auto overlap = (n != 0 && z3::ult(start, bv(a + sz, 64)) &&
                            z3::ult(bv(a, 64), end)).simplify();
            if (possible(s.guard && overlap))
                t.moTainted.insert(key);
        }
        if (isAtomic)
            t.moSymbolicAtomics.emplace_back(start, n);
    }
    void invalidateMoObject(const expr &p) {
        auto &t = s.threads;
        if (t.workers.size() <= 1 || t.moHistory.empty())
            return;
        s.mem.eachRegion(p, [&](unsigned i, const expr &match) {
            uint64_t regionId = uint64_t(i + 1);
            if (match.is_true()) {
                for (auto it = t.moHistory.begin(); it != t.moHistory.end();) {
                    if ((it->first.first >> 32) == regionId)
                        it = t.moHistory.erase(it);
                    else
                        ++it;
                }
            } else if (!match.is_false() && possible(s.guard && match)) {
                for (const auto &[key, _] : t.moHistory) {
                    if ((key.first >> 32) == regionId)
                        t.moTainted.insert(key);
                }
            }
        });
    }
    void writeMem(const expr &p, const expr &v, bool pointer, bool isAtomic = false) {
        unsigned n = pointer ? 8u : (width(v) + 7u) / 8u;
        invalidateMo(p, bv(n, 64), isAtomic);
        s.mem.write(p, v, pointer);
    }
    void transferMem(const expr &dst, const expr &src, const expr &len, bool fill) {
        invalidateMo(dst, len, false);
        s.mem.transfer(dst, src, len, fill);
    }
    string verdictQualifier() const {
        // A limit that left out executions qualifies any verdict, including that no execution remained.
        string limited = spuriousPruned ? ", spurious-wakeups<=" + std::to_string(*spuriousLimit) : "";
        if (completedPaths == 0 && feasibleChecks == 0)
            return "vacuous" + limited;
        if (induct && summaries > 0 && !usedBoundedUnwind && !spuriousPruned)
            return "inductive";
        return "bounded, unwind=" + std::to_string(bound) + limited;
    }
    // Explain an exhausted budget whose likely cause is a full state table.
    string budgetHint() const {
        return !seen.overflowed() ? string()
             : "; state table full after " + std::to_string(seen.states()) + " states, raise " + Seen::variable;
    }
    void report() const {
        if (stats) {
            std::ostringstream buf;
            buf << "llvm steps=" << steps << " paths=" << paths << " joins=" << joins
                << " exits=" << exits << " induction=" << summaries << " ranges=" << ranges << " returns=" << returns << " queries=" << queries << " tables=" << tables.size() << " tableSkips=" << tableSkips << " fixed=" << fixedCount
                << " forwarded=" << forwarded << " roundtrips=" << roundTrips << " acquireSplits=" << acquireSplits << " alternatives=" << alternatives << " linearAttempts=" << linearAttempts << " linear=" << linear << " linearUnits=" << linearUnits << " residues=" << residues << " scanSummaries=" << scanSummaries << " scanBytes=" << scanBytes << " revisits=" << revisits
                << " states=" << seen.states() << " statesFull=" << seen.overflowed()
                << " inductionFallbacks=" << summaryFallbacks << " inductionUnits=" << summaryUnits
                << " maxQueryMs=" << std::chrono::duration_cast<std::chrono::milliseconds>(slowestQuery).count()
                << " resources=" << resourceCount(fastSolver) << " maxQueryAt=" << slowestAt << "\n";
            if (seen.overflowed())
                buf << "llvm state deduplication: table full after " << seen.states()
                    << " states, new states are no longer recorded (raise " << Seen::variable << ")\n";
            writeDiag(buf.str());
        }
    }
};

#include "ir_access.inc"
#include "ir_scan.inc"
#include "ir_stdlib.inc"
#include "ir_pthread.inc"
#include "ir_loop.inc"
#include "ir_region.inc"

void Machine::external(const CallInst &call, const Function &f, const std::vector<expr> &a) {
    auto rawName = f.getName();
    auto name = rawName;
    name.consume_front("\01_");
    if (name.starts_with("pthread_")) {
        ++s.syncEpoch;
        pthreadCall(call,name,a);
        return;
    }
    auto ret = [&](const expr &e) {
        need(width(e) == bits(call.getType()), "return width");
        bind(&call, e);
    };
    if (name == "__CPROVER_atomic_begin" || name == "__CPROVER_atomic_end") {
        ++s.syncEpoch;
        auto &t = s.threads;
        auto &clock = t.workers[t.active].clock;
        if (name=="__CPROVER_atomic_begin") {
            need(!t.atomicOwner,"nested atomic section");
            clock.acquire(t.closed);
            t.atomicOwner=t.active;
        } else {
            check(ctx.bool_val(t.atomicOwner==t.active),"unmatched atomic end");
            t.closed=clock;
            t.atomicOwner.reset();
        }
    } else if (f.getIntrinsicID() == Intrinsic::threadlocal_address) {
        need(a.size()==1 && isa<GlobalVariable>(call.getArgOperand(0)) &&
             cast<GlobalVariable>(call.getArgOperand(0))->isThreadLocal(), "thread-local address");
        ret(a[0]);
    } else if (name == "__CPROVER_assert") {
        need(a.size() == 2, "assert signature");
        if (!sampling && completedPaths == 0 && feasibleChecks == 0) {
            if (s.guard.is_true() && !s.mem.hasIntBase()) {
                feasibleChecks = 1;
                deferredAssertGuards.clear();
            } else {
                auto snap = s.mem.hasIntBase() ? (s.guard && s.mem.ptrIntAxioms(ctx)).simplify() : s.guard;
                if (deferredAssertGuards.empty() || !z3::eq(deferredAssertGuards.back(), snap))
                    deferredAssertGuards.push_back(snap);
            }
        }
        check(a[0] != 0, "assertion");
    } else if (f.getIntrinsicID() == Intrinsic::assume) {
        need(a.size() == 1, "assume signature");
        check(a[0] != 0, "violated LLVM assumption");
        for (unsigned i = 0; i < call.getNumOperandBundles(); ++i) {
            auto bundle = call.getOperandBundleAt(i);
            need(bundle.getTagName() == "align" &&
                     (bundle.Inputs.size() == 2 || bundle.Inputs.size() == 3),
                 "assume bundles");
            auto ptr = eval(bundle.Inputs[0].get());
            auto al = resize(eval(bundle.Inputs[1].get()), 64);
            auto off = bundle.Inputs.size() == 3 ? resize(eval(bundle.Inputs[2].get()), 64) : bv(0, 64);
            need(width(ptr) == 128, "assume align pointer");
            check(s.mem.aligned(ptr, al, off), "violated LLVM assumption");
        }
    } else if (name == "__CPROVER_assume") {
        need(a.size() == 1, "assume signature");
        s.guard = (s.guard && a[0] != 0).simplify();
        if (!possible(s.guard))
            throw Infeasible{};
        propagate(call.getArgOperand(0));
    } else if (name == "__CPROVER_r_ok" || name == "__CPROVER_w_ok") {
        need(a.size() == 2 && call.getArgOperand(0)->getType()->isPointerTy() &&
             call.getArgOperand(1)->getType()->isIntegerTy() && width(a[1]) <= 64,
             "ok predicate signature");
        auto n = resize(a[1], 64);
        auto ok = s.mem.objectValid(a[0], n, name == "__CPROVER_w_ok");
        ret(resize(bit(ok), bits(call.getType())));
    } else if (name == "__CPROVER_OBJECT_SIZE") {
        need(a.size() == 1 && call.getArgOperand(0)->getType()->isPointerTy(), "object size signature");
        ret(resize(s.mem.objectSize(a[0]), bits(call.getType())));
    } else if (name == "__CPROVER_POINTER_OFFSET") {
        need(a.size() == 1 && call.getArgOperand(0)->getType()->isPointerTy(), "pointer offset signature");
        ret(resize(a[0].extract(31, 0), bits(call.getType())));
    } else if (name == "__CPROVER_SAME_OBJECT" || name == "__CPROVER_same_object") {
        need(a.size() == 2 && call.getArgOperand(0)->getType()->isPointerTy() &&
             call.getArgOperand(1)->getType()->isPointerTy(), "same object signature");
        ret(resize(bit(a[0].extract(63, 32) == a[1].extract(63, 32)), bits(call.getType())));
    } else if (name == "setjmp" || name == "_setjmp" || name == "sigsetjmp") {
        need(!a.empty() && width(a[0]) == 128, "setjmp signature");
        check(s.mem.valid(a[0], 8, 1, true), "invalid jmp_buf");
        if (s.threads.workers.size() > 1)
            access(a[0], 8, false, true, false);
        uint64_t key = concrete(resize(a[0], 64));
        auto &fr = frame();
        std::vector<expr> dynLocals;
        dynLocals.reserve(fr.dynamicLocals.size());
        for (size_t idx : fr.dynamicLocals)
            dynLocals.push_back(fr.locals.at(idx));
        uint64_t jmpRegion = key >> 32;
        // IR-level fallback for volatile locals when AST markers were bypassed (e.g., TMC_CLANG=external).
        auto allVolatileAccess = [](const AllocaInst *ai) {
            bool sawAccess = false;
            std::vector<const Value *> work{ai};
            std::set<const Value *> seen{ai};
            while (!work.empty()) {
                const Value *v = work.back();
                work.pop_back();
                for (const User *u : v->users()) {
                    if (auto *ld = dyn_cast<LoadInst>(u)) {
                        if (!ld->isVolatile())
                            return false;
                        sawAccess = true;
                    } else if (auto *st = dyn_cast<StoreInst>(u)) {
                        if (st->getPointerOperand() == v) {
                            if (!st->isVolatile())
                                return false;
                            sawAccess = true;
                        }
                    } else if (isa<GetElementPtrInst, BitCastInst>(u)) {
                        if (seen.insert(u).second)
                            work.push_back(u);
                    } else if (auto *intr = dyn_cast<IntrinsicInst>(u)) {
                        if (intr->getIntrinsicID() == Intrinsic::lifetime_start ||
                            intr->getIntrinsicID() == Intrinsic::lifetime_end)
                            continue;
                        return false;
                    } else {
                        return false;
                    }
                }
            }
            return sawAccess;
        };
        for (const auto &[val, ptrVal] : fr.values) {
            auto *ai = dyn_cast<AllocaInst>(val);
            if (!ai)
                continue;
            uint64_t laddr = 0;
            if (!ptrVal.extract(63, 0).simplify().is_numeral_u64(laddr))
                continue;
            if ((laddr >> 32) != jmpRegion && allVolatileAccess(ai))
                s.mem.object(ptrVal).volatileLocal = true;
        }
        std::vector<std::pair<expr, uint64_t>> savedLocals;
        for (const auto &lp : fr.locals) {
            uint64_t laddr = 0;
            if (!lp.extract(63, 0).simplify().is_numeral_u64(laddr))
                continue;
            if ((laddr >> 32) == jmpRegion)
                continue;
            const auto &obj = s.mem.object(lp);
            if (!obj.volatileLocal)
                savedLocals.emplace_back(lp, obj.writeVersion);
        }
        s.jumpBufs[key] = JumpTarget{
            fr.invocation, s.frames.size(), fr.dynamicLocals.size(), std::move(dynLocals),
            std::move(savedLocals), &call, call.getNextNode(),
            fr.values, fr.aggPtrs, fr.undefValues, fr.undefBits
        };
        ret(bv(0, bits(call.getType())));
    } else if (name == "longjmp" || name == "_longjmp" || name == "siglongjmp") {
        need(a.size() == 2 && width(a[0]) == 128 && width(a[1]) <= 64, "longjmp signature");
        check(s.mem.valid(a[0], 8, 1, false), "invalid jmp_buf");
        if (s.threads.workers.size() > 1)
            access(a[0], 8, true, false, false);
        uint64_t key = concrete(resize(a[0], 64));
        check(ctx.bool_val(s.jumpBufs.count(key) > 0), "invalid longjmp target");
        auto tgt = s.jumpBufs.at(key);
        check(ctx.bool_val(tgt.frameDepth > 0 && tgt.frameDepth <= s.frames.size() &&
                           s.frames[tgt.frameDepth - 1].invocation == tgt.invocation),
              "longjmp to exited frame");
        while (s.frames.size() > tgt.frameDepth) {
            auto &top = s.frames.back();
            for (auto &p : top.locals)
                s.mem.release(p);
            s.frames.pop_back();
        }
        auto &dst = s.frames.back();
        check(ctx.bool_val(dst.dynamicLocals.size() >= tgt.dynamicLocalCount),
              "longjmp to exited VLA scope");
        for (const auto &p : tgt.savedDynamicLocals)
            check(s.mem.objectLive(p), "longjmp to exited VLA scope");
        while (dst.dynamicLocals.size() > tgt.dynamicLocalCount) {
            s.mem.release(dst.locals.at(dst.dynamicLocals.back()));
            dst.dynamicLocals.pop_back();
        }
        for (const auto &[lp, savedVer] : tgt.savedLocals) {
            const auto &obj = s.mem.object(lp);
            if (!obj.volatileLocal && obj.writeVersion != savedVer)
                s.mem.markSetjmpClobbered(lp);
        }
        dst.pc = tgt.resumePc;
        dst.values = tgt.values;
        dst.aggPtrs = tgt.aggPtrs;
        dst.undefValues = tgt.undefValues;
        dst.undefBits = tgt.undefBits;
        unsigned rw = bits(tgt.callSite->getType());
        auto val = resize(a[1], rw);
        dst.values.insert_or_assign(tgt.callSite, z3::ite(val == 0, bv(1, rw), val).simplify());
    } else if (name == "__CPROVER_LIVE_OBJECT" || name == "__CPROVER_live_object") {
        need(a.size() == 1 && call.getArgOperand(0)->getType()->isPointerTy(), "live object signature");
        ret(resize(bit(s.mem.objectLive(a[0])), bits(call.getType())));
    } else if (name == "__CPROVER_precondition") {
        need(a.size() == 2, "precondition signature");
        check(a[0] != 0, "precondition");
    } else if (name == "__CPROVER_havoc_object") {
        need(a.size() == 1 && call.getArgOperand(0)->getType()->isPointerTy(), "havoc_object signature");
        check(s.mem.objectValid(a[0], bv(0, 64), true), "invalid havoc_object");
        auto sz = s.mem.objectSize(a[0]);
        auto base = z3::concat(a[0].extract(127, 32), bv(0, 32)).simplify();
        checkAssigns(base, sz);
        if (s.threads.workers.size() > 1)
            access(base, sz, false, true, false);
        invalidateMoObject(a[0]);
        s.mem.havocObject(a[0], ++havocSerial);
    } else if (name == "__CPROVER_havoc_slice") {
        need(a.size() == 2 && call.getArgOperand(0)->getType()->isPointerTy() &&
             call.getArgOperand(1)->getType()->isIntegerTy() && width(a[1]) <= 64, "havoc_slice signature");
        auto n = resize(a[1], 64);
        check(n == 0 || s.mem.valid(a[0], n, 1, true), "havoc_slice bounds");
        checkAssigns(a[0], n);
        if (s.threads.workers.size() > 1)
            access(a[0], n, false, true, false);
        invalidateMo(a[0], n, false);
        s.mem.havocSlice(a[0], n, ++havocSerial);
    } else if (name == "__CPROVER_is_fresh") {
        need(a.size() == 2 && call.getArgOperand(0)->getType()->isPointerTy() &&
             call.getArgOperand(1)->getType()->isIntegerTy() && width(a[1]) <= 64, "is_fresh signature");
        auto n = resize(a[1], 64);
        auto ok = s.mem.objectValid(a[0], n, true);
        auto pId = a[0].extract(63, 32);
        auto pOff = resize(a[0].extract(31, 0), 64);
        auto pEnd = (pOff + n).simplify();
        ok = (ok && z3::ule(pOff, pEnd)).simplify();
        for (const auto &[fp, fn] : s.freshRegions) {
            auto fId = fp.extract(63, 32);
            auto fOff = resize(fp.extract(31, 0), 64);
            auto fEnd = (fOff + fn).simplify();
            auto same = pId == fId;
            auto overlap = same && n != 0 && fn != 0 && z3::ult(pOff, fEnd) && z3::ult(fOff, pEnd);
            ok = (ok && !overlap).simplify();
        }
        if (possible(s.guard && ok))
            s.freshRegions.emplace_back(a[0], n);
        ret(resize(bit(ok), bits(call.getType())));
    } else if (name == "__tmc_assigns_begin") {
        s.assignsScopes.push_back({s.mem.regions().size(), {}});
    } else if (name == "__tmc_assigns_allow") {
        need(!s.assignsScopes.empty() && a.size() == 2 && width(a[0]) == 128 && width(a[1]) <= 64, "assigns allow");
        s.assignsScopes.back().allowed.emplace_back(a[0], resize(a[1], 64));
    } else if (name == "__tmc_assigns_allow_whole") {
        need(!s.assignsScopes.empty() && a.size() == 1 && width(a[0]) == 128, "assigns allow whole");
        auto base = z3::concat(a[0].extract(127, 32), bv(0, 32)).simplify();
        s.assignsScopes.back().allowed.emplace_back(base, s.mem.objectSize(a[0]));
    } else if (name == "__tmc_assigns_end") {
        need(!s.assignsScopes.empty(), "assigns end");
        s.assignsScopes.pop_back();
    } else if (name == "__assert_rtn" || name == "__assert_fail" || name == "__assert" ||
               name == "__VERIFIER_error" || f.getIntrinsicID() == Intrinsic::trap) {
        check(ctx.bool_val(false), "assertion");
    } else if (f.getIntrinsicID() == Intrinsic::ubsantrap) {
        check(ctx.bool_val(false), ubsanReason(concrete(a.at(0)), frame().origin));
    } else if (f.getIntrinsicID() == Intrinsic::stacksave) {
        need(a.empty() && privateStackSave(call),"observable stack save");
        ret(bv(stackToken(frame().dynamicLocals),128));
    } else if (f.getIntrinsicID() == Intrinsic::stackrestore) {
        need(a.size()==1 && savedStackValue(call.getArgOperand(0)),"invalid stack token");
        need(restoreStack(frame().dynamicLocals,concrete(a[0]),[&](unsigned i) {
            s.mem.release(frame().locals.at(i));
        }),"invalid stack depth");
    } else if (f.getIntrinsicID() == Intrinsic::lifetime_start ||
               f.getIntrinsicID() == Intrinsic::lifetime_end) {
        auto p = a.back();
        auto &obj = s.mem.object(p);
        need(obj.storage == Storage::Stack, "lifetime of non-local");
        if (f.getIntrinsicID() == Intrinsic::lifetime_end)
            s.mem.release(p);
        else if (!obj.live.is_true()) {
            // Allocate a fresh region ID on re-entry so stale pointers are not revived.
            auto *base = dyn_cast<AllocaInst>(call.getArgOperand(call.arg_size() - 1));
            need(base, "indirect lifetime restart");
            auto next = s.mem.allocate(obj.size, Storage::Stack, obj.alignment);
            if (base->isStaticAlloca()) {
                frame().locals.push_back(next);
            } else {
                auto &active=frame().dynamicLocals;
                auto pos=std::find_if(active.begin(),active.end(),[&](unsigned i) {
                    return z3::eq(frame().locals.at(i),p);
                });
                need(pos!=active.end(),"lifetime restart outside stack scope");
                frame().locals.at(*pos)=next;
            }
            bind(base, next);
        } else {
            obj.readonly = false;
        }
    } else if (f.getIntrinsicID() == Intrinsic::is_fpclass) {
        ret(fpClass(a.at(0), concrete(a.at(1))));
    } else if (f.getIntrinsicID() == Intrinsic::fabs) {
        auto w = width(a.at(0));
        ret(z3::concat(bv(0,1), a[0].extract(w-2,0)));
    } else if (f.getIntrinsicID() == Intrinsic::copysign) {
        auto w = width(a.at(0));
        ret(z3::concat(a.at(1).extract(w-1,w-1), a[0].extract(w-2,0)));
    } else if (f.getIntrinsicID() == Intrinsic::fma) {
        ret(fpBits(z3::fma(fp(a.at(0)), fp(a.at(1)), fp(a.at(2)), ctx.fpa_rounding_mode())));
    } else if (f.getIntrinsicID() == Intrinsic::sqrt) {
        ret(fpBits(z3::sqrt(fp(a.at(0)), ctx.fpa_rounding_mode())));
    } else if (f.getIntrinsicID() == Intrinsic::floor || f.getIntrinsicID() == Intrinsic::ceil ||
               f.getIntrinsicID() == Intrinsic::trunc || f.getIntrinsicID() == Intrinsic::round ||
               f.getIntrinsicID() == Intrinsic::rint || f.getIntrinsicID() == Intrinsic::nearbyint) {
        auto id = f.getIntrinsicID();
        z3::expr rm = id == Intrinsic::floor ? z3::expr(ctx, Z3_mk_fpa_rtn(ctx))
                    : id == Intrinsic::ceil  ? z3::expr(ctx, Z3_mk_fpa_rtp(ctx))
                    : id == Intrinsic::trunc ? z3::expr(ctx, Z3_mk_fpa_rtz(ctx))
                    : id == Intrinsic::round ? z3::expr(ctx, Z3_mk_fpa_rna(ctx))
                                             : ctx.fpa_rounding_mode();
        ret(fpBits(z3::expr(ctx, Z3_mk_fpa_round_to_integral(ctx, rm, fp(a.at(0))))));
    } else if (f.getIntrinsicID() == Intrinsic::minnum || f.getIntrinsicID() == Intrinsic::maxnum) {
        auto isSNaN = [&](const expr &bitsVal) {
            unsigned w = width(bitsVal);
            if (w == 32) {
                auto exp = bitsVal.extract(30, 23);
                auto frac = bitsVal.extract(22, 0);
                return exp == bv(0xff, 8) && frac != 0 && bitsVal.extract(22, 22) == 0;
            }
            auto exp = bitsVal.extract(62, 52);
            auto frac = bitsVal.extract(51, 0);
            return exp == bv(0x7ff, 11) && frac != 0 && bitsVal.extract(51, 51) == 0;
        };
        auto x = fp(a.at(0)), y = fp(a.at(1));
        auto r = f.getIntrinsicID() == Intrinsic::minnum
                     ? z3::expr(ctx, Z3_mk_fpa_min(ctx, x, y))
                     : z3::expr(ctx, Z3_mk_fpa_max(ctx, x, y));
        auto snan = isSNaN(a[0]) || isSNaN(a[1]);
        unsigned w = width(a[0]);
        auto qnan = w == 32 ? bv(0x7fc00000u, 32) : bv(0x7ff8000000000000ULL, 64);
        ret(z3::ite(snan, qnan, fpBits(r)).simplify());
    } else if (f.getIntrinsicID() == Intrinsic::bswap || f.getIntrinsicID() == Intrinsic::bitreverse ||
               f.getIntrinsicID() == Intrinsic::ctpop || f.getIntrinsicID() == Intrinsic::ctlz ||
               f.getIntrinsicID() == Intrinsic::cttz || f.getIntrinsicID() == Intrinsic::fshl ||
               f.getIntrinsicID() == Intrinsic::fshr || f.getIntrinsicID() == Intrinsic::abs ||
               f.getIntrinsicID() == Intrinsic::smax || f.getIntrinsicID() == Intrinsic::smin ||
               f.getIntrinsicID() == Intrinsic::umax || f.getIntrinsicID() == Intrinsic::umin ||
               f.getIntrinsicID() == Intrinsic::uadd_sat || f.getIntrinsicID() == Intrinsic::usub_sat ||
               f.getIntrinsicID() == Intrinsic::sadd_sat || f.getIntrinsicID() == Intrinsic::ssub_sat) {
        ret(bitIntrinsic(f.getIntrinsicID(), a, [&](auto cond, auto why) { check(cond, why); }, !call.use_empty()));
    } else if (f.getIntrinsicID() == Intrinsic::expect) {
        ret(a.at(0));
    } else if (f.getIntrinsicID() == Intrinsic::is_constant) {
        // The compiler may answer either way; "no" is what LLVM's own lowering says of anything it has not folded.
        ret(bv(0, 1));
    } else if (f.getIntrinsicID() == Intrinsic::vastart) {
        need(a.size() == 1 && width(a[0]) == 128 && frame().varargs.has_value(),
             "va_start outside variadic function");
        checkVaList(a[0], false, true);
        for (auto &[off, used] : vaList.exhausted)
            writeMem(offsetPointer(a[0], off), bv(used, 32), false);
        for (auto off : vaList.saveAreas)
            writeMem(offsetPointer(a[0], off), bv(0, 128), true);
        writeMem(offsetPointer(a[0], vaList.cursor), *frame().varargs, true);
    } else if (f.getIntrinsicID() == Intrinsic::vaend) {
        need(a.size() == 1 && width(a[0]) == 128, "va_end signature");
        checkVaList(a[0], false, true);
        if (vaList.aggregate)
            endVaList(a[0]);
        else
            writeMem(a[0], bv(0, 128), true);
    } else if (f.getIntrinsicID() == Intrinsic::vacopy) {
        need(a.size() == 2 && width(a[0]) == 128 && width(a[1]) == 128, "va_copy signature");
        checkVaList(a[1], true, false);
        checkVaList(a[0], false, true);
        auto cur = vaCursor(a[1]);
        if (vaList.aggregate)
            transferMem(a[0], a[1], bv(vaList.size, 64), false);
        else
            writeMem(a[0], cur, true);
    } else if (rawName == "\01__tmc.freeze" || rawName == "__tmc.freeze") {
        need(a.size() == 1 && width(a[0]) == 128, "freeze signature");
        s.mem.object(a[0]).readonly = true;
    } else if (rawName == "\01__tmc.volatile" || rawName == "__tmc.volatile") {
        need(a.size() == 1 && width(a[0]) == 128, "volatile signature");
        s.mem.object(a[0]).volatileLocal = true;
    } else if (rawName == "\01__tmc.row" || rawName == "__tmc.row") {
        need(!f.isVarArg() && !call.hasOperandBundles() &&
             call.getCallingConv() == llvm::CallingConv::C &&
             f.getCallingConv() == llvm::CallingConv::C &&
             a.size() == 2 && call.getType()->isPointerTy() &&
             call.getArgOperand(0)->getType()->isPointerTy() &&
             call.getArgOperand(1)->getType()->isIntegerTy(64),
             "row bounds signature");
        auto len = a[1];
        check(z3::ule(len, bv(UINT32_MAX, 64)), "subobject size");
        check(s.mem.valid(a[0], len, 1, false), "subobject outside parent");
        auto begin = a[0].extract(31, 0);
        auto end = (begin + resize(len, 32)).simplify();
        ret(z3::concat(end, z3::concat(begin, a[0].extract(63, 0))).simplify());
    } else if (name == "malloc" || name == "calloc") {
        need(a.size() == (name == "malloc" ? 1 : 2), "allocation signature");
        auto n = resize(a[0], 128);
        if (a.size() == 2)
            n = n * resize(a[1], 128);
        limit(z3::ule(n, bv(UINT32_MAX, 128)), "allocation exceeds object model");
        auto p = s.mem.allocate(n, Storage::Heap, 16, name == "calloc");
        auto ok = fresh("allocation", 1) != 0;
        s.mem.object(p).live = ok;
        ret(z3::ite(ok, p, bv(0, 128)));
    } else if (name == "realloc" || name == "reallocf" || name == "reallocarray") {
        bool array = name == "reallocarray";
        need(a.size() == (array ? 3 : 2) && width(a[0]) == 128 && width(a[1]) == 64 &&
             (!array || width(a[2]) == 64) && call.getType()->isPointerTy(), "realloc signature");
        auto size = a[1].simplify();
        auto overflowed = ctx.bool_val(false);
        if (array) {
            // When the product overflows size_t, fail immediately rather than treating it as a size-0 realloc.
            auto product = resize(size,128) * resize(a[2],128);
            overflowed = z3::ugt(product,bv(UINT64_MAX,128)).simplify();
            if (overflowed.is_true()) {
                ret(bv(0,128));
                return;
            }
            size = resize(product,64).simplify();
        }
        check(overflowed || s.mem.freeable(a[0]), "invalid realloc");
        limit(overflowed || z3::ule(size,bv(UINT32_MAX)), "allocation exceeds object model");
        auto success = (!overflowed && fresh("allocation",1) != 0).simplify();
        // When size-0 realloc returns NULL, model both freeing and keeping the old allocation.
        auto release = ctx.bool_val(name == "reallocf");
        auto zero = (!overflowed && size == 0).simplify();
        if (!release.is_true() && !zero.is_false())
            release = zero && fresh("release_zero",1) != 0;
        if (s.threads.workers.size() > 1) {
            auto retired = z3::ite(success || release, s.mem.heapSize(a[0]), bv(0));
            access(a[0], retired, true, true, false);
        }
        ret(s.mem.reallocate(a[0],size,success,release));
    } else if (name == "free") {
        need(a.size() == 1 && width(a.front()) == 128, "free signature");
        check(s.mem.freeable(a[0]), "invalid free");
        if (s.threads.workers.size() > 1)
            access(a[0], s.mem.heapSize(a[0]), false, true, false);
        invalidateMoObject(a[0]);
        s.mem.release(a[0]);
    } else if (name == "strlen" || name == "strnlen" || name == "strchr" || name == "memchr" ||
               name == "memcmp" || name == "strcmp" || name == "strncmp") {
        ret(scan(call, name, a));
    } else if (name == "bzero") {
        need(a.size() == 2 && width(a[0]) == 128 && width(a[1]) <= 64, "bzero signature");
        auto n = resize(a[1], 64);
        check(n == 0 || s.mem.valid(a[0], n, 1, true), "destination bounds");
        checkAssigns(a[0], n);
        if (s.threads.workers.size() > 1)
            access(a[0], n, false, true, false);
        transferMem(a[0], bv(0, 8), n, true);
    } else if (name == "__tmc_unsupported_quantifier") {
        throw std::domain_error("unsupported quantifier");
    } else if (name == "bcmp") {
        auto cmp = scan(call, "memcmp", a);
        auto nonZero = fresh("bcmp", 32);
        s.guard = (s.guard && (cmp == 0 || nonZero != 0)).simplify();
        ret(z3::ite(cmp == 0, bv(0, 32), nonZero).simplify());
    } else if (name == "memcpy" || name == "memmove" || name == "memset" || isa<MemIntrinsic>(&call) ||
               name == "__memcpy_chk" || name == "__memmove_chk" || name == "__memset_chk") {
        bool fortified = name.ends_with("_chk");
        need(a.size() == (fortified || isa<MemIntrinsic>(&call) ? 4 : 3) && width(a[2]) <= 64,
             "memory call");
        auto n = resize(a[2], 64);
        if (fortified) {
            need(width(a[3]) == 64, "checked size");
            check(z3::ule(n, a[3]), "checked destination size");
        } else if (a.size() == 4)
            (void)concrete(a[3]);
        auto dest = a[0], src = a[1];
        bool fill = name == "memset" || name == "__memset_chk" || isa<MemSetInst>(&call);
        need(width(dest) == 128 && (fill || width(src) == 128), "memory pointer");
        checkVaRead(call);
        check(n == 0 || s.mem.valid(dest, n, 1, true), "destination bounds");
        checkAssigns(dest, n);
        if (!fill) {
            check(n == 0 || s.mem.valid(src, n, 1, false), "source bounds");
            if (s.mem.hasSetjmpClobbered())
                check(n == 0 || !s.mem.isSetjmpClobbered(src), "read of non-volatile local modified before longjmp");
            if (name == "memcpy" || name == "__memcpy_chk" || isa<MemCpyInst>(&call))
                check(z3::ule(resize(dest, 64) + n, resize(src, 64)) ||
                          z3::ule(resize(src, 64) + n, resize(dest, 64)),
                      "overlapping memcpy");
        }
        if (s.threads.workers.size()>1) {
            if (!fill)
                access(src,n,true,false,false);
            access(dest,n,false,true,false);
        }
        transferMem(dest, src, n, fill);
        if (!call.getType()->isVoidTy())
            ret(dest);
    } else if (name.starts_with("llvm.") && name.contains(".with.overflow.")) {
        need(a.size() == 2, "overflow operands");
        auto result = overflow(f.getIntrinsicID(), a[0], a[1]);
        bind(&call, z3::concat(result.second, result.first));
    } else if (ctypeCall(call, name, a) || stdlibCall(call, name, a)) {
        return;
    } else if ((name.starts_with("__VERIFIER_nondet_") || name.starts_with("__CPROVER_nondet_") ||
                name.starts_with("nondet_")) && a.empty() &&
               (call.getType()->isIntegerTy() || call.getType()->isFloatingPointTy())) {
        ret(fresh(name.str(), bits(call.getType())));
    } else if (f.isIntrinsic())
        throw std::domain_error("external: " + name.str() + " (unsupported intrinsic)");
    else
        throw std::domain_error("external: " + name.str() +
                                " (not defined or modeled; add its source with --unit FILE.c)");
}

bool Machine::execute(bool inArm) {
    consumeStep();
    current = frame().pc;
    need(current, "missing terminator");
    frame().pc = current->getNextNode();
    auto arg = [&](unsigned i) { return eval(current->getOperand(i)); };
    auto output = [&](const expr &x) { bind(current, x); };
    auto verify = [&](const expr &ok, const string &reason) { check(ok, reason); };
    if (auto *op = dyn_cast<FPMathOperator>(current))
        need(!op->getFastMathFlags().any(), "fast math");
    if (auto *inst = dyn_cast<AllocaInst>(current)) {
        need(inst->getAddressSpace() == 0, "address space");
        auto size = resize(eval(inst->getArraySize()), 128) * bv(sizeOf(inst->getAllocatedType()), 128);
        limit(z3::ule(size, bv(UINT32_MAX, 128)), "stack allocation too large");
        auto p = s.mem.allocate(size.simplify(), Storage::Stack, inst->getAlign().value());
        if (!inst->isStaticAlloca())
            frame().dynamicLocals.push_back(frame().locals.size());
        frame().locals.push_back(p);
        output(p);
    } else if (auto *inst = dyn_cast<FenceInst>(current)) {
        auto ord = inst->getOrdering();
        supportedOrder(ord, inst->getSyncScopeID());
        if (s.threads.workers.size() > 1) {
            auto &w = s.threads.workers[s.threads.active];
            if (isReleaseOrder(ord))
                w.releaseFence = w.clock;
            if (isAcquireOrder(ord) && w.pendingAcquire) {
                w.clock.acquire(*w.pendingAcquire);
                w.pendingAcquire.reset();
            }
        }
    } else if (isa<AtomicRMWInst, AtomicCmpXchgInst>(current)) {
        auto *rmw = dyn_cast<AtomicRMWInst>(current);
        auto *cas = dyn_cast<AtomicCmpXchgInst>(current);
        llvm::AtomicOrdering succOrd, failOrd;
        if (rmw) {
            succOrd = failOrd = rmw->getOrdering();
            supportedOrder(succOrd, rmw->getSyncScopeID());
            need(!rmw->isVolatile(), "volatile atomic operation");
        } else {
            succOrd = cas->getSuccessOrdering();
            failOrd = cas->getFailureOrdering();
            supportedOrder(succOrd, cas->getSyncScopeID());
            supportedOrder(failOrd, cas->getSyncScopeID());
            need(!cas->isVolatile(), "volatile compare-exchange");
        }
        auto *ty = current->getOperand(1)->getType();
        need(ty->isIntegerTy() || (ty->isPointerTy() &&
             (!rmw || rmw->getOperation()==AtomicRMWInst::Xchg)), "atomic operand type");
        auto p = arg(0), value = arg(1);
        bool pointer = ty->isPointerTy();
        unsigned n = pointer ? 8 : bits(ty)/8;
        auto align = rmw ? rmw->getAlign() : cas->getAlign();
        check(s.mem.valid(p,n,align.value(),true), "invalid atomic update");
        checkReadable(p);
        checkAssigns(p, bv(n, 64));
        bool acqSucc = isAcquireOrder(succOrd), acqFail = isAcquireOrder(failOrd);
        auto &wkr = s.threads.workers[s.threads.active];
        bool rel = isReleaseOrder(succOrd) || wkr.releaseFence.has_value();
        Clock relClk = isReleaseOrder(succOrd) ? wkr.clock : (wkr.releaseFence ? *wkr.releaseFence : wkr.clock);
        auto recordPending = [&](uint64_t addr) {
            if (s.threads.workers.size() > 1 && s.threads.races.released.count({addr, addr + n})) {
                const auto &rc = s.threads.races.released.at({addr, addr + n});
                auto &cw = s.threads.workers[s.threads.active];
                if (!cw.pendingAcquire) cw.pendingAcquire = rc;
                else cw.pendingAcquire->acquire(rc);
            }
        };
        // Propagate C11 release sequence through any RMW/CAS-success write (including release RMWs).
        uint64_t cAddr = 0;
        bool hasCAddr = s.threads.workers.size() > 1 && resize(p, 64).simplify().is_numeral_u64(cAddr);
        if (hasCAddr && s.threads.races.released.count({cAddr, cAddr + n})) {
            const auto &prevRel = s.threads.races.released.at({cAddr, cAddr + n});
            if (!rel) {
                rel = true;
                relClk = prevRel;
            } else {
                relClk.acquire(prevRel);
            }
        }
        auto old = s.mem.load(p,n,pointer,[&](auto cond,auto why){ limit(cond,why); },&forwarded);
        auto recordMo = [&](const expr &written) {
            if (hasCAddr) {
                auto &hist = s.threads.moHistory[{cAddr, n}];
                if (hist.empty())
                    hist.push_back({old, pointer, pointer ? 128u : bits(ty), 0u, 0u, false, Clock{}});
                need(hist.size() <= 64, "atomic modification-order budget");
                {
                    auto &cw = s.threads.workers[s.threads.active];
                    Clock rc = isReleaseOrder(succOrd) ? cw.clock
                             : (cw.releaseFence ? *cw.releaseFence : relClk);
                    if (rel)
                        rc.acquire(relClk);
                    hist.push_back({written, pointer, pointer ? 128u : bits(ty),
                                    s.threads.active, cw.clock.stamps[s.threads.active], rel, rc});
                }
            }
        };
        if (rmw) {
            if (acqSucc) acquireAt(p, n);
            else if (hasCAddr) recordPending(cAddr);
            auto updated = update(rmw->getOperation(),old,value);
            access(p,n,true,true,true,acqSucc,rel,rel ? &relClk : nullptr);
            writeMem(p,updated,pointer,true);
            recordMo(updated);
            output(old);
        } else {
            auto equal = pointer ? resize(old,64)==resize(value,64) : old==value;
            auto success = cas->isWeak() ? equal && fresh("cas",1)!=0 : equal;
            if (s.threads.workers.size()==1) {
                writeMem(p,z3::ite(success,arg(2),old),pointer,true);
                output(z3::concat(bit(success),old));
            } else {
                // A failed compare-exchange performs only a read; apply acquire/release per branch.
                auto accept = (s.guard && success).simplify();
                auto reject = (s.guard && !success).simplify();
                bool canWrite = possible(accept);
                if (possible(reject)) {
                    auto before = s;
                    s.guard = reject;
                    if (acqFail) acquireAt(p, n);
                    else if (hasCAddr) recordPending(cAddr);
                    access(p,n,true,false,true,acqFail,false);
                    output(z3::concat(bv(0,1),old));
                    if (!canWrite)
                        return true;
                    need(pending.size()<maxPaths,"path budget");
                    s.reschedule = true;
                    pending.push_back(std::move(s));
                    s = std::move(before);
                }
                s.guard = accept;
                if (acqSucc) acquireAt(p, n);
                else if (hasCAddr) recordPending(cAddr);
                access(p,n,true,true,true,acqSucc,rel,rel ? &relClk : nullptr);
                writeMem(p,arg(2),pointer,true);
                recordMo(arg(2));
                output(z3::concat(bv(1,1),old));
            }
        }
    } else if (auto *inst = dyn_cast<StoreInst>(current)) {
        if (inst->isAtomic()) {
            need(!inst->isVolatile(), "volatile atomic operation");
            supportedOrder(inst->getOrdering(), inst->getSyncScopeID());
        }
        auto value = arg(0), p = arg(1);
        auto *valTy = inst->getValueOperand()->getType();
        unsigned w = bits(valTy);
        need(width(value) == w, "store width");
        if (valTy->isAggregateType()) {
            need(!inst->isAtomic(), "atomic aggregate");
            (void)bits(valTy);
            auto totalSize = sizeOf(valTy);
            check(s.mem.valid(p, totalSize, inst->getAlign().value(), true), "invalid write");
            checkAssigns(p, bv(totalSize, 64));
            if (s.threads.workers.size() > 1 && !visibility.privateSlot(inst->getPointerOperand()))
                access(p, totalSize, false, true, false);
            const std::map<unsigned, expr> *srcPtrs = nullptr;
            if (auto it = frame().aggPtrs.find(inst->getValueOperand()); it != frame().aggPtrs.end())
                srcPtrs = &it->second;
            auto storeAgg = [&](auto &self, const expr &base, const expr &v, Type *ty, unsigned baseBit) -> void {
                if (auto *st = dyn_cast<StructType>(ty)) {
                    auto *sl = layout.getStructLayout(st);
                    unsigned bitOff = 0;
                    for (unsigned i = 0; i < st->getNumElements(); ++i) {
                        auto *ft = st->getElementType(i);
                        unsigned fw = bits(ft);
                        auto fp = z3::concat(base.extract(127, 32),
                                             (base.extract(31, 0) + bv(sl->getElementOffset(i), 32)).simplify()).simplify();
                        self(self, fp, v.extract(bitOff + fw - 1, bitOff), ft, baseBit + bitOff);
                        bitOff += fw;
                    }
                } else if (auto *arr = dyn_cast<ArrayType>(ty)) {
                    auto *et = arr->getElementType();
                    unsigned ew = bits(et);
                    auto esz = sizeOf(et);
                    for (unsigned i = 0; i < arr->getNumElements(); ++i) {
                        auto ep = z3::concat(base.extract(127, 32),
                                             (base.extract(31, 0) + bv(i * esz, 32)).simplify()).simplify();
                        self(self, ep, v.extract(i * ew + ew - 1, i * ew), et, baseBit + i * ew);
                    }
                } else {
                    if (srcPtrs && ty->isIntegerTy(64)) {
                        if (auto pit = srcPtrs->find(baseBit); pit != srcPtrs->end()) {
                            if (writes)
                                writes->emplace_back(base, pit->second);
                            writeMem(base, pit->second, true);
                            return;
                        }
                    }
                    if (writes)
                        writes->emplace_back(base, v);
                    writeMem(base, v, ty->isPointerTy());
                }
            };
            storeAgg(storeAgg, p, value, valTy, 0);
        } else {
            bool pointer = valTy->isPointerTy();
            unsigned n = pointer ? 8 : (w + 7) / 8;
            check(s.mem.valid(p, n, inst->getAlign().value(), true),
                  "invalid write");
            checkAssigns(p, bv(n, 64));
            if (s.threads.workers.size()>1 && !visibility.privateSlot(inst->getPointerOperand())) {
                if (inst->isAtomic()) {
                    auto ord = inst->getOrdering();
                    auto &wkr = s.threads.workers[s.threads.active];
                    bool rel = isReleaseOrder(ord) || wkr.releaseFence.has_value();
                    Clock relClk = isReleaseOrder(ord) ? wkr.clock : (wkr.releaseFence ? *wkr.releaseFence : wkr.clock);
                    uint64_t addr;
                    if (resize(p, 64).simplify().is_numeral_u64(addr)) {
                        auto &hist = s.threads.moHistory[{addr, n}];
                        if (hist.empty()) {
                            auto prev = s.mem.load(p, n, pointer, [&](auto cond, auto why) { limit(cond, why); });
                            hist.push_back({resize(prev, w), pointer, w, 0u, 0u, false, Clock{}});
                        }
                        access(p, n, false, true, true, false, rel, rel ? &relClk : nullptr);
                        need(hist.size() <= 64, "atomic modification-order budget");
                        {
                            auto &cw = s.threads.workers[s.threads.active];
                            Clock rc = isReleaseOrder(ord) ? cw.clock : (cw.releaseFence ? *cw.releaseFence : cw.clock);
                            hist.push_back({value, pointer, w, s.threads.active,
                                            cw.clock.stamps[s.threads.active], rel, rc});
                        }
                    } else {
                        access(p, n, false, true, true, false, rel, rel ? &relClk : nullptr);
                    }
                } else {
                    access(p, n, false, true, false);
                }
            }
            if (writes)
                writes->emplace_back(p,value);
            writeMem(p, value, pointer, inst->isAtomic());
        }
    } else if (auto *inst = dyn_cast<LoadInst>(current)) {
        if (inst->isAtomic()) {
            need(!inst->isVolatile(), "volatile atomic operation");
            supportedOrder(inst->getOrdering(), inst->getSyncScopeID());
        }
        auto *valTy = inst->getType();
        auto p = arg(0);
        if (valTy->isAggregateType()) {
            need(!inst->isAtomic(), "atomic aggregate");
            (void)bits(valTy);
            auto totalSize = sizeOf(valTy);
            check(s.mem.valid(p, totalSize, inst->getAlign().value(), false), "invalid read");
            if (s.mem.hasSetjmpClobbered())
                check(!s.mem.isSetjmpClobbered(p), "read of non-volatile local modified before longjmp");
            if (s.threads.workers.size() > 1 && !visibility.privateSlot(inst->getPointerOperand()))
                access(p, totalSize, true, false, false);
            std::map<unsigned, expr> loadedPtrs;
            auto loadAgg = [&](auto &self, const expr &base, Type *ty, unsigned baseBit) -> expr {
                if (auto *st = dyn_cast<StructType>(ty)) {
                    auto *sl = layout.getStructLayout(st);
                    unsigned bitOff = 0;
                    auto *ft0 = st->getElementType(0);
                    expr acc = self(self,
                                    z3::concat(base.extract(127, 32),
                                               (base.extract(31, 0) + bv(sl->getElementOffset(0), 32)).simplify()).simplify(),
                                    ft0, baseBit);
                    bitOff += bits(ft0);
                    for (unsigned i = 1; i < st->getNumElements(); ++i) {
                        auto *ft = st->getElementType(i);
                        auto fp = z3::concat(base.extract(127, 32),
                                             (base.extract(31, 0) + bv(sl->getElementOffset(i), 32)).simplify()).simplify();
                        acc = z3::concat(self(self, fp, ft, baseBit + bitOff), acc);
                        bitOff += bits(ft);
                    }
                    return acc.simplify();
                } else if (auto *arr = dyn_cast<ArrayType>(ty)) {
                    auto *et = arr->getElementType();
                    unsigned ew = bits(et);
                    auto esz = sizeOf(et);
                    expr acc = self(self, base, et, baseBit);
                    for (unsigned i = 1; i < arr->getNumElements(); ++i) {
                        auto ep = z3::concat(base.extract(127, 32),
                                             (base.extract(31, 0) + bv(i * esz, 32)).simplify()).simplify();
                        acc = z3::concat(self(self, ep, et, baseBit + i * ew), acc);
                    }
                    return acc.simplify();
                } else if (ty->isIntegerTy(64)) {
                    auto [raw, ptr] = s.mem.loadRawOrPointer(base, [&](auto cond, auto why) { limit(cond, why); });
                    if (ptr)
                        loadedPtrs.insert_or_assign(baseBit, *ptr);
                    return raw;
                } else {
                    bool pointer = ty->isPointerTy();
                    unsigned fw = bits(ty), fn = pointer ? 8 : (fw + 7) / 8;
                    return resize(s.mem.load(base, fn, pointer, [&](auto cond, auto why) { limit(cond, why); }, &forwarded), fw);
                }
            };
            output(loadAgg(loadAgg, p, valTy, 0));
            if (!loadedPtrs.empty())
                frame().aggPtrs.insert_or_assign(current, std::move(loadedPtrs));
            else
                frame().aggPtrs.erase(current);
        } else {
            bool pointer = valTy->isPointerTy();
            auto w = bits(valTy), n = pointer ? 8 : (w + 7) / 8;
            checkVaRead(*inst);
            check(s.mem.valid(p, n, inst->getAlign().value(), false), "invalid read");
            if (s.mem.hasSetjmpClobbered())
                check(!s.mem.isSetjmpClobbered(p), "read of non-volatile local modified before longjmp");
            if (s.threads.workers.size()>1 && !visibility.privateSlot(inst->getPointerOperand())) {
                if (inst->isAtomic()) {
                    auto ord = inst->getOrdering();
                    bool acq = isAcquireOrder(ord);
                    uint64_t addr;
                    auto p64 = resize(p, 64).simplify();
                    if (ord != llvm::AtomicOrdering::SequentiallyConsistent) {
                        if (p64.is_numeral_u64(addr)) {
                            for (const auto &[a, sz] : s.threads.moTainted) {
                                if (a < addr + n && addr < a + sz)
                                    need(false, "unsupported weak atomic aliasing");
                            }
                            for (const auto &[sp, sn] : s.threads.moSymbolicAtomics) {
                                auto overlap = (sn != 0 && z3::ult(sp, bv(addr + n, 64)) &&
                                                z3::ult(bv(addr, 64), (sp + sn).simplify())).simplify();
                                need(!possible(s.guard && overlap), "unsupported weak atomic aliasing");
                            }
                            for (const auto &[key, _] : s.threads.moHistory) {
                                if (key != std::make_pair(addr, uint64_t(n)) &&
                                    key.first < addr + n && addr < key.first + key.second)
                                    need(false, "unsupported mixed-width weak atomic load");
                            }
                        } else {
                            auto pEnd = (p64 + bv(n, 64)).simplify();
                            for (const auto &[key, _] : s.threads.moHistory) {
                                auto overlap = (z3::ult(p64, bv(key.first + key.second, 64)) &&
                                                z3::ult(bv(key.first, 64), pEnd)).simplify();
                                need(!possible(s.guard && overlap), "unsupported symbolic weak atomic load");
                            }
                            for (const auto &[a, sz] : s.threads.moTainted) {
                                auto overlap = (z3::ult(p64, bv(a + sz, 64)) &&
                                                z3::ult(bv(a, 64), pEnd)).simplify();
                                need(!possible(s.guard && overlap), "unsupported symbolic weak atomic load");
                            }
                            for (const auto &[sp, sn] : s.threads.moSymbolicAtomics) {
                                auto overlap = (sn != 0 && z3::ult(p64, (sp + sn).simplify()) &&
                                                z3::ult(sp, pEnd)).simplify();
                                need(!possible(s.guard && overlap), "unsupported symbolic weak atomic load");
                            }
                        }
                    }
                    if (ord != llvm::AtomicOrdering::SequentiallyConsistent &&
                        p64.is_numeral_u64(addr) &&
                        s.threads.moHistory.count({addr, n})) {
                        const auto &hist = s.threads.moHistory.at({addr, n});
                        const auto &curClk = s.threads.workers[s.threads.active].clock;
                        std::vector<size_t> readable;
                        for (size_t k = 0; k < hist.size(); ++k) {
                            if (hist[k].pointer != pointer || hist[k].width != w)
                                continue;
                            bool shadowed = false;
                            for (size_t j = k + 1; j < hist.size(); ++j) {
                                if (hist[j].stamp <= curClk.stamps[hist[j].writer]) {
                                    shadowed = true;
                                    break;
                                }
                            }
                            if (!shadowed)
                                readable.push_back(k);
                        }
                        if (!readable.empty()) {
                            // Branch over all modification-order-coherent writes for weak atomics,
                            // running race checking, access history, and clock updates on every branch.
                            auto applyRead = [&](const auto &entry) {
                                auto &wkr = s.threads.workers[s.threads.active];
                                if (entry.hasRelease) {
                                    if (acq) wkr.clock.acquire(entry.releaseClock);
                                    else if (!wkr.pendingAcquire) wkr.pendingAcquire = entry.releaseClock;
                                    else wkr.pendingAcquire->acquire(entry.releaseClock);
                                }
                                access(p, n, true, false, true, false, false);
                            };
                            if (readable.size() > 1) {
                                State base = s;
                                for (size_t ri = 1; ri < readable.size(); ++ri) {
                                    need(pending.size() < maxPaths, "path budget");
                                    s = base;
                                    auto e = s.threads.moHistory.at({addr, n})[readable[ri]];
                                    applyRead(e);
                                    s.frames.back().values.insert_or_assign(current, resize(e.value, w));
                                    s.reschedule = true;
                                    pending.push_back(std::move(s));
                                }
                                s = std::move(base);
                            }
                            auto chosen = s.threads.moHistory.at({addr, n})[readable[0]];
                            applyRead(chosen);
                            output(resize(chosen.value, w));
                            return true;
                        }
                    }
                    if (acq)
                        acquireAt(p, n);
                    access(p, n, true, false, true, acq, false);
                } else {
                    access(p, n, true, false, false);
                }
            }
            auto value = resize(s.mem.load(p, n, pointer, [&](auto cond, auto why) { limit(cond, why); }, &forwarded), w);
            // A loop summary substitutes into terms and needs to see all of them.
            bool transparent = pointer || value.is_numeral() || writes || sampling || summarizing;
            output(!transparent && s.mem.selectsTable(p, n) ? tables.name(value.simplify()) : value);
        }
    } else if (auto *inst = dyn_cast<VAArgInst>(current)) {
        need(!vaList.aggregate, "unsupported va_arg lowering for this target");
        auto ap = arg(0);
        check(s.mem.valid(ap, 8, 8, true), "invalid va_list");
        if (s.threads.workers.size() > 1)
            access(ap, 8, true, true, false);
        auto cur = s.mem.load(ap, 8, true, [&](auto cond, auto why) { limit(cond, why); });
        checkReadable(ap);
        check(s.mem.valid(cur, 8, 8, false), "va_arg out of bounds");
        auto *ty = inst->getType();
        bool pointer = ty->isPointerTy();
        unsigned w = bits(ty), n = pointer ? 8 : (w + 7) / 8;
        need(pointer || n <= 8, "wide va_arg type");
        bool unknownOrigin = false;
        s.mem.eachRegion(cur, [&](unsigned i, const expr &match) {
            if (!s.varargTypes.count(uint64_t(i + 1)) && possible(s.guard && match))
                unknownOrigin = true;
        });
        need(!unknownOrigin, "unknown va_list origin");
        auto kind = pointer ? varargs::Pointer : ty->isFloatingPointTy() ? varargs::Floating : varargs::Integer;
        checkVaRequest(cur, {kind, w, std::nullopt, -1, nullptr});
        auto val = resize(s.mem.load(cur, n, pointer, [&](auto cond, auto why) { limit(cond, why); }), w);
        auto next = s.mem.advance(cur, bv(8, 128), [&](auto cond, auto why) { check(cond, why); });
        writeMem(ap, next, true);
        output(val);
    } else if (auto *inst = dyn_cast<GEPOperator>(current)) {
        checkVaAdvance(*inst);
        output(address(*inst));
    } else if (auto *inst = dyn_cast<FCmpInst>(current)) {
        output(fpCompare(inst->getPredicate(), fp(arg(0)), fp(arg(1))));
    } else if (current->getOpcode() == Instruction::FNeg) {
        auto x = arg(0);
        auto top = width(x)-1;
        output(z3::concat(~x.extract(top,top), x.extract(top-1,0)));
    } else if (auto *inst = dyn_cast<ICmpInst>(current)) {
        auto a = arg(0), b = arg(1);
        if (inst->getOperand(0)->getType()->isPointerTy() && !inst->isEquality())
            check(a.extract(63, 32) == b.extract(63, 32), "comparison of unrelated pointers");
        if (inst->getOperand(0)->getType()->isPointerTy()) {
            if (inst->isEquality()) {
                auto aId = a.extract(63, 32), bId = b.extract(63, 32);
                auto aInvalid = aId == bv(UINT32_MAX, 32), bInvalid = bId == bv(UINT32_MAX, 32);
                auto eq = sameAddress(a, b) &&
                          (!(aInvalid && bInvalid) || a.extract(127, 96) == b.extract(127, 96));
                output(bit(inst->getPredicate() == CmpInst::ICMP_EQ ? eq : !eq));
                return true;
            }
            a = resize(a, 64);
            b = resize(b, 64);
        }
        // Rewrite single-use quotients before bind splits or widens the comparison.
        auto singleDivision = [](const Value *v) {
            auto *op = dyn_cast<BinaryOperator>(v);
            return op && op->getOpcode() == Instruction::UDiv && op->hasOneUse();
        };
        auto pred = inst->getPredicate();
        if (CmpInst::isUnsigned(pred) &&
            ((singleDivision(inst->getOperand(0)) && unsignedQuotient(a)) ||
             (singleDivision(inst->getOperand(1)) && unsignedQuotient(b)))) {
            if (pred == CmpInst::ICMP_UGT || pred == CmpInst::ICMP_UGE)
                std::swap(a,b);
            output(math::bit(ordered(a,b,CmpInst::isStrictPredicate(pred))));
        } else {
            output(integerCompare(pred,a,b));
        }
    } else if (auto *inst = dyn_cast<BinaryOperator>(current)) {
        auto *wrap = dyn_cast<OverflowingBinaryOperator>(inst);
        if (pointerDifference(inst)) {
            auto left = eval(cast<PtrToIntOperator>(inst->getOperand(0))->getPointerOperand());
            auto right = eval(cast<PtrToIntOperator>(inst->getOperand(1))->getPointerOperand());
            check(left.extract(127,32) == right.extract(127,32) &&
                  s.mem.valid(left,0,1,false) && s.mem.valid(right,0,1,false),
                  "difference outside same array");
            output(binary(Instruction::Sub, resize(left.extract(31,0),64), resize(right.extract(31,0),64),
                          wrap && wrap->hasNoSignedWrap(), wrap && wrap->hasNoUnsignedWrap(), verify));
            return true;
        }
        auto a = arg(0), b = arg(1);
        if (inst->getType()->isFloatingPointTy()) {
            auto x = fp(a), y = fp(b);
            switch (inst->getOpcode()) {
            case Instruction::FAdd: output(fpBits(x+y)); break;
            case Instruction::FSub: output(fpBits(x-y)); break;
            case Instruction::FMul: output(fpBits(x*y)); break;
            case Instruction::FDiv: output(fpBits(x/y)); break;
            default: throw std::domain_error("floating-point operation");
            }
            return true;
        }
        if (auto *disjoint = dyn_cast<PossiblyDisjointInst>(inst))
            if (disjoint->isDisjoint())
                check((a & b) == 0, "disjoint operands");
        auto value = binary(inst->getOpcode(), a, b, wrap && wrap->hasNoSignedWrap(),
                            wrap && wrap->hasNoUnsignedWrap(), verify);
        if (auto *exact = dyn_cast<PossiblyExactOperator>(inst); exact && exact->isExact()) {
            switch (inst->getOpcode()) {
            case Instruction::SDiv:
                check(z3::srem(a, b) == 0,
                      pointerDifference(inst->getOperand(0)) ? "inexact pointer distance" : "inexact exact division");
                break;
            case Instruction::UDiv:
                check(z3::urem(a, b) == 0, "inexact exact division");
                break;
            case Instruction::LShr:
            case Instruction::AShr:
                check(z3::shl(value, b) == a, "inexact exact shift");
                break;
            default:
                throw std::domain_error("exact division or shift");
            }
        }
        if (inst->getOpcode() == Instruction::Sub && width(value)>=32)
            wideSubtraction=true;
        if (inst->getOpcode() == Instruction::URem && remainders.size() < 16) {
            auto rem = value.simplify();
            uint64_t d;
            if (rem.is_app() && (rem.decl().decl_kind() == Z3_OP_BUREM_I ||
                                 rem.decl().decl_kind() == Z3_OP_BUREM) &&
                rem.arg(0).is_const() && rem.arg(0).decl().decl_kind() == Z3_OP_UNINTERPRETED &&
                rem.arg(1).is_numeral_u64(d) && d &&
                std::none_of(remainders.begin(), remainders.end(),
                             [&](const expr &prior) { return z3::eq(prior, rem); }))
                remainders.push_back(rem);
        }
        output(value);
    } else if (auto *inst = dyn_cast<CastInst>(current)) {
        auto op = inst->getOpcode();
        if (op == Instruction::PtrToInt) {
            // Keep fast pointer-difference path when used solely in subtraction; otherwise materialize integer address.
            if (inst->hasOneUse() && pointerDifference(*inst->user_begin()))
                return true;
            output(resize(s.mem.ptrToInt(arg(0), [&](auto cond, auto why) { limit(cond, why); }),
                          bits(inst->getType())));
            return true;
        }
        if (op == Instruction::IntToPtr) {
            output(s.mem.intToPtr(arg(0), [&](auto cond, auto why) { limit(cond, why); }));
            return true;
        }
        if (op == Instruction::BitCast && !inst->getType()->isPointerTy() &&
            !inst->getSrcTy()->isPointerTy() && bits(inst->getType()) == bits(inst->getSrcTy())) {
            output(arg(0));
            return true;
        }
        if (inst->getSrcTy()->isFloatingPointTy() || inst->getType()->isFloatingPointTy()) {
            auto x = arg(0);
            auto w = bits(inst->getType());
            if (op == Instruction::FPToSI || op == Instruction::FPToUI) {
                auto it = conversions.find(x.id());
                if (it != conversions.end() && z3::eq(it->second.encoded, x) &&
                    it->second.isSigned == (op == Instruction::FPToSI) &&
                    width(it->second.original) == w) {
                    ++roundTrips;
                    output(it->second.original);
                    return true;
                }
            }
            auto result = fpCast(op, x, w, verify).simplify();
            // Within the significand width including the implicit bit, all integer inputs convert without rounding.
            if ((op == Instruction::SIToFP || op == Instruction::UIToFP) &&
                width(x) <= (w == 32 ? 24u : 53u))
                conversions.emplace(result.id(), ExactConversion{result, x, op == Instruction::SIToFP});
            output(result);
            return true;
        }
        need(op == Instruction::ZExt || op == Instruction::SExt || op == Instruction::Trunc,
             "unsupported cast");
        output(resize(arg(0), bits(inst->getType()), op == Instruction::SExt));
    } else if (auto *inst = dyn_cast<SelectInst>(current)) {
        auto cond = arg(0) != 0;
        output(z3::ite(cond, arg(1), arg(2)));
        auto itT = frame().aggPtrs.find(inst->getTrueValue());
        auto itF = frame().aggPtrs.find(inst->getFalseValue());
        if (itT != frame().aggPtrs.end() || itF != frame().aggPtrs.end()) {
            need(itT != frame().aggPtrs.end() && itF != frame().aggPtrs.end() &&
                 itT->second.size() == itF->second.size(), "mixed pointer and integer aggregate select");
            std::map<unsigned, expr> merged;
            for (auto &[off, pt] : itT->second) {
                auto pf = itF->second.find(off);
                need(pf != itF->second.end(), "mixed pointer and integer aggregate select");
                merged.emplace(off, z3::ite(cond, pt, pf->second).simplify());
            }
            frame().aggPtrs.insert_or_assign(current, std::move(merged));
        } else {
            frame().aggPtrs.erase(current);
        }
    } else if (auto *inst = dyn_cast<ExtractValueInst>(current)) {
        auto [bitOff, fieldTy] = aggregateSlice(inst->getAggregateOperand()->getType(), inst->getIndices());
        unsigned total = bits(inst->getAggregateOperand()->getType()), fw = bits(fieldTy);
        need(TmcCore_aggregateBounds(bitOff, fw, total), "aggregate slice bounds");
        if (auto it = frame().aggPtrs.find(inst->getAggregateOperand()); it != frame().aggPtrs.end()) {
            std::map<unsigned, expr> sub;
            for (auto &[off, p] : it->second) {
                if (off >= bitOff && off + 64 <= bitOff + fw) {
                    need(fieldTy->isAggregateType(), "pointer representation read as integer");
                    sub.emplace(off - bitOff, p);
                }
            }
            if (!sub.empty())
                frame().aggPtrs.insert_or_assign(current, std::move(sub));
            else
                frame().aggPtrs.erase(current);
        } else {
            frame().aggPtrs.erase(current);
        }
        bool anyUndef = false;
        if (isa<UndefValue>(inst->getAggregateOperand())) {
            anyUndef = true;
        } else if (auto it = frame().undefBits.find(inst->getAggregateOperand()); it != frame().undefBits.end()) {
            for (unsigned i = bitOff; i < bitOff + fw && i < it->second.size(); ++i)
                if (it->second[i])
                    anyUndef = true;
        }
        if (anyUndef)
            frame().undefValues.insert(current);
        else
            frame().undefValues.erase(current);
        output(arg(0).extract(bitOff + fw - 1, bitOff).simplify());
    } else if (auto *inst = dyn_cast<InsertValueInst>(current)) {
        auto [bitOff, fieldTy] = aggregateSlice(inst->getType(), inst->getIndices());
        unsigned total = bits(inst->getType()), fw = bits(fieldTy);
        need(TmcCore_aggregateBounds(bitOff, fw, total), "aggregate slice bounds");
        auto agg = arg(0), ins = arg(1);
        need(width(ins) == fw, "insertvalue width");
        expr res = ins;
        if (bitOff > 0)
            res = z3::concat(res, agg.extract(bitOff - 1, 0));
        if (bitOff + fw < total)
            res = z3::concat(agg.extract(total - 1, bitOff + fw), res);
        std::map<unsigned, expr> nextPtrs;
        if (auto it = frame().aggPtrs.find(inst->getAggregateOperand()); it != frame().aggPtrs.end()) {
            for (auto &[off, p] : it->second)
                if (off + 64 <= bitOff || off >= bitOff + fw)
                    nextPtrs.emplace(off, p);
        }
        if (auto it = frame().aggPtrs.find(inst->getInsertedValueOperand()); it != frame().aggPtrs.end()) {
            for (auto &[off, p] : it->second)
                nextPtrs.emplace(bitOff + off, p);
        }
        if (!nextPtrs.empty())
            frame().aggPtrs.insert_or_assign(current, std::move(nextPtrs));
        else
            frame().aggPtrs.erase(current);
        std::vector<bool> mask(total, false);
        if (isa<UndefValue>(inst->getAggregateOperand()))
            mask.assign(total, true);
        else if (auto it = frame().undefBits.find(inst->getAggregateOperand()); it != frame().undefBits.end())
            mask = it->second;
        bool insUndef = isa<UndefValue>(inst->getInsertedValueOperand()) ||
                        frame().undefValues.count(inst->getInsertedValueOperand());
        for (unsigned i = bitOff; i < bitOff + fw; ++i)
            mask[i] = insUndef;
        if (std::any_of(mask.begin(), mask.end(), [](bool b) { return b; }))
            frame().undefBits.insert_or_assign(current, std::move(mask));
        else
            frame().undefBits.erase(current);
        frame().undefValues.erase(current);
        output(res.simplify());
    } else if (auto *inst = dyn_cast<CallInst>(current)) {
        auto *f = inst->getCalledFunction();
        need(!inst->hasOperandBundles() || (f && f->getIntrinsicID() == Intrinsic::assume),
             "operand bundle");
        std::vector<expr> arguments;
        std::vector<std::map<unsigned, expr>> argPtrs;
        for (auto &a : inst->args()) {
            arguments.push_back(eval(a));
            if (auto it = frame().aggPtrs.find(a.get()); it != frame().aggPtrs.end())
                argPtrs.push_back(it->second);
            else
                argPtrs.emplace_back();
        }
        if (!f)
            dispatch(*inst, arguments, argPtrs);
        else if (f->isDeclaration()) {
            external(*inst, *f, arguments);
            if (s.frames.empty())
                return false;
        } else
            push(f, inst, arguments, argPtrs);
    } else if (auto *inst = dyn_cast<ReturnInst>(current)) {
        auto *dest = frame().caller;
        auto id = frame().invocation, epoch = frame().syncAtEntry;
        auto onceKey = frame().onceFinish;
        std::optional<expr> result;
        std::map<unsigned, expr> retPtrs;
        if (auto *rv = inst->getReturnValue()) {
            result = arg(0);
            if (auto it = frame().aggPtrs.find(rv); it != frame().aggPtrs.end())
                retPtrs = it->second;
        }
        for (auto &p : frame().locals)
            s.mem.release(p);
        s.frames.pop_back();
        if (onceKey) {
            auto &once = s.threads.onces.at(*onceKey);
            once.state = 2;
            once.owner.reset();
            once.doneClock = s.threads.workers[s.threads.active].clock;
            ++s.syncEpoch;
            bind(dest, bv(0, 32));
            return true;
        }
        if (!dest) {
            if (s.threads.active) {
                need(result && width(*result)==128,"thread result");
                finishWorker(*result);
            }
            return false;
        }
        if (result) {
            bind(dest, *result);
            if (!retPtrs.empty())
                frame().aggPtrs.insert_or_assign(dest, std::move(retPtrs));
            else
                frame().aggPtrs.erase(dest);
        }
        collect(id, epoch, dest, result.has_value());
    } else if (auto *inst = dyn_cast<BranchInst>(current)) {
        if (inst->isUnconditional())
            enter(inst->getSuccessor(0), inst->getParent());
        else {
            auto cond = (eval(inst->getCondition()) != 0).simplify();
            if (inArm) {
                enter(continuation(inst->getParent()) ? passGuard(*inst) : splitLeaving(*inst),inst->getParent());
                return true;
            }
            if (induct && s.threads.workers.size()==1 && summarize(*inst))
                return true;
            // Continuing directly along the current path requires neither re-querying nor copying state.
            if (cond.is_true() || cond.is_false())
                takeEdge(inst->getSuccessor(cond.is_true() ? 0 : 1), inst->getParent());
            else if (!join(*inst, cond)) {
                auto *yes = inst->getSuccessor(0), *no = inst->getSuccessor(1);
                Edges edges{{cond,yes},{!cond,no}};
                if (((!checkedArm(yes) && !checkedArm(no)) || !joinArms(inst->getParent(),edges)) &&
                    !mergeDecisions(*inst,cond) &&
                    ((!armLeavesLoop(yes) && !armLeavesLoop(no)) || !joinArms(inst->getParent(),edges)))
                    choose(edges);
            }
        }
    } else if (auto *inst = dyn_cast<SwitchInst>(current)) {
        auto value = eval(inst->getCondition());
        Edges edges;
        std::unordered_map<const BasicBlock *,size_t> index;
        auto add = [&](const expr &when,const BasicBlock *dest) {
            if (when.is_false())
                return;
            auto [it,fresh] = index.emplace(dest,edges.size());
            if (fresh)
                edges.emplace_back(when,dest);
            else
                edges[it->second].first = edges[it->second].first || when;
        };
        auto rest = ctx.bool_val(true);
        for (auto &c : inst->cases()) {
            auto match = (value == eval(c.getCaseValue())).simplify();
            if (match.is_true()) {
                takeEdge(c.getCaseSuccessor(),inst->getParent());
                return true;
            }
            if (!match.is_false()) {
                add(match,c.getCaseSuccessor());
                rest = rest && !match;
            }
        }
        add(rest.simplify(),inst->getDefaultDest());
        if (edges.size()==1)
            takeEdge(edges.front().second,inst->getParent());
        else if (!joinArms(inst->getParent(),edges))
            choose(edges);
    } else
        throw std::domain_error("instruction: " + string(current->getOpcodeName()));
    return true;
}

bool Program::ensureLinked() {
    if (linked)
        return true;
    if (stats)
        writeDiag("llvm link units=" + std::to_string(files.size()) + "\n");
    SMDiagnostic diagnostic;
    std::vector<std::pair<string, Function *>> localFirst;
    for (const auto &path : files) {
        auto input = parseIRFile(path,diagnostic,context);
        if (!input) {
            std::string errBuf;
            raw_string_ostream errStream(errBuf);
            diagnostic.print("tmc-ir", errStream);
            writeDiag(errBuf);
            return false;
        }
        // Reject definitions of reserved verification assertions/assumptions before linking replaces them.
        for (auto name : {"__CPROVER_assert","__CPROVER_assume",
                          "__CPROVER_atomic_begin","__CPROVER_atomic_end",
                          "__CPROVER_r_ok","__CPROVER_w_ok","__CPROVER_OBJECT_SIZE",
                          "__CPROVER_POINTER_OFFSET","__CPROVER_SAME_OBJECT","__CPROVER_same_object",
                          "__CPROVER_LIVE_OBJECT","__CPROVER_live_object",
                          "__CPROVER_havoc_object","__CPROVER_havoc_slice",
                          "__CPROVER_is_fresh","__CPROVER_precondition",
                          "__tmc_assigns_begin","__tmc_assigns_allow","__tmc_assigns_allow_whole","__tmc_assigns_end",
                          "__tmc_unsupported_quantifier",
                          "__tmc.row","\01__tmc.row",
                          "__tmc.freeze","\01__tmc.freeze",
                          "__tmc.volatile","\01__tmc.volatile"}) {
            auto *symbol = input->getNamedValue(name);
            if (symbol && (!isa<Function>(symbol) || !symbol->isDeclaration())) {
                writeDiag("reserved verification function: " + string(name) + "\n");
                return false;
            }
        }
        for (auto &f : *input) {
            if (f.isDeclarationForLinker())
                continue;
            auto &defined = definitions[f.getName().str()];
            ++defined.count;
            defined.local = defined.local || f.hasLocalLinkage();
            defined.first = defined.first || !linked;
            if (!linked && f.hasLocalLinkage())
                localFirst.emplace_back(f.getName().str(), &f);
        }
        if (!linked)
            linked = std::move(input);
        else if (Linker::linkModules(*linked,std::move(input)))
            return false;
    }
    for (auto &[name, f] : localFirst)
        definitions[name].linkedName = f->getName().str();
    std::string errBuf;
    raw_string_ostream errStream(errBuf);
    if (!linked || verifyModule(*linked, &errStream)) {
        writeDiag(errBuf);
        return false;
    }
    return true;
}

// The entry is what the first file calls by that name; other units only count if the first one does not define it.
Function *Program::findEntry(Module &module, const string &name) const {
    auto it = definitions.find(name);
    if (it == definitions.end()) {
        writeDiag("entry not defined: " + name + "\n");
        return nullptr;
    }
    const auto &defined = it->second;
    if (!defined.first && defined.local && defined.count > 1) {
        writeDiag("ambiguous entry: " + name + " is defined in several units, and static in at least one of them\n");
        return nullptr;
    }
    auto *entry = module.getFunction(defined.linkedName.empty() ? name : defined.linkedName);
    if (!entry || entry->isDeclaration()) {
        writeDiag("entry not defined: " + name + "\n");
        return nullptr;
    }
    if (auto *other = module.getFunction(name); other && other != entry) {
        other->setName(name + ".other");
        entry->setName(name);
    }
    return entry;
}

int Program::driver(const string &name, std::ostream &out) {
    retired.reset();
    if (!ensureLinked())
        return 2;
    // Clone the linked module only for multi-entry runs so internalize and GlobalDCE do not strip other entries.
    auto module = shared ? CloneModule(*linked) : std::move(linked);
    auto *entry = findEntry(*module, name);
    if (!entry)
        return 2;
    need(!module->getGlobalVariable("llvm.global_ctors") &&
             !module->getGlobalVariable("llvm.global_dtors"), "global constructors or destructors");
    // Trace post-link references, retaining targets referenced from function tables and global initializers.
    auto count = module->size();
    // Static or inline entries are discardable; keep them alive so GlobalDCE cannot free the function verified below.
    entry->setLinkage(GlobalValue::ExternalLinkage);
    internalizeModule(*module, [&](const GlobalValue &g) { return &g == entry; });
    ModuleAnalysisManager analyses;
    GlobalDCEPass().run(*module, analyses);
    ctype::provideTables(*module);
    // Lower llvm.objectsize calls referenced by fortified stdlib functions using LLVM's rules.
    SmallVector<IntrinsicInst *> sizes;
    for (auto &f : *module)
        if (f.getIntrinsicID() == Intrinsic::objectsize)
            for (auto *user : f.users())
                if (auto *inst = dyn_cast<IntrinsicInst>(user))
                    sizes.push_back(inst);
    for (auto *inst : sizes) {
        auto *value = lowerObjectSizeCall(inst, module->getDataLayout(), nullptr, true);
        inst->replaceAllUsesWith(value);
        inst->eraseFromParent();
    }
    {
        std::string errBuf;
        raw_string_ostream errStream(errBuf);
        if (verifyModule(*module, &errStream)) {
            writeDiag(errBuf);
            return 2;
        }
    }
    if (stats)
        writeDiag("llvm functions=" + std::to_string(count) + " retained=" + std::to_string(module->size()) + "\n");
    // Line number edits do not affect verification; keep debug locations in the executed IR for counterexamples.
    auto fingerprint = [&] {
        auto copy = CloneModule(*module);
        copy->setSourceFileName("");
        StripDebugInfo(*copy);
        SmallVector<char, 0> data;
        raw_svector_ostream stream(data);
        WriteBitcodeToFile(*copy, stream);
        return digest(string_view(data.data(), data.size()));
    }();
    string cachedQual;
    if (knownSlice(sliceKey(stamp, name, fingerprint), &cachedQual)) {
        if (stats)
            writeDiag("llvm slice hit\n");
        out << "HIT " << name << (cachedQual.empty() ? "" : " (" + cachedQual + ")") << "\n" << fingerprint << "\n";
        return 0;
    }
    struct Exploration {
        std::unique_ptr<Module> module; // The machine refers to its functions.
        Machine machine;
        Exploration(std::unique_ptr<Module> m, const string &bound, bool stats)
            : module(std::move(m)),
              machine(module->getDataLayout(), std::stoul(bound), stats, StringRef(bound).ends_with("i")) {}
    };
    auto exploration = std::make_shared<Exploration>(std::move(module), bound, stats);
    retired = exploration;
    auto &machine = exploration->machine;
    struct Report {
        const Machine &machine;
        ~Report() { machine.report(); }
    } report{machine};
    try {
        machine.run(*exploration->module, entry);
    } catch (const std::domain_error &e) {
        string why = e.what();
        bool exhausted = why.find("budget") != string::npos || why.find("timeout") != string::npos;
        throw std::domain_error(why + (exhausted ? machine.budgetHint() : ""));
    }
    out << "PASS " << name << " (" << machine.verdictQualifier() << ")\n" << fingerprint << "\n";
    return 0;
}
} // namespace ir

int ir::Program::runEntry(const std::string &name, std::ostream &out) {
    try {
        return driver(name, out);
    } catch (const ir::Failure &e) {
        out << "FAIL " << name << "\nTrace for " << name << "\n" << e.reason;
        return 10;
    } catch (const std::domain_error &e) {
        out << "UNKNOWN " << name << " (" << e.what() << ")\n";
        return 124;
    } catch (const std::exception &e) {
        writeDiag(string("tmc-ir: ") + e.what() + "\n");
        return 2;
    }
}
