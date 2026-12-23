// A compound condition such as `a || b && c` becomes a chain of branches that share their targets. Exploring each edge
// separately multiplies paths on every loop iteration, although the chain changes nothing but which target is taken.
// Evaluate such blocks once each, under the condition that reaches them, and leave one path per target.

namespace {
// Casts between pointers and integers record facts about the object in the memory state, even on an unreachable edge.
bool castsAddress(const Value *value, unsigned depth = 16) {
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
// Pure computation only: nothing here may write, allocate, synchronize, assume, or assert.
bool decisionInstruction(const Instruction &inst) {
    if (castsAddress(&inst))
        return false;
    if (auto *load = dyn_cast<LoadInst>(&inst))
        return load->isSimple();
    if (auto *call = dyn_cast<CallInst>(&inst)) {
        auto *f = call->getCalledFunction();
        return f && !call->hasOperandBundles() &&
               (isa<WithOverflowInst>(call) || f->getIntrinsicID()==Intrinsic::expect);
    }
    return isa<PHINode, BranchInst, CmpInst, BinaryOperator, CastInst, SelectInst, GetElementPtrInst,
               ExtractValueInst>(inst);
}
// Merging truth values keeps the state as concrete as before; merging other values could make addresses symbolic.
bool mergeablePhis(const BasicBlock *block) {
    return llvm::all_of(block->phis(), [](const PHINode &phi) { return phi.getType()->isIntegerTy(1); });
}
} // namespace

// Collect, in execution order, the blocks entered only from this branch or from earlier blocks of the collection.
const std::vector<const BasicBlock *> &Machine::decisionBlocks(const BasicBlock *from) {
    auto [slot, fresh] = decisions.try_emplace(from);
    auto &blocks = slot->second;
    if (!fresh)
        return blocks;
    auto &info = *loops.at(frame().function);
    auto *loop = info.getLoopFor(from);
    std::set<const BasicBlock *> inside{from};
    std::vector<const BasicBlock *> order{from};
    // Traps are checked in place, so they are not successors.
    auto successors = [&](const BasicBlock *block) {
        std::vector<const BasicBlock *> out;
        if (auto *next = block==from ? nullptr : continuation(block))
            out.push_back(next);
        else
            for (auto *next : llvm::successors(block))
                out.push_back(next);
        return out;
    };
    auto absorbable = [&](const BasicBlock *block) {
        bool hazard = !isa<BranchInst>(block->getTerminator()) || !llvm::all_of(*block, decisionInstruction);
        return TmcCore_arm(info.getLoopFor(block)==loop, info.isLoopHeader(block), block==from, false, true, hazard)==1 &&
               mergeablePhis(block) &&
               llvm::all_of(predecessors(block), [&](const BasicBlock *p) { return inside.count(p)>0; });
    };
    auto incoming = [&](bool absorbed) {
        std::map<const BasicBlock *, unsigned> edges;
        for (auto *block : order)
            for (auto *next : successors(block))
                if (absorbed || !inside.count(next))
                    ++edges[next];
        return edges;
    };
    constexpr size_t limit = 64;
    for (bool grown = true; grown && order.size() < limit;) {
        grown = false;
        if (incoming(false).size()==1)
            break; // Every path meets again here.
        for (size_t i=0; i<order.size() && !grown; ++i)
            for (auto *next : successors(order[i]))
                if (!inside.count(next) && absorbable(next)) {
                    inside.insert(next);
                    order.push_back(next);
                    grown = true;
                    break;
                }
    }
    // Worthwhile only if several edges meet at some block, inside or just behind the collection.
    if (llvm::any_of(incoming(true), [](const auto &edge) { return edge.second>1 && mergeablePhis(edge.first); }))
        blocks.assign(order.begin()+1, order.end());
    return blocks;
}

expr Machine::anyArrival(const Arrivals &edges) {
    auto any = edges.front().when;
    for (size_t i=1; i<edges.size(); ++i)
        any = any || edges[i].when;
    return any.simplify();
}

// Arrival conditions are mutually exclusive, and every incoming value was computed in this same frame.
void Machine::bindArrivals(const BasicBlock *dest, const Arrivals &edges) {
    if (edges.size()==1) {
        enter(dest, edges.front().from);
        return;
    }
    countIteration(dest, edges.front().from);
    std::vector<std::pair<const PHINode *, expr>> merged;
    for (auto &phi : dest->phis()) {
        auto value = eval(phi.getIncomingValueForBlock(edges.back().from));
        for (size_t i=edges.size()-1; i-->0;)
            value = z3::ite(edges[i].when, eval(phi.getIncomingValueForBlock(edges[i].from)), value);
        merged.emplace_back(&phi, value);
    }
    for (auto &[phi, value] : merged)
        bind(phi, value);
    frame().pc = &*dest->getFirstNonPHIIt();
    frame().origin = edges.front().from;
}

bool Machine::mergeDecisions(const BranchInst &branch, const expr &cond) {
    if (!combineReturns || s.threads.workers.size()!=1 || sampling || writes ||
        !s.jumpBufs.empty() || !s.freshRegions.empty())
        return false;
    auto *from = branch.getParent();
    const auto &blocks = decisionBlocks(from);
    if (blocks.empty())
        return false;
    const auto before = s;
    std::map<const BasicBlock *, Arrivals> arrivals;
    std::vector<const BasicBlock *> targets;
    auto send = [&](const BasicBlock *source, const BasicBlock *dest, const expr &when) {
        auto condition = when.simplify();
        if (condition.is_false())
            return;
        auto &edges = arrivals[dest];
        if (edges.empty())
            targets.push_back(dest);
        edges.push_back({source, condition});
    };
    send(from, branch.getSuccessor(0), cond);
    send(from, branch.getSuccessor(1), !cond);
    try {
        for (auto *block : blocks) {
            auto found = arrivals.find(block);
            if (found==arrivals.end())
                continue;
            auto reached = anyArrival(found->second);
            s.guard = (before.guard && reached).simplify();
            bindArrivals(block, found->second);
            auto *end = cast<BranchInst>(block->getTerminator());
            while (frame().pc!=end)
                need(execute(true), "unexpected return during decision");
            consumeStep();
            current = end;
            if (end->isUnconditional()) {
                send(block, end->getSuccessor(0), reached);
            } else if (continuation(block)) {
                send(block, passGuard(*end), reached);
            } else {
                auto taken = eval(end->getCondition())!=0;
                send(block, end->getSuccessor(0), reached && taken);
                send(block, end->getSuccessor(1), reached && !taken);
            }
        }
    } catch (const Timeout &) {
        throw;
    } catch (const std::domain_error &) {
        // The blocks had no effect, so exploring the edges one by one is still possible.
        s = before;
        current = &branch;
        return false;
    }
    current = &branch;
    s.guard = before.guard;
    std::vector<std::pair<const BasicBlock *, Arrivals>> paths;
    std::set<const BasicBlock *> inside(blocks.begin(), blocks.end());
    inside.insert(from);
    for (auto *dest : targets) {
        if (inside.count(dest) && dest!=from)
            continue;
        auto &edges = arrivals.at(dest);
        if (mergeablePhis(dest))
            paths.emplace_back(dest, edges);
        else
            for (auto &edge : edges)
                paths.emplace_back(dest, Arrivals{edge});
    }
    joins += arrivals.size()>paths.size() ? arrivals.size()-paths.size() : 0;
    // Stay in the loop first, so that exits of later iterations find the earlier ones to merge with.
    auto *loop = loops.at(frame().function)->getLoopFor(from);
    std::stable_partition(paths.begin(), paths.end(), [&](const auto &path) { return loop && loop->contains(path.first); });
    if (paths.size()==1) {
        bindArrivals(paths.front().first, paths.front().second);
        return true;
    }
    std::vector<expr> conditions;
    for (auto &path : paths)
        conditions.push_back(anyArrival(path.second));
    // One of two outcomes is the negation of the other; state the longer disjunction through the shorter one.
    if (paths.size()==2) {
        bool longer = paths[1].second.size() > paths[0].second.size();
        conditions[longer] = (!conditions[!longer]).simplify();
    }
    std::optional<State> first;
    size_t at = 0;
    for (auto &[dest, edges] : paths) {
        auto *target = dest;
        auto &arrived = edges;
        bool complete = llvm::all_of(predecessors(target), [&](const BasicBlock *p) { return inside.count(p)>0; });
        forkPath(first, conditions[at++], [&] {
            bindArrivals(target, arrived);
            combineExit(target, from, complete);
        });
    }
    resume(first);
    return true;
}
