// Called once after the loop header executes; state carried across iterations is restricted to fixed memory locations.
bool Machine::summarize(const BranchInst &branch) {
    auto *header = branch.getParent();
    auto *loop = loops.at(frame().function)->getLoopFor(header);
    auto *cmp = dyn_cast<ICmpInst>(branch.getCondition());
    if (!loop || loop->getHeader()!=header || frame().iterations.at(header)!=0 ||
        !loop->contains(branch.getSuccessor(0)) || loop->contains(branch.getSuccessor(1)) ||
        !cmp || !cmp->getOperand(0)->getType()->isIntegerTy() || cmp->getParent()!=header)
        return false;
    // Re-execution for verification must not fork extra paths via branches or calls.
    auto allowed = [](const Instruction &inst, bool body) {
        if (auto *load = dyn_cast<LoadInst>(&inst))
            return load->isSimple();
        if (auto *store = dyn_cast<StoreInst>(&inst)) {
            auto *t = store->getValueOperand()->getType();
            return body && store->isSimple() && t->isIntegerTy() && t->getIntegerBitWidth()%8==0;
        }
        if (auto *call = dyn_cast<CallInst>(&inst)) {
            auto *f = call->getCalledFunction();
            return body && f && f->isDeclaration() &&
                   (f->getName()=="__CPROVER_assert" || f->getIntrinsicID()==Intrinsic::expect ||
                    (f->isIntrinsic() && f->getName().contains(".with.overflow.")));
        }
        return isa<ExtractValueInst, ICmpInst, GetElementPtrInst, SelectInst, ZExtInst, SExtInst, TruncInst>(inst) ||
               (isa<BinaryOperator>(inst) && inst.getType()->isIntegerTy());
    };
    std::vector<const Instruction *> test, body;
    for (auto &inst : *header) {
        if (&inst == &branch)
            break;
        if (!allowed(inst,false))
            return false;
        test.push_back(&inst);
    }
    // If one branch arm only traps on a check failure, follow the normal arm and verify the condition at runtime.
    auto reason = [](const BasicBlock *target, const BasicBlock *origin) -> string {
        auto *call = dyn_cast<CallInst>(&target->front());
        if (!call || !isa_and_nonnull<UnreachableInst>(call->getNextNode()))
            return {};
        auto *f = call->getCalledFunction();
        if (!f || !f->isDeclaration())
            return {};
        if (f->getIntrinsicID()==Intrinsic::ubsantrap) {
            auto *handler = dyn_cast<ConstantInt>(call->getArgOperand(0));
            return handler ? ubsanReason(handler->getZExtValue(),origin) : string();
        }
        auto name = f->getName();
        name.consume_front("\01_");
        if (name=="__assert_rtn" || name=="__assert_fail" || name=="__assert" ||
            name=="__VERIFIER_error" || f->getIntrinsicID()==Intrinsic::trap)
            return "assertion";
        return {};
    };
    std::map<const BranchInst *,std::pair<unsigned,string>> checks;
    auto *block = branch.getSuccessor(0);
    for (unsigned blocks=0; block!=header; ++blocks) {
        if (blocks>=loop->getNumBlocks() || !loop->contains(block))
            return false;
        auto *br = dyn_cast<BranchInst>(block->getTerminator());
        if (!br)
            return false;
        for (auto &inst : *block) {
            if (&inst == br)
                break;
            if (!allowed(inst,true))
                return false;
            body.push_back(&inst);
        }
        unsigned next = 0;
        if (br->isConditional()) {
            next = loop->contains(br->getSuccessor(0)) ? 0 : 1;
            auto error = reason(br->getSuccessor(1-next),block);
            if (error.empty())
                return false;
            checks.emplace(br,std::make_pair(next,error));
            body.push_back(br);
        }
        block = br->getSuccessor(next);
    }
    if (body.empty() || body.size()+test.size()>4096)
        return false;
    // Summaries only replace unwinding, so their cost is bounded per entry: a loop reached on many paths is summarized
    // again on each of them. Once the budget is spent, the remaining loops are unwound as without --induct.
    auto denied = [&] {
        ++summaryFallbacks;
        unsummarized.insert(header);
        return false;
    };
    if (summaryExhausted())
        return denied();
    SummaryScope scope(*this);
    auto before = s;
    auto savedSteps = steps, savedSummaries = summaries;
    try {
        auto run = [&](const auto &list) {
            for (auto *inst : list) {
                if (auto *br = dyn_cast<BranchInst>(inst)) {
                    current = br;
                    auto &[next,error] = checks.at(br);
                    auto cond = eval(br->getCondition()) != 0;
                    check(next==0 ? cond : !cond,error);
                    continue;
                }
                frame().pc = inst;
                need(execute(), "loop instruction");
            }
        };
        auto normal = [](expr x) {
            z3::params p(x.ctx());
            p.set("som",true);
            p.set("som_blowup",8u);
            return x.simplify(p);
        };
        auto prove = [&](const expr &condition) {
            need(!possible(s.guard && !normal(condition)), "loop invariant");
        };
        auto left = [&] { return eval(cmp->getOperand(0)); };
        auto start = left(), stop = eval(cmp->getOperand(1));
        const auto w = width(start);
        need(w<=64, "counter width");
        Writes first;
        sampling = true;
        writes = &first;
        run(body);
        writes = nullptr;
        run(test);
        // Even when both sides vary, infer the first match or crossing from the per-iteration delta of their difference.
        auto delta = normal((left()-start)-(eval(cmp->getOperand(1))-stop));
        auto pred = cmp->getPredicate();
        bool down = pred==CmpInst::ICMP_UGT || pred==CmpInst::ICMP_UGE ||
                    pred==CmpInst::ICMP_SGT || pred==CmpInst::ICMP_SGE;
        bool inclusive = pred==CmpInst::ICMP_ULE || pred==CmpInst::ICMP_UGE ||
                         pred==CmpInst::ICMP_SLE || pred==CmpInst::ICMP_SGE;
        auto zero = bv(0,w);
        auto count = zero;
        if (pred==CmpInst::ICMP_NE) {
            need(delta.is_numeral() && !z3::eq(delta,zero), "constant nonzero stride");
            // Cancel common factors of 2 in delta*k = stop - start (mod 2^w).
            // Any remainder fails the exit proof and falls back to normal unrolling.
            uint64_t stride = concrete(delta);
            unsigned shift = __builtin_ctzll(stride);
            auto gap = (stop-start).extract(w-1,shift);
            count = resize(gap*bv(inverseOdd(stride >> shift),w-shift),w);
        } else {
            need(pred!=CmpInst::ICMP_EQ, "equality loop");
            auto step = normal(down ? -delta : delta);
            need(step.is_numeral() && !z3::eq(step,zero), "nonconstant stride");
            auto gap = down ? start-stop : stop-start;
            auto distance = z3::zext(gap,1);
            auto stride = z3::zext(step,1);
            auto trips = z3::udiv(distance+stride-(inclusive ? 0 : 1),stride);
            // Use the initial condition to estimate trip count; check arbitrary iterations and the exit condition afterward.
            count = z3::ite(before.frames.back().values.at(cmp)!=0,resize(trips,w),zero);
        }
        count = count.simplify();
        struct Cell {
            expr address, base, d, e;
            unsigned bytes;
            size_t last;
        };
        std::map<uint64_t,Cell> cells;
        // Use the last store before byte splitting after confirming no partial region overlaps.
        for (size_t i=0; i<first.size(); ++i) {
            auto &[p,v] = first[i];
            auto n = width(v)/8;
            auto key = concrete(resize(p,64));
            if (cells.count(key)) {
                auto &cell = cells.at(key);
                need(cell.bytes==n,"mixed widths");
                cell.last = i;
                cell.d = normal(v-cell.base);
                continue;
            }
            for (auto &[other,c] : cells)
                need(separate(key,n,other,c.bytes),"partial overlap");
            prove(before.mem.valid(p,n,1,true));
            auto base = before.mem.load(p,n,false,[&](const expr &ok,auto) { prove(ok); });
            auto d = normal(v-base);
            cells.emplace(key,Cell{p,base,d,bv(0,n*8),n,i});
        }
        auto iteration = [&] {
            Writes observed;
            writes = &observed;
            run(body);
            writes = nullptr;
            need(observed.size()==first.size(),"write count");
            for (size_t i=0; i<first.size(); ++i)
                need(width(first[i].second)==width(observed[i].second) &&
                     concrete(resize(first[i].first,64))==concrete(resize(observed[i].first,64)),
                     "moving write");
            return observed;
        };
        auto second = iteration();
        for (auto &[key,c] : cells)
            c.e = normal(second[c.last].second-c.base-c.d-c.d);

        auto k = expr(ctx,Z3_mk_fresh_const(ctx,"iteration",ctx.bv_sort(w)));
        auto t = expr(ctx,Z3_mk_fresh_const(ctx,"triangle",ctx.bv_sort(128)));
        auto value = [&](const Cell &c, const expr &i, const expr &tri) {
            unsigned bits = c.bytes*8;
            return normal(c.base+resize(i,bits)*c.d+resize(tri,bits)*c.e);
        };
        auto triangle = [&](const expr &i) {
            auto wide = resize(i,129);
            return (wide*(wide-1)).extract(128,1);
        };
        auto at = [&](const expr &i, const expr &tri, const expr &guard) {
            s = before;
            s.guard = guard;
            for (auto &[key,c] : cells)
                writeMem(c.address,value(c,i,tri),false);
            run(test);
        };
        // Check transition for an arbitrary triangular number; do not truncate k + 1 even if updated at a narrower width.
        auto active = before.guard && z3::ult(k,count);
        at(k,t,active);
        prove(eval(cmp)!=0);
        auto next = iteration();
        for (auto &[key,c] : cells)
            prove(next[c.last].second==value(c,k+1,t+resize(k,128)));
        at(count,triangle(count),before.guard);
        prove(eval(cmp)==0);

        // Only after preservation is proved, verify across all iterations and re-run the header at loop exit.
        sampling = false;
        ++summaries;
        ordinal = k;
        at(k,triangle(k),active);
        iteration();
        ordinal.reset();
        at(count,triangle(count),before.guard);
        current = &branch;
        enter(branch.getSuccessor(1),header);
        summarySteps += steps - savedSteps;
        return true;
    } catch (const Timeout &) {
        writes = nullptr;
        sampling = false;
        ordinal.reset();
        s = std::move(before);
        current = &branch;
        summarySteps += steps - savedSteps;
        steps = savedSteps;
        summaries = savedSummaries;
        throw;
    } catch (const std::domain_error &e) {
        writes = nullptr;
        sampling = false;
        ordinal.reset();
        s = std::move(before);
        current = &branch;
        summarySteps += steps - savedSteps;
        steps = savedSteps;
        summaries = savedSummaries;
        return StringRef(e.what())=="induction budget" ? denied() : false;
    }
}
