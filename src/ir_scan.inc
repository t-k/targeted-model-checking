// Avoid per-byte branching; attach only the reachability condition to each read.
expr Machine::scan(const CallInst &call, StringRef name, const std::vector<expr> &a) {
    bool length = name == "strlen" || name == "strnlen";
    bool search = name == "strchr" || name == "memchr";
    bool pair = !length && !search;
    bool text = name != "memcmp" && name != "memchr";
    bool bounded = !text || name == "strnlen" || name == "strncmp";
    unsigned args = length ? 1 : 2;
    auto arg = [&](unsigned i) { return call.getArgOperand(i)->getType(); };
    need(a.size() == args + unsigned(bounded) && arg(0)->isPointerTy() &&
             (!pair || arg(1)->isPointerTy()) && (!search || arg(1)->isIntegerTy(32)) &&
             (!bounded || arg(args)->isIntegerTy(64)) &&
             (search ? call.getType()->isPointerTy() : call.getType()->isIntegerTy(length ? 64 : 32)),
         "byte scan signature");
    need(!sampling, "sampled byte scan");
    bool concurrent = s.threads.workers.size() > 1;
    auto n = bounded ? a[args].simplify() : bv(UINT64_MAX);
    if (s.mem.hasSetjmpClobbered()) {
        check(n == 0 || !s.mem.isSetjmpClobbered(a[0]), "read of non-volatile local modified before longjmp");
        if (pair)
            check(n == 0 || !s.mem.isSetjmpClobbered(a[1]), "read of non-volatile local modified before longjmp");
    }
    if (name == "memcmp") {
        for (unsigned j = 0; j < 2; ++j)
            check(n == 0 || s.mem.valid(a[j], n, 1, false), "memcmp bounds");
        // memcmp still bounds-checks both ranges even when pointers are equal.
        if (concurrent) {
            access(a[0], n, true, false, false);
            if (!z3::eq(a[0], a[1]))
                access(a[1], n, true, false, false);
        }
        if (z3::eq(a[0], a[1]))
            return bv(0, 32);
    }
    bool track = concurrent && name != "memcmp";
    auto record = [&](const expr &count) {
        access(a[0], count, true, false, false);
        if (pair)
            access(a[1], count, true, false, false);
    };
    auto target = search ? resize(a[1], 8).simplify() : bv(0, 8);
    auto result = length ? n : bv(0, search ? 128 : 32);
    auto live = ctx.bool_val(true);
    std::vector<std::pair<expr,expr>> choices;
    // C comparison results only fix the sign; preserve all positive and negative values.
    auto raw = pair ? fresh("comparison", 32) : bv(0, 32);
    auto low = raw | bv(0x80000000, 32);
    auto magnitude = raw & bv(0x7fffffff, 32);
    auto high = z3::ite(magnitude == 0, bv(1, 32), magnitude);
    auto stopped = [&](const expr &x, const expr &y) {
        uint64_t l, r;
        if (x.is_numeral_u64(l) && y.is_numeral_u64(r))
            return ctx.bool_val(TmcCore_stopByte(pair, text, l, r));
        return ((pair ? x != y : x == y) || (ctx.bool_val(text) && x == 0)).simplify();
    };
    auto answer = [&](const expr &i, const expr &p, const expr &x, const expr &y) {
        if (length)
            return i;
        if (pair)
            return z3::ite(x == y, bv(0, 32), z3::ite(z3::ult(x, y), low, high));
        return text ? z3::ite(x == y, p, bv(0, 128)) : p;
    };
    // Use stored write positions only to seed candidates; verify minimality against current memory.
    auto summarize = [&]() -> std::optional<expr> {
        auto span = bv(UINT64_MAX);
        for (unsigned j = 0; j < (pair ? 2u : 1u); ++j) {
            auto left = resize(a[j].extract(127, 96), 64) - resize(a[j].extract(31, 0), 64);
            span = z3::ite(z3::ult(left, span), left, span).simplify();
        }
        uint64_t size;
        if ((span.is_numeral_u64(size) && size < 64) || (n.is_numeral_u64(size) && size < 64))
            return {};
        auto valid = s.mem.valid(a[0], span, 1, false);
        if (pair)
            valid = valid && s.mem.valid(a[1], span, 1, false);
        if (!valid.simplify().is_true())
            return {};

        span = z3::ite(z3::ult(n, span), n, span).simplify();
        auto at = [&](unsigned j, const expr &index) {
            auto pos = a[j].extract(31, 0) + resize(index, 32);
            return z3::concat(a[j].extract(127, 32), pos).simplify();
        };
        auto first = span;
        auto value = result;
        auto consider = [&](const expr &index) {
            auto earlier = z3::ult(index, first).simplify();
            if (earlier.is_false())
                return;
            auto p = at(0, index);
            auto x = s.mem.read(p, 1), y = pair ? s.mem.read(at(1, index), 1) : target;
            auto take = (earlier && stopped(x, y)).simplify();
            if (!take.is_false()) {
                first = z3::ite(take, index, first).simplify();
                value = z3::ite(take, answer(index, p, x, y), value).simplify();
            }
        };
        auto i = expr(ctx, Z3_mk_fresh_const(ctx, "position", ctx.bv_sort(32)));
        auto p = at(0, i), q = pair ? at(1, i) : p;
        auto stop = stopped(s.mem.read(p, 1), pair ? s.mem.read(q, 1) : target);
        auto tagged = s.mem.tag(p) != 0;
        if (pair)
            tagged = tagged || s.mem.tag(q) != 0;
        auto pos = resize(i, 64);
        for (unsigned attempt = 0; attempt < 5; ++attempt) {
            // Check tags up to the stop position itself without reading past the terminator.
            auto witness = z3::ult(pos, span) &&
                ((z3::ult(pos, first) && stop) || (z3::ule(pos, first) && tagged));
            z3::expr_vector assumptions(ctx);
            assumptions.push_back(representative(tables.defined(s.guard && witness)));
            ++queries;
            querySpent = 0;
            grant(solver, nonlinearUnits);
            auto status = solver.check(assumptions);
            if (status == z3::unsat) {
                check(first != span || span == n, "byte scan bounds");
                ++scanSummaries;
                if (track)
                    record(z3::ite(first == span, span, first + bv(1)));
                return value;
            }
            if (status == z3::unknown) {
                checkTimeout(solver);
                return {};
            }
            auto index = solver.get_model().eval(pos, true);
            // Existence of a witness within a prefix is monotonic in the upper bound.
            // If recent writes do not decide it, binary-search for the shortest prefix containing a witness.
            if (attempt && concrete(index) >= 64) {
                uint32_t lo = 0, hi = concrete(index);
                while (lo < hi) {
                    auto mid = TmcCore_midpoint(lo, hi);
                    assumptions.push_back(z3::ule(i, bv(mid, 32)));
                    ++queries;
                    querySpent = 0;
                    grant(solver, nonlinearUnits);
                    auto half = solver.check(assumptions);
                    assumptions.pop_back();
                    if (half == z3::unknown) {
                        checkTimeout(solver);
                        return {};
                    }
                    if (half == z3::sat)
                        hi = mid;
                    else
                        lo = mid + 1;
                }
                index = bv(lo);
            }
            auto previous = first;
            if (!attempt) {
                consider(bv(0));
                for (unsigned j = 0; j < (pair ? 2u : 1u); ++j) {
                    uint64_t id;
                    if (!a[j].extract(63, 32).simplify().is_numeral_u64(id) ||
                        !id || id > s.mem.regions().size())
                        continue;
                    auto data = s.mem.regions()[id - 1].bytes;
                    for (unsigned k = 0; k < 8 && data.is_app() && data.decl().decl_kind() == Z3_OP_STORE; ++k) {
                        consider(resize(data.arg(1) - a[j].extract(31, 0), 64).simplify());
                        data = data.arg(0);
                    }
                }
            }
            // Also supplement stop positions from memset or memcpy using counterexample models.
            consider(index);
            if (z3::eq(previous, first))
                return {};
        }
        return {};
    };
    if (auto summary = summarize())
        return *summary;
    auto consumed = n;
    for (unsigned i = 0; ; ++i) {
        auto within = z3::ult(bv(i), n).simplify();
        if (within.is_false() || live.is_false())
            break;
        auto active = within.is_true() ? live : live && within;
        // Check remaining reachability at powers of two only when length or termination is symbolic.
        if (i >= 16 && (i & (i - 1)) == 0 && !active.is_true() && !possible(s.guard && active))
            break;
        // If the previous byte was valid, the next position stays within a 32-bit offset.
        auto p = (a[0] + bv(i, 128)).simplify();
        auto q = pair ? (a[1] + bv(i, 128)).simplify() : p;
        auto valid = s.mem.valid(p, 1, 1, false);
        if (pair)
            valid = (valid && s.mem.valid(q, 1, 1, false)).simplify();
        if (!valid.is_true()) {
            check(!active || valid, "byte scan bounds");
            if (valid.is_false())
                break;
        }
        consumeStep();
        ++scanBytes;
        auto read = [&](const expr &ptr) {
            return s.mem.load(ptr, 1, false, [&](auto pred, auto why) {
                if (!pred.simplify().is_true())
                    limit(!active || pred, why);
            }, &forwarded);
        };
        auto x = read(p), y = pair ? read(q) : target;
        auto stop = stopped(x, y);
        if (stop.is_false())
            continue;
        if (track)
            consumed = z3::ite(active && stop, bv(i + 1), consumed);
        choices.emplace_back(within && stop, answer(bv(i), p, x, y));
        if (stop.is_true())
            break;
        live = live && !stop;
    }
    if (track)
        record(consumed);
    // Fold select expressions from back to front so the earliest stop position takes precedence.
    for (auto it = choices.rbegin(); it != choices.rend(); ++it)
        result = z3::ite(it->first, it->second, result);
    return result.simplify();
}
