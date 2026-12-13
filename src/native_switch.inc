// Select scalars and arrays with the same guard; value ranges cover both arms.
inline void Executor::merge(const z3::expr &test, const State &yes, const Arrays &taken) {
    for (auto &[name,a] : arrays) {
        auto &other = taken.at(name).element;
        if (!z3::eq(other,a.element))
            a.element = z3::ite(test,other,a.element).simplify();
    }
    for (auto &[name,v] : vars) {
        auto &a = yes.at(name);
        if (!z3::eq(a.bits,v.bits))
            v.bits = z3::ite(test,a.bits,v.bits);
        if (TmcCore_widens(false,v.range.lo,a.range.lo))
            v.range.lo = a.range.lo;
        if (TmcCore_widens(true,v.range.hi,a.range.hi))
            v.range.hi = a.range.hi;
    }
    if (!probe)
        ++report.joins;
}

inline void Executor::selection(unsigned depth) {
    require(depth < 64);
    expect("(");
    auto key = expression().bits;
    expect(")");
    expect("{");

    // Even if default appears in the middle, later matching cases jump directly to themselves.
    auto start = pos;
    auto rest = ctx.bool_val(true);
    std::set<uint32_t> labels;
    std::map<size_t,z3::expr> guards;
    std::optional<size_t> fallback;
    unsigned nested = 0;
    while (nested || peek()!="}") {
        auto label = pos;
        if (take("{"))
            ++nested;
        else if (take("}"))
            --nested;
        else if (!nested && take("case")) {
            require(std::isdigit((unsigned char)peek()[0]));
            auto value = atom(0);
            expect(":");
            require(labels.insert(uint32_t(value.range.lo)).second);
            auto match = key==value.bits;
            guards.emplace(label,match);
            rest = rest && !match;
        } else if (!nested && take("default")) {
            require(!fallback);
            expect(":");
            fallback = label;
        } else
            next();
    }
    if (fallback)
        guards.emplace(*fallback,rest);
    pos = start;

    auto initial = vars;
    auto saved = arrays;
    auto outer = path;
    State done;
    Arrays finished;
    // Without a default label, unmatched inputs retain the pre-switch state.
    bool hasExit = !fallback;
    if (hasExit) {
        done = initial;
        finished = saved;
    }
    std::optional<z3::expr> fall;
    while (!take("}")) {
        auto it = guards.find(pos);
        require(it!=guards.end());
        auto when = it->second;
        if (take("case"))
            next();
        else
            expect("default");
        expect(":");
        if (fall) {
            // Only inputs falling through from the preceding case inherit its writes.
            merge(when,initial,saved);
            when = *fall || when;
        } else {
            vars = initial;
            arrays = saved;
        }
        path = outer && when;
        block(depth+1,true);
        bool stop = take("break");
        if (stop)
            expect(";");
        if (!stop && peek()!="}") {
            fall = when;
            continue;
        }
        fall.reset();
        if (hasExit)
            merge(!when,done,finished);
        done = std::move(vars);
        finished = std::move(arrays);
        hasExit = true;
    }
    require(hasExit && !fall);
    path = outer;
    vars = std::move(done);
    arrays = std::move(finished);
}
