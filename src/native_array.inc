inline void Executor::declareArray(const string &name) {
    require(std::isdigit((unsigned char)peek()[0]));
    auto length = atom(0).range.lo;
    require(length > 0);
    expect("]");
    auto type = ctx.array_sort(ctx.bv_sort(32), ctx.bv_sort(32));
    auto element = z3::select(ctx.constant(("@array." + name).c_str(), type), slot());
    if (take("=")) {
        expect("{");
        element = bv(0);
        uint32_t i = 0;
        do {
            require(i < length);
            auto v = expression().bits;
            element = z3::ite(slot() == bv(i++), v, element).simplify();
        } while (take(",") && peek() != "}");
        expect("}");
    }
    arrays.emplace(name, Array{uint32_t(length), element});
}

inline Value Executor::subscript(const string &name, unsigned depth) {
    expect("[");
    auto at = expression(-1, depth + 1);
    expect("]");
    auto length = arrays.at(name).length;
    verify(z3::ult(at.bits, bv(length)), name + " bounds", at.range.hi < length);
    return at;
}

inline Value Executor::load(const string &name, const z3::expr &at) {
    if (recording)
        recording->accesses.push_back({name, at, path, std::nullopt});
    return {replace(arrays.at(name).element, slot(), at)};
}

inline void Executor::store(const string &name, const z3::expr &at, const z3::expr &value) {
    require(loopLevel <= 1);
    if (recording)
        recording->accesses.push_back({name, at, path, value});
    auto &element = arrays.at(name).element;
    element = z3::ite(slot() == at, value, element).simplify();
}

template <class Prove>
inline Executor::Arrays Executor::summarize(Arrays initial, const Events &events, const z3::expr &k,
                                            Prove prove) {
    auto earlier = ctx.bv_const("@previous", 32);
    for (auto &write : events.accesses) {
        if (!write.value)
            continue;
        require(!events.nested);
        auto at = [&](const z3::expr &i) { return replace(write.index, k, i); };
        // 書き込み位置から反復番号を推定し、実際の全書き込みで元に戻ることを確認する。
        auto base = at(bv(0));
        uint64_t step;
        require(simplify(at(bv(1)) - base).is_numeral_u64(step));
        if (!step)
            throw Dependence{write, std::nullopt};
        auto inv = inverse(uint32_t(step));
        auto ordinal = [&](const z3::expr &index) {
            auto delta = z3::lshr(index - base, bv(inv.shift));
            return simplify((delta * bv(inv.factor)) & bv(inv.mask));
        };
        prove(z3::implies(write.guard, ordinal(write.index) == k));
        // 同じ要素に対する異なる書き込みを拒否し、既に書いた値を読む場合は帰納検査に進む。
        auto prior = replace(write.guard, k, earlier) && z3::ult(earlier, k);
        for (auto &other : events.accesses) {
            if (other.name != write.name || &other == &write)
                continue;
            auto separate = z3::implies(prior && other.guard, at(earlier) != other.index);
            try {
                prove(separate);
            } catch (const Unsupported &) {
                if (other.value)
                    throw;
                throw Dependence{write, ordinal(slot())};
            }
        }
        auto i = ordinal(slot());
        auto applies = replace(write.guard, k, i) && at(i) == slot();
        auto &element = initial.at(write.name).element;
        element = z3::ite(applies, replace(*write.value, k, i), element).simplify();
        ++report.arrays;
    }
    return initial;
}

// 過去の書き込みを読む場合は、反復開始時の配列そのものを帰納仮説に加える。
// 1反復に1か所の書き込みだけを扱い、ガード、位置、値、全スカラーの保存を確認する。
template <class Prove, class StateAt, class Update>
inline void Executor::prefix(const Dependence &dep, const z3::expr &k, const z3::expr &n, size_t body,
                             unsigned depth, Arrays &entry, Arrays &after, Prove prove, StateAt stateAt,
                             Update update) {
    const auto &w = dep.write;
    auto base = replace(w.index, k, bv(0));
    auto guard = path;
    probe = true;
    auto simulate = [&](const z3::expr &j) -> Access {
        pos = body;
        vars = stateAt(j, triangle(j));
        Events events;
        recording = &events;
        block(depth + 1);
        recording = nullptr;
        require(!events.nested);
        for (auto &a : events.accesses)
            if (a.value)
                return a;
        throw Unsupported{};
    };
    arrays = entry;
    std::vector<z3::expr> values;
    for (unsigned r = 0; r < 3; ++r) {
        auto write = simulate(bv(r));
        values.push_back(dep.ordinal ? *write.value : load(w.name, base).bits);
    }
    auto delta = simplify(values[1] - values[0]);
    auto second = simplify(values[2] - values[1] - delta);
    auto candidate = simplify(values[0] + k * delta + triangle(k) * second);
    auto original = entry.at(w.name).element;
    if (dep.ordinal) {
        auto i = *dep.ordinal;
        auto applies = replace(w.guard, k, i) && replace(w.index, k, i) == slot();
        auto value = replace(candidate, k, i);
        entry.at(w.name).element = z3::ite(applies && z3::ult(i, k), value, original).simplify();
        after.at(w.name).element = z3::ite(applies, value, original).simplify();
    } else {
        // 固定した要素は、0回なら初期値、それ以外なら直前の反復が終わった時点の値。
        auto repeated = [&](const z3::expr &count) {
            auto prior = replace(candidate, k, count - bv(1));
            return z3::ite(count != bv(0) && slot() == base, prior, original).simplify();
        };
        entry.at(w.name).element = repeated(k);
        after.at(w.name).element = repeated(n);
    }
    arrays = entry;
    auto actual = simulate(k);
    require(actual.name == w.name);
    if (dep.ordinal) {
        prove(z3::implies(guard, actual.guard == w.guard));
        prove(z3::implies(w.guard, actual.index == w.index && *actual.value == candidate));
    } else {
        prove(z3::implies(actual.guard, actual.index == base));
        prove(z3::implies(guard, load(w.name, base).bits == candidate));
    }
    update();
    auto next = stateAt(k + bv(1), triangle(k) + k);
    for (auto &[name, v] : vars)
        prove(z3::implies(guard, v.bits == next.at(name).bits));
    probe = false;
    ++report.prefixes;
    ++report.arrays;
}
