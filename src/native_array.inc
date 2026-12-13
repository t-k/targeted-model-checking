inline void Executor::declareArray(const string &name) {
    std::vector<uint32_t> shape;
    uint64_t count = 1;
    do {
        require(shape.size() < 64 && std::isdigit((unsigned char)peek()[0]));
        auto length = uint32_t(atom(0).range.lo);
        require(fitsArray(count, length));
        shape.push_back(length);
        count *= length;
        expect("]");
    } while (take("["));
    unsigned width = shape.size() * 32;
    auto point = ctx.bv_const("@slot", width);
    auto type = ctx.array_sort(ctx.bv_sort(width), ctx.bv_sort(32));
    auto element = z3::select(ctx.constant(("@array." + name).c_str(), type), point);
    if (take("=")) {
        element = bv(0);
        // Zero-pad the tail of a brace-enclosed sub-array and resume at the start of the next row.
        auto init = [&](const auto &self, size_t axis, uint64_t base, uint64_t size) -> void {
            expect("{");
            uint64_t offset = 0;
            do {
                require(offset < size);
                if (peek() == "{") {
                    require(axis < shape.size());
                    auto part = size / shape[axis];
                    require(offset % part == 0);
                    self(self, axis + 1, base + offset, part);
                    offset += part;
                } else {
                    auto linear = base + offset++;
                    auto at = bv(linear % shape.back());
                    for (size_t d = shape.size() - 1; d > 0; --d) {
                        linear /= shape[d];
                        at = z3::concat(bv(linear % shape[d - 1]), at);
                    }
                    auto value = expression().bits;
                    element = z3::ite(point == at, value, element).simplify();
                }
            } while (take(",") && peek() != "}");
            expect("}");
        };
        init(init, 0, 0, count);
    }
    arrays.emplace(name, Array{shape, element});
}

inline z3::expr Executor::subscript(const string &name, unsigned depth) {
    auto &shape = arrays.at(name).shape;
    auto index = bv(0);
    for (unsigned d = 0; d < shape.size(); ++d) {
        expect("[");
        auto at = expression(-1, depth + 1);
        expect("]");
        verify(z3::ult(at.bits, bv(shape[d])), name + " bounds dimension " + std::to_string(d + 1),
               at.range.hi < shape[d]);
        index = d == 0 ? at.bits : z3::concat(index, at.bits);
    }
    return index.simplify();
}

inline Value Executor::load(const string &name, const z3::expr &at) {
    if (recording)
        recording->accesses.push_back({name, at, path, std::nullopt, recording->axes});
    return {replace(arrays.at(name).element, slot(name), at)};
}

inline void Executor::store(const string &name, const z3::expr &at, const z3::expr &value) {
    ++stores;
    if (recording)
        recording->accesses.push_back({name, at, path, value, recording->axes});
    auto &element = arrays.at(name).element;
    element = z3::ite(slot(name) == at, value, element).simplify();
}

template <class Prove>
inline Executor::Arrays Executor::summarize(Arrays initial, const Events &events, const z3::expr &k,
                                            Prove prove) {
    for (auto &a : events.accesses)
        if (a.value && (events.nested || initial.at(a.name).shape.size() > 1))
            return grid(std::move(initial), events, prove);
    auto earlier = ctx.bv_const("@previous", 32);
    for (auto &write : events.accesses) {
        if (!write.value)
            continue;
        require(!events.nested);
        auto at = [&](const z3::expr &i) { return replace(write.index, k, i); };
        // Infer the iteration index from the write position and verify inversion across all writes.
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
        // Reject conflicting writes to the same element, and fall back to induction when reading previously written elements.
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
                throw Dependence{write, ordinal(slot(write.name))};
            }
        }
        auto i = ordinal(slot(write.name));
        auto applies = replace(write.guard, k, i) && at(i) == slot(write.name);
        auto &element = initial.at(write.name).element;
        element = z3::ite(applies, replace(*write.value, k, i), element).simplify();
        ++report.arrays;
    }
    return initial;
}

// When reading prior writes, include the array state at iteration start in the inductive hypothesis.
// Handle a single write per iteration and verify preservation of its guard, index, value, and all scalars.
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
        auto applies = replace(w.guard, k, i) && replace(w.index, k, i) == slot(w.name);
        auto value = replace(candidate, k, i);
        entry.at(w.name).element = z3::ite(applies && z3::ult(i, k), value, original).simplify();
        after.at(w.name).element = z3::ite(applies, value, original).simplify();
    } else {
        // A fixed-index element holds its initial value at 0 trips, and otherwise the value after the previous iteration.
        auto repeated = [&](const z3::expr &count) {
            auto prior = replace(candidate, k, count - bv(1));
            return z3::ite(count != bv(0) && slot(w.name) == base, prior, original).simplify();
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
