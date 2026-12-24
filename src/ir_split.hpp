#pragma once
#include <algorithm>
#include <cstdint>
#include <optional>
#include <unordered_map>
#include <vector>
#include <z3++.h>

namespace ir {
// The ways in which a condition can be met: `x` has the truth value `want` exactly when one of the returned conditions
// holds. A bit vector counts as true when it is not zero. C code collects comparisons in the bits of an integer, so the
// choice between them is often hidden below a single comparison with zero.
class Alternatives {
    std::vector<z3::expr> found;
    unsigned budget = 4096;

    static bool zero(const z3::expr &x) {
        uint64_t n;
        return x.is_numeral_u64(n) && !n;
    }
    void leaf(const z3::expr &x, bool want) {
        // An equality stays one when it is negated again, unlike the `distinct` that != makes.
        auto holds = x.is_bool() ? x : !(x == 0);
        found.push_back(want ? holds : holds.is_not() ? holds.arg(0) : !holds);
    }
    // The bit that decides whether `x` is zero, if all others are known to be. Z3 widens truth values with constant bits
    // and may move the operations on them outside.
    static std::optional<z3::expr> varyingBit(const z3::expr &x) {
        const unsigned bits = x.get_sort().bv_size();
        std::optional<z3::expr> only;
        for (unsigned i = 0; i < bits && bits <= 64; ++i) {
            auto one = x.extract(i, i).simplify();
            if (zero(one) || (only && z3::eq(one, *only)))
                continue;
            if (only)
                return {};
            only = one;
        }
        return only;
    }
    void visit(const z3::expr &x, bool want) {
        if (!budget || !x.is_app())
            return leaf(x, want);
        --budget;
        const auto kind = x.decl().decl_kind();
        const bool bit = x.is_bool() || x.get_sort().bv_size() == 1;
        auto all = [&] {
            for (unsigned i = 0; i < x.num_args(); ++i)
                visit(x.arg(i), want);
        };
        if (kind == Z3_OP_NOT || (kind == Z3_OP_BNOT && bit))
            return visit(x.arg(0), !want);
        if ((kind == Z3_OP_OR || kind == Z3_OP_BOR || kind == Z3_OP_CONCAT) && want)
            return all();
        if ((kind == Z3_OP_AND || (kind == Z3_OP_BAND && bit)) && !want)
            return all();
        if (kind == Z3_OP_ZERO_EXT)
            return visit(x.arg(0), want);
        if (kind == Z3_OP_BXOR && x.num_args() == 2 && want)
            return leaf(x.arg(0) == x.arg(1), false);
        if (kind == Z3_OP_EQ && x.arg(0).is_bv())
            for (unsigned i : {0u, 1u}) {
                if (zero(x.arg(i)))
                    return visit(x.arg(1 - i), !want);
                if (x.arg(i).is_numeral() && x.arg(i).get_sort().bv_size() == 1)
                    return visit(x.arg(1 - i), want);
            }
        if (kind == Z3_OP_ITE && x.is_bv() && x.arg(1).is_numeral() && x.arg(2).is_numeral() &&
            zero(x.arg(1)) != zero(x.arg(2)))
            return visit(x.arg(0), want == zero(x.arg(2)));
        if (x.is_numeral() && zero(x) == want)
            return; // Never met.
        if (!want && !bit &&
            (kind == Z3_OP_BNOT || kind == Z3_OP_BOR || kind == Z3_OP_BAND || kind == Z3_OP_CONCAT))
            if (auto only = varyingBit(x))
                return visit(*only, false);
        leaf(x, want);
    }

  public:
    static std::vector<z3::expr> of(const z3::expr &x, bool want = true) {
        Alternatives a;
        a.visit(x, want);
        return std::move(a.found);
    }
    // Conditions that hold together exactly when `x` does.
    static std::vector<z3::expr> conjuncts(const z3::expr &x) {
        auto out = of(x, false);
        for (auto &y : out)
            y = y.is_not() ? y.arg(0) : !y;
        return out;
    }
};

// Groups conditions that have an unknown in common, directly or through further conditions. Groups can be decided one by
// one: solutions of all of them together are a solution of the whole.
class Groups {
    std::vector<size_t> parent;
    std::unordered_map<unsigned, size_t> owner; // The first condition that mentions an unknown.

  public:
    size_t root(size_t i) {
        while (parent[i] != i)
            i = parent[i] = parent[parent[i]];
        return i;
    }
    size_t add(const std::vector<unsigned> &unknowns) {
        const auto at = parent.size();
        parent.push_back(at);
        for (auto id : unknowns)
            if (auto [it, fresh] = owner.emplace(id, at); !fresh)
                parent[root(at)] = root(it->second);
        return at;
    }
    // Members of every group, ordered by the last member, so that the most recent condition comes first.
    std::vector<std::vector<size_t>> all() {
        std::vector<std::vector<size_t>> out;
        std::unordered_map<size_t, size_t> index;
        for (size_t i = parent.size(); i-- > 0;) {
            auto [it, fresh] = index.emplace(root(i), out.size());
            if (fresh)
                out.emplace_back();
            out[it->second].push_back(i);
        }
        for (auto &group : out)
            std::reverse(group.begin(), group.end());
        return out;
    }
};
} // namespace ir
