#include "ir_split.hpp"
#include <cstdlib>
#include <iostream>
#include <random>

namespace {
void require(bool condition, const char *what, const z3::expr &x) {
    if (condition)
        return;
    std::cerr << "FAILED: " << what << "\n" << x << "\n";
    std::exit(1);
}
bool equivalent(const z3::expr &a, const z3::expr &b) {
    z3::solver solver(a.ctx());
    solver.add(a != b);
    return solver.check() == z3::unsat;
}
z3::expr any(z3::context &ctx, const std::vector<z3::expr> &conditions, bool all) {
    z3::expr_vector out(ctx);
    for (auto &x : conditions)
        out.push_back(x);
    return all ? z3::mk_and(out) : z3::mk_or(out);
}

struct Terms {
    z3::context &ctx;
    std::mt19937 random;
    unsigned pick(unsigned n) { return random() % n; }
    z3::expr number(unsigned bits) { return ctx.bv_val(pick(3) ? pick(1u << bits) : pick(2) ? 0 : (1u << bits) - 1, bits); }
    z3::expr vector(unsigned bits, unsigned depth) {
        if (!depth || !pick(8))
            return pick(4) ? ctx.bv_const(std::string(1, char('a' + pick(3))).c_str(), bits) : number(bits);
        auto sub = [&] { return vector(bits, depth - 1); };
        switch (pick(9)) {
        case 0: return ~sub();
        case 1: return sub() | sub();
        case 2: return sub() & sub();
        case 3: return sub() ^ sub();
        case 4: return z3::ite(boolean(depth - 1), number(bits), number(bits));
        case 5: return z3::ite(boolean(depth - 1), sub(), sub());
        case 6: return sub() + sub();
        default:
            if (bits == 1)
                return z3::ite(boolean(depth - 1), ctx.bv_val(1, 1), ctx.bv_val(0, 1));
            unsigned low = 1 + pick(bits - 1);
            if (pick(2))
                return z3::zext(vector(low, depth - 1), bits - low);
            return z3::concat(pick(2) ? number(bits - low) : vector(bits - low, depth - 1), vector(low, depth - 1));
        }
    }
    z3::expr boolean(unsigned depth) {
        if (!depth)
            return ctx.bool_const(std::string(1, char('p' + pick(3))).c_str());
        const unsigned bits = 1 + pick(4);
        switch (pick(7)) {
        case 0: return !boolean(depth - 1);
        case 1: return boolean(depth - 1) || boolean(depth - 1);
        case 2: return boolean(depth - 1) && boolean(depth - 1);
        case 3: return vector(bits, depth - 1) == vector(bits, depth - 1);
        case 4: return z3::ult(vector(bits, depth - 1), vector(bits, depth - 1));
        case 5: return vector(bits, depth - 1) == number(bits);
        default: return vector(bits, depth - 1) != 0;
        }
    }
};
} // namespace

int main() {
    using ir::Alternatives;
    z3::context ctx;
    // Neither form may ever hold when the condition does not, or miss a case: both would change a verdict.
    Terms terms{ctx, std::mt19937(1)};
    unsigned split = 0;
    for (unsigned i = 0; i < 3000; ++i) {
        // Half of them compare the result of bit operations with zero, which is where most of the rules apply.
        auto x = i % 4 < 2 ? terms.boolean(2 + i % 3) : terms.vector(1 + i % 5, 1 + i % 3) == 0;
        if (i % 2)
            x = x.simplify();
        auto met = Alternatives::of(x), unmet = Alternatives::of(x, false), all = Alternatives::conjuncts(x);
        require(equivalent(x, any(ctx, met, false)), "alternatives", x);
        require(equivalent(!x, any(ctx, unmet, false)), "negated alternatives", x);
        require(equivalent(x, any(ctx, all, true)), "conjuncts", x);
        split += met.size() > 1 || all.size() > 1;
    }
    require(split > 600, "most conditions stayed whole", ctx.int_val(split));

    // Comparisons collected in the lowest bit of a wider integer, in the shapes that different Z3 versions produce.
    std::vector<z3::expr> same;
    for (unsigned i = 0; i < 16; ++i)
        same.push_back(ctx.bv_const(("x" + std::to_string(i)).c_str(), 8) == ctx.bv_const(("y" + std::to_string(i)).c_str(), 8));
    auto bit = [&](const z3::expr &x) { return z3::ite(x, ctx.bv_val(1, 1), ctx.bv_val(0, 1)); };
    auto every = z3::zext(bit(same[0]), 31), none = ~bit(same[0]), nested = z3::concat(ctx.bv_val(0x7fffffff, 31), ~bit(same[15]));
    for (unsigned i = 1; i < 16; ++i) {
        every = every & z3::zext(bit(same[i]), 31);
        if (i < 15)
            none = none | ~bit(same[i]);
    }
    nested = ~(z3::concat(ctx.bv_val(0x7fffffff, 31), none) | nested);
    for (auto &x : {every, every.simplify(), nested, nested.simplify()}) {
        require(Alternatives::of(x == 0).size() == 16, "sixteen ways to differ", x);
        require(Alternatives::conjuncts(!(x == 0)).size() == 16, "sixteen equalities", x);
        // A condition that went through one step must come apart in the next as well.
        for (auto &y : Alternatives::conjuncts(x == 0))
            require(Alternatives::of(y).size() == 16, "sixteen ways after one step", y);
    }

    // Conditions belong together if a chain of shared unknowns connects them; the newest group comes first.
    ir::Groups groups;
    for (auto &unknowns : std::vector<std::vector<unsigned>>{{1}, {2}, {3, 1}, {}, {4}, {2, 5}, {5, 4}})
        groups.add(unknowns);
    require(groups.all() == std::vector<std::vector<size_t>>{{1, 4, 5, 6}, {3}, {0, 2}}, "groups", ctx.bool_val(false));
    std::cout << "Splitting checks passed " << split << "\n";
}
