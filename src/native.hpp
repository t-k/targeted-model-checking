#pragma once
#include "quotient.hpp"
#include "common.hpp"
#include "generated/TmcCore.h"
#include "ir_witness.hpp"
#include "trip.hpp"
#include "array.hpp"
#include "grid.hpp"
#include "verdict_json.hpp"
#include <z3++.h>
#include <algorithm>
#include <chrono>
#include <map>
#include <set>
#include <sstream>
#include <optional>
#include <cctype>

// Supports only stateless unsigned functions; rather than skipping unsupported syntax,
// reject the entire translation unit back to the caller when translation fails.
namespace native {
struct Unsupported {};
inline void require(bool condition) {
    if (!condition)
        throw Unsupported{};
}

using Tokens = std::vector<string>;
inline Tokens lex(const string &s) {
    Tokens out;
    require(s.size() < 1024 * 1024 && s.find_first_of("#\\?") == string::npos);
    for (size_t i = 0; i < s.size();) {
        unsigned char c = s[i];
        if (std::isspace(c)) {
            ++i;
            continue;
        }
        size_t start = i++;
        if (c == '/' && i < s.size() && s[i] == '/') {
            while (i < s.size() && s[i] != '\n' && s[i] != '\r')
                ++i;
            continue;
        }
        if (c == '/' && i < s.size() && s[i] == '*') {
            auto end = s.find("*/", i + 1);
            require(end != string::npos);
            i = end + 2;
            continue;
        }
        if (std::isalnum(c) || c == '_') {
            while (i < s.size() && (std::isalnum((unsigned char)s[i]) || s[i] == '_'))
                ++i;
        } else if (c == '"') {
            while (i < s.size() && s[i] != '"') {
                require(s[i] != '\n' && s[i] != '\r' && s[i] != 0);
                ++i;
            }
            require(i < s.size());
            ++i;
        } else {
            static const std::set<string> pairs{"++", "--", "+=", "-=", "*=", "/=", "==",
                                                "!=", ">=", "<=", ">>", "<<", "&&", "||",
                                                "/*", "//", "<%", "%>", "<:", ":>"};
            if (pairs.count(s.substr(start, 2)))
                ++i;
        }
        out.emplace_back(s.substr(start, i - start));
    }
    return out;
}

struct Cursor {
    const Tokens &tokens;
    size_t pos = 0;
    const string &peek() const {
        static const string end;
        return pos < tokens.size() ? tokens[pos] : end;
    }
    string next() {
        require(pos < tokens.size());
        return tokens[pos++];
    }
    bool take(string_view t) {
        if (peek() != t)
            return false;
        ++pos;
        return true;
    }
    void expect(string_view t) { require(take(t)); }
    string id() {
        auto s = next();
        static const std::set<string> reserved{
            "auto",     "break",  "case",   "char",     "const",    "continue", "default",  "do",
            "double",   "else",   "enum",   "extern",   "float",    "for",      "goto",     "if",
            "inline",   "int",    "long",   "register", "restrict", "return",   "short",    "signed",
            "sizeof",   "static", "struct", "switch",   "typedef",  "union",    "unsigned", "void",
            "volatile", "while",  "asm",    "typeof",   "bool",     "true",     "false",    "linux",
            "unix",     "arm",    "i386",   "main",     "assert"};
        require(std::isalpha((unsigned char)s[0]) && !reserved.count(s));
        return s;
    }
};

// When an operation's upper bound exceeds 32 bits, reset to the full range instead of ignoring wraparound.
struct Range {
    uint64_t lo = 0, hi = UINT32_MAX;
};
struct Value {
    z3::expr bits;
    Range range{};
    bool uns = true;
};
using State = std::map<string, Value>;

inline Range arithmetic(const string &op, Range a, Range b) {
    if (op == "+" && a.hi + b.hi <= UINT32_MAX)
        return {a.lo + b.lo, a.hi + b.hi};
    if (op == "-" && a.lo >= b.hi)
        return {a.lo - b.hi, a.hi - b.lo};
    if (op == "*" && a.hi * b.hi <= UINT32_MAX)
        return {a.lo * b.lo, a.hi * b.hi};
    if (op == "&")
        return {0, std::min(a.hi, b.hi)};
    if (op == "%" && b.lo > 0)
        return {0, std::min(a.hi, b.hi - 1)};
    if (op == "/" && b.lo > 0)
        return {a.lo / b.hi, a.hi / b.lo};
    if (op == ">>" && b.hi < 32)
        return {a.lo >> b.hi, a.hi >> b.lo};
    if (op == "<<" && b.hi < 32 && (a.hi << b.hi) <= UINT32_MAX)
        return {a.lo << b.lo, a.hi << b.hi};
    return {};
}

struct Report {
    string name, key, trace, qualifier;
    bool hit = false, vacuous = false, unwinding = false;
    unsigned grids = 0, prefixes = 0, queries = 0, intervals = 0, joins = 0, loops = 0, inducted = 0,
             quadratic = 0, arrays = 0, simplified = 0;
};

class Executor : public Cursor {
    z3::context &ctx;
    std::optional<z3::solver> solver;
    State vars;
    // Represent each array as an expression giving the value at an arbitrary @slot position.
    struct Array {
        std::vector<uint32_t> shape;
        z3::expr element;
    };
    using Arrays = std::map<string, Array>;
    Arrays arrays;
    struct Access {
        string name;
        z3::expr index, guard;
        std::optional<z3::expr> value;
        std::vector<z3::expr> axes;
    };
    struct Events {
        std::vector<Access> accesses;
        bool nested = false;
        std::vector<z3::expr> axes;
    };
    Events *recording = nullptr;
    unsigned loopLevel = 0;
    z3::expr slot(const string &name) { return ctx.bv_const("@slot", 32 * arrays.at(name).shape.size()); }
    z3::expr replace(z3::expr e, const z3::expr &from, const z3::expr &to) {
        z3::expr_vector src(ctx), dest(ctx);
        src.push_back(from);
        dest.push_back(to);
        return e.substitute(src, dest).simplify();
    }
    void declareArray(const string &name);
    z3::expr subscript(const string &name, unsigned depth);
    Value load(const string &name, const z3::expr &at);
    void store(const string &name, const z3::expr &at, const z3::expr &value);
    struct Dependence {
        Access write;
        std::optional<z3::expr> ordinal;
    };
    template <class Prove> Arrays grid(Arrays, const Events &, Prove);
    template <class Prove> Arrays summarize(Arrays initial, const Events &, const z3::expr &k, Prove prove);
    template <class Prove, class StateAt, class Update>
    void prefix(const Dependence &, const z3::expr &, const z3::expr &, size_t, unsigned, Arrays &, Arrays &,
                Prove, StateAt, Update);

    std::vector<string> parameters;
    z3::expr path;
    Report &report;
    bool active, induct, int_main = false;
    bool sawAssume = false, feasibleAssert = false;
    bool hasDivision = false;
    bool probe = false, firstTrial = false;
    uint64_t stores = 0;
    unsigned loopWork = 0;
    unsigned unwind;
    unsigned indepTimeoutMs = [] {
        if (const char *v = std::getenv("TMC_INDEP_TIMEOUT_MS"); v && *v) {
            string sv(v);
            if (sv != "0" && sv.size() <= 9 && sv[0] != '0' &&
                sv.find_first_not_of("0123456789") == string::npos)
                return static_cast<unsigned>(std::stoul(sv));
        }
        return 0u;
    }();
    std::chrono::steady_clock::time_point deadline = indepTimeoutMs
        ? std::chrono::steady_clock::now() + std::chrono::milliseconds(indepTimeoutMs)
        : std::chrono::steady_clock::time_point{};
    z3::expr bv(uint32_t n) { return ctx.bv_val(n, 32); }
    void checkDeadline() const {
        if (indepTimeoutMs && std::chrono::steady_clock::now() >= deadline)
            throw Unsupported{};
    }
    z3::solver &smt() {
        if (!solver)
            solver.emplace(ctx);
        if (indepTimeoutMs) {
            auto now = std::chrono::steady_clock::now();
            if (now >= deadline)
                throw Unsupported{};
            auto rem = std::chrono::duration_cast<std::chrono::milliseconds>(deadline - now).count();
            solver->set("timeout", rem > 0 ? static_cast<unsigned>(rem) : 1u);
        }
        return *solver;
    }
    z3::expr simplify(const z3::expr &e) {
        z3::params p(ctx);
        p.set("som", true);
        p.set("som_blowup", 4u);
        return e.simplify(p);
    }
    // Bit-blasting conditional polynomials directly leaves expensive multipliers intact.
    // If substituting both boolean constants for a guard yields a tautology, the original formula is valid too.
    bool tautology(z3::expr e, unsigned budget) {
        e = simplify(e);
        if (e.is_true())
            return true;
        if (!budget || e.is_false())
            return false;
        std::vector<z3::expr> work{e};
        std::set<unsigned> seen;
        while (!work.empty()) {
            auto node = work.back();
            work.pop_back();
            if (!seen.insert(node.id()).second)
                continue;
            if (node.is_ite()) {
                z3::expr_vector from(ctx), yes(ctx), no(ctx);
                from.push_back(node.arg(0));
                yes.push_back(ctx.bool_val(true));
                no.push_back(ctx.bool_val(false));
                return tautology(e.substitute(from, yes), budget - 1) &&
                       tautology(e.substitute(from, no), budget - 1);
            }
            for (unsigned i = 0; i < node.num_args(); ++i)
                work.push_back(node.arg(i));
        }
        return false;
    }
    void verify(const z3::expr &condition, const string &label, bool by_range = false, bool isUnwinding = false) {
        if (!active || probe)
            return;
        if (!report.trace.empty() && (!report.unwinding || isUnwinding))
            return;
        if (by_range) {
            ++report.intervals;
            return;
        }
        auto goal = path && !condition;
        // Registered solver assumptions may also contain the same quotient.
        if (hasDivision && (!solver || solver->assertions().empty()))
            goal = ir::reduceQuotient(goal);
        auto bad = simplify(goal);
        if (bad.is_false() || (report.loops && tautology(!bad,4))) {
            ++report.simplified;
            return;
        }
        std::optional<z3::model> model;
        // Always check via the solver when assumptions are registered; never treat candidate failure as a proof.
        if (!solver && report.joins>=8 && !loopLevel) {
            std::map<string,z3::expr> inputs;
            for (auto &name : parameters)
                inputs.emplace(name,ctx.bv_const(name.c_str(),32));
            model = ir::endpointModel(bad,inputs);
        }
        if (!model) {
            auto &s = smt();
            ++report.queries;
            s.push();
            s.add(bad);
            auto result = s.check();
            if (result == z3::sat)
                model = s.get_model();
            s.pop();
            if (result == z3::unknown)
                throw Unsupported{};
        }
        if (model) {
            auto &m = *model;
            std::ostringstream out;
            out << "Trace for " << report.name << " at token " << pos << " (" << label << ")\n";
            for (auto &name : parameters)
                out << name << " = " << m.eval(ctx.bv_const(name.c_str(), 32), true) << "\n";
            for (unsigned j = 0; j < m.num_consts(); ++j) {
                auto sym = m.get_const_decl(j);
                if (sym.name().str().find("@iteration") == 0 || sym.name().str().find("@array.") == 0)
                    out << sym.name() << " = " << m.get_const_interp(sym) << "\n";
            }
            report.trace = out.str();
            report.unwinding = isUnwinding;
        }
    }
    Value binary(const string &op, const Value &a, const Value &b) {
        auto x = a.bits, y = b.bits;
        Range l = a.range, r = b.range;
        auto cmp = [&](z3::expr e, bool yes, bool no) -> Value {
            return {z3::ite(e, bv(1), bv(0)), {yes ? 1u : 0u, no ? 0u : 1u}, false};
        };
        if (op == "&&")
            return cmp(x != bv(0) && y != bv(0), l.lo && r.lo, !l.hi || !r.hi);
        if (op == "||")
            return cmp(x != bv(0) || y != bv(0), l.lo || r.lo, !l.hi && !r.hi);
        if (op == "==" || op == "!=") {
            bool eq = l.lo == l.hi && l.lo == r.lo && r.lo == r.hi;
            bool ne = l.hi < r.lo || r.hi < l.lo;
            return op == "==" ? cmp(x == y, eq, ne) : cmp(x != y, ne, eq);
        }
        if (op == "<")
            return cmp(z3::ult(x, y), l.hi < r.lo, l.lo >= r.hi);
        if (op == ">")
            return cmp(z3::ugt(x, y), l.lo > r.hi, l.hi <= r.lo);
        if (op == "<=")
            return cmp(z3::ule(x, y), l.hi <= r.lo, l.lo > r.hi);
        if (op == ">=")
            return cmp(z3::uge(x, y), l.lo >= r.hi, l.hi < r.lo);
        require(a.uns || b.uns);
        auto bounds = arithmetic(op, l, r);
        if (op == "+")
            return {x + y, bounds};
        if (op == "-")
            return {x - y, bounds};
        if (op == "*")
            return {x * y, bounds};
        if (op == "&")
            return {x & y, bounds};
        if (op == "|")
            return {x | y};
        if (op == "^")
            return {x ^ y};
        if (op == "/" || op == "%") {
            if (op == "/") hasDivision = true;
            verify(y != bv(0), "division by zero", r.lo > 0);
            return {op == "/" ? z3::udiv(x, y) : z3::urem(x, y), bounds};
        }
        require(a.uns && (op == "<<" || op == ">>"));
        verify(z3::ult(y, bv(32)), "shift range", r.hi < 32);
        return {op == "<<" ? z3::shl(x, y) : z3::lshr(x, y), bounds};
    }
    Value atom(unsigned depth) {
        if (take("(")) {
            auto v = expression(-1, depth + 1);
            expect(")");
            return v;
        }
        if (take("~")) {
            require(depth < 100);
            auto v = atom(depth + 1);
            require(v.uns);
            return {~v.bits};
        }
        auto t = next();
        if (std::isdigit((unsigned char)t[0])) {
            bool u = t.back() == 'u' || t.back() == 'U';
            if (u)
                t.pop_back();
            require(!t.empty() && t.size() <= 10 && (t == "0" || t[0] != '0') &&
                    t.find_first_not_of("0123456789") == string::npos);
            auto n = std::stoull(t);
            require(n <= (u ? UINT32_MAX : static_cast<unsigned>(INT32_MAX)));
            return {bv(n), {n, n}, u};
        }
        if (arrays.count(t))
            return load(t, subscript(t, depth));
        require(vars.count(t));
        return vars.at(t);
    }
    Value expression(int minprec = -1, unsigned depth = 0) {
        require(depth < 100);
        static const std::map<string, int> prec{{"||", -1}, {"&&", 0}, {"|", 1},  {"^", 2}, {"&", 3},  {"==", 4},
                                                {"!=", 4},  {"<", 5},  {"<=", 5}, {">", 5}, {">=", 5}, {"<<", 6},
                                                {">>", 6},  {"+", 7},  {"-", 7},  {"*", 8}, {"/", 8},  {"%", 8}};
        auto v = atom(depth);
        while (prec.count(peek()) && prec.at(peek()) >= minprec) {
            auto op = next();
            auto outer = path;
            if (op == "||")
                path = outer && v.bits == bv(0);
            if (op == "&&")
                path = outer && v.bits != bv(0);
            auto rhs = expression(prec.at(op) + 1, depth + 1);
            path = outer;
            v = binary(op, v, rhs);
        }
        return v;
    }
    void assertion() {
        expect("(");
        auto pred = expression();
        expect(",");
        auto message = next();
        require(message[0] == '"');
        expect(")");
        expect(";");
        if (active && !probe && !feasibleAssert) {
            if (!sawAssume && path.is_true()) {
                feasibleAssert = true;
            } else {
                auto &s = smt();
                s.push();
                s.add(path);
                auto st = s.check();
                s.pop();
                if (st == z3::unknown)
                    throw Unsupported{};
                if (st == z3::sat)
                    feasibleAssert = true;
            }
        }
        verify(pred.bits != bv(0), message, pred.range.lo > 0);
    }
    void branch(unsigned depth) {
        expect("(");
        auto test = expression().bits != bv(0);
        expect(")");
        auto before = vars;
        auto saved = arrays;
        auto outer = path;
        path = outer && test;
        block(depth + 1);
        auto taken = arrays;
        arrays = saved;
        auto yes = vars;
        vars = before;
        path = outer && !test;
        if (take("else"))
            block(depth + 1);
        path = outer;
        merge(test,yes,taken);
    }
    void merge(const z3::expr &test, const State &yes, const Arrays &taken);
    void selection(unsigned depth);
    void loop(bool counted, unsigned depth);
    void block(unsigned depth, bool arm = false) {
        require(depth < 64);
        if (!arm)
            expect("{");
        std::vector<string> locals;
        while (arm ? peek()!="}" && peek()!="case" && peek()!="default" && peek()!="break" : !take("}")) {
            checkDeadline();
            if (take("switch")) {
                selection(depth);
                continue;
            }
            if (arm && peek()=="{") {
                block(depth+1);
                continue;
            }
            if (take("__CPROVER_assert")) {
                assertion();
                continue;
            }
            if (take("return")) {
                require(int_main && depth == 0);
                expect("0");
                expect(";");
                expect("}");
                return;
            }
            if (take("if")) {
                branch(depth);
                continue;
            }
            if (take("for")) {
                loop(true, depth);
                continue;
            }
            if (take("while")) {
                loop(false, depth);
                continue;
            }
            if (take("__CPROVER_assume")) {
                require(depth == 0);
                expect("(");
                auto a = expression();
                expect(")");
                expect(";");
                if (active) {
                    sawAssume = true;
                    smt().add(a.bits != bv(0));
                }
                continue;
            }
            if (take("unsigned")) {
                require(!arm);
                take("int");
                auto name = id();
                require(!vars.count(name) && !arrays.count(name));
                if (take("[")) {
                    require(depth == 0);
                    declareArray(name);
                    expect(";");
                    continue;
                }
                expect("=");
                auto value = expression();
                value.uns = true;
                vars.emplace(name, value);
                if (depth)
                    locals.push_back(name);
            } else {
                bool prefix = peek() == "++" || peek() == "--";
                auto inc = prefix ? next() : string();
                auto name = id();
                std::optional<z3::expr> at;
                if (arrays.count(name))
                    at = subscript(name, 0);
                else
                    require(vars.count(name));
                auto read = [&] { return at ? load(name, *at) : vars.at(name); };
                auto op = prefix ? inc : next();
                auto value = [&]() -> Value {
                    if (op == "++" || op == "--")
                        return binary(op == "++" ? "+" : "-", read(), Value{bv(1), {1, 1}});
                    require(op == "=" || op == "+=" || op == "-=" || op == "*=" || op == "/=");
                    auto rhs = expression();
                    return op == "=" ? rhs : binary(op.substr(0, 1), read(), rhs);
                }();
                value.uns = true;
                if (at)
                    store(name, *at, value.bits);
                else
                    vars.at(name)=value;
            }
            expect(";");
        }
        for (auto &name:locals)
            vars.erase(name);
    }

  public:
    Executor(const Tokens &t, z3::context &c, Report &r, bool run, bool induction, unsigned bound)
        : Cursor{t}, ctx(c), path(c.bool_val(true)), report(r), active(run), induct(induction),
          unwind(bound) {}
    void execute() {
        int_main = take("int");
        if (!int_main)
            expect("void");
        else
            require(report.name == "main");
        expect(report.name);
        expect("(");
        if (report.name == "main")
            require(peek() == "void" || peek() == ")");
        if (!take("void") && peek() != ")") {
            do {
                expect("unsigned");
                take("int");
                auto name = id();
                require(!vars.count(name));
                vars.emplace(name, Value{ctx.bv_const(name.c_str(), 32)});
                parameters.push_back(name);
            } while (take(","));
        }
        expect(")");
        block(0);
        require(pos == tokens.size());
        if (active && report.trace.empty() && sawAssume && !feasibleAssert && solver) {
            auto st = smt().check();
            if (st == z3::unknown)
                throw Unsupported{};
            if (st == z3::unsat)
                report.vacuous = true;
        }
    }
};

#include "native_switch.inc"
#include "native_grid.inc"
#include "native_array.inc"

// Use the first two iterations only to synthesize candidates; re-run the body for symbolic k to prove preservation.
inline void Executor::loop(bool counted, unsigned depth) {
    require(++loopWork <= 4096);
    if (recording)
        recording->nested = true;
    auto priorStores = stores;
    ++loopLevel;
    auto saved = arrays;
    auto entryArrays = saved;
    expect("(");
    string index;
    if (counted) {
        expect("unsigned");
        take("int");
        index = id();
        require(!vars.count(index) && !arrays.count(index));
        expect("=");
        auto start = expression();
        start.uns = true;
        vars.emplace(index, start);
        expect(";");
    } else {
        index = peek();
        require(vars.count(index));
    }
    expect(index);
    auto cmp = next();
    require(cmp == "<" || cmp == "<=" || cmp == ">" || cmp == ">=" || cmp == "!=");
    auto limitName = peek();
    require(limitName != index && limitName != "(" && limitName != "~");
    require(!arrays.count(limitName));
    auto limit = atom(0).bits;
    auto start = vars.at(index).bits;
    bool up = cmp == "<" || cmp == "<=";
    uint64_t step = 1;
    if (counted) {
        expect(";");
        bool prefix = peek() == "++" || peek() == "--";
        if (!prefix)
            expect(index);
        auto op = next();
        if (prefix)
            expect(index);
        if (op == "-=" || op == "+=") {
            require(std::isdigit((unsigned char)peek()[0]));
            auto amount = atom(0);
            require(amount.range.lo == amount.range.hi && amount.range.lo > 0);
            step = amount.range.lo;
        } else
            require(op == "++" || op == "--");
        bool adding = op == "++" || op == "+=";
        if (cmp == "!=")
            up = adding;
        require(up == adding);
    }
    expect(")");
    auto body = pos;
    // Exclude inner trial runs from recording and pass only symbolic-iteration accesses to the parent.
    auto parent = recording;
    recording = nullptr;
    auto initial = vars;
    auto outer = path;
    auto run = [&] {
        pos = body;
        arrays = entryArrays;
        block(depth + 1);
        arrays = saved;
    };
    auto normal = [&](const z3::expr &e) {
        z3::params p(ctx);
        p.set("som", true);
        p.set("som_blowup", 8u);
        return e.simplify(p);
    };
    auto prove = [&](const z3::expr &e) {
        auto simple = normal(e);
        if (tautology(simple, 4))
            return;
        require(!simple.is_false());
        auto &s = smt();
        s.push();
        s.add(!simple);
        ++report.queries;
        auto result = s.check();
        s.pop();
        require(result == z3::unsat);
    };
    auto wasProbe = probe;
    auto entered = normal(binary(cmp, initial.at(index), Value{limit}).bits != bv(0));
    // Even if no closed form can be built, preserve any violation actually reached on the first iteration.
    auto before = report;
    auto priorTrial = firstTrial;
    firstTrial = true;
    path = outer && entered;
    run();
    firstTrial = priorTrial;
    path = outer;
    if (entered.is_false() || (!report.trace.empty() && !report.unwinding)) {
        recording = parent;
        --loopLevel;
        vars = initial;
        if (counted)
            vars.erase(index);
        probe = wasProbe;
        if (!probe)
            ++report.loops;
        return;
    }
    before.queries = report.queries;
    report = std::move(before);
    probe = true;
    if (!counted) {
        auto diff = normal(vars.at(index).bits - start);
        require(diff.is_numeral_u64(step) && step != 0);
        if (cmp == "!=")
            up = step == 1;
        if (!up)
            step = uint32_t(0 - step);
    }
    auto stride = up ? bv(step) : -bv(step);
    auto update = [&] {
        if (counted)
            vars.at(index) = {normal(vars.at(index).bits + stride)};
    };
    update();
    auto first = vars;
    run();
    update();

    auto k = ctx.bv_const(("@iteration" + std::to_string(body)).c_str(), 32);
    auto t = ctx.bv_const(("@triangle" + std::to_string(body)).c_str(), 32);
    std::map<string, std::pair<z3::expr, z3::expr>> differences;
    bool quadratic = false;
    for (auto &[name, v] : initial) {
        auto one = first.at(name).bits;
        auto d = normal(one - v.bits);
        auto dd = normal(vars.at(name).bits - one - d);
        if (tautology(dd == bv(0), 4))
            dd = bv(0);
        if (name == index) {
            prove(d == stride && dd == bv(0));
            continue;
        }
        if (z3::eq(d, bv(0)) && z3::eq(dd, bv(0)))
            continue;
        quadratic |= !z3::eq(dd, bv(0));
        differences.emplace(name, std::make_pair(d, dd));
    }
    auto stateAt = [&](const z3::expr &n, const z3::expr &tri) {
        auto result = initial;
        result.at(index) = {normal(start + n * stride)};
        for (auto &[name, d] : differences)
            result.at(name) = {normal(initial.at(name).bits + n * d.first + tri * d.second)};
        return result;
    };
    require(cmp != "!=" || step == 1);
    auto trips = cmp == "!=" ? Trip{normal(up ? limit - start : start - limit), ctx.bool_val(true)}
                             : trip(start, limit, up, cmp == "<=" || cmp == ">=", step);
    prove(z3::implies(outer, trips.safe));
    auto n = trips.count;
    // Treating the triangular number as an independent symbol avoids division and large products in preservation checks.
    vars = stateAt(k, t);
    if (vars.count(limitName))
        prove(vars.at(limitName).bits == limit);
    // Carry the enclosing outer loop bounds into inner termination checks.
    path = outer && z3::ult(k, n);
    run();
    path = outer;
    update();
    auto nextState = stateAt(k + bv(1), t + k);
    for (auto &[name, v] : vars)
        if (!z3::eq(v.bits, nextState.at(name).bits))
            prove(normal(v.bits - nextState.at(name).bits) == bv(0));
    // The first inner iteration can use concrete values; defer post-write iterations and trailing statements until outer disjointness is proved.
    probe = wasProbe || (priorTrial && stores != priorStores);

    auto finalArrays = saved;
    if (parent) {
        recording = parent;
        parent->axes.push_back(k);
        path = outer && z3::ult(k, n);
        vars = stateAt(k, quadratic ? triangle(k) : bv(0));
        run();
        path = outer;
        parent->axes.pop_back();
    }
    if (!probe) {
        if (!induct)
            verify(z3::ult(n, bv(unwind)), "unwinding assertion", false, true);
        path = outer && z3::ult(k, n);
        auto current = stateAt(k, quadratic ? triangle(k) : bv(0));
        if (!saved.empty() && loopLevel == 1) {
            // Verify dependences over the actual iteration range first, and report counterexamples only if they hold.
            Events events;
            events.axes.push_back(k);
            recording = &events;
            probe = true;
            vars = current;
            run();
            probe = false;
            recording = nullptr;
            try {
                finalArrays = summarize(saved, events, k, prove);
            } catch (const Dependence &dep) {
                unsigned writes = 0;
                for (auto &a : events.accesses)
                    writes += a.value.has_value();
                require(writes == 1);
                prefix(dep, k, n, body, depth, entryArrays, finalArrays, prove, stateAt, update);
            }
        }
        vars = std::move(current);
        run();
        path = outer;
        ++report.loops;
        bool loopFeasible = true;
        if (active && sawAssume) {
            auto &s = smt();
            s.push();
            s.add(outer && z3::ult(bv(0), n));
            auto st = s.check();
            s.pop();
            if (st == z3::unknown)
                throw Unsupported{};
            loopFeasible = (st == z3::sat);
        }
        if (loopFeasible)
            ++report.inducted;
        report.quadratic += quadratic;
    }
    arrays = std::move(finalArrays);
    --loopLevel;
    vars = stateAt(n, quadratic ? triangle(n) : bv(0));
    if (counted)
        vars.erase(index);
}

inline std::map<string, Tokens> split(const Tokens &ts) {
    Cursor c{ts};
    std::map<string, Tokens> funcs;
    while (c.pos < ts.size()) {
        size_t start = c.pos;
        require(c.take("void") || c.take("int"));
        auto name = c.take("main") ? string("main") : c.id();
        require(!funcs.count(name));
        while (!c.take("{"))
            c.next();
        size_t depth = 1;
        while (depth) {
            auto t = c.next();
            if (t == "{")
                ++depth;
            if (t == "}")
                --depth;
        }
        funcs.emplace(name, Tokens(ts.begin() + start, ts.begin() + c.pos));
    }
    return funcs;
}

inline int check(const string &source, const std::vector<string> &entries, unsigned bound,
                 bool induction, bool stats, const fs::path &self,
                 const verdict::Policy &policy = {},
                 std::vector<verdict::Record> *records = nullptr, verdict::Journal *journal = nullptr) {
    auto funcs = split(lex(source));
    for (auto &name : entries)
        require(funcs.count(name));
    auto base = digest(read_file(self)) + digest(Z3_get_full_version()) +
                (induction ? "induct" : "bounded") + std::to_string(bound);
    std::map<string, Report> results;
    verdict::Reporter reporter{policy, records, journal};
    std::map<string, verdict::Outcome> outcomes;
    // Turn a finished report into a verdict, publishing its cache record when it passed.
    auto settle = [&](const string &name, Report &r) {
        verdict::Outcome out;
        if (!r.trace.empty()) {
            bool asUnknown = r.unwinding && policy.unwindAsUnknown;
            out.status = asUnknown ? 124 : 10;
            out.record = {name, asUnknown ? "UNKNOWN" : "FAIL", "native", false, "none", "reachable",
                          r.unwinding ? "unwinding_assertion" : "assertion_violation", bound, r.trace};
            out.text = asUnknown ? "UNKNOWN " + name + " (unwinding assertion)\n" : "FAIL " + name + '\n' + r.trace;
            return out;
        }
        if (!r.hit) {
            r.qualifier = r.vacuous ? "vacuous"
                        : (induction && r.inducted > 0) ? "inductive"
                        : "bounded, unwind=" + std::to_string(bound);
            publish(fs::path(".tmc") / (r.key + ".native"),
                    digest("safe:" + r.key + ":" + r.qualifier) + "\n" + r.qualifier + "\n");
        }
        return verdict::passOutcome(name, "native", r.hit, r.qualifier, policy);
    };
    z3::context ctx;
    for (auto &[name, body] : funcs) {
        bool selected = std::find(entries.begin(), entries.end(), name) != entries.end();
        auto &r = results[name];
        r.name = name;
        string normalized;
        for (auto &token : body) {
            normalized += token;
            normalized += '\0';
        }
        r.key = digest(base + digest(normalized));
        auto file = fs::path(".tmc") / (r.key + ".native");
        r.hit = false;
        if (selected && fs::exists(file)) {
            auto content = read_file(file);
            auto nl = content.find('\n');
            if (nl != string::npos && content.size() > nl + 2 && content.back() == '\n') {
                auto mac = content.substr(0, nl);
                auto qual = content.substr(nl + 1, content.size() - nl - 2);
                bool validQual = qual == "inductive" || qual == "vacuous" ||
                                 qual == "bounded, unwind=" + std::to_string(bound);
                if (validQual && mac == digest("safe:" + r.key + ":" + qual)) {
                    r.hit = true;
                    r.qualifier = std::move(qual);
                }
            }
        }
        if (!r.hit)
            Executor(body, ctx, r, selected, induction, bound).execute();
        // Later functions may outlast the global deadline, so record this one before starting them.
        if (selected && journal && journal->active()) {
            auto &out = outcomes.emplace(name, settle(name, r)).first->second;
            for (auto times = std::count(entries.begin(), entries.end(), name); times > 0; --times)
                reporter.note(out);
        }
    }
    int status = 0;
    for (auto &name : entries) {
        auto &r = results.at(name);
        auto early = outcomes.find(name);
        auto out = early == outcomes.end() ? settle(name, r) : early->second;
        status = verdict::mergeStatus(status, out.status);
        reporter.show(out, std::cout);
        if (stats)
            std::cerr << "native " << name << " queries=" << r.queries << " interval=" << r.intervals
                      << " simplified=" << r.simplified << " joins=" << r.joins
                      << " induction=" << r.loops << " quadratic=" << r.quadratic << " arrays=" << r.arrays << " prefixes=" << r.prefixes << " grids=" << r.grids << '\n';
    }
    return status;
}
} // namespace native
