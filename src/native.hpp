#pragma once
#include "common.hpp"
#include <z3++.h>
#include <algorithm>
#include <map>
#include <set>
#include <sstream>
#include <optional>
#include <cctype>

// 対象は外部状態を持たないunsignedの関数だけ。構文を読み飛ばさず、
// 翻訳できないときは翻訳単位ごと呼び出し側に返す。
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

// 区間の上限が32ビットを超える演算では、折り返しを無視せず全域に戻す。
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
    string name, key, trace;
    bool hit = false;
    unsigned queries = 0, intervals = 0, joins = 0, loops = 0, simplified = 0;
};

class Executor : public Cursor {
    z3::context &ctx;
    std::optional<z3::solver> solver;
    State vars;
    std::vector<string> parameters;
    z3::expr path;
    Report &report;
    bool active, induct, int_main = false;
    unsigned unwind;
    z3::expr bv(uint32_t n) { return ctx.bv_val(n, 32); }
    z3::solver &smt() {
        if (!solver)
            solver.emplace(ctx);
        return *solver;
    }
    z3::expr simplify(const z3::expr &e) {
        z3::params p(ctx);
        p.set("som", true);
        p.set("som_blowup", 4u);
        return e.simplify(p);
    }
    void verify(const z3::expr &condition, const string &label, bool by_range = false) {
        if (!active || !report.trace.empty())
            return;
        if (by_range) {
            ++report.intervals;
            return;
        }
        auto bad = simplify(path && !condition);
        if (bad.is_false()) {
            ++report.simplified;
            return;
        }
        auto &s = smt();
        ++report.queries;
        s.push();
        s.add(bad);
        auto result = s.check();
        if (result == z3::unknown)
            throw Unsupported{};
        if (result == z3::sat) {
            auto m = s.get_model();
            std::ostringstream out;
            out << "Trace for " << report.name << " at token " << pos << " (" << label << ")\n";
            for (auto &name : parameters)
                out << name << " = " << m.eval(ctx.bv_const(name.c_str(), 32), true) << "\n";
            for (unsigned j = 0; j < m.num_consts(); ++j) {
                auto sym = m.get_const_decl(j);
                if (sym.name().str().find("@iteration") == 0)
                    out << sym.name() << " = " << m.get_const_interp(sym) << "\n";
            }
            report.trace = out.str();
        }
        s.pop();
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
        require(vars.count(t));
        return vars.at(t);
    }
    Value expression(int minprec = -1, unsigned depth = 0) {
        require(depth < 100);
        static const std::map<string, int> prec{{"||", -1}, {"&&", 0}, {"|", 1},  {"^", 2},  {"&", 3},
                                                {"==", 4},  {"!=", 4}, {"<", 5},  {"<=", 5}, {">", 5},
                                                {">=", 5},  {"<<", 6}, {">>", 6}, {"+", 7},  {"-", 7},
                                                {"*", 8},   {"/", 8},  {"%", 8}};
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
        verify(pred.bits != bv(0), message, pred.range.lo > 0);
    }
    void branch(unsigned depth) {
        expect("(");
        auto test = expression().bits != bv(0);
        expect(")");
        auto before = vars;
        auto outer = path;
        path = outer && test;
        block(depth + 1);
        auto yes = vars;
        vars = before;
        path = outer && !test;
        if (take("else"))
            block(depth + 1);
        path = outer;
        for (auto &[name, v] : vars) {
            auto &a = yes.at(name);
            if (!z3::eq(a.bits, v.bits))
                v = {z3::ite(test, a.bits, v.bits),
                     {std::min(a.range.lo, v.range.lo), std::max(a.range.hi, v.range.hi)}};
        }
        ++report.joins;
    }
    void loop(bool counted);
    void block(unsigned depth) {
        require(depth < 64);
        expect("{");
        while (!take("}")) {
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
                require(depth == 0);
                loop(true);
                continue;
            }
            if (take("while")) {
                require(depth == 0);
                loop(false);
                continue;
            }
            if (take("__CPROVER_assume")) {
                require(depth == 0);
                expect("(");
                auto a = expression();
                expect(")");
                expect(";");
                if (active)
                    smt().add(a.bits != bv(0));
                continue;
            }
            if (take("unsigned")) {
                require(depth == 0);
                take("int");
                auto name = id();
                require(!vars.count(name));
                expect("=");
                auto value = expression();
                value.uns = true;
                vars.emplace(name, value);
            } else {
                auto name = id();
                require(vars.count(name));
                auto op = next();
                require(op == "=" || op == "+=" || op == "-=" || op == "*=" || op == "/=");
                auto value = expression();
                if (op != "=")
                    value = binary(op.substr(0, 1), vars.at(name), value);
                value.uns = true;
                vars.at(name) = value;
            }
            expect(";");
        }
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
    }
};

// 反復ごとに一定量を加減する変数から v(k) = v(0) + k*d を合成する。
// kは任意の実行中の反復。本文の途中にある検査もその位置の値で評価する。
inline void Executor::loop(bool counted) {
    expect("(");
    string index;
    if (counted) {
        expect("unsigned");
        take("int");
        index = id();
        require(!vars.count(index));
        expect("=");
        require(take("0") || take("0u"));
        expect(";");
        vars.emplace(index, Value{bv(0), {0, 0}});
    } else {
        index = peek();
        require(vars.count(index) && vars.at(index).range.hi == 0);
    }
    expect(index);
    expect("<");
    auto limit_name = peek();
    require(limit_name != index && limit_name != "(" && limit_name != "~");
    auto limit = atom(0);
    auto increment = [&] {
        if (take("++"))
            expect(index);
        else {
            expect(index);
            expect("++");
        }
    };
    if (counted) {
        expect(";");
        increment();
    }
    expect(")");
    expect("{");
    size_t body = pos;
    std::map<string, z3::expr> delta;
    std::set<string> sources{limit_name, index};
    bool incremented = counted;
    while (peek() != "}") {
        if (take("__CPROVER_assert")) {
            while (!take(";")) {
                require(peek() != "}");
                next();
            }
            continue;
        }
        if (!counted && (peek() == index || peek() == "++")) {
            increment();
            expect(";");
            require(peek() == "}");
            incremented = true;
            break;
        }
        string name = id();
        require(vars.count(name) && !delta.count(name));
        auto op = next();
        if (op == "++" || op == "--") {
            delta.emplace(name, op == "++" ? bv(1) : -bv(1));
        } else {
            if (op == "=") {
                expect(name);
                op = next() + "=";
            }
            require(op == "+=" || op == "-=");
            auto step = peek();
            require(step != "(" && step != "~" && step != index);
            sources.insert(step);
            auto value = atom(0);
            delta.emplace(name, op == "+=" ? value.bits : -value.bits);
        }
        expect(";");
    }
    require(incremented);
    for (auto &item : delta)
        require(!sources.count(item.first));
    if (!induct)
        verify(z3::ult(limit.bits, bv(unwind)), "unwinding assertion", limit.range.hi < unwind);

    auto k = ctx.bv_const(("@iteration" + std::to_string(body)).c_str(), 32);
    State initial = vars;
    auto outer = path;
    path = outer && z3::ult(k, limit.bits);
    vars.at(index) = {k};
    for (auto &[name, d] : delta)
        vars.at(name) = {initial.at(name).bits + k * d};

    pos = body;
    while (peek() != "}") {
        if (take("__CPROVER_assert")) {
            assertion();
            continue;
        }
        if (!counted && (peek() == index || peek() == "++")) {
            increment();
            expect(";");
            break;
        }
        auto name = id();
        while (!take(";"))
            next();
        vars.at(name) = {vars.at(name).bits + delta.at(name)};
    }
    expect("}");
    for (auto &[name, d] : delta) {
        auto start = initial.at(name).bits;
        auto step = vars.at(name).bits == (start + (k + bv(1)) * d);
        require(simplify(step).is_true());
        vars.at(name) = {start + limit.bits * d};
    }
    if (counted)
        vars.erase(index);
    else {
        limit.uns = true;
        vars.at(index) = limit;
    }
    path = outer;
    ++report.loops;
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
                 bool induction, bool stats, const fs::path &self) {
    auto funcs = split(lex(source));
    for (auto &name : entries)
        require(funcs.count(name));
    auto base = digest(read_file(self)) + digest(Z3_get_full_version()) +
                (induction ? "induct" : "bounded") + std::to_string(bound);
    std::map<string, Report> results;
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
        r.hit = selected && fs::exists(file) && read_file(file) == digest("safe:" + r.key);
        if (!r.hit)
            Executor(body, ctx, r, selected, induction, bound).execute();
    }
    int status = 0;
    for (auto &name : entries) {
        auto &r = results.at(name);
        if (!r.trace.empty()) {
            std::cout << "FAIL " << name << '\n' << r.trace;
            status = 10;
        } else {
            if (!r.hit)
                publish(fs::path(".tmc") / (r.key + ".native"), digest("safe:" + r.key));
            std::cout << (r.hit ? "HIT " : "PASS ") << name << '\n';
        }
        if (stats)
            std::cerr << "native " << name << " queries=" << r.queries << " interval=" << r.intervals
                      << " simplified=" << r.simplified << " joins=" << r.joins
                      << " induction=" << r.loops << '\n';
    }
    return status;
}
} // namespace native
