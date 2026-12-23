#pragma once
#include <algorithm>
#include <cctype>
#include <filesystem>
#include <string>
#include <utility>
#include <vector>

namespace ir {

// Rewrites CBMC-specific syntax (__CPROVER_loop_invariant, __CPROVER_assigns,
// __CPROVER_decreases, __CPROVER_forall, __CPROVER_exists) into standard C
// plus TMC intrinsics so Clang can compile it for --engine independent.
// Returns {rewritten_source, changed}. When no CBMC contract tokens appear,
// returns immediately without modifying the source.
inline std::pair<std::string, bool> rewriteCproverContracts(const std::string &src,
                                                            const std::string &sourceDir = "") {
    bool needQsort = src.find("qsort(") != std::string::npos || src.find("qsort (") != std::string::npos;
    bool needBsearch = src.find("bsearch(") != std::string::npos || src.find("bsearch (") != std::string::npos;
    if (!needQsort && !needBsearch &&
        src.find("__CPROVER_loop_invariant") == std::string::npos &&
        src.find("__CPROVER_assigns") == std::string::npos &&
        src.find("__CPROVER_decreases") == std::string::npos &&
        src.find("__CPROVER_forall") == std::string::npos &&
        src.find("__CPROVER_exists") == std::string::npos)
        return {src, false};

    auto isIdent = [](char c) { return std::isalnum(static_cast<unsigned char>(c)) || c == '_'; };

    // Skip whitespace and C/C++ comments starting at pos.
    auto skipWs = [&](const std::string &s, size_t i) -> size_t {
        while (i < s.size()) {
            if (std::isspace(static_cast<unsigned char>(s[i]))) {
                ++i;
            } else if (i + 1 < s.size() && s[i] == '/' && s[i + 1] == '/') {
                i += 2;
                while (i < s.size() && s[i] != '\n') ++i;
            } else if (i + 1 < s.size() && s[i] == '/' && s[i + 1] == '*') {
                i += 2;
                while (i + 1 < s.size() && !(s[i] == '*' && s[i + 1] == '/')) ++i;
                if (i + 1 < s.size()) i += 2;
            } else {
                break;
            }
        }
        return i;
    };

    // Match balanced delimiters '('..')' or '{'..'}' starting at openPos.
    // Returns index of matching close delimiter, or npos on failure.
    auto matchDelim = [&](const std::string &s, size_t openPos, char openC, char closeC) -> size_t {
        if (openPos >= s.size() || s[openPos] != openC)
            return std::string::npos;
        int depth = 0;
        for (size_t i = openPos; i < s.size(); ++i) {
            char c = s[i];
            if (c == '"' || c == '\'') {
                char q = c;
                ++i;
                while (i < s.size() && s[i] != q) {
                    if (s[i] == '\\' && i + 1 < s.size()) ++i;
                    ++i;
                }
            } else if (i + 1 < s.size() && c == '/' && s[i + 1] == '/') {
                i += 2;
                while (i < s.size() && s[i] != '\n') ++i;
            } else if (i + 1 < s.size() && c == '/' && s[i + 1] == '*') {
                i += 2;
                while (i + 1 < s.size() && !(s[i] == '*' && s[i + 1] == '/')) ++i;
                if (i + 1 < s.size()) ++i;
            } else if (c == openC) {
                ++depth;
            } else if (c == closeC) {
                if (--depth == 0)
                    return i;
            }
        }
        return std::string::npos;
    };

    auto trim = [](std::string t) {
        size_t a = 0, b = t.size();
        while (a < b && std::isspace(static_cast<unsigned char>(t[a]))) ++a;
        while (b > a && std::isspace(static_cast<unsigned char>(t[b - 1]))) --b;
        return t.substr(a, b - a);
    };

    auto splitTopLevelCommas = [&](const std::string &s) -> std::vector<std::string> {
        std::vector<std::string> parts;
        int pdepth = 0, bdepth = 0, sdepth = 0;
        size_t start = 0;
        for (size_t i = 0; i < s.size(); ++i) {
            char c = s[i];
            if (c == '(') ++pdepth;
            else if (c == ')') --pdepth;
            else if (c == '{') ++bdepth;
            else if (c == '}') --bdepth;
            else if (c == '[') ++sdepth;
            else if (c == ']') --sdepth;
            else if (c == ',' && pdepth == 0 && bdepth == 0 && sdepth == 0) {
                auto part = trim(s.substr(start, i - start));
                if (!part.empty()) parts.push_back(part);
                start = i + 1;
            }
        }
        auto tail = trim(s.substr(start));
        if (!tail.empty()) parts.push_back(tail);
        return parts;
    };

    // Map a C integer type string to a __CPROVER_nondet_* call.
    auto nondetForType = [&](const std::string &ty) -> std::string {
        std::string t = trim(ty);
        if (t == "int" || t == "signed" || t == "signed int" || t == "int32_t")
            return "__CPROVER_nondet_int()";
        if (t == "unsigned" || t == "unsigned int" || t == "uint32_t")
            return "__CPROVER_nondet_uint()";
        if (t == "long" || t == "signed long" || t == "int64_t")
            return "__CPROVER_nondet_long()";
        if (t == "unsigned long" || t == "size_t" || t == "uint64_t")
            return "__CPROVER_nondet_ulong()";
        if (t == "long long" || t == "signed long long")
            return "__CPROVER_nondet_llong()";
        if (t == "unsigned long long")
            return "__CPROVER_nondet_ullong()";
        if (t == "short" || t == "signed short" || t == "int16_t")
            return "(short)__CPROVER_nondet_int()";
        if (t == "unsigned short" || t == "uint16_t")
            return "(unsigned short)__CPROVER_nondet_uint()";
        if (t == "char" || t == "signed char" || t == "int8_t")
            return "(signed char)__CPROVER_nondet_int()";
        if (t == "unsigned char" || t == "uint8_t")
            return "(unsigned char)__CPROVER_nondet_uint()";
        return "";
    };

    // Parse `{ TYPE VAR; BODY }` for __CPROVER_forall / __CPROVER_exists.
    struct Quantifier {
        bool isForall = false;
        std::string type;
        std::string var;
        std::string pre;   // non-empty if `pre ==> body`
        std::string body;
        bool valid = false;
    };

    auto parseQuantifier = [&](const std::string &s, size_t kwPos, size_t &afterPos) -> Quantifier {
        Quantifier q;
        size_t kwLen = 0;
        if (s.compare(kwPos, 16, "__CPROVER_forall") == 0) {
            q.isForall = true;
            kwLen = 16;
        } else if (s.compare(kwPos, 16, "__CPROVER_exists") == 0) {
            q.isForall = false;
            kwLen = 16;
        } else {
            return q;
        }
        size_t openB = skipWs(s, kwPos + kwLen);
        size_t closeB = matchDelim(s, openB, '{', '}');
        if (closeB == std::string::npos)
            return q;
        std::string inner = s.substr(openB + 1, closeB - openB - 1);
        size_t semi = inner.find(';');
        if (semi == std::string::npos)
            return q;
        std::string decl = trim(inner.substr(0, semi));
        std::string expr = trim(inner.substr(semi + 1));
        // Split decl into type and variable name (last identifier token).
        size_t end = decl.size();
        while (end > 0 && std::isspace(static_cast<unsigned char>(decl[end - 1]))) --end;
        size_t vstart = end;
        while (vstart > 0 && isIdent(decl[vstart - 1])) --vstart;
        if (vstart == 0 || vstart == end)
            return q;
        q.type = trim(decl.substr(0, vstart));
        q.var = decl.substr(vstart, end - vstart);
        // Find top-level `==>` in expr if present (tracking (), {}, [], strings, and comments).
        int pdepth = 0, bdepth = 0, sdepth = 0;
        size_t impPos = std::string::npos;
        for (size_t i = 0; i + 2 < expr.size(); ++i) {
            char c = expr[i];
            if (c == '"' || c == '\'') {
                char quote = c;
                ++i;
                while (i < expr.size() && expr[i] != quote) {
                    if (expr[i] == '\\' && i + 1 < expr.size()) ++i;
                    ++i;
                }
            } else if (i + 1 < expr.size() && c == '/' && expr[i + 1] == '/') {
                i += 2;
                while (i < expr.size() && expr[i] != '\n') ++i;
            } else if (i + 1 < expr.size() && c == '/' && expr[i + 1] == '*') {
                i += 2;
                while (i + 1 < expr.size() && !(expr[i] == '*' && expr[i + 1] == '/')) ++i;
                if (i + 1 < expr.size()) ++i;
            } else if (c == '(') ++pdepth;
            else if (c == ')') --pdepth;
            else if (c == '{') ++bdepth;
            else if (c == '}') --bdepth;
            else if (c == '[') ++sdepth;
            else if (c == ']') --sdepth;
            else if (pdepth == 0 && bdepth == 0 && sdepth == 0 &&
                     expr[i] == '=' && expr[i + 1] == '=' && expr[i + 2] == '>') {
                impPos = i;
                break;
            }
        }
        if (impPos != std::string::npos) {
            q.pre = trim(expr.substr(0, impPos));
            q.body = trim(expr.substr(impPos + 3));
        } else {
            q.body = expr;
        }
        afterPos = closeB + 1;
        q.valid = !nondetForType(q.type).empty();
        return q;
    };

    // Rewrite top-level `__CPROVER_assert(__CPROVER_forall {...}, msg)` and
    // `__CPROVER_assume(__CPROVER_exists {...})` as well as general bounded
    // `__CPROVER_forall`/`__CPROVER_exists` expressions.
    std::string out = src;
    bool changed = false;
    unsigned serial = 0;

    // Pass 1: exact polarity lowering for assert(forall) and assume(exists).
    {
        std::string next;
        size_t i = 0;
        while (i < out.size()) {
            if (out[i] == '"' || out[i] == '\'') {
                char q = out[i];
                size_t j = i + 1;
                while (j < out.size() && out[j] != q) {
                    if (out[j] == '\\' && j + 1 < out.size()) ++j;
                    ++j;
                }
                if (j < out.size()) ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '/') {
                size_t j = i + 2;
                while (j < out.size() && out[j] != '\n') ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '*') {
                size_t j = i + 2;
                while (j + 1 < out.size() && !(out[j] == '*' && out[j + 1] == '/')) ++j;
                if (j + 1 < out.size()) j += 2;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            bool atAssert = (i == 0 || !isIdent(out[i - 1])) &&
                            out.compare(i, 16, "__CPROVER_assert") == 0 &&
                            (i + 16 >= out.size() || !isIdent(out[i + 16]));
            bool atAssume = (i == 0 || !isIdent(out[i - 1])) &&
                            out.compare(i, 16, "__CPROVER_assume") == 0 &&
                            (i + 16 >= out.size() || !isIdent(out[i + 16]));
            if (atAssert || atAssume) {
                size_t openP = skipWs(out, i + 16);
                size_t closeP = matchDelim(out, openP, '(', ')');
                if (closeP != std::string::npos) {
                    std::string argsStr = out.substr(openP + 1, closeP - openP - 1);
                    auto args = splitTopLevelCommas(argsStr);
                    if ((atAssert && args.size() == 2) || (atAssume && args.size() == 1)) {
                        size_t afterQ = 0;
                        auto q = parseQuantifier(args[0], 0, afterQ);
                        if (q.valid && skipWs(args[0], afterQ) == args[0].size() &&
                            ((atAssert && q.isForall) || (atAssume && !q.isForall))) {
                            std::string nd = nondetForType(q.type);
                            if (atAssert) {
                                std::string checkExpr = q.pre.empty()
                                    ? "(" + q.body + ")"
                                    : "(!(" + q.pre + ") || (" + q.body + "))";
                                next += "do { " + q.type + " " + q.var + " = " + nd +
                                        "; __CPROVER_assert(" + checkExpr + ", " + args[1] + "); } while (0)";
                            } else {
                                std::string assumeExpr = q.pre.empty()
                                    ? "(" + q.body + ")"
                                    : "(!(" + q.pre + ") || (" + q.body + "))";
                                next += "do { " + q.type + " " + q.var + " = " + nd +
                                        "; __CPROVER_assume(" + assumeExpr + "); } while (0)";
                            }
                            changed = true;
                            i = closeP + 1;
                            continue;
                        }
                    }
                }
            }
            next.push_back(out[i++]);
        }
        out = std::move(next);
    }

    // Pass 2: general bounded __CPROVER_forall / __CPROVER_exists expressions
    // of the form `{ TYPE v; (lo <= v && v < hi) ==> body }` or `(lo <= v && v < hi) && body`.
    auto lowerBoundedQuantifier = [&](const Quantifier &q) -> std::string {
        // Extract `lo <= var && var < hi` or `var >= lo && var < hi` or `var < hi` (unsigned).
        std::string rangeSrc = q.isForall ? q.pre : q.body;
        std::string pred = q.isForall ? q.body : "";
        // Strip outer parens from rangeSrc.
        auto stripParens = [&](std::string e) {
            e = trim(e);
            while (e.size() >= 2 && e.front() == '(' && matchDelim(e, 0, '(', ')') == e.size() - 1)
                e = trim(e.substr(1, e.size() - 2));
            return e;
        };
        // Skip string/char literals and comments when scanning C expressions.
        auto skipLiteralOrComment = [](const std::string &e, size_t k) -> size_t {
            if (e[k] == '"' || e[k] == '\'') {
                char quote = e[k];
                ++k;
                while (k < e.size() && e[k] != quote) {
                    if (e[k] == '\\' && k + 1 < e.size()) ++k;
                    ++k;
                }
                return k;
            }
            if (k + 1 < e.size() && e[k] == '/' && e[k + 1] == '/') {
                k += 2;
                while (k < e.size() && e[k] != '\n') ++k;
                return k;
            }
            if (k + 1 < e.size() && e[k] == '/' && e[k + 1] == '*') {
                k += 2;
                while (k + 1 < e.size() && !(e[k] == '*' && e[k + 1] == '/')) ++k;
                if (k + 1 < e.size()) ++k;
                return k;
            }
            return k;
        };
        // Check whether `expr` has any top-level operator with lower precedence than `&&`
        // (`||`, `?:`, assignment, `,`).
        auto hasLowerThanAnd = [&](const std::string &expr) -> bool {
            int pd = 0, bd = 0, sd = 0;
            for (size_t k = 0; k < expr.size(); ++k) {
                size_t next = skipLiteralOrComment(expr, k);
                if (next != k) { k = next; continue; }
                char c = expr[k];
                if (c == '(') ++pd;
                else if (c == ')') --pd;
                else if (c == '{') ++bd;
                else if (c == '}') --bd;
                else if (c == '[') ++sd;
                else if (c == ']') --sd;
                else if (pd == 0 && bd == 0 && sd == 0) {
                    if (c == ',' || c == '?' || c == ':')
                        return true;
                    if (c == '|' && k + 1 < expr.size() && expr[k + 1] == '|')
                        return true;
                    if (c == '=') {
                        char prev = k > 0 ? expr[k - 1] : '\0';
                        char nxt = k + 1 < expr.size() ? expr[k + 1] : '\0';
                        // Ignore `==`, `!=`, `<=`, `>=`; reject assignment `=`, `+=`, `&=`, etc.
                        if (nxt != '=' && prev != '=' && prev != '!' && prev != '<' && prev != '>')
                            return true;
                    }
                }
            }
            return false;
        };
        // Recursively flatten nested `&&` clauses (including parenthesized ones),
        // refusing to split across any lower-precedence top-level operator.
        std::vector<std::string> clauses;
        auto collectAnd = [&](auto &self, std::string expr) -> void {
            expr = stripParens(expr);
            if (expr.empty())
                return;
            if (hasLowerThanAnd(expr)) {
                clauses.push_back(expr);
                return;
            }
            int pd = 0, bd = 0, sd = 0;
            size_t st = 0;
            bool split = false;
            for (size_t k = 0; k < expr.size(); ++k) {
                size_t next = skipLiteralOrComment(expr, k);
                if (next != k) { k = next; continue; }
                char c = expr[k];
                if (c == '(') ++pd;
                else if (c == ')') --pd;
                else if (c == '{') ++bd;
                else if (c == '}') --bd;
                else if (c == '[') ++sd;
                else if (c == ']') --sd;
                else if (pd == 0 && bd == 0 && sd == 0 &&
                         c == '&' && k + 1 < expr.size() && expr[k + 1] == '&') {
                    self(self, expr.substr(st, k - st));
                    st = k + 2;
                    ++k;
                    split = true;
                }
            }
            if (split)
                self(self, expr.substr(st));
            else
                clauses.push_back(expr);
        };
        collectAnd(collectAnd, rangeSrc);
        // Collect all `#define` macro names in `src` so macro-expanded bounds (which can
        // hide `q.var`, lower-precedence operators, or side effects) are conservatively
        // rejected as UNKNOWN rather than misparsed pre-preprocessing.
        auto collectDefinedMacros = [&]() -> std::vector<std::string> {
            std::vector<std::string> macros;
            size_t pos = 0;
            while (pos < src.size()) {
                size_t nl = src.find('\n', pos);
                size_t lineEnd = nl == std::string::npos ? src.size() : nl;
                size_t p = pos;
                while (p < lineEnd && std::isspace(static_cast<unsigned char>(src[p]))) ++p;
                if (p < lineEnd && src[p] == '#') {
                    ++p;
                    while (p < lineEnd && std::isspace(static_cast<unsigned char>(src[p]))) ++p;
                    if (p + 6 <= lineEnd && src.compare(p, 6, "define") == 0 &&
                        (p + 6 == lineEnd || std::isspace(static_cast<unsigned char>(src[p + 6])))) {
                        p += 6;
                        while (p < lineEnd && std::isspace(static_cast<unsigned char>(src[p]))) ++p;
                        size_t nameStart = p;
                        while (p < lineEnd && isIdent(src[p])) ++p;
                        if (p > nameStart)
                            macros.push_back(src.substr(nameStart, p - nameStart));
                    }
                }
                if (nl == std::string::npos) break;
                pos = nl + 1;
            }
            return macros;
        };
        auto definedMacros = collectDefinedMacros();
        auto unsafeBound = [&](const std::string &expr) -> bool {
            for (size_t k = 0; k < expr.size(); ++k) {
                size_t next = skipLiteralOrComment(expr, k);
                if (next != k) { k = next; continue; }
                if (isIdent(expr[k])) {
                    size_t j = k;
                    while (j < expr.size() && isIdent(expr[j])) ++j;
                    auto tok = expr.substr(k, j - k);
                    if (tok == q.var)
                        return true;
                    for (const auto &m : definedMacros)
                        if (tok == m)
                            return true;
                    k = j - 1;
                }
            }
            return false;
        };
        // Check whether a clause has any top-level operator of lower precedence than relational
        // (`==`, `!=`, `&`, `^`, `|`, `&&`, `||`, `?:`, assignment, `,`) or more than one relational op.
        auto findUniqueRelational = [&](const std::string &cl, std::string &opOut, size_t &posOut) -> bool {
            int pd = 0, bd = 0, sd = 0;
            size_t foundPos = std::string::npos;
            std::string foundOp;
            for (size_t k = 0; k < cl.size(); ++k) {
                size_t next = skipLiteralOrComment(cl, k);
                if (next != k) { k = next; continue; }
                char c = cl[k];
                if (c == '(') ++pd;
                else if (c == ')') --pd;
                else if (c == '{') ++bd;
                else if (c == '}') --bd;
                else if (c == '[') ++sd;
                else if (c == ']') --sd;
                else if (pd == 0 && bd == 0 && sd == 0) {
                    char nxt = k + 1 < cl.size() ? cl[k + 1] : '\0';
                    if (c == ',' || c == '?' || c == ':' || c == '^' || c == '|')
                        return false;
                    if (c == '&')
                        return false;
                    if (c == '=' || (c == '!' && nxt == '='))
                        return false;
                    if (c == '<' || c == '>') {
                        // Skip shift operators `<<`, `>>` and arrow `->`.
                        if (c == '<' && nxt == '<') { ++k; continue; }
                        if (c == '>' && nxt == '>') { ++k; continue; }
                        if (c == '>' && k > 0 && cl[k - 1] == '-') continue;
                        if (foundPos != std::string::npos)
                            return false; // Chained comparison like `a < i < b`
                        foundPos = k;
                        if (nxt == '=') {
                            foundOp = cl.substr(k, 2);
                            ++k;
                        } else {
                            foundOp = cl.substr(k, 1);
                        }
                    }
                }
            }
            if (foundPos == std::string::npos)
                return false;
            opOut = foundOp;
            posOut = foundPos;
            return true;
        };
        auto isPureAtom = [&](std::string e) -> bool {
            e = stripParens(e);
            if (e.empty()) return false;
            size_t pos = 0;
            bool signedLit = false;
            if (e[pos] == '+' || e[pos] == '-') {
                signedLit = true;
                ++pos;
            }
            if (pos >= e.size()) return false;
            if (std::isdigit(static_cast<unsigned char>(e[pos]))) {
                // Simple integer literal (reject floating-point `.`, `e`/`E`/`p`/`P` outside hex).
                bool hex = pos + 1 < e.size() && e[pos] == '0' && (e[pos + 1] == 'x' || e[pos + 1] == 'X');
                for (size_t k = pos; k < e.size(); ++k) {
                    char ch = e[k];
                    if (ch == '.') return false;
                    if (!hex && (ch == 'e' || ch == 'E')) return false;
                    if (hex && (ch == 'p' || ch == 'P')) return false;
                    if (!std::isalnum(static_cast<unsigned char>(ch))) return false;
                }
                return true;
            }
            if (!signedLit && (std::isalpha(static_cast<unsigned char>(e[pos])) || e[pos] == '_')) {
                for (size_t k = pos; k < e.size(); ++k)
                    if (!isIdent(e[k])) return false;
                return true;
            }
            return false;
        };
        std::string lo, hi;
        bool hiInclusive = false;
        bool seenClause = false;
        std::vector<std::string> rest;
        for (auto &rawCl : clauses) {
            auto cl = stripParens(rawCl);
            std::string op;
            size_t p = std::string::npos;
            if (findUniqueRelational(cl, op, p)) {
                auto lhs = trim(cl.substr(0, p));
                auto rhs = trim(cl.substr(p + op.size()));
                auto canHoist = [&](const std::string &boundExpr) {
                    return rest.empty() && (!seenClause || isPureAtom(boundExpr));
                };
                if (op == "<=") {
                    if (rhs == q.var && lo.empty() && !unsafeBound(lhs) && canHoist(lhs)) { lo = lhs; seenClause = true; continue; }
                    if (lhs == q.var && hi.empty() && !unsafeBound(rhs) && canHoist(rhs)) { hi = rhs; hiInclusive = true; seenClause = true; continue; }
                } else if (op == ">=") {
                    if (lhs == q.var && lo.empty() && !unsafeBound(rhs) && canHoist(rhs)) { lo = rhs; seenClause = true; continue; }
                    if (rhs == q.var && hi.empty() && !unsafeBound(lhs) && canHoist(lhs)) { hi = lhs; hiInclusive = true; seenClause = true; continue; }
                } else if (op == "<") {
                    if (lhs == q.var && hi.empty() && !unsafeBound(rhs) && canHoist(rhs)) { hi = rhs; hiInclusive = false; seenClause = true; continue; }
                } else if (op == ">") {
                    if (rhs == q.var && hi.empty() && !unsafeBound(lhs) && canHoist(lhs)) { hi = lhs; hiInclusive = false; seenClause = true; continue; }
                }
            }
            seenClause = true;
            rest.push_back(cl);
        }
        bool isUnsigned = q.type.find("unsigned") != std::string::npos || q.type == "size_t" ||
                          q.type.find("uint") != std::string::npos;
        if (lo.empty() && isUnsigned)
            lo = "0";
        if (lo.empty() || hi.empty())
            return "";
        std::string extra;
        for (auto &r : rest) {
            if (!extra.empty()) extra += " && ";
            extra += "(" + r + ")";
        }
        std::string cond;
        if (q.isForall) {
            cond = extra.empty() ? "(" + pred + ")" : "(!(" + extra + ") || (" + pred + "))";
        } else {
            cond = extra.empty() ? "1" : "(" + extra + ")";
        }
        std::string resVar = "__tmc_q_" + std::to_string(serial++);
        std::string idxVar = "__tmc_qi_" + std::to_string(serial++);
        std::string loVar = "__tmc_qlo_" + std::to_string(serial++);
        std::string hiVar = "__tmc_qhi_" + std::to_string(serial++);
        std::string loUVar = "__tmc_qlou_" + std::to_string(serial++);
        std::string hiUVar = "__tmc_qhiu_" + std::to_string(serial++);
        std::string hiOkVar = "__tmc_qhiok_" + std::to_string(serial++);
        std::string loValVar = "__tmc_qlov_" + std::to_string(serial++);
        std::string hiValVar = "__tmc_qhiv_" + std::to_string(serial++);
        std::string cmpOp = hiInclusive ? "<=" : "<";
        std::string wideTy = isUnsigned ? "unsigned long long" : "long long";
        // Convert lo and hi using C's usual arithmetic conversions against `q.type`,
        // matching the exact semantics of `lo <= var` and `var <(=) hi` in C.
        // Reject floating-point or >64-bit bounds as UNKNOWN so truncation never alters semantics.
        std::string setup =
            "__typeof__((" + lo + ") + ((" + q.type + ")0)) " + loVar + " = (" + lo + "); " +
            "__typeof__((" + hi + ") + ((" + q.type + ")0)) " + hiVar + " = (" + hi + "); " +
            "if (_Generic((" + loVar + "), float: 1, double: 1, long double: 1, default: 0) || " +
            "_Generic((" + hiVar + "), float: 1, double: 1, long double: 1, default: 0) || " +
            "sizeof(" + loVar + ") > sizeof(unsigned long long) || " +
            "sizeof(" + hiVar + ") > sizeof(unsigned long long)) " +
            "(void)__tmc_unsupported_quantifier(); " +
            "_Bool " + loUVar + " = ((__typeof__(" + loVar + "))-1 > (__typeof__(" + loVar + "))0); " +
            "_Bool " + hiUVar + " = ((__typeof__(" + hiVar + "))-1 > (__typeof__(" + hiVar + "))0); ";
        if (isUnsigned) {
            setup +=
                "unsigned long long " + loValVar + " = " + loUVar +
                " ? (unsigned long long)" + loVar +
                " : (" + loVar + " < 0 ? 0ULL : (unsigned long long)" + loVar + "); " +
                "_Bool " + hiOkVar + " = " + hiUVar + " || (" + hiVar + " >= 0); " +
                "unsigned long long " + hiValVar + " = " + hiOkVar + " ? (unsigned long long)" + hiVar + " : 0ULL; ";
        } else {
            // For signed quantifier variables, if either bound promotes to unsigned, negative values
            // of `q.type` can wrap and satisfy the comparison; allow only the safe all-non-negative case
            // where both bounds are unsigned and `hi <= T_max`, otherwise report UNKNOWN.
            std::string tmax = "(((unsigned long long)1ULL << (sizeof(" + q.type + ") * 8 - 1)) - 1ULL)";
            setup +=
                "if ((" + loUVar + " || " + hiUVar + ") && !(" + loUVar + " && " + hiUVar +
                " && (unsigned long long)" + hiVar + " <= " + tmax + ")) " +
                "(void)__tmc_unsupported_quantifier(); " +
                "_Bool " + hiOkVar + " = !(" + loUVar + " && (unsigned long long)" + loVar + " > (unsigned long long)" + hiVar + "); " +
                "long long " + loValVar + " = " + hiOkVar + " ? (long long)" + loVar + " : 0LL; " +
                "long long " + hiValVar + " = " + hiOkVar + " ? (long long)" + hiVar + " : 0LL; ";
        }
        std::string hiCond = "(" + hiOkVar + " && " + idxVar + " " + cmpOp + " " + hiValVar + ")";
        std::string bindCheck = q.type + " " + q.var + " = (" + q.type + ")" + idxVar + "; " +
                                "if ((" + wideTy + ")" + q.var + " != " + idxVar + ") { " +
                                (hiInclusive ? "if (" + idxVar + " == " + hiValVar + ") break; " : "") +
                                "continue; } ";
        std::string endGuard = hiInclusive ? " if (" + idxVar + " == " + hiValVar + ") break;" : "";
        if (q.isForall) {
            return "({ _Bool " + resVar + " = 1; " + setup +
                   "for (" + wideTy + " " + idxVar + " = " + loValVar + "; " +
                   hiCond + "; ++" + idxVar + ") { " + bindCheck +
                   "if (!(" + cond + ")) { " + resVar + " = 0; break; }" + endGuard + " } " + resVar + "; })";
        }
        return "({ _Bool " + resVar + " = 0; " + setup +
               "for (" + wideTy + " " + idxVar + " = " + loValVar + "; " +
               hiCond + "; ++" + idxVar + ") { " + bindCheck +
               "if (" + cond + ") { " + resVar + " = 1; break; }" + endGuard + " } " + resVar + "; })";
    };

    for (unsigned pass = 0; pass < 16; ++pass) {
        std::string next;
        size_t i = 0;
        bool passChanged = false;
        while (i < out.size()) {
            if (out[i] == '"' || out[i] == '\'') {
                char q = out[i];
                size_t j = i + 1;
                while (j < out.size() && out[j] != q) {
                    if (out[j] == '\\' && j + 1 < out.size()) ++j;
                    ++j;
                }
                if (j < out.size()) ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '/') {
                size_t j = i + 2;
                while (j < out.size() && out[j] != '\n') ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '*') {
                size_t j = i + 2;
                while (j + 1 < out.size() && !(out[j] == '*' && out[j + 1] == '/')) ++j;
                if (j + 1 < out.size()) j += 2;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if ((i == 0 || !isIdent(out[i - 1])) &&
                (out.compare(i, 16, "__CPROVER_forall") == 0 ||
                 out.compare(i, 16, "__CPROVER_exists") == 0) &&
                (i + 16 >= out.size() || !isIdent(out[i + 16]))) {
                size_t afterQ = 0;
                auto q = parseQuantifier(out, i, afterQ);
                if (q.valid) {
                    auto lowered = lowerBoundedQuantifier(q);
                    if (!lowered.empty()) {
                        next += lowered;
                        changed = true;
                        passChanged = true;
                        i = afterQ;
                        continue;
                    }
                    next += "(__tmc_unsupported_quantifier())";
                    changed = true;
                    passChanged = true;
                    i = afterQ;
                    continue;
                }
                size_t openB = skipWs(out, i + 16);
                size_t closeB = matchDelim(out, openB, '{', '}');
                if (closeB != std::string::npos) {
                    next += "(__tmc_unsupported_quantifier())";
                    changed = true;
                    passChanged = true;
                    i = closeB + 1;
                    continue;
                }
            }
            next.push_back(out[i++]);
        }
        out = std::move(next);
        if (!passChanged)
            break;
    }

    // Pass 3: loop contracts `while (COND) __CPROVER_... { BODY }`.
    auto hasUnsupportedJump = [&](const std::string &body) -> bool {
        int loopDepth = 0;
        for (size_t i = 0; i < body.size(); ++i) {
            char c = body[i];
            if (c == '"' || c == '\'') {
                char q = c;
                ++i;
                while (i < body.size() && body[i] != q) {
                    if (body[i] == '\\' && i + 1 < body.size()) ++i;
                    ++i;
                }
            } else if (i + 1 < body.size() && c == '/' && body[i + 1] == '/') {
                i += 2;
                while (i < body.size() && body[i] != '\n') ++i;
            } else if (i + 1 < body.size() && c == '/' && body[i + 1] == '*') {
                i += 2;
                while (i + 1 < body.size() && !(body[i] == '*' && body[i + 1] == '/')) ++i;
                if (i + 1 < body.size()) ++i;
            } else if ((i == 0 || !isIdent(body[i - 1])) && isIdent(c)) {
                size_t j = i;
                while (j < body.size() && isIdent(body[j])) ++j;
                std::string tok = body.substr(i, j - i);
                if (tok == "goto" || tok == "return")
                    return true;
                if (loopDepth == 0 && (tok == "break" || tok == "continue"))
                    return true;
                if (tok == "for" || tok == "while" || tok == "switch")
                    ++loopDepth;
                i = j - 1;
            }
        }
        return false;
    };

    {
        std::string next;
        size_t i = 0;
        while (i < out.size()) {
            if (out[i] == '"' || out[i] == '\'') {
                char q = out[i];
                size_t j = i + 1;
                while (j < out.size() && out[j] != q) {
                    if (out[j] == '\\' && j + 1 < out.size()) ++j;
                    ++j;
                }
                if (j < out.size()) ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '/') {
                size_t j = i + 2;
                while (j < out.size() && out[j] != '\n') ++j;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if (i + 1 < out.size() && out[i] == '/' && out[i + 1] == '*') {
                size_t j = i + 2;
                while (j + 1 < out.size() && !(out[j] == '*' && out[j + 1] == '/')) ++j;
                if (j + 1 < out.size()) j += 2;
                next.append(out, i, j - i);
                i = j;
                continue;
            }
            if ((i == 0 || !isIdent(out[i - 1])) &&
                out.compare(i, 5, "while") == 0 &&
                (i + 5 >= out.size() || !isIdent(out[i + 5]))) {
                size_t openP = skipWs(out, i + 5);
                size_t closeP = matchDelim(out, openP, '(', ')');
                if (closeP != std::string::npos) {
                    std::string cond = out.substr(openP + 1, closeP - openP - 1);
                    size_t pos = skipWs(out, closeP + 1);
                    std::vector<std::string> assigns;
                    std::vector<std::string> invs;
                    std::vector<std::string> decs;
                    bool hasClause = false;
                    bool hasAssigns = false;
                    while (pos < out.size()) {
                        const char *kws[] = {"__CPROVER_assigns", "__CPROVER_loop_invariant", "__CPROVER_decreases"};
                        int matched = -1;
                        size_t kwLen = 0;
                        for (int k = 0; k < 3; ++k) {
                            size_t len = std::char_traits<char>::length(kws[k]);
                            if (out.compare(pos, len, kws[k]) == 0 &&
                                (pos + len >= out.size() || !isIdent(out[pos + len]))) {
                                matched = k;
                                kwLen = len;
                                break;
                            }
                        }
                        if (matched < 0)
                            break;
                        size_t cp = skipWs(out, pos + kwLen);
                        size_t ce = matchDelim(out, cp, '(', ')');
                        if (ce == std::string::npos)
                            break;
                        hasClause = true;
                        std::string clause = trim(out.substr(cp + 1, ce - cp - 1));
                        if (matched == 0) {
                            hasAssigns = true;
                            for (auto &t : splitTopLevelCommas(clause))
                                assigns.push_back(t);
                        } else if (matched == 1) {
                            if (!clause.empty()) invs.push_back("(" + clause + ")");
                        } else {
                            if (!clause.empty()) decs.push_back(clause);
                        }
                        pos = skipWs(out, ce + 1);
                    }
                    if (hasClause && !invs.empty() && hasAssigns && pos < out.size() && out[pos] == '{') {
                        size_t bodyEnd = matchDelim(out, pos, '{', '}');
                        if (bodyEnd != std::string::npos) {
                            std::string body = out.substr(pos + 1, bodyEnd - pos - 1);
                            if (!hasUnsupportedJump(body)) {
                                std::string invExpr;
                                for (size_t k = 0; k < invs.size(); ++k) {
                                    if (k) invExpr += " && ";
                                    invExpr += invs[k];
                                }
                                std::string capStmts, havocStmts, allowStmts;
                                // Capture assign target pointers and sizes once before havoc so havoc and assigns checking match identically.
                                for (auto &target : assigns) {
                                    std::string pVar = "__tmc_ap_" + std::to_string(serial++);
                                    std::string nVar = "__tmc_an_" + std::to_string(serial++);
                                    if (target.rfind("__CPROVER_object_upto(", 0) == 0 && target.back() == ')') {
                                        auto inner = splitTopLevelCommas(target.substr(22, target.size() - 23));
                                        if (inner.size() == 2) {
                                            capStmts += "void *" + pVar + " = (void *)(" + inner[0] + "); "
                                                        "unsigned long " + nVar + " = (unsigned long)(" + inner[1] + "); ";
                                            havocStmts += "__CPROVER_havoc_slice(" + pVar + ", " + nVar + "); ";
                                            allowStmts += "__tmc_assigns_allow(" + pVar + ", " + nVar + "); ";
                                        }
                                    } else if (target.rfind("__CPROVER_object_whole(", 0) == 0 && target.back() == ')') {
                                        auto ptr = trim(target.substr(23, target.size() - 24));
                                        capStmts += "void *" + pVar + " = (void *)(" + ptr + "); ";
                                        havocStmts += "__CPROVER_havoc_object(" + pVar + "); ";
                                        allowStmts += "__tmc_assigns_allow_whole(" + pVar + "); ";
                                    } else {
                                        capStmts += "void *" + pVar + " = (void *)&(" + target + "); "
                                                    "unsigned long " + nVar + " = sizeof(" + target + "); ";
                                        havocStmts += "__CPROVER_havoc_slice(" + pVar + ", " + nVar + "); ";
                                        allowStmts += "__tmc_assigns_allow(" + pVar + ", " + nVar + "); ";
                                    }
                                }
                                std::string decDecl, decSet, decAfter;
                                for (size_t k = 0; k < decs.size(); ++k) {
                                    std::string dv = "__tmc_dec_" + std::to_string(serial++);
                                    decDecl += "unsigned long long " + dv + " = 0; ";
                                    allowStmts += "__tmc_assigns_allow(&" + dv + ", sizeof(" + dv + ")); ";
                                    decSet += dv + " = (unsigned long long)(" + decs[k] + "); ";
                                    decAfter += "__CPROVER_assert((unsigned long long)(" + decs[k] + ") < " + dv + ", \"loop decreases\"); ";
                                }
                                next += "{ __CPROVER_assert((" + invExpr + "), \"loop invariant base\"); " +
                                        capStmts + decDecl + havocStmts +
                                        "__CPROVER_assume((" + invExpr + ")); " +
                                        "__tmc_assigns_begin(); " + allowStmts +
                                        "if (" + cond + ") { " +
                                        decSet +
                                        "{ " + body + " } " +
                                        "__tmc_assigns_end(); " +
                                        "__CPROVER_assert((" + invExpr + "), \"loop invariant step\"); " +
                                        decAfter +
                                        "__CPROVER_assume(0); } else { __tmc_assigns_end(); } }";
                                changed = true;
                                i = bodyEnd + 1;
                                continue;
                            }
                        }
                    }
                }
            }
            next.push_back(out[i++]);
        }
        out = std::move(next);
    }

    if (needQsort) {
        static const char *qsortDef =
            "\nstatic void __tmc_qsort(void *base, unsigned long nmemb, unsigned long size, "
            "int (*compar)(const void *, const void *)) {\n"
            "  unsigned char *b = (unsigned char *)base;\n"
            "  for (unsigned long i = 1; i < nmemb; ++i) {\n"
            "    for (unsigned long j = i; j > 0 && compar(b + (j - 1) * size, b + j * size) > 0; --j) {\n"
            "      unsigned char *p = b + (j - 1) * size;\n"
            "      unsigned char *q = b + j * size;\n"
            "      for (unsigned long k = 0; k < size; ++k) {\n"
            "        unsigned char tmp = p[k]; p[k] = q[k]; q[k] = tmp;\n"
            "      }\n"
            "    }\n"
            "  }\n"
            "  unsigned char __tmc_eq_diff = 0;\n"
            "  for (unsigned long i = 0; i + 1 < nmemb; ++i) {\n"
            "    if (compar(b + i * size, b + (i + 1) * size) == 0) {\n"
            "      unsigned char d = 0;\n"
            "      for (unsigned long k = 0; k < size; ++k) d |= (unsigned char)(b[i * size + k] ^ b[(i + 1) * size + k]);\n"
            "      if (d) __tmc_eq_diff = 1;\n"
            "    }\n"
            "  }\n"
            "  if (__tmc_eq_diff) {\n"
            "    for (unsigned long rs = 0; rs < nmemb; ) {\n"
            "      unsigned long re = rs + 1;\n"
            "      while (re < nmemb && compar(b + rs * size, b + re * size) == 0) ++re;\n"
            "      for (unsigned long a = rs; a + 1 < re; ++a) {\n"
            "        for (unsigned long c = a; c < re; ++c) {\n"
            "          if (c + 1 == re || (__CPROVER_nondet_uint() & 1u)) {\n"
            "            if (c != a) {\n"
            "              unsigned char *p = b + a * size;\n"
            "              unsigned char *q = b + c * size;\n"
            "              for (unsigned long k = 0; k < size; ++k) {\n"
            "                unsigned char tmp = p[k]; p[k] = q[k]; q[k] = tmp;\n"
            "              }\n"
            "            }\n"
            "            break;\n"
            "          }\n"
            "        }\n"
            "      }\n"
            "      rs = re;\n"
            "    }\n"
            "  }\n"
            "}\n#define qsort __tmc_qsort\n";
        // Insert after the last #include so system <stdlib.h> declarations are unaffected.
        size_t insertPos = 0, pos = 0;
        while ((pos = out.find("#include", pos)) != std::string::npos) {
            size_t nl = out.find('\n', pos);
            insertPos = nl == std::string::npos ? out.size() : nl + 1;
            pos = insertPos;
        }
        out.insert(insertPos, qsortDef);
        changed = true;
    }
    if (needBsearch) {
        static const char *bsearchDef =
            "\nstatic void *__tmc_bsearch(const void *key, const void *base, unsigned long nmemb, "
            "unsigned long size, int (*compar)(const void *, const void *)) {\n"
            "  const unsigned char *b = (const unsigned char *)base;\n"
            "  unsigned long lo = 0, hi = nmemb;\n"
            "  while (lo < hi) {\n"
            "    unsigned long mid = lo + (hi - lo) / 2;\n"
            "    const void *elem = b + mid * size;\n"
            "    int c = compar(key, elem);\n"
            "    if (c == 0) {\n"
            "      const unsigned char *res = (const unsigned char *)elem;\n"
            "      for (unsigned long k = 0; k < nmemb; ++k) {\n"
            "        int eq = (compar(key, b + k * size) == 0);\n"
            "        unsigned __tmc_r = __CPROVER_nondet_uint();\n"
            "        if (eq && (__tmc_r & 1u))\n"
            "          res = b + k * size;\n"
            "      }\n"
            "      return (void *)res;\n"
            "    }\n"
            "    if (c < 0) hi = mid; else lo = mid + 1;\n"
            "  }\n"
            "  return (void *)0;\n"
            "}\n#define bsearch __tmc_bsearch\n";
        size_t insertPos = 0, pos = 0;
        while ((pos = out.find("#include", pos)) != std::string::npos) {
            size_t nl = out.find('\n', pos);
            insertPos = nl == std::string::npos ? out.size() : nl + 1;
            pos = insertPos;
        }
        out.insert(insertPos, bsearchDef);
        changed = true;
    }

    (void)sourceDir;
    return {out, changed};
}

// Clang does not know CBMC contract clauses and reports them as a cascade of syntax errors.
// When the first error points at one, summarize it as a single line; otherwise return an empty string.
// Working from Clang's output keeps sources that define these names away as macros compiling unchanged.
inline std::string describeContractError(const std::string &diagnostics) {
    std::string text;
    for (size_t i = 0; i < diagnostics.size(); ++i) {
        if (diagnostics[i] == '\033' && i + 1 < diagnostics.size() && diagnostics[i + 1] == '[') {
            while (i < diagnostics.size() && !std::isalpha(static_cast<unsigned char>(diagnostics[i])))
                ++i;
            continue;
        }
        text += diagnostics[i];
    }
    const std::string marker = "error: ";
    size_t error = text.find(marker);
    if (error == std::string::npos)
        return "";
    size_t lineStart = text.rfind('\n', error);
    lineStart = lineStart == std::string::npos ? 0 : lineStart + 1;
    size_t lineEnd = std::min(text.find('\n', error), text.size());
    std::string first = text.substr(lineStart, std::min(text.find(marker, lineEnd), text.size()) - lineStart);
    std::string message = text.substr(error + marker.size(), lineEnd - error - marker.size());
    auto mentions = [&](const std::string &name) {
        for (size_t at = first.find(name); at != std::string::npos; at = first.find(name, at + 1)) {
            size_t end = at + name.size();
            bool wordEnd = end >= first.size() ||
                           (!std::isalnum(static_cast<unsigned char>(first[end])) && first[end] != '_');
            if (wordEnd)
                return true;
        }
        return false;
    };
    bool declarator = message.find("after function declarator") != std::string::npos ||
                      message.find("after top level declarator") != std::string::npos;
    std::string clause, advice;
    for (const char *name : {"__CPROVER_requires", "__CPROVER_ensures", "__CPROVER_requires_contract",
                             "__CPROVER_ensures_contract", "__CPROVER_frees", "__CPROVER_assigns"}) {
        if (clause.empty() && mentions(name) && (declarator || std::string(name) != "__CPROVER_assigns")) {
            clause = std::string("function contract ") + name;
            advice = "express it with __CPROVER_assume/__CPROVER_assert in a harness, or define the clause away "
                     "when verifying with tmc";
        }
    }
    for (const char *name : {"__CPROVER_loop_invariant", "__CPROVER_assigns", "__CPROVER_decreases"}) {
        if (clause.empty() && mentions(name)) {
            clause = std::string("loop contract form at ") + name;
            advice = "write it without macros as while (cond) __CPROVER_assigns(...) __CPROVER_loop_invariant(...) { ... }";
        }
    }
    if (clause.empty())
        return "";
    return "tmc: " + text.substr(lineStart, error - lineStart) + "unsupported CBMC " + clause + " (" + message + "); " +
           advice + "\n";
}

inline std::string presentDiagnostics(std::string diagnostics, bool failed) {
    if (failed)
        if (auto summary = describeContractError(diagnostics); !summary.empty())
            return summary;
    return diagnostics;
}

} // namespace ir
