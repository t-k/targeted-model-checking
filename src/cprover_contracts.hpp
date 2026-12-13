#pragma once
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
        // Find top-level `==>` in expr if present.
        int pdepth = 0;
        size_t impPos = std::string::npos;
        for (size_t i = 0; i + 2 < expr.size(); ++i) {
            if (expr[i] == '(') ++pdepth;
            else if (expr[i] == ')') --pdepth;
            else if (pdepth == 0 && expr[i] == '=' && expr[i + 1] == '=' && expr[i + 2] == '>') {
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
        // Recursively flatten nested `&&` clauses (including parenthesized ones).
        std::vector<std::string> clauses;
        auto collectAnd = [&](auto &self, std::string expr) -> void {
            expr = stripParens(expr);
            int pd = 0;
            size_t st = 0;
            bool split = false;
            for (size_t k = 0; k + 1 < expr.size(); ++k) {
                if (expr[k] == '(') ++pd;
                else if (expr[k] == ')') --pd;
                else if (pd == 0 && expr[k] == '&' && expr[k + 1] == '&') {
                    self(self, expr.substr(st, k - st));
                    st = k + 2;
                    ++k;
                    split = true;
                }
            }
            if (split)
                self(self, expr.substr(st));
            else if (!expr.empty())
                clauses.push_back(expr);
        };
        collectAnd(collectAnd, rangeSrc);
        std::string lo, hi;
        bool hiInclusive = false;
        std::vector<std::string> rest;
        for (auto &cl : clauses) {
            // Try matching `A <= var`, `var >= A`, `var < B`, `var <= B`.
            auto findOp = [&](const std::string &op) -> size_t {
                int d = 0;
                for (size_t k = 0; k + op.size() <= cl.size(); ++k) {
                    if (cl[k] == '(') ++d;
                    else if (cl[k] == ')') --d;
                    else if (d == 0 && cl.compare(k, op.size(), op) == 0) {
                        if (op.size() == 1 && ((k + 1 < cl.size() && cl[k + 1] == '=') ||
                                               (k > 0 && (cl[k - 1] == '<' || cl[k - 1] == '>' || cl[k - 1] == '=' || cl[k - 1] == '!'))))
                            continue;
                        return k;
                    }
                }
                return std::string::npos;
            };
            size_t p;
            if ((p = findOp("<=")) != std::string::npos) {
                auto lhs = trim(cl.substr(0, p)), rhs = trim(cl.substr(p + 2));
                if (rhs == q.var && lo.empty()) { lo = lhs; continue; }
                if (lhs == q.var && hi.empty()) { hi = rhs; hiInclusive = true; continue; }
            } else if ((p = findOp(">=")) != std::string::npos) {
                auto lhs = trim(cl.substr(0, p)), rhs = trim(cl.substr(p + 2));
                if (lhs == q.var && lo.empty()) { lo = rhs; continue; }
                if (rhs == q.var && hi.empty()) { hi = lhs; hiInclusive = true; continue; }
            } else if ((p = findOp("<")) != std::string::npos) {
                auto lhs = trim(cl.substr(0, p)), rhs = trim(cl.substr(p + 1));
                if (lhs == q.var && hi.empty()) { hi = rhs; hiInclusive = false; continue; }
            } else if ((p = findOp(">")) != std::string::npos) {
                auto lhs = trim(cl.substr(0, p)), rhs = trim(cl.substr(p + 1));
                if (rhs == q.var && hi.empty()) { hi = lhs; hiInclusive = false; continue; }
            }
            rest.push_back(cl);
        }
        if (lo.empty() && (q.type.find("unsigned") != std::string::npos || q.type == "size_t" ||
                           q.type.find("uint") != std::string::npos))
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
        std::string cmpOp = hiInclusive ? "<=" : "<";
        bool isUnsigned = q.type.find("unsigned") != std::string::npos || q.type == "size_t" ||
                          q.type.find("uint") != std::string::npos;
        std::string wideTy = isUnsigned ? "unsigned long long" : "long long";
        // Iterate in a wider integer type so out-of-range bounds cannot truncate and create false matches.
        // For unsigned types, clamp negative signed lower bounds to 0 and treat negative upper bounds as empty.
        std::string loInit = isUnsigned
            ? "((long long)(" + lo + ") < 0 ? 0ULL : (unsigned long long)(" + lo + "))"
            : "(long long)(" + lo + ")";
        std::string hiCond = isUnsigned
            ? "((long long)(" + hi + ") >= 0 && " + idxVar + " " + cmpOp + " (unsigned long long)(" + hi + "))"
            : "(" + idxVar + " " + cmpOp + " (long long)(" + hi + "))";
        std::string bindCheck = q.type + " " + q.var + " = (" + q.type + ")" + idxVar + "; " +
                                "if ((" + wideTy + ")" + q.var + " != " + idxVar + ") continue; ";
        if (q.isForall) {
            return "({ _Bool " + resVar + " = 1; for (" + wideTy + " " + idxVar + " = " + loInit + "; " +
                   hiCond + "; ++" + idxVar + ") { " + bindCheck +
                   "if (!(" + cond + ")) { " + resVar + " = 0; break; } } " + resVar + "; })";
        }
        return "({ _Bool " + resVar + " = 0; for (" + wideTy + " " + idxVar + " = " + loInit + "; " +
               hiCond + "; ++" + idxVar + ") { " + bindCheck +
               "if (" + cond + ") { " + resVar + " = 1; break; } } " + resVar + "; })";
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
                        i = afterQ;
                        continue;
                    }
                }
            }
            next.push_back(out[i++]);
        }
        out = std::move(next);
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
                                        capStmts += "void *" + pVar + " = (void *)((char *)(" + ptr + ") - __CPROVER_POINTER_OFFSET(" + ptr + ")); "
                                                    "unsigned long " + nVar + " = __CPROVER_OBJECT_SIZE(" + pVar + "); ";
                                        havocStmts += "__CPROVER_havoc_object(" + pVar + "); ";
                                        allowStmts += "__tmc_assigns_allow(" + pVar + ", " + nVar + "); ";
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
            "    unsigned char d = 0;\n"
            "    for (unsigned long k = 0; k < size; ++k) d |= (unsigned char)(b[i * size + k] ^ b[(i + 1) * size + k]);\n"
            "    int eq = (compar(b + i * size, b + (i + 1) * size) == 0);\n"
            "    if (d && eq) __tmc_eq_diff = 1;\n"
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

    // Preserve per-translation-unit quoted #include "..." resolution when compiling from .tmc/.
    if (changed && !sourceDir.empty()) {
        std::string resolved;
        size_t pos = 0;
        while (pos < out.size()) {
            size_t nl = out.find('\n', pos);
            size_t end = nl == std::string::npos ? out.size() : nl + 1;
            std::string line = out.substr(pos, end - pos);
            size_t p = 0;
            while (p < line.size() && (line[p] == ' ' || line[p] == '\t')) ++p;
            if (p < line.size() && line[p] == '#') {
                size_t q = p + 1;
                while (q < line.size() && (line[q] == ' ' || line[q] == '\t')) ++q;
                if (line.compare(q, 7, "include") == 0) {
                    size_t r = q + 7;
                    while (r < line.size() && (line[r] == ' ' || line[r] == '\t')) ++r;
                    if (r < line.size() && line[r] == '"') {
                        size_t closeQ = line.find('"', r + 1);
                        if (closeQ != std::string::npos) {
                            std::string inc = line.substr(r + 1, closeQ - r - 1);
                            auto cand = std::filesystem::path(sourceDir) / inc;
                            if (!inc.empty() && inc[0] != '/' && std::filesystem::exists(cand))
                                line = line.substr(0, r + 1) + cand.string() + line.substr(closeQ);
                        }
                    }
                }
            }
            resolved += line;
            pos = end;
        }
        out = std::move(resolved);
    }

    return {out, changed};
}

} // namespace ir
