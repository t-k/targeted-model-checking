#pragma once
#include "common.hpp"
#include <cctype>
#include <set>
#include <type_traits>

// Accept only pure functions composed of declarations, initialized locals, and a single return.
// Leave original operator precedence and implicit conversions to the C frontend.
namespace pal_contract {
// Use the same underlying types for fixed-width casts as in typedefs inside the preprocessed unit passed to CBMC.
inline string ctype(const string &word) {
    if (word == "int8_t")
        return "signed char";
    if (word == "int16_t")
        return "short";
    if (word == "int32_t")
        return "int";
    if (word == "int64_t")
        return std::is_same_v<int64_t, long> ? "long" : "long long";
    if (word == "uint8_t")
        return "unsigned char";
    if (word == "uint16_t")
        return "unsigned short";
    if (word == "uint32_t")
        return "unsigned";
    if (word == "uint64_t")
        return std::is_same_v<uint64_t, unsigned long> ? "unsigned long" : "unsigned long long";
    return "";
}
inline string typedefs() {
    string out;
    for (auto name :
         {"int8_t", "int16_t", "int32_t", "int64_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t"})
        out += "typedef " + ctype(name) + " " + name + ";\n";
    return out;
}

struct Module {
    string name, parameters, arguments, body, summary, result;
    std::vector<string> conditions;

    // Prove equivalence only within the precondition domain; check those preconditions at every call to exported functions.
    string requirements(bool assume) const {
        string out;
        for (size_t i=0; i<conditions.size(); ++i) {
            if (assume)
                out += "__CPROVER_assume(" + conditions[i] + "); ";
            else
                out += "__CPROVER_assert(" + conditions[i] + ", \"" + name +
                       " requires " + std::to_string(i+1) + "\"); ";
        }
        return out;
    }

    string function(const string &symbol, bool use_summary, bool exported=false) const {
        return result + " " + symbol + "(" + parameters + ") { " +
               (exported ? requirements(false) : "") + (use_summary ? "return " + summary + ";" : body) + " }\n";
    }
    string equivalence() const {
        return typedefs() + function("tmc_original", false) + function("tmc_summary", true) +
               "void tmc_compare(" + parameters + ") { " + requirements(true) +
               "__CPROVER_assert(tmc_original(" + arguments +
               ") == tmc_summary(" + arguments + "), \"contract\"); }\n";
    }
};

class Parser {
    string_view rest;
    std::set<string> names;
    bool inCondition = false, guarded = false;
    [[noreturn]] static void reject() { throw runtime_error("unsupported PAL module"); }

    void spaces() {
        while (!rest.empty() && std::isspace(static_cast<unsigned char>(rest.front())))
            rest.remove_prefix(1);
    }
    bool take(string_view token) {
        spaces();
        if (rest.substr(0, token.size()) != token)
            return false;
        rest.remove_prefix(token.size());
        return true;
    }
    void expect(string_view token) {
        if (!take(token))
            reject();
    }
    static bool letter(char c) { return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z'); }
    string identifier() {
        spaces();
        if (rest.empty() || !letter(rest.front()))
            reject();
        size_t i = 1;
        while (i < rest.size() &&
               (letter(rest[i]) || rest[i] == '_' || (rest[i] >= '0' && rest[i] <= '9')))
            ++i;
        if (i > 63)
            reject();
        auto word = string(rest.substr(0, i));
        rest.remove_prefix(i);
        return word;
    }
    static string type(const string &word) {
        auto result = ctype(word);
        if (result.empty())
            reject();
        return result;
    }
    void bind(const string &name) {
        if (!ctype(name).empty() || !names.insert(name).second || name == "tmc_summary" ||
            name == "tmc_original")
            reject();
    }
    void number() {
        auto n = rest.find_first_not_of("0123456789");
        if (n == 0 || n > 20 || (n > 1 && rest.front() == '0'))
            reject();
        auto digits = string(rest.substr(0, n));
        rest.remove_prefix(n);
        if (rest.substr(0, 3) == "ull" || rest.substr(0, 3) == "ULL") {
            if (n == 20 && digits > "18446744073709551615")
                reject();
            rest.remove_prefix(3);
        } else {
            if (n > 10 || std::stoull(digits) > UINT32_MAX || rest.empty() ||
                (rest[0] != 'u' && rest[0] != 'U'))
                reject();
            rest.remove_prefix(1);
        }
    }
    void term(unsigned depth) {
        if (depth > 64)
            reject();
        if (take("(")) {
            spaces();
            auto before = rest;
            if (!rest.empty() && letter(rest.front()) && !ctype(identifier()).empty()) {
                expect(")");
                term(depth + 1);
            } else {
                rest = before;
                expression(depth + 1);
                expect(")");
            }
        } else if (take("~") || take("!"))
            term(depth + 1);
        else if (!rest.empty() && letter(rest.front())) {
            if (!names.count(identifier()))
                reject();
        } else
            number();
    }
    string expression(unsigned depth = 0) {
        spaces();
        auto start = rest;
        term(depth);
        while ((inCondition && (take("&&") || take("||"))) ||
               (guarded && (take("/") || take("%"))) || take("+") || take("-") || take("*") || take("&") || take("|") || take("^") ||
               take("<<") || take(">>") || take("<=") || take(">=") || take("<") || take(">") ||
               take("==") || take("!="))
            term(depth);
        if (take("?")) {
            expression(depth + 1);
            expect(":");
            expression(depth + 1);
        }
        return string(start.substr(0, start.size() - rest.size()));
    }

  public:
    explicit Parser(string_view source) : rest(source) {}
    Module parse() {
        Module m;
        expect("#include <stdint.h>");
        expect("#include \"pal.h\"");
        m.result = type(identifier());
        m.name = identifier();
        expect("(");
        do {
            if (!m.parameters.empty()) {
                m.parameters += ", ";
                m.arguments += ", ";
            }
            auto ty = type(identifier());
            auto arg = identifier();
            bind(arg);
            m.parameters += ty + " " + arg;
            m.arguments += arg;
        } while (take(","));
        expect(")");
        while (take("_requires")) {
            expect("(");
            guarded = true;
            inCondition = true;
            m.conditions.push_back(expression());
            inCondition = false;
            expect(")");
        }
        expect("_ensures");
        expect("(");
        expect("return");
        expect("==");
        expect("(");
        m.summary = expression();
        expect(")");
        expect(")");
        expect("{");
        for (;;) {
            auto word = identifier();
            if (word == "return") {
                m.body += "return " + expression() + ";";
                expect(";");
                expect("}");
                spaces();
                if (!rest.empty())
                    reject();
                return m;
            }
            auto ty = type(word);
            auto local = identifier();
            expect("=");
            m.body += ty + " " + local + " = " + expression() + "; ";
            expect(";");
            bind(local);
        }
    }
};
} // namespace pal_contract
