#pragma once
#include "common.hpp"
#include <regex>
#include <set>

// 32ビット符号なしの全域式だけを受け入れる。Cの型昇格、別名、部分関数は扱わない。
class Expression {
    string_view rest;
    void spaces() {
        while (!rest.empty() && rest.front() == ' ') rest.remove_prefix(1);
    }
    bool take(char c) {
        spaces();
        if (rest.empty() || rest.front() != c) return false;
        rest.remove_prefix(1);
        return true;
    }
    bool term(unsigned depth) {
        if (depth > 64) return false;
        if (take('(')) return expr(depth+1) && take(')');
        if (take('x')) return true;
        auto n = rest.find_first_not_of("0123456789");
        if (n == 0 || n > 10 || rest[n] != 'u' || (n > 1 && rest[0] == '0')) return false;
        if (std::stoull(string(rest.substr(0,n))) > UINT32_MAX) return false;
        rest.remove_prefix(n+1);
        return true;
    }
    bool expr(unsigned depth) {
        if (!term(depth)) return false;
        while (take('+') || take('*') || take('&') || take('|') || take('^'))
            if (!term(depth)) return false;
        return true;
    }
public:
    explicit Expression(string_view input) : rest(input) {}
    bool valid() { return expr(0) && rest.empty(); }
};

static string proof_dependencies() {
    if (!getenv("PAL_ROOT") && !getenv("HOME")) throw runtime_error("missing PAL_ROOT");
    fs::path root = getenv("PAL_ROOT") ? string(getenv("PAL_ROOT")) :
                    string(getenv("HOME")) + "/.local/share/toolchains/pal";
    std::set<fs::path> files{root/"test/include/pal.h", program("pal"),
                             program("fstar.exe"), program("cbmc")};
    for (auto &f : fs::recursive_directory_iterator(root/"pulse"))
        if (f.is_regular_file()) files.insert(f.path());
    Temp version(".tmc");
    if (run({program("fstar.exe"), "--version"}, version.path))
        throw runtime_error("F* version");
    string hashes = digest(read_file(version.path));
    for (auto &file : files) hashes += digest(file.string()) + digest(read_file(file));
    return digest(hashes);
}

inline string contract(const fs::path &path, bool full, const fs::path &bin) {
    auto source = read_file(path);
    std::smatch parts;
    const std::regex grammar(
        R"pal(#include <stdint.h>\n#include "pal.h"\nuint32_t (tmc_[a-z][a-z0-9_]{0,60})\(uint32_t x\)\n)pal"
        R"(    _ensures\(return == \(([^\n]+)\)\)\n\{\n    return ([^\n]+);\n\}\n)");
    if (fs::exists(path.parent_path() / "pal.h") || fs::exists(".tmc/pal.h") ||
        source.size() > 2048 || !std::regex_match(source, parts, grammar) ||
        !Expression(parts[2].str()).valid() || !Expression(parts[3].str()).valid())
        throw runtime_error("unsupported PAL module");
    string name = parts[1];
    if (!full) {
        auto script = bin / "tmc-prove";
        auto key = digest("pal1" + digest(source) + digest(read_file(script)) +
                          digest(read_file(bin / "tmc")) + proof_dependencies());
        auto record = fs::path(".tmc") / (key + ".pal");
        auto expected = digest("proved:" + key);
        if (fs::exists(record) && read_file(record) == expected) {
            std::cout << "PAL HIT " << name << '\n';
        } else {
            Temp input(".tmc", ".c"), log(".tmc");
            input.write(source);
            if (run({"/bin/sh", script, input.path, name}, log.path)) {
                std::cerr << read_file(log.path);
                throw runtime_error("PAL proof failed");
            }
            // PALの翻訳と独立に、実際にリンクする式の等価性も検査する。
            Temp miter(".tmc", ".i");
            miter.write("void compare(unsigned x) { __CPROVER_assert((" + parts[3].str() +
                        ") == (" + parts[2].str() + "), \"contract\"); }\n");
            if (run({program("cbmc"), miter.path, "--function", "compare"}, log.path) ||
                read_file(log.path).find("VERIFICATION SUCCESSFUL") == string::npos) {
                std::cerr << read_file(log.path);
                throw runtime_error("CBMC equivalence proof failed");
            }
            publish(record, expected);
            std::cout << "PROVED " << name << '\n';
        }
    }
    return "_Static_assert(sizeof(unsigned)==4, \"uint32\");\nunsigned " + name +
           "(unsigned x) { return " + parts[full ? 3 : 2].str() + "; }\n";
}
