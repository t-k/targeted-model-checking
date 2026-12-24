#pragma once
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

// Conversion specifications of the printf family, applied to concrete values. Whatever the C standard leaves undefined or
// up to the implementation is not accepted, so the result is what every conforming library prints.
namespace format {
constexpr int maxField = 4096; // Largest supported width and precision.

struct Spec {
    bool left = false, plus = false, space = false, alternate = false, zero = false;
    // A field given as `*` takes its value from an int argument that precedes the converted one.
    bool widthArgument = false, precisionArgument = false;
    std::optional<int> width, precision;
    std::string_view length;
    char conversion = 0;

    bool is(std::string_view set) const { return set.find(conversion) != set.npos; }
    bool integral() const { return is("diouxX"); }
    bool floating() const { return is("fFeEgG"); }
    // Bits of an integer argument after the default argument promotions.
    unsigned argumentWidth() const { return length.empty() || length[0] == 'h' ? 32 : 64; }

    bool supported() const {
        if ((width && *width > maxField) || (precision && *precision > maxField))
            return false;
        const bool precise = precision || precisionArgument;
        if (integral())
            return !(alternate && is("diu")) && !((plus || space) && !is("di"));
        if (floating()) // `l` has no effect here.
            return length.empty() || length == "l";
        if (!length.empty() || alternate || zero || plus || space)
            return false;
        return conversion == 's' || (is("cp") && !precise);
    }
    // A negative width means left-justified; a negative precision counts as omitted. False when out of range.
    bool setWidth(int value) {
        if (value < -maxField || value > maxField)
            return false;
        left = left || value < 0;
        width = value < 0 ? -value : value;
        return true;
    }
    bool setPrecision(int value) {
        if (value > maxField)
            return false;
        precision = value < 0 ? std::nullopt : std::optional<int>(value);
        return true;
    }
};

// Parse the specification that starts at the `%` at `at` and move `at` behind it. Empty when it is not supported.
inline std::optional<Spec> parse(std::string_view text, size_t &at) {
    size_t i = at + 1;
    auto peek = [&] { return i < text.size() ? text[i] : '\0'; };
    auto number = [&] {
        int value = 0;
        for (; peek() >= '0' && peek() <= '9'; ++i)
            value = std::min(value * 10 + (peek() - '0'), maxField + 1);
        return value;
    };
    Spec spec;
    for (;; ++i) {
        bool *flag = peek() == '-'   ? &spec.left
                     : peek() == '+' ? &spec.plus
                     : peek() == ' ' ? &spec.space
                     : peek() == '#' ? &spec.alternate
                     : peek() == '0' ? &spec.zero
                                     : nullptr;
        if (!flag)
            break;
        *flag = true;
    }
    if (peek() == '*') {
        spec.widthArgument = true;
        ++i;
    } else if (peek() >= '1' && peek() <= '9') {
        spec.width = number();
    }
    if (peek() == '.') {
        ++i;
        if (peek() == '*') {
            spec.precisionArgument = true;
            ++i;
        } else {
            spec.precision = number(); // Digits may be missing, which means zero.
        }
    }
    for (std::string_view length : {"hh", "h", "ll", "l", "j", "z", "t"})
        if (text.substr(i, length.size()) == length) {
            spec.length = length;
            i += length.size();
            break;
        }
    spec.conversion = peek();
    if (!spec.conversion || !spec.supported())
        return std::nullopt;
    at = i + 1;
    return spec;
}

// The specification at `at` for a message, up to its conversion character and without control characters.
inline std::string quote(std::string_view text, size_t at) {
    std::string out;
    for (; at < text.size() && out.size() < 24; ++at) {
        const char c = text[at];
        out += c >= ' ' && c <= '~' ? c : '?';
        if (((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) && std::string_view("hljztLq").find(c) == std::string_view::npos)
            break;
    }
    return out;
}

// Let the host library convert one value; the caller only passes specifications whose result the C standard fixes.
template <class Value> std::string convert(const Spec &spec, std::string_view length, Value value) {
    std::string pattern = "%";
    for (auto [flag, symbol] : {std::pair(spec.left, '-'), {spec.plus, '+'}, {spec.space, ' '}, {spec.alternate, '#'}, {spec.zero, '0'}})
        if (flag)
            pattern += symbol;
    pattern += "*.*";
    pattern += length;
    pattern += spec.conversion;
    const int width = spec.width.value_or(0), precision = spec.precision.value_or(-1);
    const int size = std::snprintf(nullptr, 0, pattern.c_str(), width, precision, value);
    std::string out(static_cast<size_t>(size) + 1, '\0');
    std::snprintf(out.data(), out.size(), pattern.c_str(), width, precision, value);
    out.pop_back();
    return out;
}

// The argument is converted to the type that the length modifier names before it is printed.
inline std::string integer(const Spec &spec, uint64_t bits) {
    const unsigned width = spec.length == "hh" ? 8 : spec.length == "h" ? 16 : spec.argumentWidth();
    const uint64_t value = width == 64 ? bits : bits & ((uint64_t(1) << width) - 1);
    if (!spec.is("di"))
        return convert(spec, "ll", static_cast<unsigned long long>(value));
    const uint64_t sign = uint64_t(1) << (width - 1);
    return convert(spec, "ll", static_cast<long long>((value ^ sign) - sign));
}

inline std::string floating(const Spec &spec, double value) { return convert(spec, "", value); }

// Surround a converted item with spaces up to the field width.
template <class Item> std::vector<Item> pad(const Spec &spec, std::vector<Item> item, const Item &blank) {
    const size_t width = static_cast<size_t>(spec.width.value_or(0));
    if (item.size() < width)
        item.insert(spec.left ? item.end() : item.begin(), width - item.size(), blank);
    return item;
}
} // namespace format
