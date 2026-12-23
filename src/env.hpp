#pragma once
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <optional>
#include <string_view>

namespace ir {
// Parse a string of ASCII digits. Signs, spaces, and values that do not fit are rejected; strtoull would accept "-1" as
// the largest value and turn a typo into an unlimited budget.
inline std::optional<uint64_t> parseDecimal(std::string_view text) {
    if (text.empty())
        return std::nullopt;
    uint64_t value = 0;
    for (char c : text) {
        if (c < '0' || c > '9')
            return std::nullopt;
        auto digit = static_cast<uint64_t>(c - '0');
        if (value > (std::numeric_limits<uint64_t>::max() - digit) / 10)
            return std::nullopt;
        value = value * 10 + digit;
    }
    return value;
}

// Read a positive limit from the environment; unset, zero, and malformed values yield the fallback.
inline size_t envLimit(const char *name, size_t fallback) {
    const char *text = std::getenv(name);
    auto parsed = text ? parseDecimal(text) : std::nullopt;
    return parsed && *parsed && *parsed <= std::numeric_limits<size_t>::max() ? static_cast<size_t>(*parsed) : fallback;
}
} // namespace ir
