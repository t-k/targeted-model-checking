#include "simd.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

static void check(size_t n, size_t offset, const std::string &diff) {
    // Leave no padding right after the end so ASan catches any over-read.
    std::vector<uint8_t> left(n + offset), right(n + (offset * 7) % 16);
    auto a = left.data() + offset;
    auto b = right.data() + (offset * 7) % 16;
    for (size_t i = 0; i < n; ++i) a[i] = b[i] = static_cast<uint8_t>(i * 131);
    auto compare = [&](bool expected) {
        assert(same_clause(a, b, n) == expected);
        assert(equal_bytes(a, b, n) == expected);
    };
    compare(true);
    if (diff == "none") return;
    for (size_t pos = 0; pos < n; ++pos) {
        if (diff == "first" && pos != 0) continue;
        if (diff == "middle" && pos != n / 2) continue;
        if (diff == "last" && pos != n - 1) continue;
        for (unsigned bit = 0; bit < 8; ++bit) {
            b[pos] ^= 1u << bit;
            compare(false);
            b[pos] = a[pos];
        }
    }
}

static void bench() {
    constexpr size_t n = 1024 * 1024;
    std::vector<uint8_t> a(n, 1), b(n, 1);
    for (auto fn : {same_clause, equal_bytes}) {
        // Prevent the compiler from hoisting the function call out of the loop.
        auto volatile call = fn;
        std::array<double, 5> ms{};
        for (auto &sample : ms) {
            const auto start = std::chrono::steady_clock::now();
            for (size_t i = 0; i < 64; ++i)
                if (!call(a.data(), b.data(), n)) std::abort();
            sample = std::chrono::duration<double, std::milli>(
                std::chrono::steady_clock::now() - start).count();
        }
        std::sort(ms.begin(), ms.end());
        std::cout << (fn == same_clause ? "scalar" : "equal_bytes")
                  << " 64 x 1 MiB median " << ms[2] << " ms\n";
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--bench") {
        bench();
        return 0;
    }
    if (argc == 2) {
        std::ifstream table(argv[1]);
        std::string row;
        std::getline(table, row);
        assert(row == "Length\tOffset\tDiff");
        size_t len, off, count = 0;
        while (table >> len >> off >> row) {
            check(len, off, row);
            ++count;
        }
        assert(table.eof() && count);
        std::cout << count << " PICT rows passed\n";
    }
    for (size_t len = 0; len <= 129; ++len)
        for (size_t off = 0; off < 16; ++off)
            check(len, off, "all");
    std::cout << "SIMD comparison passed\n";
}
