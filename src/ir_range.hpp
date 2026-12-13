#pragma once
#include <algorithm>
#include <cstdint>

namespace ir {
struct Bounds {
    uint64_t lo, hi;
};

// 符号ビットを反転し、符号付き比較を符号なしの順序に移す。
// 符号境界をまたぐ区間は反転すると分裂するので全域を返す。
inline Bounds signedOrder(Bounds a, unsigned bits) {
    uint64_t sign = uint64_t(1) << (bits-1);
    if (a.lo < sign && a.hi >= sign)
        return {0, sign | (sign-1)};
    return {a.lo ^ sign, a.hi ^ sign};
}

// 1〜64ビットの符号なし演算。区間全体の折り返し回数が等しい場合だけ端点を使える。
inline Bounds arithmeticRange(char op, Bounds a, Bounds b, unsigned bits) {
    using Wide = unsigned __int128;
    Wide modulus = Wide(1) << bits;
    uint64_t mask = modulus - 1;
    // Z3が減算を全ビット1との積に正規化する場合も、符号反転として扱う。
    if (op == '*' && (a.lo == mask || b.lo == mask)) {
        b = a.lo == mask ? b : a;
        a = {0,0};
        op = '-';
    }
    Wide lo, hi;
    if (op == '+') {
        lo = Wide(a.lo) + b.lo;
        hi = Wide(a.hi) + b.hi;
    } else if (op == '-') {
        lo = modulus + a.lo - b.hi;
        hi = modulus + a.hi - b.lo;
    } else {
        lo = Wide(a.lo) * b.lo;
        hi = Wide(a.hi) * b.hi;
    }
    if ((lo >> bits) != (hi >> bits))
        return {0,mask};
    return {uint64_t(lo) & mask, uint64_t(hi) & mask};
}
} // namespace ir
