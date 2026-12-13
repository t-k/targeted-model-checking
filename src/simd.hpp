#pragma once
#include <stddef.h>
#include <stdint.h>

#if !defined(TMC_SCALAR) && defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#elif !defined(TMC_SCALAR) && defined(__SSE2__)
#include <emmintrin.h>
#endif

extern "C" bool same_clause(const uint8_t *, const uint8_t *, size_t);

// Skip only blocks where all 16 bytes match; pass any trailing bytes to the PAL-verified comparison.
inline bool equal_bytes(const uint8_t *a, const uint8_t *b, size_t n) {
#if !defined(TMC_SCALAR) && defined(__aarch64__) && defined(__ARM_NEON)
    while (n >= 16) {
        const auto mask = vceqq_u8(vld1q_u8(a), vld1q_u8(b));
        if (vminvq_u8(mask) != 255) return false;
        a += 16;
        b += 16;
        n -= 16;
    }
#elif !defined(TMC_SCALAR) && defined(__SSE2__)
    while (n >= 16) {
        const auto x = _mm_loadu_si128(reinterpret_cast<const __m128i *>(a));
        const auto y = _mm_loadu_si128(reinterpret_cast<const __m128i *>(b));
        if (_mm_movemask_epi8(_mm_cmpeq_epi8(x, y)) != 0xffff) return false;
        a += 16;
        b += 16;
        n -= 16;
    }
#endif
    return !n || same_clause(a, b, n);
}
