#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

bool same_clause(const uint8_t *, const uint8_t *, size_t);

int main(void) {
    uint8_t a[8], b[8];
#ifdef __CPROVER__
    size_t n;
    __CPROVER_assume(n <= 8);
    bool equal = true;
    for (size_t i = 0; i < n; i++)
        if (a[i] != b[i]) equal = false;
    assert(same_clause(a, b, n) == equal);
#else
    for (size_t n = 0; n <= 8; n++) {
        for (unsigned x = 0; x < 256; x++) {
            for (unsigned i = 0; i < 8; i++) {
                a[i] = 128 + i;
                b[i] = a[i] ^ ((x >> i) & 1u);
            }
            assert(same_clause(a, b, n) == ((x & ((1u << n) - 1)) == 0));
        }
    }
#endif
}
