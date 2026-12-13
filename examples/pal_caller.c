#include <stdint.h>

uint64_t mix(uint64_t, uint64_t);

void check_mix(uint64_t a, uint64_t b) {
    __CPROVER_assert(mix(a, b) == (a ^ b), "xor");
}

void bad_mix(uint64_t a, uint64_t b) {
    __CPROVER_assert(mix(a, b) == a, "ignores second argument");
}
