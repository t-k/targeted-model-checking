#include <stdint.h>
uint32_t quotient(uint32_t, uint32_t);

void bounded(uint32_t x, uint32_t d) {
    if (d != 0 && d <= 16)
        __CPROVER_assert(quotient(x, d) == x / d, "quotient");
}

void unchecked(uint32_t x, uint32_t d) {
    (void)quotient(x, d);
}
