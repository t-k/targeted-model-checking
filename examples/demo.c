void low_bit(unsigned x) {
    __CPROVER_assert((x & 1u) == x % 2u, "low bit");
}

void average(unsigned x, unsigned y) {
    unsigned mid = (x & y) + ((x ^ y) >> 1);
    __CPROVER_assert(mid == ((unsigned long long)x + y) / 2, "average");
}

void overflow(unsigned x) {
    __CPROVER_assert(x + 1u > x, "increment");
}
