void check(unsigned seed) {
    unsigned i = seed, ticks = 0;
    while (i != seed + 2u) {
        i += 6u;
        ++ticks;
    }
    __CPROVER_assert(ticks == 715827883u, "first match");
}

void inward(unsigned n) {
    unsigned left = 0, right = n;
    while (left < right) {
        ++left;
        --right;
    }
    __CPROVER_assert(left == n / 2 + n % 2, "middle");
}
