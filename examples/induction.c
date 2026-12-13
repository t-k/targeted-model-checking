void count(unsigned n, unsigned delta) {
    unsigned sum = 0u;
    for (unsigned i = 0; i < n; ++i) {
        sum += delta;
    }
    __CPROVER_assert(sum == n * delta, "sum");
}

void late(unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        __CPROVER_assert(i < 1000000u, "late failure");
    }
}
