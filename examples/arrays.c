void copy(unsigned n, unsigned x) {
    unsigned a[1000000];
    unsigned b[1000000] = {0};
    __CPROVER_assume(n <= 1000000u);
    for (unsigned i = 0; i < n; ++i) {
        a[i] = i + x;
    }
    for (unsigned j = 0; j < n; ++j) {
        b[j] = a[j];
    }
    for (unsigned p = 0; p < 1000000u; ++p) {
        if (p < n) {
            __CPROVER_assert(b[p] == p + x, "copied");
        } else {
            __CPROVER_assert(b[p] == 0u, "untouched");
        }
    }
}

void series(unsigned x, unsigned delta) {
    unsigned a[1000000];
    a[0] = x;
    for (unsigned i = 1; i < 1000000u; ++i) {
        a[i] = a[i - 1u] + delta;
    }
    __CPROVER_assert(a[999999u] == x + 999999u * delta, "last");
}
