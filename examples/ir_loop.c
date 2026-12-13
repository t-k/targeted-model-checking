struct Counter {
    unsigned value;
    unsigned untouched;
};

static void advance(struct Counter *p, unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        __CPROVER_assert(p->value == i * 3u, "prefix");
        p->value += 3u;
    }
}

void check(unsigned n, unsigned seed) {
    struct Counter c;
    c.value = 0;
    c.untouched = seed;
    advance(&c, n);
    __CPROVER_assert(c.value == 3u * n, "total");
    __CPROVER_assert(c.untouched == seed, "frame");
}

void late(unsigned n) {
    unsigned x = 0;
    for (unsigned i = 0; i < n; ++i) {
        __CPROVER_assert(i != 1000000u, "late");
        x += 3u;
    }
    __CPROVER_assert(x == n * 3u, "total");
}
