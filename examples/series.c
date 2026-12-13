void series(unsigned n) {
    unsigned sum = 0;
    for (unsigned i = 0; i < n; ++i) {
        for (unsigned j = 0; j <= i; ++j) {
            ++sum;
        }
    }
    __CPROVER_assert(2u * sum == n * (n + 1u), "twice the triangular number");
}
