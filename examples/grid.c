void transpose(unsigned seed, unsigned rows) {
    unsigned source[1000][1024];
    unsigned result[1024][1000] = {0};
    __CPROVER_assume(rows <= 1000u);
    for (unsigned i = 0; i < rows; ++i) {
        for (unsigned j = 0; j < 1024; ++j) {
            unsigned offset = i * 1024u + j;
            source[i][j] = seed + offset;
        }
    }
    for (unsigned i = 0; i < rows; ++i) {
        for (unsigned j = 0; j < 1024; ++j) {
            result[j][i] = source[i][j];
        }
    }
    for (unsigned r = 0; r < 1024; ++r) {
        for (unsigned c = 0; c < 1000; ++c) {
            if (c < rows) {
                __CPROVER_assert(result[r][c] == seed + c * 1024u + r, "transposed");
            } else {
                __CPROVER_assert(result[r][c] == 0, "untouched");
            }
        }
    }
}
