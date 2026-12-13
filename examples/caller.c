unsigned tmc_scale(unsigned x);

void correct(unsigned x) {
    __CPROVER_assert(tmc_scale(x) == 30u * x, "scale");
}

void incorrect(unsigned x) {
    __CPROVER_assert(tmc_scale(x) == 31u * x, "wrong scale");
}
