"""State deduplication: verified locking stays affordable, a full state table never changes a verdict, and it is reported."""
from tmc_run import expect, parallel, run

LOCKED = """
static pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER, k = PTHREAD_MUTEX_INITIALIZER;
static int n;
#define ADD pthread_mutex_lock(&m); n++; pthread_mutex_unlock(&m)
static void *inc(void *a) { for (int i = 0; i < L; i++) { ADD; } return a; }
static void *crossed(void *a) {
    for (int i = 0; i < L; i++) { ADD; }
    pthread_mutex_lock(&k); pthread_mutex_lock(&m); n++; pthread_mutex_unlock(&m); pthread_mutex_unlock(&k);
    return a;
}
#define MAIN(worker, body, last, total) \\
    pthread_t t; if (pthread_create(&t, 0, worker, 0)) return; \\
    for (int i = 0; i < L; i++) { body; } last; \\
    pthread_join(t, 0); CHECK(n == (total));
void good(void) { MAIN(inc, ADD, , 2 * L) }
void wrong(void) { MAIN(inc, ADD, , 2 * L - 1) }
void race(void) { MAIN(inc, if (i == L - 1) n++; else { ADD; }, , 2 * L) }
void stuck(void) { MAIN(inc, pthread_mutex_lock(&m); n++; if (i != L - 1) pthread_mutex_unlock(&m), , 2 * L) }
void inverted(void) {
    MAIN(crossed, ADD, pthread_mutex_lock(&m); pthread_mutex_lock(&k); n++; pthread_mutex_unlock(&k); pthread_mutex_unlock(&m),
         2 * L + 2)
}
"""
CASES = {"good": (0, ""), "wrong": (10, "assertion"), "race": (10, "data race"), "stuck": (10, "deadlock"),
         "inverted": (10, "deadlock")}

jobs = []
for size in (4, 5):
    for name, (code, why) in CASES.items():
        jobs.append(lambda size=size, name=name, code=code, why=why:
                    expect(LOCKED, name, code, f"-DL={size}", contains=why))
# A table that holds nothing, little, or half of the states must only cost time.
for words in ("1", "1000", "20000"):
    for name, (code, why) in CASES.items():
        jobs.append(lambda words=words, name=name, code=code, why=why:
                    expect(LOCKED, name, code, "-DL=1", "--max-steps", "5000000", contains=why,
                           env={"TMC_MAX_STATE_WORDS": words}))
results = parallel(jobs)
assert results[0].stat("statesFull") == 0 and results[0].stat("revisits") > 1000, results[0]

# Once full, registered states still cut revisited schedules, so a nearly large enough table still completes in budget.
full, partial, empty = parallel([
    lambda: expect(LOCKED, "good", 0, "-DL=2"),
    lambda: expect(LOCKED, "good", 0, "-DL=2", env={"TMC_MAX_STATE_WORDS": "200000"}),
    lambda: run(LOCKED, ["good"], "-DL=2", env={"TMC_MAX_STATE_WORDS": "1"})])
assert full.stat("statesFull") == 0 and partial.stat("statesFull") == 1 and empty.stat("statesFull") == 1
assert 0 < partial.stat("states") < full.stat("states"), (partial, full)
assert partial.stat("revisits") > partial.stat("states"), partial
assert full.stat("steps") < partial.stat("steps") < empty.stat("steps"), (full, partial, empty)
# The cap must be named when it is the likely reason for running out of budget.
assert empty.code == 124 and "state table full after" in empty.out and "TMC_MAX_STATE_WORDS" in empty.out, empty
assert "table full after 1 states" in empty.err, empty

# A schedule that is cut because its state is already being explored has not completed, so it cannot refute vacuity.
VACUOUS = LOCKED + """
#define START(otherwise) pthread_t t; if (pthread_create(&t, 0, inc, 0)) otherwise
void never(void) {
    START(__CPROVER_assume(0));
    for (int i = 0; i < L; i++) { ADD; }
    pthread_join(t, 0); __CPROVER_assume(n < 0); CHECK(0);
}
void sometimes(void) {
    START(__CPROVER_assume(0));
    for (int i = 0; i < L; i++) { ADD; }
    pthread_join(t, 0); __CPROVER_assume(__VERIFIER_nondet_int() == 1);
}
"""
strict = "--fail-on-vacuous"
never, rejected, sometimes = parallel([lambda: expect(VACUOUS, "never", 0, "-DL=2", contains="PASS never (vacuous)"),
                                       lambda: expect(VACUOUS, "never", 10, "-DL=2", strict, contains="FAIL never (vacuous)"),
                                       lambda: expect(VACUOUS, "sometimes", 0, "-DL=2", strict, contains="(bounded, unwind=8)")])
assert all(r.stat("revisits") > 0 for r in (never, rejected, sometimes)), (never, rejected, sometimes)

# Anything but a positive decimal number that fits leaves the default table size in place.
MALFORMED = ("-1", "-1000", "+1000", " 1000", "1000x", "0x10", "", "0", "99999999999999999999999")
for value, result in zip(MALFORMED, parallel([lambda v=v: expect(LOCKED, "good", 0, "-DL=2", env={"TMC_MAX_STATE_WORDS": v})
                                              for v in MALFORMED])):
    assert all(result.stat(name) == full.stat(name) for name in ("states", "steps", "statesFull")), (value, result)
print(f"State deduplication checks passed {len(jobs) + 6 + len(MALFORMED)}")
