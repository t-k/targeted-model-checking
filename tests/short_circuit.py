"""Short-circuit conditions inside loops stay linear, and inductive summaries give up before they cost more than unrolling."""
import itertools
import random
import time

from tmc_run import expect, expect_all, parallel, run

ALPHABET = (0, 9, 32, 200)


def spaces(items, limit):
    test = " || ".join(f"c == {value}" for value in (32, 10, 13, 9, 11, 12)[:items])
    return f"""
void skip(void) {{
    unsigned char b[N]; for (int k = 0; k < N; k++) b[k] = __VERIFIER_nondet_uchar();
    unsigned i = 0; while (i {limit} N) {{ unsigned char c = b[i]; if (!({test})) break; i++; }}
    CHECK(i <= N);
}}
"""


def check_linear():
    for items in (2, 4, 6):
        steps = parallel([lambda n=n: expect(spaces(items, "<"), "skip", 0, f"-DN={n}", "--unwind", "20").stat("steps")
                          for n in (4, 6, 8, 16)])
        per_character = (steps[1] - steps[0]) / 2
        assert steps[2] - steps[1] <= 2 * per_character * 1.1 and steps[3] - steps[2] <= 8 * per_character * 1.1, (items, steps)
        assert steps[3] < 250 * 16, (items, steps)
        # Reading one element past the end is still reached after N matching characters.
        parallel([lambda n=n: expect(spaces(items, "<="), "skip", 10, f"-DN={n}", "--unwind", "20", contains="out-of-bounds index")
                  for n in (3, 5, 8)])


class Condition:
    """A random nested condition over characters: C text and its meaning, including where evaluation is undefined."""

    def __init__(self, rng, depth, width):
        self.kind = rng.choice(["and", "or", "not", "ternary"]) if depth else rng.choice(["eq", "lt", "guard", "divide", "sum"])
        self.width, self.at, self.value = width, rng.randrange(width), rng.choice(ALPHABET + (1, 33))
        self.other = rng.randrange(width)
        count = {"and": 2, "or": 2, "not": 1, "ternary": 3}.get(self.kind, 0)
        self.parts = [Condition(rng, rng.randrange(depth), width) for _ in range(count)]

    def text(self):
        p = [part.text() for part in self.parts]
        x = f"b[{self.at}]"
        return {"and": lambda: f"({p[0]} && {p[1]})", "or": lambda: f"({p[0]} || {p[1]})", "not": lambda: f"!{p[0]}",
                "ternary": lambda: f"({p[0]} ? {p[1]} : {p[2]})", "eq": lambda: f"({x} == {self.value})",
                "lt": lambda: f"({x} < {self.value})", "sum": lambda: f"({x} + b[{self.other}] > {self.value})",
                "guard": lambda: f"({x} != 0 && 64 / {x} == 2)", "divide": lambda: f"(64 / {x} == 2)"}[self.kind]()

    def value_of(self, b):
        """Return the truth value; raise ZeroDivisionError where C is undefined."""
        x, p = b[self.at], self.parts
        if self.kind == "and":
            return p[0].value_of(b) and p[1].value_of(b)
        if self.kind == "or":
            return p[0].value_of(b) or p[1].value_of(b)
        if self.kind == "not":
            return not p[0].value_of(b)
        if self.kind == "ternary":
            return p[1].value_of(b) if p[0].value_of(b) else p[2].value_of(b)
        return {"eq": lambda: x == self.value, "lt": lambda: x < self.value, "sum": lambda: x + b[self.other] > self.value,
                "guard": lambda: x != 0 and 64 // x == 2, "divide": lambda: 64 // x == 2}[self.kind]()


def random_conditions(rng, count):
    """Compare every loop outcome with a brute-force enumeration of the inputs."""
    source, wanted, width = "", {}, 3
    setup = f"unsigned char a[{width}], b[{width}]; for (int k = 0; k < {width}; k++) {{ a[k] = __VERIFIER_nondet_uchar(); " \
            f"__CPROVER_assume({' || '.join(f'a[k] == {v}' for v in ALPHABET)}); }}"
    for i in range(count):
        first, second = Condition(rng, 3, width), Condition(rng, 2, width)
        results, undefined = set(), False
        for a in itertools.product(ALPHABET, repeat=width):
            try:
                score = 0
                for turn in range(width):
                    b = [a[(k + turn) % width] for k in range(width)]
                    if first.value_of(b):
                        score = score * 2 + 1
                    elif second.value_of(b):
                        break
                results.add(score)
            except ZeroDivisionError:
                undefined = True
        for claim in (sorted(results)[-1] if results else 0, 6):
            name = f"c{i}_{claim}"
            source += f"""void {name}(void) {{ {setup}
    unsigned score = 0;
    for (int turn = 0; turn < {width}; turn++) {{
        for (int k = 0; k < {width}; k++) b[k] = a[(k + turn) % {width}];
        if ({first.text()}) score = score * 2 + 1; else if ({second.text()}) break;
    }}
    CHECK(score != {claim});
}}
"""
            wanted[name] = 10 if undefined or claim in results else 0
    assert set(wanted.values()) == {0, 10}
    return source, wanted


EFFECTS = """
static int calls;
static _Bool touch(unsigned char x) { calls++; return x == 1; }
#define X unsigned char x = __VERIFIER_nondet_uchar(), y = __VERIFIER_nondet_uchar(); int hits = 0; calls = 0
void counted(void) { X; for (int i = 0; i < 3; i++) if (x == 7 || touch(y) || y == 2) hits++; CHECK(calls == (x == 7 ? 0 : 3)); }
void counted_wrong(void) { X; for (int i = 0; i < 3; i++) if (x == 7 || touch(y) || y == 2) hits++; CHECK(calls == 3); }
void assigned(void) { X; int last = 0; for (int i = 0; i < 3; i++) if (x == i || (last = i) > 5 || y == 2) hits++; CHECK(x != 2 || last == 1); }
void assigned_wrong(void) { X; int last = 0; for (int i = 0; i < 3; i++) if (x == i || (last = i) > 5 || y == 2) hits++; CHECK(last == 2); }
void guarded(void) { X; int t[4] = {1, 2, 3, 4}; for (int i = 0; i < 3; i++) if (x < 4 && t[x] == 3 && y == i) hits++; CHECK(hits == (x == 2 && y < 3)); }
void guarded_wrong(void) { X; int t[4] = {1, 2, 3, 4}; for (int i = 0; i < 3; i++) if (x <= 4 && t[x] == 3 && y == i) hits++; CHECK(hits <= 1); }
void pointer(void) { X; int v = 3, *p = x == 1 ? 0 : &v; for (int i = 0; i < 3; i++) if (p && *p == 3 && y == 1) hits++; CHECK(hits == (x != 1 && y == 1 ? 3 : 0)); }
void pointer_wrong(void) { X; int v = 3, *p = x == 1 ? 0 : &v; for (int i = 0; i < 3; i++) if ((p || y == 1) && *p == 3) hits++; }
"""

TOKENS = """
struct token { int start, end; };
static int split(const unsigned char *s, int n, struct token *out) {
    int count = 0, start = -1;
    for (int i = 0; i < n; i++) {
        if (s[i] == ' ' || s[i] == ',' || s[i] == '\\n' || s[i] == '\\t') {
            if (start >= 0) { out[count].start = start; out[count].end = i; count++; start = -1; }
        } else if (start < 0) start = i;
    }
    if (start >= 0) { out[count].start = start; out[count].end = n; count++; }
    return count;
}
#define INPUT unsigned char s[N]; struct token t[N]; for (int k = 0; k < N; k++) s[k] = __VERIFIER_nondet_uchar(); int r = split(s, N, t)
void tokens(void) { INPUT; for (int i = 0; i < r; i++) { CHECK(t[i].start >= 0); CHECK(t[i].start < t[i].end); CHECK(t[i].end <= N); } }
void tokens_wrong(void) { INPUT; for (int i = 0; i < r; i++) { CHECK(t[i].start >= 0); CHECK(t[i].start < t[i].end); CHECK(t[i].end < N); } }
void counting(void) { unsigned n = __VERIFIER_nondet_uint(), i = 0; while (i < n) i++; CHECK(i == n); }
void counting_wrong(void) { unsigned n = __VERIFIER_nondet_uint(), i = 0; while (i < n) i++; CHECK(i != 77); }
"""


def timed(*options, entry="tokens", code=0, **kwargs):
    start = time.monotonic()
    result = expect(TOKENS, entry, code, "-DN=4", "--unwind", "10", *options, **kwargs)
    return result, time.monotonic() - start


def check_induction():
    # Measured one after another so that the runs do not slow each other down.
    plain, plain_seconds = timed()
    budgeted, seconds = timed("--induct")
    assert seconds < 3 * plain_seconds + 1.5, (seconds, plain_seconds, budgeted)
    assert budgeted.stat("inductionUnits") <= 8000000, budgeted
    timed("--induct", entry="tokens_wrong", code=10, contains="assertion")
    # A tiny budget rejects every summary; unrolling then gives the same verdicts.
    tiny = {"TMC_INDUCT_RLIMIT": "1"}
    fallback, _ = timed("--induct", env=tiny)
    assert fallback.stat("inductionFallbacks") > 0 and fallback.stat("induction") == 0, fallback
    assert "(bounded, unwind=10)" in fallback.out, fallback
    timed("--induct", entry="tokens_wrong", code=10, env=tiny, contains="assertion")
    # Loops that need induction keep it, and running out of its budget is never reported as a counterexample or a proof.
    good = expect(TOKENS, "counting", 0, "-DN=1", "--induct")
    assert "PASS counting (inductive)" in good.out and good.stat("inductionFallbacks") == 0, good
    expect(TOKENS, "counting_wrong", 10, "-DN=1", "--induct", contains="assertion")
    for entry in ("counting", "counting_wrong"):
        result = run(TOKENS, [entry], "-DN=1", "--induct", env=tiny)
        assert result.code == 124 and "induction budget" in result.out, result


check_linear()
check_induction()
batches = [random_conditions(random.Random(seed), 12) for seed in range(20261223, 20261227)]
parallel([lambda b=b: expect_all(*b, "--unwind", "5") for b in batches] +
         [lambda b=b: expect_all(*b, "--unwind", "5", "--induct") for b in batches[:1]] +
         [lambda: expect_all(EFFECTS, {name: 10 if name.endswith("wrong") else 0 for name in
                                       ("counted", "counted_wrong", "assigned", "assigned_wrong", "guarded", "guarded_wrong",
                                        "pointer", "pointer_wrong")})])
print(f"Short-circuit and induction budget checks passed {sum(len(w) for _, w in batches)}")
