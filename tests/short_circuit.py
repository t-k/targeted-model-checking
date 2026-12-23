"""Short-circuit conditions inside loops stay linear, and inductive summaries give up before they cost more than unrolling."""
import itertools
import random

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

# Casting the address of a member records which object an integer came from. The unreachable right-hand side of a
# condition must not leave such a record behind for casts of the whole object.
CASTS = """
#include <stdint.h>
struct two { int a, b; };
static struct two g;
#define NEVER(cast) int hits = 0; unsigned char x = __VERIFIER_nondet_uchar(); \\
    for (int i = 0; i < 3; i++) if (x == 1 && x == 2 && (cast)) hits++; CHECK(hits == 0)
void member(void) {
    struct two s; NEVER(((uintptr_t)&s.b & 3) == 0);
    struct two *p = (struct two *)(uintptr_t)&s; p->a = 1; p->b = 2; CHECK(s.b == 2);
}
void constant(void) {
    NEVER(((uintptr_t)&g.b & 3) == 0);
    struct two *p = (struct two *)(uintptr_t)&g; p->a = 1; p->b = 2; CHECK(g.b == 2);
}
void back(void) {
    struct two s = {1, 2}; NEVER(*(int *)((uintptr_t)&s.b) == 2);
    struct two *p = (struct two *)(uintptr_t)&s; CHECK(p->a == 1 && p->b == 2);
}
void member_wrong(void) {
    struct two s; NEVER(((uintptr_t)&s.b & 3) == 0);
    struct two *p = (struct two *)(uintptr_t)&s; p->a = 1; p->b = 2; CHECK(s.b == 1);
}
"""

# The same for arms and PHIs that are merged at a join. Their conditions are false for a reason that only the solver sees.
JOINS = """
#include <stdint.h>
struct two { int a, b; };
static struct two g;
#define X unsigned x = __VERIFIER_nondet_uint(); uintptr_t seen = 0
#define NEVER (x * 2u == 3u)
#define WHOLE(object) struct two *p = (struct two *)(uintptr_t)&object; p->a = 1; p->b = 2
void one_arm(void) { X; struct two s; if (NEVER) seen = (uintptr_t)&s.b; WHOLE(s); CHECK(s.b == 2 && seen == 0); }
void one_arm_constant(void) { X; if (NEVER) seen = (uintptr_t)&g.b; WHOLE(g); CHECK(g.b == 2 && seen == 0); }
void two_arms(void) { X; struct two s; if (NEVER) seen = (uintptr_t)&s.b; else seen = 1; WHOLE(s); CHECK(s.b == 2 && seen == 1); }
void truth_phi(void) { X; _Bool t = NEVER && ((uintptr_t)&g.b & 3) == 0; WHOLE(g); CHECK(g.b == 2 && !t); }
void many_arms(void) {
    X; struct two s; switch (x * 2u) { case 3: seen = (uintptr_t)&s.b; break; case 5: seen = 2; break; default: seen = 0; }
    WHOLE(s); CHECK(s.b == 2 && seen == 0);
}
void many_phi(void) { X; seen = x * 2u == 3u ? (uintptr_t)&g.b : x * 2u == 5u ? 1 : 0; WHOLE(g); CHECK(g.b == 2 && seen == 0); }
void trapping_arm(void) { X; struct two s; if (NEVER) { x = 7 / (int)x; seen = (uintptr_t)&s.b; } WHOLE(s); CHECK(s.b == 2 && seen == 0); }
void one_arm_wrong(void) { X; struct two s; if (NEVER) seen = (uintptr_t)&s.b; WHOLE(s); CHECK(s.b == 1); }
void reachable(void) { X; if (x == 3u) seen = (uintptr_t)&g.b; CHECK((seen != 0) == (x == 3u)); }
void reachable_wrong(void) { X; if (x == 3u) seen = (uintptr_t)&g.b; CHECK(seen == 0); }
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


# One iteration of this loop is longer than the share of the steps that a summary attempt may use.
LONG = """
#define R(x) x x x x x x x x
void body(void) {
    unsigned n = __VERIFIER_nondet_uint(), t = 0; __CPROVER_assume(n <= 1);
    for (unsigned i = 0; i < n; i++) { R(R(t = t * 3 + i;)) R(R(t = t * 3 + i;)) }
    CHECK(n <= 1);
}
"""


def tokens(*options, entry="tokens", code=0, **kwargs):
    return expect(TOKENS, entry, code, "-DN=4", "--unwind", "10", *options, **kwargs)


def check_induction():
    # Compare what the engine did rather than how long it took: that does not depend on the load of the machine.
    plain, budgeted = parallel([tokens, lambda: tokens("--induct")])
    assert budgeted.stat("steps") <= 3 * plain.stat("steps"), (plain, budgeted)
    assert budgeted.stat("queries") <= 3 * plain.stat("queries"), (plain, budgeted)
    assert plain.stat("inductionUnits") == 0 and budgeted.stat("inductionUnits") <= 8000000, (plain, budgeted)
    tokens("--induct", entry="tokens_wrong", code=10, contains="assertion")
    # An attempt also stops at a quarter of the step limit, in the middle of an iteration, and leaves the rest to unrolling.
    options = ("--induct", "--unwind", "4", "--max-steps")
    short, ample = parallel([lambda n=n: expect(LONG, "body", 0, *options, n) for n in ("1000", "250000")])
    assert short.stat("inductionFallbacks") == 1 and ample.stat("inductionFallbacks") == 0, (short, ample)
    # A tiny budget rejects every summary; unrolling then gives the same verdicts.
    tiny = {"TMC_INDUCT_RLIMIT": "1"}
    fallback = tokens("--induct", env=tiny)
    assert fallback.stat("inductionFallbacks") > 0 and fallback.stat("induction") == 0, fallback
    assert "(bounded, unwind=10)" in fallback.out, fallback
    tokens("--induct", entry="tokens_wrong", code=10, env=tiny, contains="assertion")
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
                                        "pointer", "pointer_wrong")}),
          lambda: expect_all(CASTS, {"member": 0, "constant": 0, "back": 0, "member_wrong": 10}),
          lambda: expect_all(JOINS, {name: 10 if name.endswith("wrong") else 0 for name in
                                     ("one_arm", "one_arm_constant", "two_arms", "truth_phi", "many_arms", "many_phi",
                                      "trapping_arm", "one_arm_wrong", "reachable", "reachable_wrong")})])
print(f"Short-circuit and induction budget checks passed {sum(len(w) for _, w in batches)}")
