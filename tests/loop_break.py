"""Ways out of a loop in the middle of a branch: one path per iteration goes on, and no way out is lost or invented."""
import os
from pathlib import Path
import random
import subprocess
import tempfile

from tmc_run import expect, expect_all, parallel

SCAN = """
unsigned char __VERIFIER_nondet_uchar(void);
#define INPUT unsigned char b[N]; for (int k = 0; k < N; k++) b[k] = __VERIFIER_nondet_uchar(); unsigned i = 0, n = 0;
void escape(void) { INPUT while (i < N) { if (b[i] == '\\\\') { if (i + 1 >= N) break; i += 2; } else i++; } CHECK(i <= N); }
void counted(void) { INPUT while (i < N) { if (b[i] == '\\\\') { if (n >= N) break; n++; i++; } else i++; } CHECK(i <= N && n <= i); }
void scoped(void) { INPUT while (i < N) { unsigned char c = b[i]; if (c == '\\\\') { if (i + 1 >= N) break; i += 2; } else i++; } CHECK(i <= N); }
void nested(void) { INPUT while (i < N) { unsigned char c = b[i]; if (c == '\\\\') { unsigned char d = c; if (i + 1 >= N) { n = d; break; } i += 2; } else i++; }
    CHECK(i <= N && (n == 0 || (n == '\\\\' && i == N - 1))); }
int quoted(const unsigned char *b, unsigned *at) {
    unsigned i = 0;
    while (i < N) { if (b[i] == '\\\\') { if (i + 1 >= N) return 0; i += 2; } else { if (b[i] == '"') { *at = i; return 1; } i++; } }
    return 0;
}
void returned(void) { INPUT (void)i; if (quoted(b, &n)) CHECK(n < N && b[n] == '"'); }
/* The check comes one element too late. */
void escape_past(void) { INPUT while (i < N) { if (b[i] == '\\\\') { if (i + 1 > N) break; i++; n += b[i]; i++; } else i++; } CHECK(i <= N + 1); }
void escape_wrong(void) { INPUT while (i < N) { if (b[i] == '\\\\') { if (i + 1 >= N) break; i += 2; } else i++; } CHECK(i == N); }
void counted_wrong(void) { INPUT while (i < N) { if (b[i] == '\\\\') { if (n >= N - 1) break; n++; i++; } else i++; } CHECK(i == N); }
void scoped_past(void) { INPUT while (i < N) { unsigned char c = b[i]; if (c == '\\\\') { if (i + 1 > N) break; i++; n += b[i]; i++; } else i++; } CHECK(i <= N + 1); }
void scoped_wrong(void) { INPUT while (i < N) { unsigned char c = b[i]; if (c == '\\\\') { if (i + 1 >= N) break; i += 2; } else i++; } CHECK(i == N); }
void nested_wrong(void) { INPUT while (i < N) { unsigned char c = b[i]; if (c == '\\\\') { unsigned char d = c; if (i + 1 >= N) { n = d; break; } i += 2; } else i++; }
    CHECK(n == 0); }
void returned_wrong(void) { INPUT (void)i; if (quoted(b, &n)) CHECK(n != N - 1); }
/* The way out is always or never taken, and what follows it would be undefined. */
void always(void) { INPUT unsigned char *p = 0; while (i < N) { if (b[i] == 7) { if (i < N) break; n = *p; } else i++; } CHECK(n == 0); }
void never(void) { INPUT while (i < N) { if (b[i] == 7) { if (i >= N) break; n++; } i++; } CHECK(i == N && n <= N); }
void never_wrong(void) { INPUT while (i < N) { if (b[i] == 7) { if (i >= N) break; n++; } i++; } CHECK(n < N); }
/* An assumption behind the way out restricts only the paths that stay. */
void assumed(void) { INPUT while (i < N) { if (b[i] == 7) { if (i == 2 || i == N - 1) break; __CPROVER_assume(b[i + 1] == 9); i++; } else i++; } CHECK(i == 2 || i >= N - 1); }
void assumed_wrong(void) { INPUT while (i < N) { if (b[i] == 7) { if (i == 2) break; __CPROVER_assume(0); } else i++; } CHECK(i != 2); }
/* Addresses that are cast to integers in the arm. */
void cast(void) { INPUT unsigned long a = 0; while (i < N) { if (b[i] == 7) { if (i + 1 >= N) break; a = (unsigned long)&b[i]; i += 2; } else i++; } CHECK(!a || a >= (unsigned long)b); }
void cast_wrong(void) { INPUT unsigned long a = 0; while (i < N) { if (b[i] == 7) { if (i + 1 >= N) break; a = (unsigned long)&b[i]; i += 2; } else i++; } CHECK(!a); }
"""
GOOD = ["escape", "counted", "scoped", "nested", "returned", "always", "never", "assumed", "cast"]
BAD = ["escape_past", "escape_wrong", "counted_wrong", "scoped_past", "scoped_wrong", "nested_wrong", "returned_wrong",
       "never_wrong", "assumed_wrong", "cast_wrong"]


def linear(name):
    """Each further element costs the same number of steps, for two arms per iteration as for one path."""
    steps = [expect(SCAN, name, 0, f"-DN={n}", "--unwind", str(n + 2)).stat("steps") for n in (4, 6, 8, 10)]
    growth = [after - before for before, after in zip(steps, steps[1:])]
    assert max(growth) <= min(growth) * 1.2 and steps[-1] < 1000, (name, steps)


def body(rng, depth, breaks):
    """A random loop body over the bytes b[0..2], the counter i, and the result r."""
    condition = rng.choice(["b[i] == {0}", "b[i] < {0}", "(b[i] ^ r) & 1", "r % 3 == {0} % 3", "i == {0} % 3", "b[(i + 1) % 3] == {0}"])
    condition = condition.format(rng.randrange(4))
    step = rng.choice(["r += b[i] + {0};", "r ^= {0};", "r = r * 3 + {0};", "i += r & 1;", "r += i;"]).format(rng.randrange(1, 6))
    if depth == 0:
        return step
    kind = rng.choice(["break", "scoped", "else", "return", "continue", "plain"] if breaks else ["else", "plain"])
    first, second = body(rng, depth - 1, breaks), body(rng, depth - 1, breaks)
    return {"break": f"{step} if ({condition}) {{ {first} break; }} {second}",
            "scoped": f"{{ unsigned char c = b[i]; if ({condition}) {{ r += c; break; }} {second} r ^= c; }}",
            "else": f"if ({condition}) {{ {first} }} else {{ {second} }}",
            "return": f"{step} if ({condition}) return r + 100; {second}",
            "continue": f"if ({condition}) {{ {first} i++; continue; }} {second}",
            "plain": f"{step} {second}"}[kind]


def random_loops(count):
    rng = random.Random(20261224)
    return "".join(f"unsigned loop{n}(const unsigned char *b) {{ unsigned r = 0; for (unsigned i = 0; i < 3; i++) "
                   f"{{ if (b[i] & 1) {{ {body(rng, 2, True)} if (i >= 3) break; r++; }} else {{ {body(rng, 1, True)} }} if (i >= 3) break; }} return r; }}\n"
                   for n in range(count))


def reachable(loops, count):
    """Run every loop on all inputs and collect the results."""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        table = ", ".join(f"loop{n}" for n in range(count))
        (work / "t.c").write_text(f"#include <stdio.h>\n{loops}unsigned (*all[])(const unsigned char *) = {{{table}}};\n" + """
int main(void) {
    for (unsigned n = 0; n < sizeof all / sizeof *all; n++)
        for (unsigned v = 0; v < 64; v++) { unsigned char b[3] = {v & 3, v >> 2 & 3, v >> 4}; printf("%u %u\\n", n, all[n](b)); }
}""")
        subprocess.run([os.environ.get("CC", "cc"), "-w", "-o", "t", "t.c"], cwd=work, check=True, timeout=60)
        lines = subprocess.run([work / "t"], text=True, capture_output=True, check=True, timeout=20).stdout.split("\n")
    found = [set() for _ in range(count)]
    for line in filter(None, lines):
        n, value = map(int, line.split())
        found[n].add(value)
    return found


def random_checks(count):
    """Exactly the results that some input produces are reachable."""
    loops = random_loops(count)
    source, wanted = loops, {}
    for n, values in enumerate(reachable(loops, count)):
        given = f"unsigned char b[3]; for (int k = 0; k < 3; k++) {{ b[k] = __VERIFIER_nondet_uchar(); __CPROVER_assume(b[k] < 4); }} unsigned r = loop{n}(b);"
        source += f"void only{n}(void) {{ {given} CHECK({' || '.join(f'r == {v}u' for v in sorted(values))}); }}\n"
        wanted[f"only{n}"] = 0
        for v in sorted(values)[:2] + sorted(values)[-1:]:
            source += f"void never{n}_{v}(void) {{ {given} CHECK(r != {v}u); }}\n" if f"never{n}_{v}" not in wanted else ""
            wanted[f"never{n}_{v}"] = 10
    names = list(wanted)
    parts = [{name: wanted[name] for name in names[at::4]} for at in range(4)]
    parallel([lambda part=part: expect_all(source, part, "--unwind", "5") for part in parts])
    return len(wanted)


jobs = [lambda name=name: linear(name) for name in ("escape", "counted", "scoped")]
jobs += [lambda: expect_all(SCAN, {**dict.fromkeys(GOOD, 0), **dict.fromkeys(BAD, 10)}, "-DN=5", "--unwind", "8")]
parallel(jobs)
print(f"Loop exits inside branches passed {len(GOOD)} + {len(BAD)} + {random_checks(12)}")
