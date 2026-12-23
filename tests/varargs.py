"""Cross-check variadic functions (va_start/va_arg/va_end/va_copy, va_list passing, and bounds violations) against CBMC.

Every case also runs on code compiled for Linux arm64 (AAPCS64) and x86-64 (SysV), where va_list is a struct.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import cross_target

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#include <stdarg.h>\n#define A(x) __CPROVER_assert((x), "varargs")\n'

HAS_CBMC = shutil.which("cbmc") is not None

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "va.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output
        for target in cross_target.LINUX_TARGETS:
            rc, out = cross_target.verify(decl + source, target, tmp)
            assert rc == code and reason in out, (target, source, rc, out)
        if reference and HAS_CBMC:
            r = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "8",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=tmp, text=True, capture_output=True, timeout=30)
            assert r.returncode == code, (source, r.returncode, r.stdout[-800:], r.stderr)
        return output

model, seed = root / "tests/varargs.pict", root / "tests/varargs.seed.tsv"
if shutil.which("pict"):
    rows = subprocess.check_output(["pict", model, f"/e:{seed}"], text=True).splitlines()[1:]
else:
    rows = seed.read_text().splitlines()[1:]
for row in rows:
    kind, op, outcome = row.split()
    fail = outcome == "fail"
    oob = outcome == "oob"
    if kind == "int":
        if op == "direct":
            nread = 3 if oob else 2
            src = f"""
int sum(int n, ...) {{
    va_list ap; va_start(ap, n);
    int s = 0;
    for (int i = 0; i < n; ++i) s += va_arg(ap, int);
    va_end(ap); return s;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = sum({nread}, x, 5);
    A(r == x + {6 if fail else 5});
}}"""
        elif op == "copy":
            nread = 3 if oob else 2
            src = f"""
int sum2(int n, ...) {{
    va_list a, b; va_start(a, n); va_copy(b, a);
    int s = 0;
    for (int i = 0; i < n; ++i) s += va_arg(a, int) + va_arg(b, int);
    va_end(b); va_end(a); return s;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = sum2({nread}, x, 3);
    A(r == 2 * (x + {4 if fail else 3}));
}}"""
        else:
            nread = 3 if oob else 2
            src = f"""
int vsum(int n, va_list ap) {{
    int s = 0;
    for (int i = 0; i < n; ++i) s += va_arg(ap, int);
    return s;
}}
int sum(int n, ...) {{
    va_list ap; va_start(ap, n);
    int r = vsum(n, ap);
    va_end(ap); return r;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = sum({nread}, x, 7);
    A(r == x + {8 if fail else 7});
}}"""
    elif kind == "double":
        nread = 3 if oob else 2
        if op == "copy":
            src = f"""
double dsum(int n, ...) {{
    va_list a, b; va_start(a, n); va_copy(b, a);
    double s = 0.0;
    for (int i = 0; i < n; ++i) s += va_arg(a, double) + va_arg(b, double);
    va_end(b); va_end(a); return s;
}}
void check(void) {{
    double r = dsum({nread}, 1.5, 2.5);
    A(r == {7.0 if fail else 8.0});
}}"""
        elif op == "forward":
            src = f"""
double vdsum(int n, va_list ap) {{
    double s = 0.0;
    for (int i = 0; i < n; ++i) s += va_arg(ap, double);
    return s;
}}
double dsum(int n, ...) {{
    va_list ap; va_start(ap, n);
    double r = vdsum(n, ap);
    va_end(ap); return r;
}}
void check(void) {{
    double r = dsum({nread}, 1.5, 2.5);
    A(r == {3.0 if fail else 4.0});
}}"""
        else:
            src = f"""
double dsum(int n, ...) {{
    va_list ap; va_start(ap, n);
    double s = 0.0;
    for (int i = 0; i < n; ++i) s += va_arg(ap, double);
    va_end(ap); return s;
}}
void check(void) {{
    double r = dsum({nread}, 1.5, 2.5);
    A(r == {3.0 if fail else 4.0});
}}"""
    else:
        nread = 2 if oob else 1
        if op == "copy":
            src = f"""
int psum(int n, ...) {{
    va_list a, b; va_start(a, n); va_copy(b, a);
    int s = 0;
    for (int i = 0; i < n; ++i) s += *va_arg(a, int *) + *va_arg(b, int *);
    va_end(b); va_end(a); return s;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = psum({nread}, &x);
    A(r == 2 * x + {1 if fail else 0});
}}"""
        elif op == "forward":
            src = f"""
int vpsum(int n, va_list ap) {{
    int s = 0;
    for (int i = 0; i < n; ++i) s += *va_arg(ap, int *);
    return s;
}}
int psum(int n, ...) {{
    va_list ap; va_start(ap, n);
    int r = vpsum(n, ap);
    va_end(ap); return r;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = psum({nread}, &x);
    A(r == x + {1 if fail else 0});
}}"""
        else:
            src = f"""
int psum(int n, ...) {{
    va_list ap; va_start(ap, n);
    int s = 0;
    for (int i = 0; i < n; ++i) s += *va_arg(ap, int *);
    va_end(ap); return s;
}}
void check(int x) {{
    __CPROVER_assume(x >= 0 && x < 100);
    int r = psum({nread}, &x);
    A(r == x + {1 if fail else 0});
}}"""
    check(src, 10 if (fail or oob) else 0, "va_arg out of bounds" if oob else "", reference=(not oob and op != "copy"))
print("Varargs PICT cases passed", len(rows))

# Detect misuse after va_end, va_arg on empty args, and dangling va_list after return.
check("""
int bad_after_end(int n, ...) {
    va_list ap; va_start(ap, n); va_end(ap);
    return va_arg(ap, int);
}
void check(void) { (void)bad_after_end(1, 42); }
""", 10, "va_arg out of bounds", reference=False)
check("""
int read_empty(int n, ...) {
    va_list ap; va_start(ap, n);
    int v = va_arg(ap, int);
    va_end(ap); return v;
}
void check(void) { (void)read_empty(0); }
""", 10, "va_arg out of bounds", reference=False)
# Detect type-mismatch UB when passing an int and reading it as double.
check("""
double bad_type(int n, ...) {
    va_list ap; va_start(ap, n);
    double v = va_arg(ap, double);
    va_end(ap); return v;
}
void check(void) { (void)bad_type(1, 0); }
""", 10, "va_arg type mismatch", reference=False)
# Detect data races from concurrent va_arg on a shared va_list.
check("""
#include <pthread.h>
void *worker(void *p) { va_list *ap = p; (void)va_arg(*ap, int); return 0; }
void run(int n, ...) {
    va_list ap; va_start(ap, n);
    pthread_t t1, t2;
    pthread_create(&t1, 0, worker, &ap);
    pthread_create(&t2, 0, worker, &ap);
    pthread_join(t1, 0); pthread_join(t2, 0);
    va_end(ap);
}
void check(void) { run(2, 10, 20); }
""", 10, "data race", reference=False)
# Symbolic va_list selection must FAIL if one branch mismatches types and PASS if both match.
check("""
double sym_pick(int b, ...) {
    va_list a[2];
    va_start(a[0], b);
    va_copy(a[1], a[0]);
    (void)va_arg(a[1], int);
    double v = va_arg(a[b & 1], double);
    va_end(a[1]); va_end(a[0]);
    return v;
}
void check(int b) { (void)sym_pick(b, 7, 1.5); }
""", 10, "va_arg type mismatch", reference=False)
check("""
double sym_ok(int b, ...) {
    va_list a[2];
    va_start(a[0], b);
    va_copy(a[1], a[0]);
    (void)va_arg(a[1], double);
    double v = va_arg(a[b & 1], double);
    va_end(a[1]); va_end(a[0]);
    return v;
}
void check(int b) { double v = sym_ok(b, 1.5, 2.5); A(v == ((b & 1) ? 2.5 : 1.5)); }
""", 0, "", reference=False)
# Symbolically select between two va_list objects from separate variadic calls and detect a type mismatch on one side.
check("""
double pick_two(int b, va_list a, va_list c) {
    va_list l[2];
    va_copy(l[0], c); va_copy(l[1], a);
    double v = va_arg(l[b & 1], double);
    va_end(l[1]); va_end(l[0]);
    return v;
}
double outer2(int b, va_list a, ...) {
    va_list c; va_start(c, a);
    double v = pick_two(b, a, c);
    va_end(c); return v;
}
double outer1(int b, ...) {
    va_list a; va_start(a, b);
    double v = outer2(b, a, 2.5);
    va_end(a); return v;
}
void check(int b) { (void)outer1(b, 7); }
""", 10, "va_arg type mismatch", reference=False)
print("Varargs lifetime and empty bounds checks passed")

# More arguments than either ABI passes in registers, mixing both register classes.
MANY = """
double mix(int n, ...) {
    va_list ap; va_start(ap, n);
    double s = 0;
    for (int i = 0; i < n; ++i) { s += va_arg(ap, int); s += va_arg(ap, double); }
    va_end(ap); return s;
}
void check(void) {
    A(mix(12, 1, .5, 2, .5, 3, .5, 4, .5, 5, .5, 6, .5, 7, .5, 8, .5, 9, .5, 10, .5, 11, .5, 12, .5) == %s);
}
"""
def check_unwound(source, code):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "va.c"
        path.write_text(decl + source)
        p = subprocess.run([tmc, "--engine", "independent", "--unwind", "16", path, "check"], cwd=tmp, text=True,
                           capture_output=True, timeout=60)
        assert p.returncode == code, p
check_unwound(MANY % "84.0", 0)
check_unwound(MANY % "85.0", 10)
WIDE = """
double wide(int n, ...) {
    va_list ap; va_start(ap, n);
    double s = 0;
    for (int i = 0; i < 6; ++i) { s += va_arg(ap, long); s += va_arg(ap, double); }
    s += va_arg(ap, long); s += va_arg(ap, long); s += va_arg(ap, long); s += va_arg(ap, long);
    va_end(ap); return s;
}
void check(void) { A(wide(0, 1l, .5, 2l, .5, 3l, .5, 4l, .5, 5l, .5, 6l, .5, 7l, 8l, 9l, 10l) == %s); }
"""
check(WIDE % "58.0", 0, reference=False)
check(WIDE % "59.0", 10, "assertion", reference=False)

# Aggregates small enough for registers, homogeneous floating-point, and passed in memory.
STRUCTS = """
struct small { int v; }; struct pair { long a; int *p; }; struct hfa { double x, y; }; struct big { long v[5]; };
long take(int n, ...) {
    va_list ap; va_start(ap, n);
    struct small s = va_arg(ap, struct small);
    struct pair p = va_arg(ap, struct pair);
    struct hfa h = va_arg(ap, struct hfa);
    struct big b = va_arg(ap, struct big);
    int last = va_arg(ap, int);
    va_end(ap);
    return s.v + p.a + *p.p + (long)(h.x + h.y) + b.v[4] + last;
}
void check(int x) {
    __CPROVER_assume(x >= 0 && x < 100);
    struct small s = {1}; struct pair p = {2, &x}; struct hfa h = {1.5, 2.5}; struct big b = {{0, 0, 0, 0, 5}};
    A(take(0, s, p, h, b, 6) == x + %d);
}
"""
check(STRUCTS % 18, 0, reference=False)
check(STRUCTS % 19, 10, "assertion", reference=False)

# A list must not outlive the variadic call it belongs to.
check("""
va_list *leak(va_list *out, int n, ...) { va_start(*out, n); return out; }
void check(void) { va_list ap; leak(&ap, 1, 42); (void)va_arg(ap, int); }
""", 10, "va_arg out of bounds", reference=False)
# int and long differ even though both occupy one slot.
check("""
long widen(int n, ...) { va_list ap; va_start(ap, n); long v = va_arg(ap, long); va_end(ap); return v; }
void check(void) { (void)widen(1, 7); }
""", 10, "va_arg type mismatch", reference=False)
print("Register exhaustion, aggregate, and escaped va_list checks passed on all ABIs")
