"""Cross-check variadic functions (va_start/va_arg/va_end/va_copy, va_list passing, and bounds violations) against CBMC.

Every case also runs on code compiled for Linux arm64 (AAPCS64) and x86-64 (SysV), where va_list is a struct.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import cross_target

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#include <stdarg.h>\n#define A(x) __CPROVER_assert((x), "varargs")\n'

HAS_CBMC = shutil.which("cbmc") is not None

def verify(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "va.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=60)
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

# Every case is independent; settle() reports the failures among those started so far.
pool, started = ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4)), []

def check(*args, **kwargs):
    started.append(pool.submit(verify, *args, **kwargs))

def settle():
    failures = [str(error) for case in started if (error := case.exception())]
    assert not failures, "\n\n".join(failures)
    count = len(started)
    started.clear()
    return count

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
settle()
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
    va_list a0, a1;
    va_start(a0, b);
    va_copy(a1, a0);
    (void)va_arg(a1, double);
    va_list *p = (b & 1) ? &a1 : &a0;
    double v = va_arg(*p, double);
    va_end(a1); va_end(a0);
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
settle()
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
def verify_unwound(source, code):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "va.c"
        path.write_text(decl + source)
        p = subprocess.run([tmc, "--engine", "independent", "--unwind", "16", path, "check"], cwd=tmp, text=True,
                           capture_output=True, timeout=60)
        assert p.returncode == code, p
started += [pool.submit(verify_unwound, MANY % total, code) for total, code in (("84.0", 0), ("85.0", 10))]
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
settle()
print("Register exhaustion, aggregate, and escaped va_list checks passed on all ABIs")

# va_arg must ask for the type that was passed, whichever way the ABI splits either of them. The argument `call` is read
# as `read`, once using the value and once discarding it; `rest` more bytes of arguments keep every read in bounds.
TYPES = """
struct small { int v; }; struct one { long v; }; struct real { double v; }; struct pair { long a, b; };
struct tri { int a, b, c; }; struct mixed { long a; int b; }; struct three { long v[3]; }; struct big { long v[5]; };
struct hfa { double x, y; }; struct half { double x; long n; }; struct odd { char c[3]; };
struct outer { struct pair p; long more; };
int x; struct small s; struct one o; struct real r; struct pair p; struct tri t; struct mixed m; struct three h;
struct big b; struct hfa f; struct half d; struct odd c; struct outer u; _Complex double z;
"""
ALL = {"int": "x", "long": "1L", "double": "1.5", "int *": "&x", "struct small": "s", "struct one": "o",
       "struct real": "r", "struct pair": "p", "struct tri": "t", "struct mixed": "m", "struct three": "h",
       "struct big": "b", "struct hfa": "f", "struct half": "d", "struct odd": "c", "_Complex double": "z"}

def mismatch(read, call, use=True, rest=", 1L, 2L, 3L, 4L, 5L"):
    body = f"{read} got = va_arg(ap, {read}); (void)&got;" if use else f"(void)va_arg(ap, {read});"
    return TYPES + f"""
void take(int n, ...) {{ va_list ap; va_start(ap, n); {body} va_end(ap); }}
void check(void) {{ take(0, {call}{rest}); }}"""

# Several scalars, a scalar and the neighbour it would swallow, and an aggregate taken apart or resized.
WRONG = [("struct three", "1L, 2L, 3L"), ("struct pair", "1L, 2L"), ("struct hfa", "1.5, 2.5"), ("struct one", "1L"),
         ("struct small", "x"), ("struct real", "1.5"), ("struct big", "&b"), ("struct big", "1L"),
         ("struct pair", "o, o"), ("struct pair", "1L, o"), ("struct pair", "h"), ("struct three", "p"),
         ("struct three", "p, 1L"), ("struct big", "h"), ("struct three", "b"), ("struct tri", "p"), ("struct pair", "t"),
         ("struct small", "o"), ("struct one", "s"), ("struct odd", "s"), ("struct pair", "f"), ("struct hfa", "p"),
         ("struct real", "o"), ("struct one", "r"), ("struct hfa", "d"), ("long", "p"), ("long", "o"), ("int", "s"),
         ("double", "f"), ("double", "r"), ("long", "h"), ("int *", "b"), ("int *", "o"), ("_Complex double", "f"),
         ("_Complex double", "1.5, 2.5"), ("struct hfa", "z"), ("struct pair", "u"), ("long", "u")]
for read, call in WRONG:
    check(mismatch(read, call), 10, "va_arg type mismatch", reference=False)
# Nothing is copied from a discarded result; what the list skipped still counts.
for read, call in [("struct three", "1L, 2L, 3L"), ("struct pair", "1L, 2L"), ("struct one", "1L"), ("struct small", "x"),
                   ("struct pair", "h"), ("struct three", "p"), ("long", "p"), ("int", "s")]:
    check(mismatch(read, call, use=False), 10, "va_arg type mismatch", reference=False)
# An aggregate that no argument is left for is out of bounds rather than of the wrong type.
# Only the ABIs that pass 24 bytes by value notice this for struct three; the others find a scalar in place of a pointer.
check(mismatch("struct pair", "1L", rest=""), 10, "va_arg out of bounds", reference=False)
for call in ("1L", "p"):
    check(mismatch("struct three", call, rest=""), 10, "va_arg ", reference=False)
# Matching types stay accepted, wherever the argument comes from and whatever follows it.
for ty, value in ALL.items():
    for use in (True, False):
        check(mismatch(ty, value, use), 0, reference=False)
check(TYPES + """
long take(int n, ...) {
    va_list ap; va_start(ap, n);
    struct tri t = va_arg(ap, struct tri); struct pair p = va_arg(ap, struct pair); struct mixed m = va_arg(ap, struct mixed);
    struct small s = va_arg(ap, struct small); struct odd c = va_arg(ap, struct odd); int i = va_arg(ap, int);
    struct half d = va_arg(ap, struct half); struct three h = va_arg(ap, struct three); void *q = va_arg(ap, void *);
    va_end(ap);
    return t.c + p.b + m.b + s.v + c.c[2] + i + d.n + h.v[2] + (q == &x);
}
struct pair make(long n) { return (struct pair){n, n}; }
void check(int k) {
    __CPROVER_assume(k >= 0 && k < 2);
    struct outer w[2] = {{{1, 2}, 3}, {{4, 2}, 6}};
    struct mixed copy = {1, 3};
    struct { struct tri inner; int last; } nested = {{1, 1, 1}, 9};
    A(take(0, nested.inner, w[k].p, copy, (struct small){4}, (struct odd){{5, 5, 5}}, 6, (struct half){0.5, 7},
           (struct three){{8, 8, 8}}, &x) == 1 + 2 + 3 + 4 + 5 + 6 + 7 + 8 + 1);
    A(take(0, nested.inner, make(2), copy, (struct small){4}, (struct odd){{5, 5, 5}}, 6, (struct half){0.5, 7},
           (struct three){{8, 8, 8}}, &x) == 37);
}""", 0, reference=False)
print("Aggregate va_arg type checks passed on all ABIs", settle())

# Compile for all three ABIs whatever the host is; `wanted` holds one exit code for each of them.
ABIS = (cross_target.DARWIN_TARGET, *cross_target.LINUX_TARGETS)

def verify_abis(source, wanted, reason="", rewrite=None):
    for target, code in zip(ABIS, wanted):
        with tempfile.TemporaryDirectory() as tmp:
            rc, out = cross_target.verify(decl + source, target, tmp, rewrite=rewrite)
        assert rc == code and (code != 10 or reason in out), (target, source, code, rc, out)

def check_abis(*args, **kwargs):
    started.append(pool.submit(verify_abis, *args, **kwargs))

# Passing and reading the same type is never a mismatch, however the ABI treats padding, unnamed bit-fields, unions, and
# arrays, and wherever the argument comes from. The int that follows must stay in place.
SAME = {
    "aligned_float": "struct __attribute__((aligned(8))) aligned_float { float a; };",
    "aligned_int": "struct __attribute__((aligned(8))) aligned_int { int a; };",
    "float_tail": "struct float_tail { float a; int :32; };",
    "int_tail": "struct int_tail { int a; int :32; };",
    "shorts": "struct shorts { short a, b; };",
    "char_long": "struct char_long { char a; long b; };",
    "nested": "struct tail { int a; int :32; }; struct nested { struct tail t; long k[3]; };",
    "longs2": "struct longs2 { long x[2]; };",
    "doubles2": "struct doubles2 { double x[2]; };",
    "longs3": "struct longs3 { long x[3]; };",
    "doubles3": "struct doubles3 { double x[3]; };",
    "overlay": "struct overlay { union { long a; double d; } u; };",
    "tagged": "struct tagged { int tag; union { long l; double d; } u; long rest[2]; };",
    # Vectors of floats are not supported on x86-64.
    "aligned_floats": "struct __attribute__((aligned(8))) aligned_floats { float a, b, c; };",
    # SysV passes only the part that has named members, but the callee skips all of it.
    "double_tail": "struct double_tail { double a; int :32; };",
    "long_tail": "struct long_tail { long a; long :64; };",
    "head": "struct head { long :64; double a; };",
}
UNKNOWN_ON_X86 = ("aligned_floats", "double_tail", "long_tail", "head")
SOURCES = {"local": "s", "global": "g", "member": "w.m", "call": "make()", "pointer": "*p"}
for tag, definition in SAME.items():
    calls = [f"A(take(1, {value}, 5) == 5);" for value in SOURCES.values()]
    # An UNKNOWN ends the entry, so give every source an entry of its own where one is expected.
    for body in (calls if tag in UNKNOWN_ON_X86 else [" ".join(calls)]):
        check_abis(f"""{definition} typedef struct {tag} T; T g;
T make(void) {{ return g; }}
int take(int n, ...) {{ va_list ap; va_start(ap, n); T s = va_arg(ap, T); int last = va_arg(ap, int); va_end(ap); (void)&s; return last; }}
void run(T *p) {{ T s = *p; struct {{ T m; long more[4]; }} w; w.m = s; {body} }}
void check(void) {{ T t; __builtin_memset(&t, 0, sizeof t); run(&t); }}""", (0, 0, 124 if tag in UNKNOWN_ON_X86 else 0))
        # The argument may also be the last one.
        check_abis(f"""{definition} typedef struct {tag} T; T g;
int take(int n, ...) {{ va_list ap; va_start(ap, n); T s = va_arg(ap, T); va_end(ap); (void)&s; return n; }}
void check(void) {{ A(take(1, g) == 1); }}""", (0, 0, 124 if tag in UNKNOWN_ON_X86 else 0))

# Structs of one size but with other members differ. A destination of unknown type may hide the difference, which must
# then be UNKNOWN; members that the copy lists one by one still settle it.
MEMBERS = """
struct longs { long x[3]; }; struct doubles { double x[3]; }; struct bytes { char x[24]; };
struct fields { long a, b, c; }; struct mix { long a; double b; long c; }; struct pointers { long a; int *b; long c; };
struct one { long v; }; struct longs2 { long x[2]; }; struct doubles2 { double x[2]; };
"""
def reads(read, passed, value="g", into="local"):
    use = f"struct {read} s = va_arg(ap, struct {read}); (void)&s;" if into == "local" else f"struct {read} s; fill(&s, &ap);"
    return MEMBERS + f"""
struct {passed} g; struct {passed} make(void) {{ return g; }}
void fill(struct {read} *out, va_list *ap) {{ *out = va_arg(*ap, struct {read}); }}
void take(int n, ...) {{ va_list ap; va_start(ap, n); {use} va_end(ap); }}
void check(void) {{ take(1, {value}, 1L, 2L); }}"""

for value in ("g", "make()"):
    for read, passed in [("doubles", "longs"), ("longs", "doubles"), ("doubles", "bytes"), ("fields", "mix"), ("mix", "fields"),
                         ("pointers", "fields"), ("doubles2", "longs2"), ("longs2", "doubles2")]:
        check_abis(reads(read, passed, value), (10, 10, 10), "va_arg type mismatch")
    for ty in ("longs", "doubles", "bytes", "fields", "mix", "pointers", "longs2", "doubles2"):
        check_abis(reads(ty, ty, value), (0, 0, 0))
for read, passed in [("fields", "mix"), ("mix", "fields"), ("pointers", "fields")]:
    check_abis(reads(read, passed, into="pointer"), (10, 10, 10), "va_arg type mismatch")
for ty in ("fields", "mix", "pointers"):
    check_abis(reads(ty, ty, into="pointer"), (0, 0, 0))
check_abis(reads("bytes", "longs", into="pointer"), (124, 124, 124))
# A member of a union has the address of the others, so its type says nothing about the destination.
check_abis(MEMBERS + """
struct longs g; union either { struct doubles d; struct longs l; };
void take(int n, ...) { va_list ap; va_start(ap, n); union either u; u.l = va_arg(ap, struct longs); (void)&u; va_end(ap); }
void check(void) { take(1, g); }""", (124, 124, 124))
check_abis(reads("longs", "longs", into="pointer"), (124, 124, 124))
# The result of a call that fits one register is still a struct.
check_abis("""struct one { long v; }; struct one g; struct one make_one(void) { return g; }
long take(int n, ...) { va_list ap; va_start(ap, n); long v = va_arg(ap, long); va_end(ap); return v; }
void check(void) { (void)take(1, make_one()); }""", (10, 10, 10), "va_arg type mismatch")

# Other producers of LLVM IR set neither `noundef` nor !tbaa. An argument without marks must not be taken for a struct,
# nor may a struct returned in a register be taken for a scalar.
def unmarked(ir):
    return re.sub(r", !tbaa(\.struct)? !\d+", "", ir).replace(" noundef", "")

def unmarked_argument(ir):
    """Remove the marks of variadic arguments only."""
    ir = re.sub(r"(call [^\n]*@take\(i32 noundef[^,]*,)([^\n]*)", lambda m: m[1] + m[2].replace(" noundef", ""), ir)
    return re.sub(r", !tbaa !\d+", "", ir)

def direct_result(ir):
    """Pass the register that a call returned a struct in without storing it first."""
    ir, count = re.subn(r"%0 = load i64, ptr %coerce\.dive1[^\n]*\n", "", ir)
    assert count == 1, ir
    return ir.replace("@take(i32 noundef 1, i64 %0", "@take(i32 noundef 1, i64 %call")

for rewrite in (unmarked, unmarked_argument):
    for ty in ("int", "long", "double", "int *"):
        for value in ("x", "g", "*p"):
            check_abis(f"""typedef {ty} T; T g;
void take(int n, ...) {{ va_list ap; va_start(ap, n); T v = va_arg(ap, T); (void)&v; va_end(ap); }}
void run(T *p) {{ T x = *p; take(1, {value}); }}
void check(void) {{ T t = 0; run(&t); }}""", (124, 124, 124), rewrite=rewrite)
    # The declaration shows that this is no struct, but not that the read is right.
    check_abis("""struct one { long v; };
void take(int n, ...) { va_list ap; va_start(ap, n); struct one v = va_arg(ap, struct one); (void)&v; va_end(ap); }
void check(void) { long x = 1; take(1, x); }""", (124, 124, 124), rewrite=rewrite)
    # Whatever the marks say, a constant is a scalar, and the wrong register class or width is a mismatch.
    check_abis("""void take(int n, ...) { va_list ap; va_start(ap, n); int v = va_arg(ap, int); (void)&v; va_end(ap); }
void check(void) { take(1, 7); }""", (0, 0, 0), rewrite=rewrite)
    for read, passed in (("double", "long"), ("int", "long"), ("long", "double")):
        check_abis(f"""void take(int n, ...) {{ va_list ap; va_start(ap, n); {read} v = va_arg(ap, {read}); (void)&v; va_end(ap); }}
void check(void) {{ {passed} x = 1; take(1, x); }}""", (10, 10, 10), "va_arg type mismatch", rewrite=rewrite)
    # Formatting functions read the same arguments.
    for value, code in (("*p", 124), ("7L", 0)):
        check_abis(f"""int vsnprintf(char *, unsigned long, const char *, va_list);
void take(int n, ...) {{ char out[8]; va_list ap; va_start(ap, n); vsnprintf(out, 8, "%ld", ap); va_end(ap); A(out[0] == '7'); }}
void run(long *p) {{ take(1, {value}); }}
void check(void) {{ long x = 7; run(&x); }}""", (code,) * 3, rewrite=rewrite)
check_abis("""struct one { long v; }; struct one g; struct one make_one(void) { return g; }
void take(int n, ...) { va_list ap; va_start(ap, n); long v = va_arg(ap, long); (void)&v; va_end(ap); }
void check(void) { take(1, make_one()); }""", (124, 124, 124), rewrite=direct_result)
print("Padding, member, and unmarked argument checks passed on all ABIs", settle())
