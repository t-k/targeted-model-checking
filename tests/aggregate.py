"""Check aggregate pass-by-value, return-by-value, and extractvalue/insertvalue for small structs and arrays against CBMC and raw IR."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#define A(x) __CPROVER_assert((x), "aggregate")\n'

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "agg.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output
        if reference:
            r = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "8",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=tmp, text=True, capture_output=True, timeout=30)
            assert r.returncode == code, (source, r.returncode, r.stdout[-800:], r.stderr)
        return output

rows = (root / "build/aggregate.tsv").read_text().splitlines()[1:]
for row in rows:
    shape, op, outcome = row.split()
    if shape == "pair":
        head = "struct P { unsigned long a, b; };\n"
        if op == "return":
            src = head + f"""
struct P make(unsigned long v) {{ struct P p = {{v, v + 3}}; return p; }}
void check(unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct P p = make(v);
    {"A(p.b == v + 2);" if outcome == "fail" else
     "unsigned long *q = &p.a; (void)q[2];" if outcome == "oob" else
     "A(p.a == v && p.b == v + 3);"}
}}"""
        elif op == "pass":
            src = head + f"""
unsigned long sum(struct P p) {{ p.a += 10; return p.a + p.b; }}
void check(unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct P p = {{v, v + 1}};
    unsigned long s = sum(p);
    {"A(p.a == v + 10);" if outcome == "fail" else
     "unsigned long *q = &p.b; (void)q[1];" if outcome == "oob" else
     "A(s == 2 * v + 11 && p.a == v);"}
}}"""
        else:
            src = head + f"""
struct P pick(unsigned c, unsigned long v) {{
    struct P x = {{v, 1}}, y = {{v + 2, 3}};
    return c ? x : y;
}}
void check(unsigned c, unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct P p = pick(c, v);
    {"A(p.b == 1);" if outcome == "fail" else
     "unsigned long *q = &p.a; (void)q[2];" if outcome == "oob" else
     "A(c ? (p.a == v && p.b == 1) : (p.a == v + 2 && p.b == 3));"}
}}"""
    elif shape == "nested":
        head = "struct Inner { unsigned x; unsigned y; }; struct Outer { struct Inner in; unsigned z; };\n"
        if op == "return":
            src = head + f"""
struct Outer make(unsigned v) {{ struct Outer o = {{{{v, v + 1}}, v + 2}}; return o; }}
void check(unsigned v) {{
    __CPROVER_assume(v < 100);
    struct Outer o = make(v);
    {"A(o.z == v);" if outcome == "fail" else
     "unsigned *q = &o.in.x; (void)q[1];" if outcome == "oob" else
     "A(o.in.x == v && o.in.y == v + 1 && o.z == v + 2);"}
}}"""
        elif op == "pass":
            src = head + f"""
unsigned get(struct Outer o) {{ o.in.x = 0; return o.in.y + o.z; }}
void check(unsigned v) {{
    __CPROVER_assume(v < 100);
    struct Outer o = {{{{v, v + 1}}, v + 2}};
    unsigned r = get(o);
    {"A(r == 2 * v);" if outcome == "fail" else
     "unsigned *q = &o.z; (void)q[1];" if outcome == "oob" else
     "A(r == 2 * v + 3 && o.in.x == v);"}
}}"""
        else:
            src = head + f"""
struct Outer step(unsigned c, unsigned v) {{
    struct Outer o = {{{{v, v + 1}}, v + 2}};
    if (c) o.z += 5;
    return o;
}}
void check(unsigned c, unsigned v) {{
    __CPROVER_assume(v < 100);
    struct Outer o = step(c, v);
    {"A(o.z == v + 2);" if outcome == "fail" else
     "unsigned *q = &o.in.y; (void)q[1];" if outcome == "oob" else
     "A(o.z == (c ? v + 7 : v + 2));"}
}}"""
    else:
        head = "struct Ref { unsigned *p; unsigned n; };\n"
        if op == "return":
            src = head + f"""
struct Ref make(unsigned *p, unsigned n) {{ struct Ref r = {{p, n}}; return r; }}
void check(unsigned v) {{
    unsigned buf[2] = {{v, v + 1}};
    struct Ref r = make(buf, 2);
    {"A(r.p[0] == v + 1);" if outcome == "fail" else
     "A(r.p[2] == 0);" if outcome == "oob" else
     "A(r.p[0] == v && r.p[1] == v + 1 && r.n == 2);"}
}}"""
        elif op == "pass":
            src = head + f"""
unsigned read_ref(struct Ref r) {{ return r.p[r.n - 1]; }}
void check(unsigned v) {{
    unsigned buf[2] = {{v, v + 5}};
    struct Ref r = {{buf, 2}};
    {"A(read_ref(r) == v);" if outcome == "fail" else
     "r.n = 3; (void)read_ref(r);" if outcome == "oob" else
     "A(read_ref(r) == v + 5);"}
}}"""
        else:
            src = head + f"""
struct Ref choose(unsigned c, unsigned *a, unsigned *b) {{
    struct Ref r = {{c ? a : b, 2}};
    return r;
}}
void check(unsigned c, unsigned v) {{
    unsigned a[2] = {{v, 1}}, b[2] = {{v + 1, 2}};
    struct Ref r = choose(c, a, b);
    {"A(r.p[1] == 1);" if outcome == "fail" else
     "A(r.p[2] == 0);" if outcome == "oob" else
     "A(r.p[1] == (c ? 1u : 2u));"}
}}"""
    # oob on struct member pointer (&p.a)[2] is caught by TMC's subobject bounds even where CBMC allows cross-member access
    check(src, 0 if outcome == "pass" else 10, reference=(outcome != "oob" or shape == "ptr_field"))
print("Aggregate PICT cases passed", len(rows))

# Verify insertvalue, extractvalue, nested aggregates, poison bases, and constant aggregates in raw LLVM IR.
def raw(ir, code, reason=""):
    llvm = Path(os.environ.get("LLVM_ROOT", "/opt/homebrew/opt/llvm@22"))
    with tempfile.TemporaryDirectory() as tmp:
        bc = Path(tmp) / "agg.bc"
        subprocess.run([llvm / "bin/llvm-as", "-o", bc], input=ir, text=True, check=True)
        p = subprocess.run([tmc.with_name("tmc-ir"), "8", "0", "check", bc],
                           cwd=tmp, text=True, capture_output=True, timeout=15)
        out = p.stdout + p.stderr
        assert p.returncode == code and reason in out, (ir, p.returncode, out)

raw("""
declare void @__CPROVER_assert(i1, ptr)
define void @check() {
  %a0 = insertvalue { i32, [2 x i16] } poison, i32 42, 0
  %a1 = insertvalue { i32, [2 x i16] } %a0, i16 7, 1, 0
  %a2 = insertvalue { i32, [2 x i16] } %a1, i16 9, 1, 1
  %x = extractvalue { i32, [2 x i16] } %a2, 0
  %y = extractvalue { i32, [2 x i16] } %a2, 1, 0
  %z = extractvalue { i32, [2 x i16] } %a2, 1, 1
  %ok1 = icmp eq i32 %x, 42
  %ok2 = icmp eq i16 %y, 7
  %ok3 = icmp eq i16 %z, 9
  %ok12 = and i1 %ok1, %ok2
  %ok = and i1 %ok12, %ok3
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 0)

# Reading an uninitialized (poison) field produces a counterexample and does not falsely pass even on self-comparison.
raw("""
declare void @__CPROVER_assert(i1, ptr)
define void @check() {
  %a0 = insertvalue { i32, i32 } poison, i32 42, 0
  %u = extractvalue { i32, i32 } %a0, 1
  %ok = icmp eq i32 %u, 0
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 10, "assertion")
raw("""
declare void @__CPROVER_assert(i1, ptr)
define void @check() {
  %a0 = insertvalue { i32, i32 } poison, i32 42, 0
  %u = extractvalue { i32, i32 } %a0, 1
  %ok = icmp eq i32 %u, %u
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 10, "assertion")
# Pointer provenance in [1 x i64] must be preserved across both arms of a branch-join phi.
raw("""
declare void @__CPROVER_assert(i1, ptr)
define void @check(i1 %c) {
entry:
  %x = alloca i32, align 4
  %y = alloca i32, align 4
  store i32 8, ptr %x, align 4
  store i32 7, ptr %y, align 4
  %px = alloca ptr, align 8
  %py = alloca ptr, align 8
  store ptr %x, ptr %px, align 8
  store ptr %y, ptr %py, align 8
  br i1 %c, label %t, label %f
t:
  %ax = load [1 x i64], ptr %px, align 8
  br label %m
f:
  %ay = load [1 x i64], ptr %py, align 8
  br label %m
m:
  %ap = phi [1 x i64] [ %ax, %t ], [ %ay, %f ]
  %slot = alloca ptr, align 8
  store [1 x i64] %ap, ptr %slot, align 8
  %p = load ptr, ptr %slot, align 8
  %v = load i32, ptr %p, align 4
  %ok = icmp eq i32 %v, 7
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 10, "assertion")
# Loading an empty struct or zero-length array must return UNKNOWN without crashing.
raw("define void @check() { %p = alloca i8\n %v = load {}, ptr %p\n ret void }", 124, "empty struct value")
raw("define void @check() { %p = alloca i8\n %v = load [0 x i64], ptr %p\n ret void }", 124, "aggregate array length")
print("Raw IR insertvalue/extractvalue checks passed")
# Entry function directly receiving a small struct by value (compared against CBMC).
check("""
struct Pair { unsigned a, b; };
void check(struct Pair p) {
    __CPROVER_assume(p.a < 100 && p.b < 100);
    A(p.a + p.b < 200);
}""")
check("""
struct Pair { unsigned a, b; };
void check(struct Pair p) {
    __CPROVER_assume(p.a < 100 && p.b < 100);
    A(p.a + p.b < 150);
}""", 10)
print("Entry aggregate argument checks passed")
