"""構造体の値渡し(byval)・値返し(sret)とexact除算・シフトをCBMCおよび生IRで照合する。"""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#define A(x) __CPROVER_assert((x), "byval")\n'

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "byval.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--unwind", "10", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output
        if reference:
            r = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "10",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=tmp, text=True, capture_output=True, timeout=30)
            assert r.returncode == code, (source, r.returncode, r.stdout[-800:], r.stderr)
        return output

rows = (root / "build/byval.tsv").read_text().splitlines()[1:]
for row in rows:
    mode, size, outcome = row.split()
    n = int(size) // 8
    struct_def = f"struct S {{ unsigned long a[{n}]; }};\n"
    if mode == "sret":
        src = struct_def + f"""
struct S make(unsigned long v) {{
    struct S s;
    for (unsigned i = 0; i < {n}; ++i) s.a[i] = v + i;
    return s;
}}
void check(unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct S s = make(v);
    {"A(s.a[0] == v + 1);" if outcome == "fail" else
     f"volatile unsigned long x = s.a[{n}]; (void)x;" if outcome == "oob" else
     f"A(s.a[0] == v && s.a[{n - 1}] == v + {n - 1});"}
}}"""
    elif mode == "byval":
        src = struct_def + f"""
unsigned long take(struct S s) {{
    s.a[0] = 999;
    return s.a[{n - 1}];
}}
void check(unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct S s;
    for (unsigned i = 0; i < {n}; ++i) s.a[i] = v + i;
    unsigned long r = take(s);
    {"A(s.a[0] == 999);" if outcome == "fail" else
     f"unsigned long *p = s.a; (void)p[{n}];" if outcome == "oob" else
     f"A(r == v + {n - 1} && s.a[0] == v);"}
}}"""
    else:
        src = struct_def + f"""
struct S bump(struct S s) {{
    s.a[0] += 1;
    s.a[{n - 1}] += 2;
    return s;
}}
void check(unsigned long v) {{
    __CPROVER_assume(v < 100);
    struct S a;
    for (unsigned i = 0; i < {n}; ++i) a.a[i] = v + i;
    struct S b = bump(a);
    {"A(b.a[0] == a.a[0]);" if outcome == "fail" else
     f"unsigned long *p = b.a; p[{n}] = 1;" if outcome == "oob" else
     f"A(a.a[0] == v && b.a[0] == v + 1 && b.a[{n - 1}] == v + {n + 1});"}
}}"""
    check(src, 0 if outcome == "pass" else 10, reference=(outcome != "oob" or mode != "sret"))
print("Struct byval/sret PICT cases passed", len(rows))

# ポインタメンバを含む構造体の値渡し・値返し（ポインタ由来を保持）と関数ポインタ経由のsret。
check("""
struct Box { unsigned *p; unsigned long pad[3]; };
struct Box wrap(unsigned *p) { struct Box b = {p, {1, 2, 3}}; return b; }
unsigned read_box(struct Box b) { b.pad[0] = 9; return *b.p; }
void check(unsigned x) {
    struct Box (*fn)(unsigned *) = wrap;
    struct Box b = fn(&x);
    A(read_box(b) == x && b.pad[0] == 1);
}""")

# 記号ストライドのVLA行ポインタ差（sdiv exact）。
check("""
void check(unsigned n) {
    __CPROVER_assume(n > 0 && n < 5);
    int a[2][3][n];
    int (*p)[n] = a[1];
    int (*end)[n] = p + 3;
    A(end - p == 3);
}""", reference=False)
print("Struct pointer provenance, indirect sret and symbolic VLA pointer difference passed")

# 生LLVM IRでbyval独立コピー・ダングリング・無効読み取り・属性不一致・exact演算を検査する。
def raw(ir, code, reason=""):
    llvm = Path(os.environ.get("LLVM_ROOT", "/opt/homebrew/opt/llvm@22"))
    with tempfile.TemporaryDirectory() as tmp:
        bc = Path(tmp) / "test.bc"
        subprocess.run([llvm / "bin/llvm-as", "-o", bc], input=ir, text=True, check=True)
        p = subprocess.run([tmc.with_name("tmc-ir"), "8", "0", "check", bc],
                           cwd=tmp, text=True, capture_output=True, timeout=15)
        out = p.stdout + p.stderr
        assert p.returncode == code and reason in out, (ir, p.returncode, out)

raw("""
%S = type { [4 x i64] }
define i64 @mutate(ptr byval(%S) align 8 %s) {
  store i64 77, ptr %s, align 8
  %v = load i64, ptr %s, align 8
  ret i64 %v
}
declare void @__CPROVER_assert(i1, ptr)
define void @check() {
  %a = alloca %S, align 8
  store i64 11, ptr %a, align 8
  %r = call i64 @mutate(ptr byval(%S) align 8 %a)
  %orig = load i64, ptr %a, align 8
  %ok1 = icmp eq i64 %r, 77
  %ok2 = icmp eq i64 %orig, 11
  %ok = and i1 %ok1, %ok2
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 0)

# byvalローカルコピーのポインタが復帰後に読まれると失効を検出する。
raw("""
%S = type { [4 x i64] }
define ptr @escape(ptr byval(%S) align 8 %s) {
  ret ptr %s
}
define void @check() {
  %a = alloca %S, align 8
  store i64 5, ptr %a, align 8
  %p = call ptr @escape(ptr byval(%S) align 8 %a)
  %v = load i64, ptr %p, align 8
  ret void
}""", 10, "invalid read")

# byval引数に親領域不足またはアラインメント違反のポインタを渡すとinvalid byval read。
raw("""
%S = type { [4 x i64] }
define void @take(ptr byval(%S) align 8 %s) {
  ret void
}
define void @check() {
  %small = alloca i64, align 8
  call void @take(ptr byval(%S) align 8 %small)
  ret void
}""", 10, "invalid byval read")
raw("""
%S = type { [1 x i64] }
define void @take(ptr byval(%S) align 8 %s) {
  ret void
}
define void @check() {
  %buf = alloca [16 x i8], align 8
  %unaligned = getelementptr i8, ptr %buf, i64 1
  call void @take(ptr byval(%S) align 8 %unaligned)
  ret void
}""", 10, "invalid byval read")

# 呼び出し元と呼び出し先でbyval属性が不一致ならUNKNOWN。
raw("""
%S = type { [4 x i64] }
define void @take(ptr byval(%S) align 8 %s) {
  ret void
}
define void @check() {
  %a = alloca %S, align 8
  call void @take(ptr %a)
  ret void
}""", 124, "incompatible argument layout")

# exact演算（sdiv/udiv/lshr/ashr）の正常・不正確。
raw("""
declare void @__CPROVER_assert(i1, ptr)
define void @check() {
  %a = udiv exact i32 12, 3
  %b = lshr exact i32 12, 2
  %c = ashr exact i32 -12, 2
  %ok1 = icmp eq i32 %a, 4
  %ok2 = icmp eq i32 %b, 3
  %ok3 = icmp eq i32 %c, -3
  %ok12 = and i1 %ok1, %ok2
  %ok = and i1 %ok12, %ok3
  call void @__CPROVER_assert(i1 %ok, ptr null)
  ret void
}""", 0)
raw("define i32 @check() { %v = udiv exact i32 13, 3\n ret i32 %v }", 10, "inexact exact division")
raw("define i32 @check() { %v = lshr exact i32 13, 2\n ret i32 %v }", 10, "inexact exact shift")
raw("define i32 @check() { %v = ashr exact i32 -13, 2\n ret i32 %v }", 10, "inexact exact shift")
print("Raw IR byval, sret and exact division/shift checks passed")
