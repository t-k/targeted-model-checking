"""Check LLVM bit, arithmetic, saturating, and floating-point rounding intrinsics plus volatile accesses against CBMC and raw IR."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#include <stdint.h>\n#include <stdbool.h>\n#define A(x) __CPROVER_assert((x), "intrinsics")\n'

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "intr.c"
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

rows = (root / "build/intrinsics.tsv").read_text().splitlines()[1:]
for row in rows:
    kind, width, outcome = row.split()
    w = int(width)
    u = f"uint{w}_t"
    s = f"int{w}_t"
    fail = outcome == "fail"
    if kind == "bswap":
        fn = f"__builtin_bswap{w}"
        if w == 16:
            expr = f"({fn}(x) == ({u})((x >> 8) | (x << 8)))"
        elif w == 32:
            expr = f"({fn}({fn}(x)) == x)"
        else:
            expr = f"({fn}({fn}(x)) == x)"
        if fail:
            expr = f"({fn}(x) == x)"
        src = f"void check({u} x) {{ A({expr}); }}"
        check(src, 10 if fail else 0)
    elif kind == "ctpop":
        fn = "__builtin_popcount" if w <= 32 else "__builtin_popcountll"
        bound = f"__CPROVER_assume(x == 0x55);" if not fail else "__CPROVER_assume(x == 0x55);"
        expect = "== 4" if not fail else "== 3"
        src = f"void check({u} x) {{ {bound} A({fn}(x) {expect}); }}"
        check(src, 10 if fail else 0)
    elif kind == "ctlz":
        fn = "__builtin_clz" if w <= 32 else "__builtin_clzll"
        expect = f"== ({w <= 32 and 31 or 63})" if not fail else "== 0"
        src = f"void check({u} x) {{ __CPROVER_assume(x == 1); A({fn}(x) {expect}); }}"
        check(src, 10 if fail else 0)
    elif kind == "cttz":
        fn = "__builtin_ctz" if w <= 32 else "__builtin_ctzll"
        expect = "== 3" if not fail else "== 2"
        src = f"void check({u} x) {{ __CPROVER_assume(x == 8); A({fn}(x) {expect}); }}"
        check(src, 10 if fail else 0)
    elif kind == "abs":
        if fail:
            src = f"void check({s} x) {{ __CPROVER_assume(x == -5); A((x < 0 ? -x : x) == 4); }}"
            check(src, 10)
        else:
            src = f"void check({s} x) {{ __CPROVER_assume(x > -100 && x < 100); {s} r = x < 0 ? -x : x; A(r >= 0); }}"
            check(src, 0)
    elif kind == "minmax":
        op = ">" if fail else ">="
        src = f"void check({u} a, {u} b) {{ {u} m = a > b ? a : b; A(m {op} a && m >= b); }}"
        check(src, 10 if fail else 0)
    elif kind == "sat":
        # Unsigned saturating addition check
        op = "==" if not fail else "!="
        src = f"void check({u} a, {u} b) {{ __CPROVER_assume(a == ({u})-1 && b == 1); {u} r = (a > ({u})-1 - b) ? ({u})-1 : ({u})(a + b); A(r {op} ({u})-1); }}"
        check(src, 10 if fail else 0)
    elif kind == "fpround":
        ty = "float" if w <= 32 else "double"
        fn = "__builtin_floorf" if w <= 32 else "__builtin_floor"
        expect = "== -2.0" if not fail else "== -1.0"
        src = f"void check(void) {{ {ty} x = -1.25; A({fn}(x) {expect}); }}"
        check(src, 10 if fail else 0, reference=False)
print("Intrinsics PICT cases passed", len(rows))

# Normal and out-of-bounds detection for volatile reads/writes.
check("void check(unsigned x) { volatile unsigned v = x; unsigned y = v; A(y == x); }")
check("void check(void) { volatile unsigned a[2] = {1, 2}; volatile unsigned *p = a; (void)p[2]; }", 10, "invalid read")

# Directly verify bitreverse, fshl, fshr, abs(INT_MIN poison), smax/smin/umax/umin, sadd.sat/uadd.sat/ssub.sat/usub.sat, and ceil/trunc/round/minnum/maxnum in raw LLVM IR.
def raw(ir, code, reason=""):
    llvm = Path(os.environ.get("LLVM_ROOT", "/opt/homebrew/opt/llvm@22"))
    with tempfile.TemporaryDirectory() as tmp:
        bc = Path(tmp) / "intr.bc"
        subprocess.run([llvm / "bin/llvm-as", "-o", bc], input=ir, text=True, check=True)
        p = subprocess.run([tmc.with_name("tmc-ir"), "8", "0", "check", bc],
                           cwd=tmp, text=True, capture_output=True, timeout=15)
        out = p.stdout + p.stderr
        assert p.returncode == code and reason in out, (ir, p.returncode, out)

raw("""
declare void @__CPROVER_assert(i1, ptr)
declare i8 @llvm.bitreverse.i8(i8)
declare i32 @llvm.fshl.i32(i32, i32, i32)
declare i32 @llvm.fshr.i32(i32, i32, i32)
declare i32 @llvm.abs.i32(i32, i1)
declare i32 @llvm.smax.i32(i32, i32)
declare i32 @llvm.smin.i32(i32, i32)
declare i32 @llvm.umax.i32(i32, i32)
declare i32 @llvm.umin.i32(i32, i32)
declare i8 @llvm.uadd.sat.i8(i8, i8)
declare i8 @llvm.usub.sat.i8(i8, i8)
declare i8 @llvm.sadd.sat.i8(i8, i8)
declare i8 @llvm.ssub.sat.i8(i8, i8)
declare double @llvm.ceil.f64(double)
declare double @llvm.trunc.f64(double)
declare double @llvm.round.f64(double)
declare double @llvm.minnum.f64(double, double)
declare double @llvm.maxnum.f64(double, double)
define void @check() {
  %br = call i8 @llvm.bitreverse.i8(i8 1)
  %ok1 = icmp eq i8 %br, -128
  %fl = call i32 @llvm.fshl.i32(i32 1, i32 2, i32 1)
  %ok2 = icmp eq i32 %fl, 2
  %fr = call i32 @llvm.fshr.i32(i32 1, i32 2, i32 1)
  %ok3 = icmp eq i32 %fr, -2147483647
  %ab = call i32 @llvm.abs.i32(i32 -9, i1 true)
  %ok4 = icmp eq i32 %ab, 9
  %smx = call i32 @llvm.smax.i32(i32 -1, i32 2)
  %smn = call i32 @llvm.smin.i32(i32 -1, i32 2)
  %umx = call i32 @llvm.umax.i32(i32 -1, i32 2)
  %umn = call i32 @llvm.umin.i32(i32 -1, i32 2)
  %ok5 = icmp eq i32 %smx, 2
  %ok6 = icmp eq i32 %smn, -1
  %ok7 = icmp eq i32 %umx, -1
  %ok8 = icmp eq i32 %umn, 2
  %ua = call i8 @llvm.uadd.sat.i8(i8 200, i8 100)
  %us = call i8 @llvm.usub.sat.i8(i8 10, i8 20)
  %sa = call i8 @llvm.sadd.sat.i8(i8 100, i8 100)
  %ss = call i8 @llvm.ssub.sat.i8(i8 -100, i8 100)
  %ok9 = icmp eq i8 %ua, -1
  %ok10 = icmp eq i8 %us, 0
  %ok11 = icmp eq i8 %sa, 127
  %ok12 = icmp eq i8 %ss, -128
  %ce = call double @llvm.ceil.f64(double 1.25)
  %tr = call double @llvm.trunc.f64(double -1.75)
  %rn = call double @llvm.round.f64(double 2.5)
  %mn = call double @llvm.minnum.f64(double 3.0, double -1.0)
  %mx = call double @llvm.maxnum.f64(double 3.0, double -1.0)
  %ok13 = fcmp oeq double %ce, 2.0
  %ok14 = fcmp oeq double %tr, -1.0
  %ok15 = fcmp oeq double %rn, 3.0
  %ok16 = fcmp oeq double %mn, -1.0
  %ok17 = fcmp oeq double %mx, 3.0
  %a1 = and i1 %ok1, %ok2
  %a2 = and i1 %a1, %ok3
  %a3 = and i1 %a2, %ok4
  %a4 = and i1 %a3, %ok5
  %a5 = and i1 %a4, %ok6
  %a6 = and i1 %a5, %ok7
  %a7 = and i1 %a6, %ok8
  %a8 = and i1 %a7, %ok9
  %a9 = and i1 %a8, %ok10
  %a10 = and i1 %a9, %ok11
  %a11 = and i1 %a10, %ok12
  %a12 = and i1 %a11, %ok13
  %a13 = and i1 %a12, %ok14
  %a14 = and i1 %a13, %ok15
  %a15 = and i1 %a14, %ok16
  %all = and i1 %a15, %ok17
  call void @__CPROVER_assert(i1 %all, ptr null)
  ret void
}""", 0)

raw("""
declare i32 @llvm.abs.i32(i32, i1)
define i32 @check() {
  %v = call i32 @llvm.abs.i32(i32 -2147483648, i1 true)
  ret i32 %v
}""", 10, "abs of INT_MIN")
raw("""
declare i32 @llvm.ctlz.i32(i32, i1)
define i32 @check() {
  %v = call i32 @llvm.ctlz.i32(i32 0, i1 true)
  ret i32 %v
}""", 10, "ctlz of zero")
raw("""
declare i64 @llvm.cttz.i64(i64, i1)
define i64 @check() {
  %v = call i64 @llvm.cttz.i64(i64 0, i1 true)
  ret i64 %v
}""", 10, "cttz of zero")
# Unused poison values PASS rather than failing immediately; minnum with signaling NaN returns NaN.
raw("""
declare i32 @llvm.ctlz.i32(i32, i1)
define void @check() {
  %v = call i32 @llvm.ctlz.i32(i32 0, i1 true)
  ret void
}""", 0)
raw("""
declare void @__CPROVER_assert(i1, ptr)
declare double @llvm.minnum.f64(double, double)
define void @check() {
  %snan = bitcast i64 9218868437227405313 to double
  %r = call double @llvm.minnum.f64(double %snan, double 1.0)
  %is_nan = fcmp uno double %r, %r
  call void @__CPROVER_assert(i1 %is_nan, ptr null)
  ret void
}""", 0)
print("Raw IR bit, saturating, minmax and FP rounding intrinsics passed")
