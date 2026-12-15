"""Regression and PICT tests for quantifier signedness/precedence, bcmp, and verdict qualifiers."""
import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
TMC = str(ROOT / "tmc")


def run_tmc(code, engine="independent", entry="check", extra_args=(), workdir=None):
    def _exec(d):
        p = pathlib.Path(d) / "test.c"
        p.write_text(code)
        cmd = [TMC, "--engine", engine, *extra_args, str(p), entry]
        return subprocess.run(cmd, cwd=d, capture_output=True, text=True)

    if workdir is not None:
        return _exec(workdir)
    with tempfile.TemporaryDirectory() as d:
        return _exec(d)


def expect(res, code, needle, label):
    assert res.returncode == code, (
        f"[{label}] expected rc={code}, got {res.returncode}\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )
    assert needle in res.stdout, (
        f"[{label}] expected {needle!r} in stdout\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
    )


# 1. P1: Quantifier signed/unsigned conversion.
QUANT_SIGN_FAIL = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; (-1 <= i && i < 1) && i == 0 }, "unsigned_neg_lo");
}
"""
for eng in ("independent", "auto"):
    expect(run_tmc(QUANT_SIGN_FAIL, engine=eng), 10, "FAIL check", f"quant_sign_fail/{eng}")

QUANT_SIGN_PASS = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; (-1 <= i && i < 1) && i == 0 }, "unsigned_neg_lo_empty");
}
"""
for eng in ("independent", "auto"):
    expect(run_tmc(QUANT_SIGN_PASS, engine=eng), 0, "PASS check (bounded, unwind=8)", f"quant_sign_pass/{eng}")

# `unsigned char i` promotes to `int` in C, so `-1 <= i` IS true for `i == 0`.
QUANT_UCHAR_PROMO = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned char i; (-1 <= i && i < 1) && i == 0 }, "uchar_promo");
}
"""
expect(run_tmc(QUANT_UCHAR_PROMO, engine="independent"), 0, "PASS check (bounded, unwind=8)", "quant_uchar_promo")

# `unsigned i` with `long long` negative lower bound: common type is `long long` (signed).
QUANT_UINT_LL_LO = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; (-1LL <= i && i < 1LL) && i == 0 }, "uint_ll_lo");
}
"""
expect(run_tmc(QUANT_UINT_LL_LO, engine="independent"), 0, "PASS check (bounded, unwind=8)", "quant_uint_ll_lo")

# `unsigned i` with negative `int` upper bound: `-1` converts to `UINT_MAX`.
QUANT_UINT_NEG_HI = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; (0u <= i && i < -1) && i == 0 }, "uint_neg_hi");
}
"""
expect(run_tmc(QUANT_UINT_NEG_HI, engine="independent"), 0, "PASS check (bounded, unwind=8)", "quant_uint_neg_hi")

# Signed variable mixed with unsigned bound where negative values can satisfy `0u <= i`: UNKNOWN.
QUANT_SIGNED_MIXED = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { int i; (0u <= i && i < 2) && i == -1 }, "signed_mixed");
}
"""
expect(run_tmc(QUANT_SIGNED_MIXED, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_signed_mixed")

# Floating-point bound must not truncate to 0 and falsely PASS.
QUANT_FLOAT_BOUND = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < 0.5 && i == 0 }, "float_bound");
}
"""
expect(run_tmc(QUANT_FLOAT_BOUND, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_float_bound")


# 2. P1: Quantifier operator precedence and unsupported forms.
QUANT_PREC_UNSIGNED = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < 2 && i == 9 || i == 3 }, "prec_unsigned");
}
"""
expect(run_tmc(QUANT_PREC_UNSIGNED, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_prec_unsigned")

QUANT_PREC_INT = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { int i; 0 <= i && i < 2 && i == 9 || i == 3 }, "prec_int");
}
"""
expect(run_tmc(QUANT_PREC_INT, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_prec_int")

QUANT_PREC_UNBOUNDED = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { int i; i < 2 && i == 9 || i == 3 }, "prec_unbounded");
}
"""
expect(run_tmc(QUANT_PREC_UNBOUNDED, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_prec_unbounded")

QUANT_PREC_REL_EQ = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; (i < 2 == 0) && i == 5 }, "prec_rel_eq");
}
"""
expect(run_tmc(QUANT_PREC_REL_EQ, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_prec_rel_eq")

# Comment before binary `&` must not misparse `(i < 7 /* gap */ & 2)` as `i < (7 & 2)`.
QUANT_PREC_COMMENT_AMP = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; (i < 7 /* gap */ & 2) && i == 0 }, "comment_amp");
}
"""
expect(run_tmc(QUANT_PREC_COMMENT_AMP, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_comment_amp")

# Non-pure bound after short-circuited clause must not hoist division-by-zero.
QUANT_SHORT_CIRCUIT = """
void __CPROVER_assert(_Bool, const char *);
void check(unsigned d) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; 0 && i < 1u / d && i == 0 }, "short_circuit");
}
"""
expect(run_tmc(QUANT_SHORT_CIRCUIT, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_short_circuit")

# Nested unsupported quantifier must return UNKNOWN (exit 124), not Clang syntax error (exit 2).
QUANT_NESTED_UNSUPPORTED = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; i < 1 && __CPROVER_exists { unsigned j; j == 0 } }, "nested");
}
"""
expect(run_tmc(QUANT_NESTED_UNSUPPORTED, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_nested")

QUANT_SELF_BOUND = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < i + 1 && i == 0 }, "self_bound");
}
"""
expect(run_tmc(QUANT_SELF_BOUND, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_self_bound")

# Macro expanding to the bound variable must not silently capture an outer variable and PASS.
QUANT_MACRO_BOUND = """
#define LIM (i + 1u)
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    unsigned i = 0u;
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < LIM && i == 1u }, "macro_bound");
}
"""
expect(run_tmc(QUANT_MACRO_BOUND, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_macro_bound")

# Transitive macro alias and operator-containing macro must also return UNKNOWN, never false PASS.
QUANT_MACRO_TRANSITIVE = """
#define INNER (i + 1u)
#define LIM INNER
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    unsigned i = 0u;
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < LIM && i == 1u }, "macro_transitive");
}
"""
expect(run_tmc(QUANT_MACRO_TRANSITIVE, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_macro_transitive")

QUANT_MACRO_OR = """
#define LIM 1u || 1u
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < LIM && i == 3u }, "macro_or");
}
"""
expect(run_tmc(QUANT_MACRO_OR, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_macro_or")

# Bound appearing after a non-bound predicate must not reorder past potential UB in the predicate.
QUANT_BOUND_AFTER_REST = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(!__CPROVER_exists { unsigned i; (1u / (i - 1u) != 0u) && i < 1u }, "bound_after_rest");
}
"""
expect(run_tmc(QUANT_BOUND_AFTER_REST, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_bound_after_rest")

# Short-circuit after extracted lower/upper bound must not hoist division-by-zero.
QUANT_SHORT_CIRCUIT_AFTER_LO = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(unsigned d) {
    __CPROVER_assume(d == 0u);
    __CPROVER_assert(!__CPROVER_exists { unsigned char i; 256 <= i && i < 1u / d }, "sc_after_lo");
}
"""
expect(run_tmc(QUANT_SHORT_CIRCUIT_AFTER_LO, engine="independent"), 124, "UNKNOWN check (unsupported quantifier)", "quant_sc_after_lo")

QUANT_SHORT_CIRCUIT_AFTER_HI = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(unsigned d) {
    __CPROVER_assume(d == 0u);
    __CPROVER_assert(!__CPROVER_exists { unsigned i; i < 0u && 1u / d <= i }, "sc_after_hi");
}
"""
expect(run_tmc(QUANT_SHORT_CIRCUIT_AFTER_HI, engine="independent"), 0, "PASS check (bounded, unwind=8)", "quant_sc_after_hi")

# Nested forall with `==>` inside exists must not let outer quantifier steal inner `==>`.
QUANT_NESTED_FORALL = """
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    __CPROVER_assert(__CPROVER_exists { unsigned i; i < 1u && __CPROVER_forall { unsigned j; j < 1u ==> j == 0u } }, "nested_forall");
}
"""
expect(run_tmc(QUANT_NESTED_FORALL, engine="independent"), 0, "PASS check (bounded, unwind=8)", "quant_nested_forall")


# 3. P1: bcmp return value (0 vs any non-zero int, not forced odd).
BCMP_ODD_FAIL = """
#include <strings.h>
void __CPROVER_assert(_Bool, const char *);
void check(void) {
    int r = bcmp("c", "a", 1);
    __CPROVER_assert((r & 1) != 0, "bcmp_not_always_odd");
}
"""
for eng in ("independent", "auto"):
    expect(run_tmc(BCMP_ODD_FAIL, engine=eng), 10, "FAIL check", f"bcmp_odd_fail/{eng}")

BCMP_NONZERO_PASS = """
#include <strings.h>
void __CPROVER_assert(_Bool, const char *);
void check(unsigned char x, unsigned char y, unsigned n) {
    unsigned char a[4] = {x, 1, 2, 3};
    unsigned char b[4] = {x, 1, y, 3};
    __CPROVER_assume(n <= 2u);
    __CPROVER_assert(bcmp(a, b, 0) == 0, "bcmp_len0");
    __CPROVER_assert(bcmp(a, b, n) == 0, "bcmp_eq_prefix");
    if (y != 2)
        __CPROVER_assert(bcmp(a, b, 4) != 0, "bcmp_diff");
}
"""
for eng in ("independent", "auto"):
    expect(run_tmc(BCMP_NONZERO_PASS, engine=eng), 0, "PASS check (bounded, unwind=8)", f"bcmp_nonzero_pass/{eng}")


# 4. Verdict distinction: inductive vs bounded vs vacuous (cold + cached).
INDUCT_NATIVE_CODE = """
void check(unsigned n) {
    unsigned i = 0u;
    unsigned s = 0u;
    for (unsigned k = 0u; k < n; ++k) {
        s += 1u;
        i += 1u;
    }
    __CPROVER_assert(s == n && i == n, "induct");
}
"""

BOUNDED_CODE = """
void check(unsigned x) {
    __CPROVER_assume(x < 4u);
    __CPROVER_assert(x < 10u, "bounded");
}
"""

VACUOUS_IR_CODE = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    __CPROVER_assume(x > 0 && x < 0);
    __CPROVER_assert(0, "unreachable");
}
"""

VACUOUS_NATIVE_CODE = """
void check(unsigned x) {
    __CPROVER_assume(x > 5u);
    __CPROVER_assume(x < 2u);
    __CPROVER_assert(0u == 1u, "unreachable");
}
"""

# Reachable assertion followed by trailing assume(0) must NOT be marked vacuous (both IR and native).
REACHABLE_THEN_ASSUME0_NATIVE = """
void check(unsigned x) {
    __CPROVER_assume(x < 4u);
    __CPROVER_assert(x < 10u, "reachable");
    __CPROVER_assume(0u);
}
"""
for eng in ("native", "independent", "auto"):
    expect(run_tmc(REACHABLE_THEN_ASSUME0_NATIVE, engine=eng),
           0, "PASS check (bounded, unwind=8)", f"reachable_then_assume0/{eng}")

REACHABLE_THEN_ASSUME0_IR = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    __CPROVER_assume(x >= 0 && x < 4);
    __CPROVER_assert(x < 10, "reachable");
    __CPROVER_assume(0);
}
"""
expect(run_tmc(REACHABLE_THEN_ASSUME0_IR, engine="independent"),
       0, "PASS check (bounded, unwind=8)", "reachable_then_assume0_ir")

# Unreachable branch assertion followed by assume(0) MUST still be marked vacuous (cold + hit).
UNREACHABLE_BRANCH_ASSUME0_IR = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    __CPROVER_assume(x < 4);
    if (x >= 4)
        __CPROVER_assert(0, "dead_branch");
    __CPROVER_assume(0);
}
"""
with tempfile.TemporaryDirectory() as d:
    expect(run_tmc(UNREACHABLE_BRANCH_ASSUME0_IR, engine="independent", workdir=d),
           0, "PASS check (vacuous)", "unreachable_branch_assume0_ir_cold")
    expect(run_tmc(UNREACHABLE_BRANCH_ASSUME0_IR, engine="independent", workdir=d),
           0, "HIT check (vacuous)", "unreachable_branch_assume0_ir_hit")

# Zero-trip loop in native with --induct did not perform inductive proof, so it reports bounded.
ZERO_TRIP_NATIVE = """
void check(unsigned x) {
    for (unsigned i = 0u; i < 0u; ++i) {
        x += 1u;
    }
    __CPROVER_assert(x == x, "zero_trip");
}
"""
expect(run_tmc(ZERO_TRIP_NATIVE, engine="native", extra_args=("--induct",)),
       0, "PASS check (bounded, unwind=8)", "zero_trip_native_induct")

# Assumption-forced zero-trip loop in native with --induct must also report bounded (cold + hit).
ASSUMED_ZERO_TRIP_NATIVE = """
void check(unsigned n, unsigned x) {
    __CPROVER_assume(n == 0u);
    for (unsigned i = 0u; i < n; ++i) {
        x += 1u;
    }
    __CPROVER_assert(x == x, "assumed_zero_trip");
}
"""
with tempfile.TemporaryDirectory() as d:
    expect(run_tmc(ASSUMED_ZERO_TRIP_NATIVE, engine="native", extra_args=("--induct",), workdir=d),
           0, "PASS check (bounded, unwind=8)", "assumed_zero_trip_native_cold")
    expect(run_tmc(ASSUMED_ZERO_TRIP_NATIVE, engine="native", extra_args=("--induct",), workdir=d),
           0, "HIT check (bounded, unwind=8)", "assumed_zero_trip_native_hit")

# LLVM IR induction (examples/ir_loop.c), cold + cached.
with tempfile.TemporaryDirectory() as d:
    ir_loop_code = (ROOT / "examples" / "ir_loop.c").read_text()
    expect(run_tmc(ir_loop_code, engine="independent", extra_args=("--induct",), workdir=d),
           0, "PASS check (inductive)", "verdict_ir_induct_cold")
    expect(run_tmc(ir_loop_code, engine="independent", extra_args=("--induct",), workdir=d),
           0, "HIT check (inductive)", "verdict_ir_induct_hit")

# Custom unwind reflected in bounded qualifier, cold + cached.
for eng in ("independent", "auto", "native"):
    with tempfile.TemporaryDirectory() as d:
        expect(run_tmc(BOUNDED_CODE, engine=eng, extra_args=("--unwind", "12"), workdir=d),
               0, "PASS check (bounded, unwind=12)", f"verdict_bounded_cold/{eng}")
        expect(run_tmc(BOUNDED_CODE, engine=eng, extra_args=("--unwind", "12"), workdir=d),
               0, "HIT check (bounded, unwind=12)", f"verdict_bounded_hit/{eng}")

# Slice cache hit (editing an unrelated function in a second file) preserves qualifier.
with tempfile.TemporaryDirectory() as d:
    helper = pathlib.Path(d) / "helper.c"
    main_c = pathlib.Path(d) / "main.c"
    helper.write_text("int unused_fn(int a) { return a + 1; }\n")
    main_c.write_text(VACUOUS_IR_CODE)
    r1 = subprocess.run([TMC, "--engine", "independent", "--unit", str(helper), str(main_c), "check"],
                        cwd=d, capture_output=True, text=True)
    expect(r1, 0, "PASS check (vacuous)", "slice_vacuous_cold")
    helper.write_text("int unused_fn(int a) { return a + 42; }\n")
    r2 = subprocess.run([TMC, "--engine", "independent", "--unit", str(helper), str(main_c), "check"],
                        cwd=d, capture_output=True, text=True)
    expect(r2, 0, "HIT check (vacuous)", "slice_vacuous_hit")

# Tampering only the qualifier line in .ir / .slice / .native cache must reject the cache entry.
with tempfile.TemporaryDirectory() as d:
    expect(run_tmc(BOUNDED_CODE, engine="native", workdir=d), 0, "PASS check (bounded, unwind=8)", "tamper_native_cold")
    for f in (pathlib.Path(d) / ".tmc").glob("*.native"):
        lines = f.read_text().splitlines()
        f.write_text(lines[0] + "\ninductive\n")
    expect(run_tmc(BOUNDED_CODE, engine="native", workdir=d), 0, "PASS check (bounded, unwind=8)", "tamper_native_reverify")

with tempfile.TemporaryDirectory() as d:
    expect(run_tmc(VACUOUS_IR_CODE, engine="independent", workdir=d), 0, "PASS check (vacuous)", "tamper_ir_cold")
    for f in (pathlib.Path(d) / ".tmc").glob("*.ir"):
        lines = f.read_text().splitlines()
        f.write_text(lines[0] + "\ninductive\n")
    for f in (pathlib.Path(d) / ".tmc").glob("*.slice"):
        lines = f.read_text().splitlines()
        f.write_text(lines[0] + "\ninductive\n")
    expect(run_tmc(VACUOUS_IR_CODE, engine="independent", workdir=d), 0, "PASS check (vacuous)", "tamper_ir_reverify")

# 5. Execute PICT-generated matrix when `pict` is available.
if shutil.which("pict"):
    pict_file = ROOT / "tests" / "verdict_soundness.pict"
    seed_file = ROOT / "tests" / "verdict_soundness.seed.tsv"
    tsv = subprocess.check_output(["pict", str(pict_file), f"/e:{seed_file}"], text=True)
    if shutil.which("pict-check"):
        with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False) as tf:
            tf.write(tsv)
            tf_path = tf.name
        try:
            subprocess.check_call(["pict-check", str(pict_file), str(seed_file), tf_path])
        finally:
            pathlib.Path(tf_path).unlink(missing_ok=True)
    rows = [line.split("\t") for line in tsv.strip().splitlines()[1:]]
    for topic, engine, induct, cache, outcome in rows:
        extra = ("--induct",) if induct == "on" else ()
        if topic == "quant_sign":
            code = QUANT_SIGN_FAIL if outcome == "fail" else QUANT_SIGN_PASS
        elif topic == "quant_prec":
            code = QUANT_PREC_UNSIGNED
        elif topic == "bcmp":
            code = BCMP_ODD_FAIL if outcome == "fail" else BCMP_NONZERO_PASS
        elif topic == "verdict":
            if outcome == "pass_inductive":
                code = INDUCT_NATIVE_CODE
            elif outcome == "pass_vacuous":
                code = VACUOUS_NATIVE_CODE
            else:
                code = BOUNDED_CODE
        else:
            raise AssertionError(topic)
        expected_rc = {"fail": 10, "unknown": 124}.get(outcome, 0)
        qual_map = {
            "pass_inductive": "(inductive)",
            "pass_bounded": "(bounded, unwind=8)",
            "pass_vacuous": "(vacuous)",
        }
        with tempfile.TemporaryDirectory() as d:
            if cache == "hit":
                first = run_tmc(code, engine=engine, extra_args=extra, workdir=d)
                expect(first, 0, f"PASS check {qual_map[outcome]}", f"pict_warm/{topic}/{engine}/{induct}/{outcome}")
                second = run_tmc(code, engine=engine, extra_args=extra, workdir=d)
                expect(second, 0, f"HIT check {qual_map[outcome]}", f"pict_hit/{topic}/{engine}/{induct}/{outcome}")
            else:
                res = run_tmc(code, engine=engine, extra_args=extra, workdir=d)
                if outcome == "fail":
                    needle = "FAIL check"
                elif outcome == "unknown":
                    needle = "UNKNOWN check (unsupported quantifier)"
                else:
                    needle = f"PASS check {qual_map[outcome]}"
                expect(res, expected_rc, needle, f"pict_cold/{topic}/{engine}/{induct}/{outcome}")
    print(f"verdict_soundness PICT matrix passed ({len(rows)} rows)")

print("verdict_soundness checks passed")
