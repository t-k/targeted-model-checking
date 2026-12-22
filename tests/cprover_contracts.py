"""Verify CBMC havoc, quantifiers, and explicit loop contracts under --engine independent."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
header = '#include <stdint.h>\n#include <stddef.h>\n#define A(x) __CPROVER_assert((x), "contract")\n'

def check(source, code=0, reason="", extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "contract.c"
        path.write_text(header + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", *extra, path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output

# __CPROVER_havoc_object overwrites the entire object with unconstrained bytes.
check("""
void check(void) {
    int a[4] = {1, 2, 3, 4};
    __CPROVER_havoc_object(a);
    A(a[0] == 1);
}""", 10, "assertion")

check("""
void check(void) {
    int a[4] = {1, 2, 3, 4};
    __CPROVER_havoc_object(a);
    A(a[0] == a[0]);
}""", 0)

check("""
static const int ro[2] = {1, 2};
void check(void) { __CPROVER_havoc_object((void *)ro); }
""", 10, "invalid havoc_object")

# __CPROVER_havoc_slice overwrites only the specified byte slice.
check("""
void check(void) {
    unsigned char b[8] = {10, 20, 30, 40, 50, 60, 70, 80};
    __CPROVER_havoc_slice(b + 2, 3);
    A(b[0] == 10 && b[1] == 20 && b[5] == 60 && b[7] == 80);
}""", 0)

check("""
void check(void) {
    unsigned char b[8] = {10, 20, 30, 40, 50, 60, 70, 80};
    __CPROVER_havoc_slice(b + 2, 3);
    A(b[3] == 40);
}""", 10, "assertion")

check("""
void check(void) {
    unsigned char b[4] = {0};
    __CPROVER_havoc_slice(b + 2, 4);
}""", 10, "havoc_slice bounds")

# __CPROVER_is_fresh and __CPROVER_precondition.
check("""
void check(void) {
    int x = 5;
    __CPROVER_precondition(x > 0, "positive");
    A(__CPROVER_is_fresh(&x, sizeof(x)));
}""", 0)

check("""
void check(int x) {
    __CPROVER_precondition(x > 0, "positive");
}""", 10, "precondition")

# Explicit loop contracts: base, step, decreases, and assigns enforcement.
check("""
void check(unsigned n) {
    unsigned i = 0, s = 0;
    while (i < n)
      __CPROVER_assigns(i, s)
      __CPROVER_loop_invariant(i <= n && s == 3u * i)
      __CPROVER_decreases(n - i)
    { i++; s += 3u; }
    A(s == 3u * n);
}""", 0)

# Base case violation.
check("""
void check(unsigned n) {
    unsigned i = 1, s = 0;
    while (i < n)
      __CPROVER_assigns(i, s)
      __CPROVER_loop_invariant(i <= n && s == 3u * i)
      __CPROVER_decreases(n - i)
    { i++; s += 3u; }
}""", 10, "assertion")

# Step case violation.
check("""
void check(unsigned n) {
    unsigned i = 0, s = 0;
    while (i < n)
      __CPROVER_assigns(i, s)
      __CPROVER_loop_invariant(i <= n && s == 3u * i)
      __CPROVER_decreases(n - i)
    { i++; s += 2u; }
}""", 10, "assertion")

# Decreases violation (non-decreasing variant).
check("""
void check(unsigned n) {
    unsigned i = 0, s = 0;
    while (i < n)
      __CPROVER_assigns(i, s)
      __CPROVER_loop_invariant(i <= n && s == 0u)
      __CPROVER_decreases(n - i)
    { s = 0u; }
}""", 10, "assertion")

# Undeclared write outside __CPROVER_assigns is caught as assigns clause violation.
check("""
void check(unsigned n) {
    unsigned i = 0, s = 0, hidden = 0;
    while (i < n)
      __CPROVER_assigns(i, s)
      __CPROVER_loop_invariant(i <= n && s == i)
      __CPROVER_decreases(n - i)
    { i++; s++; hidden = 1; }
    A(hidden == 0);
}""", 10, "assigns clause violation")

# Array slice assigns with __CPROVER_object_upto.
check("""
void check(unsigned n) {
    __CPROVER_assume(n <= 4);
    unsigned a[4] = {0, 0, 0, 0};
    unsigned i = 0;
    while (i < n)
      __CPROVER_assigns(i, __CPROVER_object_upto(a, 4 * sizeof(unsigned)))
      __CPROVER_loop_invariant(i <= n)
      __CPROVER_decreases(n - i)
    { a[i] = i; i++; }
    A(i == n);
}""", 0)

# __CPROVER_forall in assert (exact universal check) and bounded assume.
check("""
void check(void) {
    unsigned a[4] = {2, 4, 6, 8};
    __CPROVER_assert(__CPROVER_forall { unsigned i; (i < 4) ==> (a[i] == 2u * (i + 1u)) }, "all");
}""", 0)

check("""
void check(void) {
    unsigned a[4] = {2, 4, 5, 8};
    __CPROVER_assert(__CPROVER_forall { unsigned i; (i < 4) ==> ((a[i] & 1u) == 0u) }, "even");
}""", 10, "assertion")

check("""
void check(unsigned a0, unsigned a1, unsigned a2, unsigned a3) {
    unsigned a[4] = {a0, a1, a2, a3};
    __CPROVER_assume(__CPROVER_forall { unsigned i; (0u <= i && i < 4u) ==> (a[i] == 7u) });
    A(a[2] == 7u && a[3] == 7u);
}""", 0)

# __CPROVER_exists in assume (Skolemization) and bounded assert.
check("""
void check(unsigned x) {
    __CPROVER_assume(__CPROVER_exists { unsigned k; k < 10u && x == 2u * k });
    A((x & 1u) == 0u && x < 20u);
}""", 0)

check("""
void check(void) {
    int a[4] = {1, 3, 8, 5};
    A(__CPROVER_exists { int i; (0 <= i && i < 4) && (a[i] == 8) });
}""", 0)

check("""
void check(void) {
    int a[4] = {1, 3, 7, 5};
    A(__CPROVER_exists { int i; (0 <= i && i < 4) && (a[i] == 8) });
}""", 10, "assertion")

# Side effect in loop condition outside assigns must be caught.
check("""
void check(void) {
    int x = 0;
    while (x++ < 1)
      __CPROVER_assigns()
      __CPROVER_loop_invariant(1)
    {}
}""", 10, "assigns clause violation")

# Dynamic assigns(a[i], i) evaluated before havoc catches out-of-footprint write to a[1].
check("""
void check(void) {
    int a[2] = {0, 0};
    int i = 0;
    while (i < 2)
      __CPROVER_assigns(a[i], i)
      __CPROVER_loop_invariant(i >= 0 && i <= 2)
      __CPROVER_decreases(2 - i)
    { a[i] = 1; i++; }
    A(a[1] == 0);
}""", 10, "assigns clause violation")

# Out-of-type-range quantifier bound must not truncate to a false match.
check("""
void check(void) {
    A(__CPROVER_exists { unsigned char i; (256 <= i && i < 1) && (i == 0) });
}""", 10, "assertion")

# Negative lower bound on unsigned quantifier must include 0 (not wrap to ULLONG_MAX).
check("""
void check(void) {
    int ok = __CPROVER_forall { unsigned char i; (-1 <= i && i < 1) ==> (i != 0) };
    A(ok);
}""", 10, "assertion")

# Unsigned quantifier bounds above LLONG_MAX must not be treated as negative.
check("""
void check(void) {
    int ok = __CPROVER_forall { unsigned long long i;
        (9223372036854775808ULL <= i && i < 9223372036854775809ULL) ==> (i == 0ULL) };
    A(ok);
}""", 10, "assertion")

# __CPROVER_object_whole(&s.b) permits writing to the entire enclosing struct including s.a.
check("""
void check(unsigned n) {
    struct { unsigned a; unsigned b; } s = {0, 0};
    unsigned i = 0;
    while (i < n)
      __CPROVER_assigns(i, __CPROVER_object_whole(&s.b))
      __CPROVER_loop_invariant(i <= n && s.a == i)
      __CPROVER_decreases(n - i)
    { s.a++; s.b++; i++; }
    A(s.a == n);
}""", 0)

# Inclusive ULLONG_MAX upper bound must terminate without wrapping to 0.
check("""
#include <limits.h>
void check(void) {
    int ok = __CPROVER_forall { unsigned long long i;
        (ULLONG_MAX <= i && i <= ULLONG_MAX) ==> (i == ULLONG_MAX) };
    A(ok);
}""", 0)

# __CPROVER_is_fresh detects overlapping/aliased regions while allowing disjoint objects.
check("""
void check(void) {
    int x = 1, y = 2;
    A(__CPROVER_is_fresh(&x, sizeof(x)));
    A(__CPROVER_is_fresh(&y, sizeof(y)));
}""", 0)

check("""
void check(void) {
    int x = 1;
    A(__CPROVER_is_fresh(&x, sizeof(x)));
    A(__CPROVER_is_fresh(&x, sizeof(x)));
}""", 10, "assertion")

print("CBMC contracts, havoc, and quantifier checks passed")
