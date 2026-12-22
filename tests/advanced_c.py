"""Verify setjmp/longjmp, snprintf/sprintf, qsort/bsearch, struct va_arg, and long double."""
import os
from pathlib import Path
import platform
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()

def check(source, code=0, reason="", extra=()):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "adv.c"
        path.write_text(source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", *extra, path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output

# 1. setjmp / longjmp.
check("""
#include <setjmp.h>
static jmp_buf env;
static void inner(int v) { longjmp(env, v); }
void check(void) {
    volatile int seen = 0;
    int r = setjmp(env);
    if (r == 0) {
        seen = 1;
        inner(7);
    }
    __CPROVER_assert(r == 7 && seen == 1, "longjmp");
}""", 0)

# POSIX: longjmp(env, 0) causes setjmp to return 1.
check("""
#include <setjmp.h>
void check(void) {
    jmp_buf env;
    int r = setjmp(env);
    if (r == 0) longjmp(env, 0);
    __CPROVER_assert(r == 1, "zero_becomes_one");
}""", 0)

# longjmp to an exited frame must FAIL.
check("""
#include <setjmp.h>
static jmp_buf env;
static void setup(void) { (void)setjmp(env); }
void check(void) {
    setup();
    longjmp(env, 1);
}""", 10, "longjmp to exited frame")

# longjmp with uninitialized jmp_buf must FAIL.
check("""
#include <setjmp.h>
void check(void) {
    jmp_buf env;
    longjmp(env, 1);
}""", 10, "invalid longjmp target")

# 2. snprintf / sprintf.
check("""
#include <stdio.h>
#include <string.h>
void check(void) {
    char buf[32];
    int n = snprintf(buf, sizeof(buf), "%d-%u-%x-%X-%c-%s-%%", -5, 12u, 255u, 10u, 'Z', "hi");
    __CPROVER_assert(n == 17 && strcmp(buf, "-5-12-ff-A-Z-hi-%") == 0, "snprintf");
}""", 0)

# snprintf truncation returns full length and NUL-terminates at size - 1.
check("""
#include <stdio.h>
#include <string.h>
void check(void) {
    char buf[4];
    int n = snprintf(buf, sizeof(buf), "abcdef");
    __CPROVER_assert(n == 6 && strcmp(buf, "abc") == 0, "trunc");
}""", 0)

# snprintf(0, 0, ...) queries length without touching destination.
check("""
#include <stdio.h>
void check(void) {
    int n = snprintf(0, 0, "%u", 12345u);
    __CPROVER_assert(n == 5, "query");
}""", 0)

# sprintf overflow must FAIL.
check("""
#include <stdio.h>
void check(void) {
    char buf[4];
    sprintf(buf, "hello");
}""", 10, "sprintf destination bounds")

# 3. qsort and bsearch.
check("""
#include <stdlib.h>
static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}
void check(int x, int y, int z) {
    int a[3] = {x, y, z};
    qsort(a, 3, sizeof(int), cmp_int);
    __CPROVER_assert(a[0] <= a[1] && a[1] <= a[2], "sorted");
}""", 0)

check("""
#include <stdlib.h>
static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}
void check(int x, int y, int z) {
    __CPROVER_assume(x <= y && y <= z);
    int a[3] = {x, y, z};
    int key = y;
    int *found = (int *)bsearch(&key, a, 3, sizeof(int), cmp_int);
    __CPROVER_assert(found != 0 && *found == y, "found");
}""", 0)

check("""
#include <stdlib.h>
static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}
void check(void) {
    int a[4] = {2, 4, 6, 8};
    int key = 5;
    __CPROVER_assert(bsearch(&key, a, 4, sizeof(int), cmp_int) == 0, "missing");
}""", 0)

# 4. Struct va_arg (16-byte aggregate and 24-byte byval) and long double (ARM64 ABI).
if platform.machine().lower() in ("arm64", "aarch64"):
    check("""
#include <stdarg.h>
struct Pair { int a; long b; };
struct Big { long x, y, z; };
static long sum_structs(int n, ...) {
    va_list ap;
    va_start(ap, n);
    struct Pair p = va_arg(ap, struct Pair);
    struct Big b = va_arg(ap, struct Big);
    va_end(ap);
    return (long)p.a + p.b + b.x + b.y + b.z;
}
void check(void) {
    struct Pair p = {3, 4};
    struct Big b = {10, 20, 30};
    __CPROVER_assert(sum_structs(2, p, b) == 67, "struct_va_arg");
}""", 0)

    check("""
void check(long double x) {
    __CPROVER_assume(x >= 1.0L && x <= 2.0L);
    long double y = x + 1.5L;
    __CPROVER_assert(y >= 2.5L && y <= 3.5L, "ldouble");
}""", 0)

# longjmp back into an exited VLA scope must FAIL.
check("""
#include <setjmp.h>
void check(unsigned n) {
    __CPROVER_assume(n > 0 && n < 8);
    jmp_buf env;
    int jumped = 0;
    {
        int vla[n];
        vla[0] = 1;
        if (setjmp(env) != 0) {
            jumped = 1;
            return;
        }
    }
    if (!jumped) longjmp(env, 1);
}""", 10, "longjmp to exited VLA scope")

# qsort equal-element relative order is unspecified (asserting stability must FAIL).
check("""
#include <stdlib.h>
struct Item { int key; int id; };
static int cmp_item(const void *a, const void *b) {
    int x = ((const struct Item *)a)->key, y = ((const struct Item *)b)->key;
    return (x > y) - (x < y);
}
void check(void) {
    struct Item a[2] = {{1, 10}, {1, 20}};
    qsort(a, 2, sizeof(a[0]), cmp_item);
    __CPROVER_assert(a[0].id == 10, "stability");
}""", 10, "assertion")

# bsearch with duplicate keys may return any matching element (asserting specific id must FAIL).
check("""
#include <stdlib.h>
struct Item { int key; int id; };
static int cmp_item(const void *a, const void *b) {
    int x = ((const struct Item *)a)->key, y = ((const struct Item *)b)->key;
    return (x > y) - (x < y);
}
void check(void) {
    struct Item a[3] = {{1, 10}, {1, 20}, {2, 30}};
    struct Item k = {1, 0};
    struct Item *r = (struct Item *)bsearch(&k, a, 3, sizeof(a[0]), cmp_item);
    __CPROVER_assert(r != 0 && r->id == 10, "specific_match");
}""", 10, "assertion")

# snprintf handles format strings longer than 256 bytes without silent truncation.
long_fmt = "a" * 260
check(f"""
#include <stdio.h>
void check(void) {{
    int n = snprintf(0, 0, "{long_fmt}");
    __CPROVER_assert(n == 260, "long_fmt");
}}""", 0)

# qsort with 3 equal keys can place the 3rd element first (all permutations explored).
check("""
#include <stdlib.h>
struct Item { int key; int id; };
static int cmp_item(const void *a, const void *b) {
    int x = ((const struct Item *)a)->key, y = ((const struct Item *)b)->key;
    return (x > y) - (x < y);
}
void check(void) {
    struct Item a[3] = {{1, 10}, {1, 20}, {1, 30}};
    qsort(a, 3, sizeof(a[0]), cmp_item);
    __CPROVER_assert(a[0].id != 30, "all_perms");
}""", 10, "assertion")

# bsearch with 5 equal keys can return the last element (index 4).
check("""
#include <stdlib.h>
struct Item { int key; int id; };
static int cmp_item(const void *a, const void *b) {
    int x = ((const struct Item *)a)->key, y = ((const struct Item *)b)->key;
    return (x > y) - (x < y);
}
void check(void) {
    struct Item a[5] = {{1, 10}, {1, 20}, {1, 30}, {1, 40}, {1, 50}};
    struct Item k = {1, 0};
    struct Item *r = (struct Item *)bsearch(&k, a, 5, sizeof(a[0]), cmp_item);
    __CPROVER_assert(r != 0 && r->id != 50, "all_matches");
}""", 10, "assertion")

# Lowering --max-steps after a cached PASS must invalidate cache and return UNKNOWN (124).
with tempfile.TemporaryDirectory() as tmp:
    p = Path(tmp) / "lim.c"
    p.write_text("void check(void) { int s = 0; for (int i = 0; i < 4; ++i) s += i; __CPROVER_assert(s == 6, \"ok\"); }\n")
    env = dict(os.environ, PATH="/bin:/usr/bin")
    r1 = subprocess.run([tmc, "--engine", "independent", p, "check"], cwd=tmp, text=True, capture_output=True, env=env)
    assert r1.returncode == 0, r1
    r2 = subprocess.run([tmc, "--engine", "independent", "--max-steps", "3", p, "check"], cwd=tmp, text=True, capture_output=True, env=env)
    assert r2.returncode == 124, (r2.returncode, r2.stdout, r2.stderr)

# 5. Undefined behavior checks: snprintf overlap & format-argument mismatch, const local write,
# and reading non-volatile locals modified between setjmp and longjmp.
check("""
#include <stdio.h>
void check(void) {
    char buf[16] = "hello";
    snprintf(buf, sizeof(buf), "%s!", buf);
}""", 10, "overlapping")

check("""
#include <stdio.h>
void check(void) {
    char buf[16] = "%d";
    snprintf(buf, sizeof(buf), buf, 1);
}""", 10, "overlapping")

check("""
#include <stdio.h>
void check(void) {
    char buf[16];
    snprintf(buf, sizeof(buf), "%ld", 42);
}""", 10, "format integer type mismatch")

check("""
#include <stdio.h>
void check(void) {
    char buf[16];
    snprintf(buf, sizeof(buf), "%s", 42);
}""", 10, "format %s type mismatch")

check("""
#include <stdio.h>
void check(void) {
    char buf[16];
    snprintf(buf, sizeof(buf), "%d %d", 1);
}""", 10, "format argument mismatch")

# Writing to a const local via pointer cast must FAIL; reading it must PASS.
check("""
void check(void) {
    const int x = 7;
    int *p = (int *)&x;
    *p = 9;
}""", 10, "invalid write")

check("""
void check(void) {
    const int a[2] = {3, 4};
    __CPROVER_assert(a[0] + a[1] == 7, "const_read");
}""", 0)

# Reading a non-volatile local modified between setjmp and longjmp must FAIL.
check("""
#include <setjmp.h>
void check(void) {
    jmp_buf env;
    int x = 1;
    if (setjmp(env) == 0) {
        x = 2;
        longjmp(env, 1);
    }
    __CPROVER_assert(x == 2, "clobbered");
}""", 10, "non-volatile local modified before longjmp")

# Overwriting a clobbered non-volatile local after longjmp before reading it is legal (PASS).
check("""
#include <setjmp.h>
void check(void) {
    jmp_buf env;
    int x = 1;
    if (setjmp(env) == 0) {
        x = 2;
        longjmp(env, 1);
    }
    x = 5;
    __CPROVER_assert(x == 5, "reassigned");
}""", 0)

# M3 regression: const local re-entered via longjmp or switch must not fail initialization.
check("""
#include <setjmp.h>
void check(void) {
    jmp_buf env;
    volatile int n = 0;
    setjmp(env);
    if (n < 2) {
        const int k = n;
        __CPROVER_assert(k == n, "reenter_const");
        n = n + 1;
        longjmp(env, 1);
    }
}""", 0)

# M4 regression: conditional modification before longjmp must not clobber unmodified path.
check("""
#include <setjmp.h>
void check(int c) {
    jmp_buf env;
    int x = 1;
    if (setjmp(env) == 0) {
        if (c) x = 2;
        longjmp(env, 1);
    }
    if (!c) __CPROVER_assert(x == 1, "unmodified_path");
}""", 0)

# M5 regression: memcpy reading a setjmp-clobbered local must FAIL.
check("""
#include <setjmp.h>
#include <string.h>
void check(void) {
    jmp_buf env;
    int x = 1, y = 0;
    if (setjmp(env) == 0) {
        x = 2;
        longjmp(env, 1);
    }
    memcpy(&y, &x, sizeof(x));
}""", 10, "non-volatile local modified before longjmp")

# S3 regression: volatile parameter survives longjmp (PASS); const parameter write fails (FAIL).
check("""
#include <setjmp.h>
static int helper(volatile int v) {
    jmp_buf env;
    if (setjmp(env) == 0) {
        v = 42;
        longjmp(env, 1);
    }
    return v;
}
void check(void) {
    __CPROVER_assert(helper(1) == 42, "volatile_param");
}""", 0)

check("""
static void bad_const_param(const int x) {
    *(int *)&x = 9;
}
void check(void) {
    bad_const_param(1);
}""", 10, "invalid write")

# Helium #9 regression: unsupported %ls/%lc length modifiers return UNKNOWN, not silent narrow read.
check("""
#include <stdio.h>
void check(void) {
    char buf[16];
    snprintf(buf, sizeof(buf), "%ls", "a");
}""", 124, "unsupported format specifier")

print("Advanced C (setjmp/longjmp, snprintf, qsort/bsearch, struct va_arg, long double) checks passed")
