"""Verify weak C11 atomics (relaxed/acquire/release/acq_rel, fences) and uintptr_t pointer-int casts."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()

def check(source, code=0, reason=""):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "weak.c"
        path.write_text(source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output

# 1. Message passing: release/acquire synchronizes data write (PASS).
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int flag = 0;
void *prod(void *p) { (void)p; data = 42; atomic_store_explicit(&flag, 1, memory_order_release); return 0; }
void *cons(void *p) { (void)p; if (atomic_load_explicit(&flag, memory_order_acquire)) __CPROVER_assert(data == 42, "mp"); return 0; }
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, prod, 0); pthread_create(&t2, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
}""", 0)

# 2. Broken message passing: relaxed/relaxed fails with data race.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int flag = 0;
void *prod(void *p) { (void)p; data = 42; atomic_store_explicit(&flag, 1, memory_order_relaxed); return 0; }
void *cons(void *p) { (void)p; if (atomic_load_explicit(&flag, memory_order_relaxed)) __CPROVER_assert(data == 42, "mp"); return 0; }
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, prod, 0); pthread_create(&t2, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
}""", 10, "data race")

# 3. Release/acquire fences with relaxed atomics synchronize data write (PASS).
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int flag = 0;
void *prod(void *p) {
    (void)p; data = 77;
    atomic_thread_fence(memory_order_release);
    atomic_store_explicit(&flag, 1, memory_order_relaxed);
    return 0;
}
void *cons(void *p) {
    (void)p;
    if (atomic_load_explicit(&flag, memory_order_relaxed)) {
        atomic_thread_fence(memory_order_acquire);
        __CPROVER_assert(data == 77, "fence");
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, prod, 0); pthread_create(&t2, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
}""", 0)

# 4. Store buffering: under relaxed ordering r1==0 && r2==0 is reachable (FAIL), under seq_cst it is forbidden (PASS).
sb = """
#include <pthread.h>
#include <stdatomic.h>
atomic_int x = 0, y = 0;
int r1 = -1, r2 = -1;
void *w1(void *p) { (void)p; atomic_store_explicit(&x, 1, ORD); r1 = atomic_load_explicit(&y, ORD); return 0; }
void *w2(void *p) { (void)p; atomic_store_explicit(&y, 1, ORD); r2 = atomic_load_explicit(&x, ORD); return 0; }
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, w1, 0); pthread_create(&t2, 0, w2, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
    __CPROVER_assert(!(r1 == 0 && r2 == 0), "sb");
}"""
check("#define ORD memory_order_relaxed\n" + sb, 10, "assertion")
check("#define ORD memory_order_seq_cst\n" + sb, 0)

# 5. Pointer-to-integer casts: tagged pointers, alignment soundness, offset arithmetic, forged pointer rejection.
check("""
#include <stdint.h>
void check(void) {
    _Alignas(8) int x = 123;
    uintptr_t u = (uintptr_t)&x;
    __CPROVER_assert((u & 7u) == 0u, "aligned");
    uintptr_t tagged = u | 5u;
    __CPROVER_assert((tagged & 7u) == 5u, "tag");
    int *q = (int *)(tagged & ~(uintptr_t)7u);
    __CPROVER_assert(*q == 123, "roundtrip");
}""", 0)

# Soundness: over-aligned assertion on 1-byte-aligned char must FAIL (no false PASS).
check("""
#include <stdint.h>
void check(void) {
    char c = 1;
    __CPROVER_assert(((uintptr_t)&c & 7u) == 0u, "overaligned");
}""", 10, "assertion")

# Offset arithmetic through uintptr_t.
check("""
#include <stdint.h>
void check(void) {
    int a[4] = {10, 20, 30, 40};
    int *p = (int *)((uintptr_t)a + 2u * sizeof(int));
    __CPROVER_assert(*p == 30, "arith");
}""", 0)

# Out-of-bounds via uintptr_t must FAIL.
check("""
#include <stdint.h>
void check(void) {
    int a[2] = {1, 2};
    int *p = (int *)((uintptr_t)a + 4u * sizeof(int));
    (void)*p;
}""", 10, "invalid read")

# Forged non-zero integer cast to pointer must FAIL on dereference.
check("""
#include <stdint.h>
void check(void) {
    int *p = (int *)(uintptr_t)0x1234u;
    (void)*p;
}""", 10, "invalid read")

# Zero integer casts to NULL.
check("""
#include <stdint.h>
void check(void) {
    void *p = (void *)(uintptr_t)0;
    __CPROVER_assert(p == 0, "null");
}""", 0)

# Subobject bounds are preserved across uintptr_t round-trip.
check("""
#include <stdint.h>
void check(void) {
    struct { char pad; char a[4]; char b; } s = {0, {1, 2, 3, 4}, 5};
    char *p = (char *)(uintptr_t)s.a;
    p[4] = 9;
}""", 10, "invalid write")

# Acquire fence after reading a stale value must not synchronize with an unread release store.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int x = 0, ready = 0;
void *prod(void *p) {
    (void)p;
    data = 1;
    atomic_store_explicit(&x, 1, memory_order_release);
    atomic_store_explicit(&ready, 1, memory_order_relaxed);
    return 0;
}
void *cons(void *p) {
    (void)p;
    if (atomic_load_explicit(&ready, memory_order_relaxed) == 1 &&
        atomic_load_explicit(&x, memory_order_relaxed) == 0) {
        atomic_thread_fence(memory_order_acquire);
        (void)data;
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, prod, 0); pthread_create(&t2, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
}""", 10, "data race")

# Subobject bounds are preserved even when integer arithmetic jumps past the subobject.
check("""
#include <stdint.h>
void check(void) {
    struct { char pad; char a[4]; char gap; char b; } s = {0, {1, 2, 3, 4}, 0, 5};
    *(char *)((uintptr_t)s.a + 5) = 9;
}""", 10, "invalid write")

# Symbolic mix of function pointer and data pointer cast to integer returns UNKNOWN (never silently 0).
check("""
#include <stdint.h>
void helper(void) {}
void check(int c) {
    int x = 1;
    void *p = c ? (void *)&x : (void *)&helper;
    uintptr_t u = (uintptr_t)p;
    __CPROVER_assert(u != 0, "nonnull");
}""", 124, "cast")

# Relaxed RMW reading a release store synchronizes with a subsequent acquire fence.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int x = 0;
void *prod(void *p) { (void)p; data = 99; atomic_store_explicit(&x, 1, memory_order_release); return 0; }
void *cons(void *p) {
    (void)p;
    if (atomic_fetch_add_explicit(&x, 0, memory_order_relaxed) == 1) {
        atomic_thread_fence(memory_order_acquire);
        __CPROVER_assert(data == 99, "rmw_fence");
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, prod, 0); pthread_create(&t2, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
}""", 0)

# Two distinct subobjects of the same object cast to uintptr_t return UNKNOWN (ambiguous subobject bounds).
check("""
#include <stdint.h>
void check(void) {
    struct { char pad; char a[4]; char b[4]; } s = {0, {1, 2, 3, 4}, {5, 6, 7, 8}};
    uintptr_t ua = (uintptr_t)s.a;
    uintptr_t ub = (uintptr_t)s.b;
    *(char *)(ua + 4) = 9;
    (void)ub;
}""", 124, "ambiguous subobject address cast")

# 3-thread C11 release sequence: release store -> relaxed RMW -> acquire load synchronizes data.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int x = 0;
void *t1(void *p) { (void)p; data = 123; atomic_store_explicit(&x, 1, memory_order_release); return 0; }
void *t2(void *p) { (void)p; if (atomic_load_explicit(&x, memory_order_relaxed) == 1) atomic_fetch_add_explicit(&x, 1, memory_order_relaxed); return 0; }
void *t3(void *p) { (void)p; if (atomic_load_explicit(&x, memory_order_acquire) == 2) __CPROVER_assert(data == 123, "relseq"); return 0; }
void check(void) {
    pthread_t a, b, c;
    pthread_create(&a, 0, t1, 0); pthread_create(&b, 0, t2, 0); pthread_create(&c, 0, t3, 0);
    pthread_join(a, 0); pthread_join(b, 0); pthread_join(c, 0);
}""", 0)

# Separate branches casting &s and s.a to uintptr_t merge as ambiguous (UNKNOWN, never false PASS).
check("""
#include <stdint.h>
void check(int c) {
    struct { char pad; char a[4]; char b; } s = {0, {1, 2, 3, 4}, 5};
    uintptr_t u = c ? (uintptr_t)&s : (uintptr_t)s.a;
    *(char *)(u + 4) = 9;
}""", 124, "ambiguous subobject address cast")

# 3-thread release sequence through a release RMW preserves the prior release clock.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int x = 0;
void *t1(void *p) { (void)p; data = 55; atomic_store_explicit(&x, 1, memory_order_release); return 0; }
void *t2(void *p) { (void)p; if (atomic_load_explicit(&x, memory_order_relaxed) == 1) atomic_fetch_add_explicit(&x, 1, memory_order_release); return 0; }
void *t3(void *p) { (void)p; if (atomic_load_explicit(&x, memory_order_acquire) == 2) __CPROVER_assert(data == 55, "rel_rmw_seq"); return 0; }
void check(void) {
    pthread_t a, b, c;
    pthread_create(&a, 0, t1, 0); pthread_create(&b, 0, t2, 0); pthread_create(&c, 0, t3, 0);
    pthread_join(a, 0); pthread_join(b, 0); pthread_join(c, 0);
}""", 0)

# MF-1: Same value written by a release store in prod1 vs a relaxed store in prod2 (not in prod1's release sequence)
# must not be deduplicated before an acquire fence.
check("""
#include <pthread.h>
#include <stdatomic.h>
int data = 0;
atomic_int flag = 0;
void *prod1(void *p) {
    (void)p;
    data = 77;
    atomic_store_explicit(&flag, 1, memory_order_release);
    return 0;
}
void *prod2(void *p) {
    (void)p;
    atomic_store_explicit(&flag, 1, memory_order_relaxed);
    return 0;
}
void *cons(void *p) {
    (void)p;
    if (atomic_load_explicit(&flag, memory_order_relaxed) == 1) {
        atomic_thread_fence(memory_order_acquire);
        int r = data;
        __CPROVER_assert(r == 77 || r == 0, "use");
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2, t3;
    pthread_create(&t1, 0, prod1, 0);
    pthread_create(&t2, 0, prod2, 0);
    pthread_create(&t3, 0, cons, 0);
    pthread_join(t1, 0); pthread_join(t2, 0); pthread_join(t3, 0);
}""", 10, "data race")

# MF-2: Alternative weak-atomic load branch must record atomic read access for race detection
# (writer happens-before updater via done1, and updater only writes non-atomically when reader observed v == 2).
check("""
#include <pthread.h>
#include <stdatomic.h>
atomic_int flag = 0;
atomic_int done1 = 0;
atomic_int seen2 = 0;
void *writer(void *p) {
    (void)p;
    atomic_store_explicit(&flag, 1, memory_order_relaxed);
    atomic_store_explicit(&flag, 2, memory_order_relaxed);
    atomic_store_explicit(&done1, 1, memory_order_release);
    return 0;
}
void *reader(void *p) {
    (void)p;
    int v = atomic_load_explicit(&flag, memory_order_relaxed);
    if (v == 2) {
        atomic_store_explicit(&seen2, 1, memory_order_relaxed);
    }
    return 0;
}
void *updater(void *p) {
    (void)p;
    if (atomic_load_explicit(&done1, memory_order_acquire) == 1 &&
        atomic_load_explicit(&seen2, memory_order_relaxed) == 1) {
        *(int *)&flag = 3;
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2, t3;
    pthread_create(&t1, 0, writer, 0);
    pthread_create(&t2, 0, reader, 0);
    pthread_create(&t3, 0, updater, 0);
    pthread_join(t1, 0); pthread_join(t2, 0); pthread_join(t3, 0);
}""", 10, "data race")

# Soundness (Must Fix B): distinct objects must NOT have fixed allocation-order addresses or forced high bits.
check("""
#include <stdint.h>
void check(void) {
    int a = 1, b = 2;
    __CPROVER_assert((uintptr_t)&a < (uintptr_t)&b, "order_lt");
}""", 10, "assertion")

check("""
#include <stdint.h>
void check(void) {
    int a = 1, b = 2;
    __CPROVER_assert((uintptr_t)&a > (uintptr_t)&b, "order_gt");
}""", 10, "assertion")

check("""
#include <stdint.h>
void check(void) {
    int a = 1;
    __CPROVER_assert((uintptr_t)&a > (uintptr_t)0xFFFFFFFFFULL, "high_bits_gt");
}""", 10, "assertion")

check("""
#include <stdint.h>
void check(void) {
    int a = 1;
    __CPROVER_assert((uintptr_t)&a < (uintptr_t)0x1000000000ULL, "high_bits_lt");
}""", 10, "assertion")

# Distinct live non-zero-size objects still have disjoint addresses (PASS).
check("""
#include <stdint.h>
void check(void) {
    int a = 1, b = 2;
    __CPROVER_assert((uintptr_t)&a != (uintptr_t)&b, "distinct");
}""", 0)

# M2 regression: saved inequality of two co-live allocations survives free().
check("""
#include <stdint.h>
#include <stdlib.h>
void check(void) {
    int *p = malloc(sizeof(int)), *q = malloc(sizeof(int));
    if (!p || !q) { free(p); free(q); return; }
    _Bool same = ((uintptr_t)p == (uintptr_t)q);
    free(p);
    __CPROVER_assert(!same, "co_live_after_free");
    free(q);
}""", 0)

# S1 regression: casting two live objects and round-tripping one via intToPtr succeeds (no spurious UNKNOWN).
check("""
#include <stdint.h>
void check(void) {
    int a = 11, b = 22;
    uintptr_t ua = (uintptr_t)&a, ub = (uintptr_t)&b;
    int *pa = (int *)ua;
    int *pb = (int *)ub;
    __CPROVER_assert(*pa == 11 && *pb == 22, "two_obj_roundtrip");
}""", 0)

# Codex #2 regression: distinct unresolved integer addresses must not compare equal as pointers.
check("""
#include <stdint.h>
void check(void) {
    _Alignas(8) char c = 1;
    uintptr_t u = (uintptr_t)&c;
    void *p = (void *)(u | 2u);
    void *q = (void *)(u | 3u);
    __CPROVER_assert(p == q, "unresolved_distinct");
}""", 10, "assertion")

# Helium #4 regression: non-null malloc(0) and malloc(4) have distinct addresses.
check("""
#include <stdint.h>
#include <stdlib.h>
void check(void) {
    void *p = malloc(0), *q = malloc(4);
    if (p && q) __CPROVER_assert((uintptr_t)p != (uintptr_t)q, "size0_distinct");
    free(p);
    free(q);
}""", 0)

print("Weak atomics and uintptr_t pointer-int checks passed")
