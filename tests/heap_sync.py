"""Heap-allocated synchronization objects and the --max-spurious-wakeups limit."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from tmc_run import PRELUDE, TMC, expect, expect_all, parallel, run

# Every allocator, object kind, and defect combination is verified.
ALLOCATORS = {"malloc": "malloc(sizeof(T))", "calloc": "calloc(1, sizeof(T))",
              "aligned": "aligned_alloc(64, (sizeof(T) + 63) / 64 * 64)"}
OBJECTS = {"mutex": "pthread_mutex_lock(p); n++; pthread_mutex_unlock(p);",
           "cond": "pthread_cond_signal(p); pthread_cond_broadcast(p);",
           "rwlock": "pthread_rwlock_wrlock(p); n++; pthread_rwlock_unlock(p);"}
DEFECTS = {"good": 0, "unchecked": 10, "freed": 10}


def heap_source():
    source, wanted = "static int n;\n", {}
    for how, allocation in ALLOCATORS.items():
        for kind, use in OBJECTS.items():
            for defect, code in DEFECTS.items():
                name = f"{how}_{kind}_{defect}"
                wanted[name] = code
                source += f"""void {name}(void) {{
    pthread_{kind}_t *p = {allocation.replace('T', f'pthread_{kind}_t')};
    {'' if defect == 'unchecked' else 'if (!p) return;'}
    pthread_{kind}_init(p, NULL);
    {'free(p);' if defect == 'freed' else ''}
    {use}
    pthread_{kind}_destroy(p);
    {'' if defect == 'freed' else 'free(p);'}
}}
"""
    return source, wanted


# Every kind of deadlock has the same reason in JSON, whichever part of the engine found it.
DEADLOCKS = """
static pthread_mutex_t a = PTHREAD_MUTEX_INITIALIZER, b = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t c = PTHREAD_COND_INITIALIZER;
static pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;
static void *reversed(void *p) { pthread_mutex_lock(&b); pthread_mutex_lock(&a); pthread_mutex_unlock(&a); pthread_mutex_unlock(&b); return p; }
void mutex_order(void) {
    pthread_t t; if (pthread_create(&t, 0, reversed, 0)) return;
    pthread_mutex_lock(&a); pthread_mutex_lock(&b); pthread_mutex_unlock(&b); pthread_mutex_unlock(&a); pthread_join(t, 0);
}
static void *relock(void *p) { pthread_mutex_lock(&a); pthread_mutex_lock(&a); return p; }
void mutex_self(void) { pthread_t t; if (pthread_create(&t, 0, relock, 0)) return; pthread_join(t, 0); }
void cond_lost(void) { pthread_mutex_lock(&a); pthread_cond_signal(&c); pthread_cond_wait(&c, &a); pthread_mutex_unlock(&a); }
void rwlock_self(void) { pthread_rwlock_wrlock(&rw); pthread_rwlock_rdlock(&rw); }
void no_deadlock(void) { pthread_mutex_lock(&a); CHECK(0); }
"""


def deadlock_reasons():
    names = ["mutex_order", "mutex_self", "cond_lost", "rwlock_self", "no_deadlock"]
    p = run(DEADLOCKS, names, "--json", "--max-spurious-wakeups", "0")
    report = json.loads(p.out)
    reasons = {e["entry"]: (e["verdict"], e["reason"]) for e in report["entries"]}
    assert p.code == 10 and reasons == {name: ("FAIL", "assertion_violation" if name == "no_deadlock" else "deadlock")
                                        for name in names}, (reasons, p)


# The object lives in a heap structure shared by two threads.
SHARED = """
struct box { int value; pthread_mutex_t lock; pthread_cond_t ready; pthread_rwlock_t gate; };
static void *locked(void *a) { struct box *b = a; pthread_mutex_lock(&b->lock); b->value++; pthread_mutex_unlock(&b->lock); return 0; }
static void *gated(void *a) { struct box *b = a; pthread_rwlock_wrlock(&b->gate); b->value++; pthread_rwlock_unlock(&b->gate); return 0; }
static void *unlocked(void *a) { struct box *b = a; b->value++; return 0; }
static struct box *make(void) {
    struct box *b = calloc(1, sizeof *b);
    if (b) { pthread_mutex_init(&b->lock, 0); pthread_cond_init(&b->ready, 0); pthread_rwlock_init(&b->gate, 0); }
    return b;
}
#define RUN(worker, wanted) \\
    struct box *b = make(); if (!b) return; \\
    pthread_t t; if (pthread_create(&t, 0, worker, b)) { free(b); return; } \\
    locked(b); pthread_join(t, 0); CHECK(b->value == (wanted)); free(b);
void shared_good(void) { RUN(locked, 2) }
void shared_wrong(void) { RUN(locked, 1) }
void shared_race(void) { RUN(unlocked, 2) }
void shared_other(void) { RUN(gated, 2) }
"""
WAITING = """
#include <time.h>
struct box { int ready; pthread_mutex_t lock; pthread_cond_t cond; };
static void *signal_ready(void *a) {
    struct box *b = a;
    pthread_mutex_lock(&b->lock); b->ready = 1; pthread_cond_signal(&b->cond); pthread_mutex_unlock(&b->lock);
    return 0;
}
static void *signal_only(void *a) {
    struct box *b = a;
    pthread_mutex_lock(&b->lock); pthread_cond_signal(&b->cond); pthread_mutex_unlock(&b->lock);
    return 0;
}
#define WAIT(worker, keyword, call) \\
    struct box *b = malloc(sizeof *b); if (!b) return; \\
    b->ready = 0; pthread_mutex_init(&b->lock, 0); pthread_cond_init(&b->cond, 0); \\
    pthread_t t; if (pthread_create(&t, 0, worker, b)) { free(b); return; } \\
    pthread_mutex_lock(&b->lock); keyword (!b->ready) call; CHECK(b->ready == 1); pthread_mutex_unlock(&b->lock); \\
    pthread_join(t, 0); free(b);
#define PLAIN pthread_cond_wait(&b->cond, &b->lock)
#define TIMED pthread_cond_timedwait(&b->cond, &b->lock, &(struct timespec){0, 0})
void loop(void) { WAIT(signal_ready, while, PLAIN) }
void once(void) { WAIT(signal_ready, if, PLAIN) }
void unset(void) { WAIT(signal_only, while, PLAIN) }
void unset_once(void) { WAIT(signal_only, if, PLAIN) }
void timed_once(void) { WAIT(signal_ready, if, TIMED) }
"""

# Nothing satisfies the last assumption, whether or not wakeups are limited. No check is reachable either.
IDLE = """
void idle(void) {
    struct box *b = malloc(sizeof *b); __CPROVER_assume(b != 0);
    b->ready = 0; pthread_mutex_init(&b->lock, 0); pthread_cond_init(&b->cond, 0);
    pthread_t t; if (pthread_create(&t, 0, signal_ready, b)) __CPROVER_assume(0);
    pthread_mutex_lock(&b->lock); while (!b->ready) PLAIN; pthread_mutex_unlock(&b->lock);
    pthread_join(t, 0); __CPROVER_assume(b->ready == 2);
}
"""
# The independent engine cannot decide this one, so that it would normally fall back to CBMC.
OPEN = "int missing(int);\nvoid open_entry(void) { CHECK(missing(1) == 1); }\n"


def limit(value):
    return ("--max-spurious-wakeups", str(value))


def check_reporting():
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "t.c").write_text(PRELUDE + WAITING)

        def tmc(*options, **env):
            return subprocess.run([TMC, *options], cwd=tmp, text=True, capture_output=True, timeout=60,
                                  env=dict(os.environ, **env))
        base = ("--engine", "llvm")
        # A limited proof is labelled as such, fresh or cached, and never reused for a wider limit.
        for verdict in ("PASS", "HIT"):
            p = tmc(*base, *limit(1), "t.c", "loop")
            assert p.returncode == 0 and p.stdout == f"{verdict} loop (bounded, unwind=8, spurious-wakeups<=1)\n", p
        p = tmc(*base, "t.c", "loop")
        assert p.returncode == 10 and "FAIL loop" in p.stdout and "unwinding assertion" in p.stdout, p
        p = tmc(*base, *limit(2), "t.c", "loop")
        assert p.stdout == "PASS loop (bounded, unwind=8, spurious-wakeups<=2)\n", p
        p = tmc(*base, "t.c", "loop", TMC_MAX_SPURIOUS_WAKEUPS="1")
        assert p.stdout == "HIT loop (bounded, unwind=8, spurious-wakeups<=1)\n", p
        for options, wanted in ((limit(1), 1), (limit(0), 0), ((), None)):
            p = tmc(*base, "--json", *options, "t.c", "loop", "once")
            report = json.loads(p.stdout)
            assert report["max_spurious_wakeups"] == wanted and report["exit_code"] == p.returncode, p
            for entry in report["entries"]:
                if entry["verdict"] in ("PASS", "HIT"):
                    assert f"up to {wanted} per thread" in entry["detail"], entry
        for bad in ("", "x", "01", "1000000000", "1.5"):
            p = tmc(*base, *limit(bad), "t.c", "loop")
            assert p.returncode == 2 and "invalid --max-spurious-wakeups" in p.stderr, (bad, p)
        for tail in ((), ("-1", "t.c", "loop")):
            p = tmc(*base, "--max-spurious-wakeups", *tail)
            assert p.returncode == 2 and "missing --max-spurious-wakeups value" in p.stderr, p
        for engine in ("cbmc", "smt", "native"):
            p = tmc("--engine", engine, *limit(1), "t.c", "loop")
            assert p.returncode == 2 and "needs the LLVM engine" in p.stderr, p
            p = tmc("--engine", engine, "t.c", "loop", TMC_MAX_SPURIOUS_WAKEUPS="1")
            assert p.returncode == 2 and "TMC_MAX_SPURIOUS_WAKEUPS" in p.stderr, p
        # A malformed environment value must fall back to the unlimited, sound default.
        p = tmc(*base, "t.c", "once", TMC_MAX_SPURIOUS_WAKEUPS="-1")
        assert p.returncode == 10, p


def check_vacuous():
    """That a proof is vacuous and that it depends on the wakeup limit are separate facts; every report keeps both."""
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "t.c").write_text(PRELUDE + WAITING + IDLE)

        def tmc(*options):
            return subprocess.run([TMC, "--engine", "llvm", *limit(1), *options, "t.c", "idle"], cwd=tmp, text=True,
                                  capture_output=True, timeout=60)
        for verdict in ("PASS", "HIT"):
            p = tmc()
            assert p.returncode == 0 and p.stdout == f"{verdict} idle (vacuous, spurious-wakeups<=1)\n", p
            p = tmc("--json")
            entry = json.loads(p.stdout)["entries"][0]
            assert p.returncode == 0 and entry["reachability"] == "vacuous" and entry["cached"], p
            assert entry["reason"] == "vacuous_assumptions" and "up to 1 per thread" in entry["detail"], p
            p = tmc("--fail-on-vacuous")
            assert p.returncode == 10 and p.stdout == "FAIL idle (vacuous, spurious-wakeups<=1)\n", p


def check_fallback():
    """CBMC has no such limit, so its verdict must not stand in for a limited one, however the limit was requested."""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "t.c").write_text(PRELUDE + OPEN)
        (work / "bin").mkdir()
        for name in ("cbmc", "goto-cc", "goto-instrument", "cadical"):
            tool = work / "bin" / name
            tool.write_text(f"#!/bin/sh\necho {name} >>'{work}/called'\necho 6.11.0\n")
            tool.chmod(0o755)
        path = f"{work / 'bin'}:{os.environ['PATH']}"
        for options, env in ((limit(1), {}), ((), {"TMC_MAX_SPURIOUS_WAKEUPS": "1"}), ((), {"TMC_MAX_SPURIOUS_WAKEUPS": "0"})):
            p = subprocess.run([TMC, "--engine", "auto", *options, "t.c", "open_entry"], cwd=work, text=True,
                               capture_output=True, timeout=60, env=dict(os.environ, PATH=path, **env))
            assert p.returncode == 124 and "UNKNOWN open_entry" in p.stdout and "fallback" not in p.stderr, (env, p)
            assert not (work / "called").exists(), (env, p)
        # Without a limit the same entry does reach the tools.
        p = subprocess.run([TMC, "--engine", "auto", "t.c", "open_entry"], cwd=work, text=True, capture_output=True,
                           timeout=60, env=dict(os.environ, PATH=path))
        assert "CBMC fallback for open_entry" in p.stderr and (work / "called").exists(), p


heap, wanted = heap_source()
jobs = [lambda: expect_all(heap, wanted),
        lambda: expect_all(SHARED, {"shared_good": 0, "shared_wrong": 10, "shared_race": 10, "shared_other": 10}),
        lambda: expect(WAITING, "loop", 10, contains="unwinding assertion"),
        lambda: expect(WAITING, "once", 10, contains="assertion"),
        check_reporting, check_vacuous, check_fallback]
for value in (1, 2, 3):
    jobs += [lambda v=value: expect(WAITING, "loop", 0, *limit(v)),
             lambda v=value: expect(WAITING, "once", 10, *limit(v), contains="assertion"),
             # A signal that does not establish the predicate is a lost wakeup, not a spurious one.
             lambda v=value: expect(WAITING, "unset", 10, *limit(v), contains="deadlock"),
             lambda v=value: expect(WAITING, "unset_once", 10, *limit(v), contains="assertion"),
             lambda v=value: expect(WAITING, "timed_once", 10, *limit(v), contains="assertion")]
# With no spurious wakeup at all, only defects that need one disappear; a timeout is not a spurious wakeup.
jobs += [deadlock_reasons, lambda: expect(WAITING, "loop", 0, *limit(0)), lambda: expect(WAITING, "unset", 10, *limit(0), contains="deadlock"),
         lambda: expect(WAITING, "unset_once", 10, *limit(0), contains="assertion"),
         lambda: expect(WAITING, "timed_once", 10, *limit(0), contains="assertion")]
parallel(jobs)
print(f"Heap synchronization and spurious wakeup checks passed {len(wanted)} + {len(jobs) - 1}")
