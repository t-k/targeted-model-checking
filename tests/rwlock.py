"""Verify exclusion, sharing, synchronization, and lifecycle violations for pthread_rwlock_* and pthread_once."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
header = '#include <pthread.h>\n#include <errno.h>\n#define A(x) __CPROVER_assert((x), "rwlock")\n'

def check(source, code=0, reason=""):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "rw.c"
        path.write_text(header + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", "--timeout-ms", "15000", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        return output

rows = (root / "build/rwlock.tsv").read_text().splitlines()[1:]
for row in rows:
    init, pattern, outcome = row.split()
    fail = outcome == "fail"
    decl = "pthread_rwlock_t rw = PTHREAD_RWLOCK_INITIALIZER;" if init == "static" else "pthread_rwlock_t rw;"
    setup = "" if init == "static" else "pthread_rwlock_init(&rw, 0);"
    teardown = "" if init == "static" else "pthread_rwlock_destroy(&rw);"
    if pattern == "readers":
        src = decl + f"""
unsigned shared = 7;
void *reader(void *p) {{
    (void)p;
    pthread_rwlock_rdlock(&rw);
    unsigned v = shared;
    pthread_rwlock_unlock(&rw);
    A(v == {8 if fail else 7});
    return 0;
}}
void check(void) {{
    {setup}
    pthread_t t1, t2;
    pthread_create(&t1, 0, reader, 0);
    pthread_create(&t2, 0, reader, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
    {teardown}
}}"""
    elif pattern == "writer_reader":
        src = decl + f"""
unsigned shared = 0;
void *writer(void *p) {{
    (void)p;
    pthread_rwlock_wrlock(&rw);
    shared += 1;
    pthread_rwlock_unlock(&rw);
    return 0;
}}
void check(void) {{
    {setup}
    pthread_t t1, t2;
    pthread_create(&t1, 0, writer, 0);
    pthread_create(&t2, 0, writer, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
    A(shared == {1 if fail else 2});
    {teardown}
}}"""
    elif pattern == "try":
        src = decl + f"""
void check(void) {{
    {setup}
    A(pthread_rwlock_rdlock(&rw) == 0);
    A(pthread_rwlock_tryrdlock(&rw) == 0);
    A(pthread_rwlock_trywrlock(&rw) == {0 if fail else "EBUSY"});
    A(pthread_rwlock_unlock(&rw) == 0);
    A(pthread_rwlock_unlock(&rw) == 0);
    {teardown}
}}"""
    else:
        src = f"""
pthread_once_t once_ctl = PTHREAD_ONCE_INIT;
unsigned inits = 0, val = 0;
void init_fn(void) {{ inits += 1; val = 42; }}
void *worker(void *p) {{
    (void)p;
    pthread_once(&once_ctl, init_fn);
    A(val == {41 if fail else 42});
    return 0;
}}
void check(void) {{
    pthread_t t1, t2;
    pthread_create(&t1, 0, worker, 0);
    pthread_create(&t2, 0, worker, 0);
    pthread_join(t1, 0); pthread_join(t2, 0);
    A(inits == 1 && val == 42);
}}"""
    check(src, 10 if fail else 0)
print("RwLock and pthread_once PICT cases passed", len(rows))

# Detect lifecycle and ownership violations.
check("pthread_rwlock_t rw=PTHREAD_RWLOCK_INITIALIZER; void check(void){pthread_rwlock_unlock(&rw);}", 10, "rwlock unlock without ownership")
check("pthread_rwlock_t rw; void check(void){pthread_rwlock_init(&rw,0); pthread_rwlock_wrlock(&rw); pthread_rwlock_destroy(&rw);}", 10, "destroy locked rwlock")
check("pthread_rwlock_t rw=PTHREAD_RWLOCK_INITIALIZER; void check(void){pthread_rwlock_wrlock(&rw); pthread_rwlock_rdlock(&rw);}", 10, "rwlock self deadlock")
check("pthread_rwlock_t rw=PTHREAD_RWLOCK_INITIALIZER; void check(void){pthread_rwlock_rdlock(&rw); pthread_rwlock_wrlock(&rw);}", 10, "rwlock self deadlock")
# Detect data races (readers writing shared state without an exclusive rwlock).
check("""
pthread_rwlock_t rw=PTHREAD_RWLOCK_INITIALIZER;
unsigned shared=0;
void *w(void *p){(void)p; pthread_rwlock_rdlock(&rw); shared=1; pthread_rwlock_unlock(&rw); return 0;}
void check(void){pthread_t t1,t2; pthread_create(&t1,0,w,0); pthread_create(&t2,0,w,0); pthread_join(t1,0); pthread_join(t2,0);}
""", 10, "data race")
# Flag automatic-storage pthread_once_t as POSIX UB, and initialize TLS pthread_once_t once per thread.
check("void f(void){} void check(void){pthread_once_t c=PTHREAD_ONCE_INIT; pthread_once(&c,f);}", 10, "pthread_once non-static storage")
check("""
_Thread_local pthread_once_t tls_once=PTHREAD_ONCE_INIT;
_Thread_local unsigned tls_inits=0;
void tls_init(void){ tls_inits+=1; }
void *tls_w(void *p){
    (void)p;
    pthread_once(&tls_once,tls_init);
    pthread_once(&tls_once,tls_init);
    A(tls_inits==1);
    return 0;
}
void check(void){
    pthread_t t1,t2;
    pthread_create(&t1,0,tls_w,0);
    pthread_create(&t2,0,tls_w,0);
    pthread_join(t1,0); pthread_join(t2,0);
}""")
# If the initializing thread calls pthread_exit while another waits in pthread_once, the waiter can retry and finish.
check("""
pthread_once_t once_ctl=PTHREAD_ONCE_INIT;
unsigned calls=0, done=0;
void init_fn(void){
    calls+=1;
    if(calls==1) pthread_exit(0);
    done=1;
}
void *w(void *p){(void)p; pthread_once(&once_ctl,init_fn); return 0;}
void check(void){
    pthread_t t1,t2;
    pthread_create(&t1,0,w,0);
    pthread_create(&t2,0,w,0);
    pthread_join(t1,0); pthread_join(t2,0);
    A(calls==2 && done==1);
}""")
print("RwLock lifecycle, deadlock and data race checks passed")
