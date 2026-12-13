"""Check sequentially consistent atomic operations and thread execution orderings."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def check(source, status=0, reference=False):
    with TemporaryDirectory() as work:
        path = Path(work)/"case.c"
        path.write_text(source)
        p = run([tmc,"--engine","independent","--stats","--timeout-ms","15000",path,"check"],
                cwd=work,capture_output=True,text=True,env=dict(os.environ,PATH="/usr/bin:/bin"))
        assert p.returncode==status,(source,p)
        if reference:
            r=run(["cbmc",path,"--function","check","--unwind","8","--unwinding-assertions"],
                  cwd=work,capture_output=True,text=True,timeout=15)
            assert r.returncode==status,(source,r.stdout[-500:],r.stderr[-500:])
        if status:
            assert not list((Path(work)/".tmc").glob("*.slice"))
        return p.stdout+p.stderr


for op, symbol in [("add","+"),("sub","-"),("and","&"),("or","|"),("xor","^")]:
    for equality in ["==","!="]:
        check(f"""unsigned n;
void check(unsigned x){{ n=x; unsigned old=__atomic_fetch_{op}(&n,5u,__ATOMIC_SEQ_CST);
__CPROVER_assert(old==x && n{equality}(x{symbol}5u),"update");}}""",
              0 if equality=="==" else 10,True)
atomic = "#include <stdatomic.h>\natomic_uint n;\n"
check(atomic+"""void check(unsigned x){
atomic_store(&n,x);atomic_thread_fence(memory_order_seq_cst);
unsigned old=atomic_exchange(&n,3u);
__CPROVER_assert(old==x && atomic_load(&n)==3,"exchange");}""")
check(atomic+"""void check(unsigned x){
unsigned expect=2;atomic_store(&n,x);
_Bool ok=atomic_compare_exchange_strong(&n,&expect,7);
__CPROVER_assert(ok==(x==2) && n==(ok?7:x) && expect==x,"compare");}""")
check(atomic+"""void check(void){unsigned expect=0;
_Bool ok=atomic_compare_exchange_weak(&n,&expect,7);
__CPROVER_assert(ok,"spurious");}""",10)
check(atomic+'void check(void){atomic_store_explicit(&n,1,memory_order_relaxed);}',0)
check(atomic+'void check(void){unsigned y=atomic_load_explicit(&n,memory_order_acquire); (void)y;}',0)
check(atomic+'void check(void){atomic_store(&n,1); __CPROVER_assert(n==2,"wrong");}',10)
print("Sequentially consistent atomics and weak compare-exchange passed",flush=True)

# Independently compute reachable final values across all interleavings of small programs.
def outcomes(op, workers):
    def explore(total, stages):
        if not stages:
            return {total}
        results = set()
        for i, snapshot in enumerate(stages):
            rest = stages[:i]+stages[i+1:]
            if op=="split" and snapshot is None:
                results |= explore(total,rest+[total])
            else:
                results |= explore((total if snapshot is None else snapshot)+1,rest)
        return results
    return explore(0,[None]*workers)


header = "#include <pthread.h>\n#include <stdatomic.h>\n"
for row in (root/"build/threads.tsv").read_text().splitlines()[1:]:
    op, workers, expect = row.split()
    n = 1 if workers=="one" else 2
    test = {"exact":f"count=={n}", "bounded":f"count>=1 && count<={n}", "wrong":"count==0"}[expect]
    verdict = all({"exact":value==n,"bounded":1<=value<=n,"wrong":value==0}[expect]
                  for value in outcomes(op,n))
    decl = "atomic_uint count;"
    update = "atomic_fetch_add(&count,1);"
    if op=="split":
        update = "unsigned x=atomic_load(&count); atomic_store(&count,x+1);"
    if op=="mutex":
        decl = "unsigned count; pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;"
        update = "pthread_mutex_lock(&m); count++; pthread_mutex_unlock(&m);"
    program = header + decl + "void *worker(void *p){"+update+"return p;}void check(void){"
    program += "".join(f"pthread_t t{i};pthread_create(&t{i},0,worker,0);" for i in range(n))
    program += "".join(f"pthread_join(t{i},0);" for i in range(n))
    out=check(program+f'__CPROVER_assert({test},"counter");}}',0 if verdict else 10)
    if not verdict:
        assert "schedule" in out,out
    print(row,flush=True)
demo=(root/"examples/threads.c").read_text()
check(demo+"void check(void){exact();}")
check(demo+"void check(void){lost();}",10)
check(header+"""void *f(void *p){*(int *)p=42;return p;}
void check(void){int x=0; void *result; pthread_t t;
pthread_create(&t,0,f,&x);pthread_join(t,&result);
__CPROVER_assert(result==&x && x==42,"join");}""")
check(header+"""pthread_mutex_t m;void check(void){
pthread_mutex_init(&m,0);pthread_mutex_lock(&m);pthread_mutex_lock(&m);}""",10)
check(header+"""pthread_mutex_t m;void check(void){
pthread_mutex_init(&m,0);pthread_mutex_lock(&m);pthread_mutex_unlock(&m);pthread_mutex_destroy(&m);}""")
check(header+"""pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
void check(void){pthread_mutex_unlock(&m);}""",10)
check(header+"""void *f(void *x){return 0;}
void check(void){pthread_t t; pthread_create(&t,0,f,0);pthread_join(t,0);pthread_join(t,0);}""",10)
print("Thread scheduling, join and mutex checks passed")

plain = header + "unsigned shared; "
spawn = "pthread_t t;pthread_create(&t,0,worker,0);"
wait = "pthread_join(t,0);"
for child, parent, status in [
    ("shared=3;", "shared=4;", 10),
    ("shared=3;", "unsigned x=shared;", 10),
    ("unsigned x=shared;", "shared=4;", 10),
    ("unsigned x=shared;", "unsigned y=shared;", 0),
    ("shared=3;", "", 0)
]:
    source = plain+"void *worker(void *p){"+child+"return p;}void check(void){"+spawn+parent+wait+"}"
    out = check(source,status)
    if status:
        assert "data race" in out,out
publish = plain+"""atomic_uint ready;
void *worker(void *p){shared=42;atomic_store(&ready,1);return p;}
void check(void){"""+spawn+"""
if(atomic_load(&ready)){__CPROVER_assert(shared==42,"visible");}
"""+wait+"}"
check(publish)
check(publish.replace("if(atomic_load(&ready))","if(!atomic_load(&ready))").replace("shared==42","shared<=42"),10)
check(plain+"void *worker(void *p){*(unsigned char *)&shared=1;return p;}void check(void){"+
      spawn+"shared=5;"+wait+"}",10)
check(plain+"void *worker(void *p){shared=7;return p;}void check(void){shared=5;"+
      spawn+wait+'__CPROVER_assert(shared==7,"joined");}')
print("Thread synchronization and data races passed")

check(header+"""void *worker(void *x){
pthread_exit(x);}
void check(void){int x;void *r;pthread_t t;
pthread_create(&t,0,worker,&x);
__CPROVER_assert(!pthread_equal(t,pthread_self()),"identity");
pthread_join(t,&r);__CPROVER_assert(r==&x,"exit");}""")
check(header+"""pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
void check(void){pthread_mutex_lock(&m);
__CPROVER_assert(pthread_mutex_trylock(&m)!=0,"busy");pthread_mutex_unlock(&m);
__CPROVER_assert(pthread_mutex_trylock(&m)==0,"acquired");pthread_mutex_unlock(&m);}""")
check(header+"""atomic_uint n;void *worker(void *x){unsigned expect=0;
atomic_compare_exchange_strong(&n,&expect,1);return x;}
void check(void){"""+spawn+"""unsigned expect=0;
atomic_compare_exchange_strong(&n,&expect,2);"""+wait+"""
__CPROVER_assert(n==1 || n==2,"cas");}""")
check(header+"""atomic_uint n;void *worker(void *x){unsigned expect=0;
atomic_compare_exchange_weak(&n,&expect,1);return x;}
void check(void){"""+spawn+wait+'__CPROVER_assert(n==1,"weak");}',10)
check(plain+'void *worker(void *p){__CPROVER_atomic_begin();shared++;__CPROVER_atomic_end();return p;}'
      'void check(void){'+spawn+'worker(0);'+wait+'__CPROVER_assert(shared==2,"section");}')
check("void check(void){__CPROVER_atomic_begin();}",10)
check("void check(void){__CPROVER_atomic_end();}",10)
check("int i;void run(void){i++;}void check(void){__CPROVER_ASYNC_1: run();"
      '__CPROVER_assert(i==1,"unsupported");}',124)
print("Thread identity, exit, trylock, CAS and atomic sections passed")

# Independent synchronization is also required when a child reads the creator's handle variable.
handle = header+"""pthread_t t; atomic_uint ready;
void *worker(void *p){
if(atomic_load(&ready)) __CPROVER_assert(pthread_equal(t,pthread_self()),"handle");
return p;}
void check(void){pthread_create(&t,0,worker,0);atomic_store(&ready,1);pthread_join(t,0);}"""
check(handle)
assert "data race" in check(handle.replace("if(atomic_load(&ready))",""),10)
if os.uname().sysname=="Darwin":
    check(header+"pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;"
          "void check(void){pthread_mutex_init(&m,0);}",10)
check(header+"""pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
void check(void){pthread_mutex_destroy(&m);pthread_mutex_init(&m,0);
pthread_mutex_lock(&m);pthread_mutex_unlock(&m);}""")
print("Creator output and static mutex lifecycle passed")

cond = header + """pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
pthread_cond_t c=PTHREAD_COND_INITIALIZER;
int ready;
"""
for row in (root/"build/cond.tsv").read_text().splitlines()[1:]:
    init, notify, guard = row.split()
    setup = cond
    start = ""
    if init=="dynamic":
        setup = setup.replace("=PTHREAD_COND_INITIALIZER","")
        start = "pthread_cond_init(&c,0);"
    predicate = "if(!ready)" if guard=="predicate" else ""
    test = setup + f"""
void *worker(void *p){{
  pthread_mutex_lock(&m);
  ready=1;pthread_cond_{notify}(&c);ready=2;
  pthread_mutex_unlock(&m);
  return p;
}}
void check(void){{
  {start}
  pthread_t t;pthread_create(&t,0,worker,0);
  pthread_mutex_lock(&m);
  {predicate} pthread_cond_wait(&c,&m);
  __CPROVER_assert(ready!=1,"relock");
  pthread_mutex_unlock(&m);
  pthread_join(t,0);
  pthread_cond_destroy(&c);
  __CPROVER_assert(ready==2,"done");
}}"""
    if predicate:
        check(test)
        assert "assertion" in check(test.replace("ready!=1","ready==2"),10)
    else:
        assert "deadlock" in check(test,10)

def condition_error(body, message):
    assert message in check(cond+"void check(void){"+body+"}",10)

condition_error("pthread_cond_wait(&c,&m);","not owned")
condition_error("pthread_cond_destroy(&c);pthread_cond_signal(&c);","destroyed condition")
condition_error("pthread_mutex_lock(&m);pthread_cond_signal(&c);pthread_cond_wait(&c,&m);","deadlock")
check(cond+"void check(void){pthread_cond_destroy(&c);pthread_cond_init(&c,0);pthread_cond_signal(&c);}")
condition_error("pthread_mutex_lock(&m);pthread_cond_timedwait(&c,&m,0);","invalid deadline")
waiting = cond+"""pthread_mutex_t n=PTHREAD_MUTEX_INITIALIZER;
void *worker(void *p){pthread_mutex_lock(&m);ready=1;pthread_cond_wait(&c,&m);
pthread_mutex_unlock(&m);return p;}
void check(void){pthread_t t;pthread_create(&t,0,worker,0);pthread_mutex_lock(&m);
if(ready){ACTION;}else ready=2;
pthread_mutex_unlock(&m);pthread_join(t,0);}"""
waiting = waiting.replace("ready=1;pthread_cond_wait(&c,&m);","if(!ready){ready=1;pthread_cond_wait(&c,&m);}")
for action, reason in [("pthread_cond_destroy(&c)","awaited condition"),
                       ("pthread_mutex_lock(&n);pthread_cond_wait(&c,&n)","different mutex")]:
    assert reason in check(waiting.replace("ACTION",action),10)
print("Condition lifecycle, missed signals, spurious wakeups and reacquisition passed")

# When two threads are waiting and notified, waking only one cannot complete the join.
two = cond+"""
void *worker(void *p){
  pthread_mutex_lock(&m);
  if(!ready) pthread_cond_wait(&c,&m);
  pthread_mutex_unlock(&m);
  return p;
}
void check(void){
  pthread_t a,b;
  pthread_create(&a,0,worker,0); pthread_create(&b,0,worker,0);
  pthread_mutex_lock(&m);
  ready=1;
  pthread_cond_broadcast(&c);
  pthread_cond_destroy(&c);
  pthread_mutex_unlock(&m);
  pthread_join(a,0); pthread_join(b,0);
}"""
check(two)
assert "deadlock" in check(two.replace("pthread_cond_broadcast","pthread_cond_signal")
                          .replace("pthread_cond_destroy(&c);",""),10)
print("Multiple waiters and destruction before reacquisition passed")

# An expired timed waiter can still consume a signal meant for a normal waiter.
mixed = cond+"""#include <time.h>
void *waiter(void *p){
  pthread_mutex_lock(&m);
  if(!ready) pthread_cond_wait(&c,&m);
  pthread_mutex_unlock(&m);
  return p;
}
void *notify(void *p){
  pthread_mutex_lock(&m);
  pthread_cond_broadcast(&c);
  pthread_mutex_unlock(&m);
  return p;
}
void check(void){
  pthread_t a,b;
  struct timespec deadline={0,0};
  pthread_create(&a,0,waiter,0);
  pthread_mutex_lock(&m);
  ready=1;
  pthread_create(&b,0,notify,0);
  pthread_cond_timedwait(&c,&m,&deadline);
  pthread_mutex_unlock(&m);
  pthread_join(a,0); pthread_join(b,0);
}"""
check(mixed)
assert "deadlock" in check(mixed.replace("pthread_cond_broadcast","pthread_cond_signal"),10)
