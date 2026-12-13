"""Check absolute deadlines, notifications, and mutex release/reacquisition in independent mode."""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def check(body, worker="", error="", dynamic=False):
    init = "" if dynamic else "=PTHREAD_COND_INITIALIZER"
    source = f"""#include <errno.h>
#include <pthread.h>
#include <time.h>
#define A(x) __CPROVER_assert(x,"result")
pthread_cond_t c{init};
pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
int stage;
struct timespec shared;
void *run(void *p){{ {worker} return p; }}
void check(long x,long y){{ pthread_t t;
{"pthread_cond_init(&c,0);" if dynamic else ""}
{body}
}}"""
    with tempfile.TemporaryDirectory() as work:
        src = Path(work)/"wait.c"
        src.write_text(source)
        p = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","15000",src,"check"],
                           cwd=work,env=dict(os.environ,PATH="/bin:/usr/bin"),
                           capture_output=True,text=True,timeout=20)
        out = p.stdout+p.stderr
        assert p.returncode == (10 if error else 0) and (error or "PASS check") in out,(source,out)
        return out


lock = "pthread_mutex_lock(&m);"
unlock = "pthread_mutex_unlock(&m);"
spawn = "pthread_create(&t,0,run,0);"
join = "pthread_join(t,0);"
wait = "int r=pthread_cond_timedwait(&c,&m,&d);"
for row in (root/"build/timedwait.tsv").read_text().splitlines()[1:]:
    sec, nano, notify, init = row.split()
    s = {"past":-1,"epoch":0,"future":2147483647}[sec]
    ns = {"negative":-1,"zero":0,"one":1,"last":999999999,"invalid":1000000000}[nano]
    wrong = ns<0 or ns>=1000000000
    expired = s<0 or (s==0 and ns==0)
    result = "r==EINVAL" if wrong else "r==ETIMEDOUT" if expired else "r==0 || r==ETIMEDOUT"
    op = "" if notify=="none" else f"pthread_cond_{notify}(&c);"
    worker = lock+"stage=1;"+op+"stage=2;"+unlock
    body = f"struct timespec d={{{s},{ns}}};"+lock+spawn+wait+f"A({result});"
    body += ("A(stage==0);" if wrong else "A(stage!=1);") + unlock+join+"pthread_cond_destroy(&c);"
    check(body,worker,dynamic=init=="dynamic")

future = "struct timespec d={2147483647,0};"
for assertion in ("r==0","r==ETIMEDOUT"):
    check(future+lock+wait+f"A({assertion});"+unlock,error="assertion")
check("struct timespec d={0,0};"+lock+spawn+wait+"A(stage==0);"+unlock+join,
      lock+"stage=2;"+unlock,"assertion")
check("struct timespec d={x,y};"+lock+wait+"""
    if (y<0 || y>=1000000000) A(r==EINVAL);
    else if (x<0 || (x==0 && y==0)) A(r==ETIMEDOUT);
    else A(r==0 || r==ETIMEDOUT);
"""+unlock)
check("struct timespec d={0,0};"+wait,error="not owned")
check(future+lock+"pthread_cond_destroy(&c);"+wait,error="destroyed condition")
check(lock+spawn+"pthread_cond_timedwait(&c,&m,&shared);"+unlock+join,
      "shared.tv_nsec=1;","data race")
check(future+lock+spawn+wait+unlock+join,lock+"pthread_cond_destroy(&c);"+unlock,
      "destroying awaited condition")
check(future+lock+spawn+wait+unlock+join,lock+"pthread_cond_broadcast(&c);pthread_cond_destroy(&c);"+unlock)

# Repeated waits by the same worker yield independent outcomes.
for condition in ("a==b","a!=b"):
    check(future+lock+wait.replace("int r","int a")+wait.replace("int r","int b")+
          f"A({condition});"+unlock,error="assertion")

check(spawn+"int z=x && stage;"+join,"stage=2;","data race")
out = check(future+lock+spawn+wait+"A(r==0 || r==ETIMEDOUT);"+unlock+join,
            lock+"pthread_cond_signal(&c);"+unlock)
assert int(out.split("joins=")[1].split()[0]) > 0,out
check("struct timespec d={x,y};"+lock+spawn+wait+
      "if(y<0 || y>=1000000000) { A(r==EINVAL); A(stage==0); }"+unlock+join,
      lock+"stage=2;"+unlock)
# Even when expired, a waiter may consume a notification between mutex release and reacquisition.
check("struct timespec d={0,0};"+lock+spawn+wait+unlock+join,
      lock+"pthread_cond_destroy(&c);"+unlock,"destroying awaited condition")
check("static pthread_mutex_t locks[2]={PTHREAD_MUTEX_INITIALIZER,PTHREAD_MUTEX_INITIALIZER};"+
      spawn+"int z=1; pthread_mutex_t *p=&locks[x && z]; pthread_mutex_lock(p); pthread_mutex_unlock(p);"+join)
out = check(spawn+"A(x || stage==0);"+join)
assert int(out.split("joins=")[1].split()[0]) == 0,out
print("Timed wait outcomes, invalid deadlines, notification and reacquisition passed")
