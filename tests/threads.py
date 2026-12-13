"""逐次一貫なアトミック操作とスレッドの実行順序を検査する。"""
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
check(atomic+'void check(void){atomic_store_explicit(&n,1,memory_order_relaxed);}',124)
check(atomic+'void check(void){unsigned y=atomic_load_explicit(&n,memory_order_acquire);}',124)
check(atomic+'void check(void){atomic_store(&n,1); __CPROVER_assert(n==2,"wrong");}',10)
print("Sequentially consistent atomics and weak compare-exchange passed",flush=True)
