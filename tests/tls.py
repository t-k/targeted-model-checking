"""スレッド固有の初期化、ポインタの共有と終了時の生存期間を検査する。"""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def check(source, error=""):
    with tempfile.TemporaryDirectory() as work:
        src = Path(work)/"local.c"
        src.write_text('#include <pthread.h>\n#define A(x) __CPROVER_assert(x,"local")\n'+source)
        p = subprocess.run([tmc,"--engine","independent","--stats",src,"check"],cwd=work,
                           env=dict(os.environ,PATH="/bin:/usr/bin"),timeout=20,capture_output=True,text=True)
        out = p.stdout+p.stderr
        assert p.returncode == (10 if error else 0) and (error or "PASS check") in out,(source,out)
        return out


for row in (root/"build/tls.tsv").read_text().splitlines()[1:]:
    decl,value,finish,access = row.split()
    definition,ref,initial,changed = {
        "zero":("int x","x","0","7"),
        "scalar":("int x=17","x","17","9"),
        "array":("int x[3]={3,4,5}","x[1]","4","6"),
        "pointer":("int *x=&a","x","&a","&b"),
    }[value]
    global_decl = ("__thread " if decl=="gnu" else "_Thread_local ")+definition+";"
    local_decl = ""
    if decl=="block":
        local_decl = "static "+global_decl
        global_decl = ""
    ty = "int *" if value=="pointer" else "int"
    helper = f"{ty} *slot(void){{{local_decl} return &{ref};}}"
    if access=="helper" or decl=="block":
        ref = "(*slot())"
    else:
        helper = ""
    end = "return p;" if finish=="normal" else "pthread_exit(p);"
    check(f"""int a,b;
{global_decl}
{helper}
void *run(void *p){{ A({ref}=={initial}); {ref}={changed}; A({ref}=={changed}); {end} }}
void check(void){{
  pthread_t t;
  A({ref}=={initial}); {ref}={changed};
  pthread_create(&t,0,run,0);
  {ref}={initial};
  pthread_join(t,0);
  A({ref}=={initial});
}}""")

base = "_Thread_local int x=11;\n"
for end in ("return &x;", "pthread_exit(&x);"):
    check(base+f"""void *run(void *p){{{end}}}
void check(void){{pthread_t t;void *q;pthread_create(&t,0,run,0);pthread_join(t,&q);A(*(int*)q==11);}}""",
          "invalid read")
cross = base+"""int *address(void){return &x;}
void *run(void *p){A(p!=&x); *(int*)p=42; A(x==11);return p;}
void check(void){pthread_t t;pthread_create(&t,0,run,address()); ACTION pthread_join(t,0); A(x==42);}"""
check(cross.replace("ACTION",""))
check(cross.replace("ACTION","x=9;"),"data race")
check(base+"""void *run(void *p){x=8;return p;}
void check(void){pthread_t t;pthread_create(&t,0,run,0);pthread_join(t,0);A(x==8);}""","assertion")
check(base+"""void *run(void *p){A(x==11);x=9;return p;}
void check(void){pthread_t a,b;pthread_create(&a,0,run,0);pthread_create(&b,0,run,0);
pthread_join(a,0);pthread_join(b,0);A(x==11);}""")

# 本体とヘルパーの両方で更新しても、他のスレッドから観測できない。
def paths(n):
    out = check("_Thread_local unsigned value; void update(void){"+"++value;"*n+
                f'A(value=={n});'+"} void *run(void *p){update();return p;}"
                "void check(void){pthread_t t;pthread_create(&t,0,run,0);update();pthread_join(t,0);}")
    return int(out.split(" paths=")[1].split()[0])


assert paths(1)==paths(12)
check(base+"""int *public;
void *run(void *p){*public=88;return p;}
void check(void){pthread_t t;public=&x;pthread_create(&t,0,run,0);x=3;pthread_join(t,0);}""","data race")
check("""_Thread_local _Atomic int x=1;
void *run(void *p){x=8;return p;}
void check(void){pthread_t t;pthread_create(&t,0,run,0);pthread_join(t,0);A(x==1);}""")
check("""void *run(void *p){*(int*)p=88;return p;}
void check(void){int local=0;pthread_t t;pthread_create(&t,0,run,&local);local=3;pthread_join(t,0);}""","data race")
print("TLS initializers, address escape, isolation and lifetime passed")
