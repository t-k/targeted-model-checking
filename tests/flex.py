"""Check trailing struct arrays against both enclosing object bounds and per-element bounds."""
import os
from pathlib import Path
import resource
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def no_core():
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))


def check(source, expected=0, reference=True, matrix=False, negative=False):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"tail.c"
        path.write_text("#include <stdlib.h>\n"+source)
        p = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","15000",path,"check"],
                           cwd=work,env=dict(os.environ,PATH="/bin:/usr/bin"),
                           text=True,capture_output=True,timeout=20)
        assert p.returncode == expected, (source,p)
        assert {0:"PASS check",10:"Trace for check",124:"UNKNOWN"}[expected] in p.stdout+p.stderr, p
        if reference:
            ref = subprocess.run(["cbmc",path,"--function","check","--unwind","8",
                                  "--unwinding-assertions","--slice-formula"],cwd=work,
                                 capture_output=True,text=True,timeout=20,preexec_fn=no_core)
            if matrix and ref.returncode == -6 and "simplify_expr.cpp:3374" in ref.stderr and "simplify_rec" in ref.stderr:
                print("CBMC matrix reference stopped in simplify_rec",flush=True)
                return
            if negative and ref.returncode == 10:
                assert ref.stdout.count(": FAILURE") == 1 and "negative: SUCCESS" in ref.stdout, ref.stdout
                assert "arithmetic overflow on signed - in p->a - q: FAILURE" in ref.stdout, ref.stdout
                print("CBMC accepted distance -2 but reported signed pointer subtraction overflow")
                return
            assert ref.returncode == expected, (source,ref.stdout[-600:],ref.stderr[-300:])


rows = (root/"build/flex.tsv").read_text().splitlines()[1:]
for row in rows:
    kind, length, position, use = row.split()
    element, field = {"byte":("unsigned char",""), "word":("unsigned",""),
                      "record":("struct Pair",".hi"), "row":("Row","[1]")}[kind]
    count = {"fixed":"3u","symbolic":"1+(n&3u)","empty":"0u"}[length]
    index = {"first":"0","last":"len-1","past":"len"}[position]
    expr = ("p->a" if use=="direct" else "saved")+f"[{index}]"+field
    source = ("struct Pair{unsigned lo,hi;};typedef unsigned Row[3];"
              f"typedef {element} E; struct F{{unsigned len;E a[];}};"
              f"void check(unsigned n){{unsigned len={count};"
              "struct F *p=malloc(sizeof *p+len*sizeof(E));__CPROVER_assume(p!=0);"
              "p->len=len;E *saved=p->a;"
              f'{expr}=42;__CPROVER_assert({expr}==42 && p->len==len,"same");free(p);}}')
    expected = 10 if length=="empty" or position=="past" else 0
    check(source,expected,matrix=kind=="row")
    if kind=="row":
        # Even when CBMC 6.11.0 aborts on 2D flexible arrays, cross-check with a struct of identical layout.
        wrapped = source.replace("typedef unsigned Row[3];","typedef struct {unsigned cell[3];} Row;")
        check(wrapped.replace("][1]", "].cell[1]"),expected)
print("Flexible member differential cases passed",len(rows),flush=True)

header = "struct F{unsigned len;unsigned a[];};"
prefix = header+"void check(unsigned n){struct F *p=malloc(sizeof *p+8);__CPROVER_assume(p!=0);"
check(prefix+'unsigned *q=p->a+2;__CPROVER_assert(q-p->a==2,"end");free(p);}')
check(prefix+'p->a[-1]=4;}',10,False)
check(prefix+'unsigned *q=p->a;free(p);*q=3;}',10,False)
check(prefix+'p->a[0]=n;struct F *q=realloc(p,sizeof *p+12);if(q){q->a[2]=7;'
      '__CPROVER_assert(q->a[0]==n && q->a[2]==7,"resize");free(q);}else free(p);}',reference=False)
check(header+'void check(void){struct F s={0};s.a[0]=1;}',10,False)
check(header+'struct F t={3,{7,8,9}};void check(void){__CPROVER_assert(t.a[2]==9,"global");}',reference=False)
check(header+'struct F t={3,{7,8,9}};void check(void){t.a[3]=1;}',10,False)
check('struct F{unsigned len;unsigned a[][3];};void check(void){struct F *p=malloc(sizeof *p+24);'
      'if(p)p->a[0][3]=1;}',10,False)
# Disallow referencing an incomplete trailing element even when its leading field fits in the remainder.
check('struct E{unsigned x,y;};struct F{unsigned len;struct E a[];};'
      'void check(void){struct F *p=malloc(sizeof *p+12);if(p)p->a[1].x=1;}',10,False)
check('struct F{unsigned len;unsigned a[0];unsigned end;};'
      'void check(void){struct F v;v.a[0]=0;}',124,False)
print("Flexible member subobject, lifetime, regrowth and partial element checks passed")

check(prefix+'unsigned *q=p->a+2;__CPROVER_assert(p->a-q==-2,"negative");free(p);}',negative=True)
check('void check(unsigned n){unsigned a[4];unsigned *p=a+(n&3);'
      '__CPROVER_assert(p-a==(n&3),"distance");}')
check('void check(void){unsigned a[4],b[4];__CPROVER_assert(a-b==0,"other");}',10,False)
check('void check(void){unsigned char a[12];unsigned *p=(unsigned *)a,*q=(unsigned *)(a+1);'
      '__CPROVER_assert(q-p==0,"inexact");}',10,False)
check('void check(void){unsigned a[4];__CPROVER_assert((unsigned long)a!=0,"address");}',124,False)
print("Pointer distances and unsupported address casts passed")

check('unsigned a[4];void check(void){unsigned *p=a+4;__CPROVER_assert(p-a==4,"global");}')
check('unsigned a[4];void check(void){unsigned *p=a;__CPROVER_assert(a-p==0,"global left");}')
check('unsigned a[4],b[4];void check(void){unsigned *p=b;__CPROVER_assert(p-a==0,"distinct");}',10,False)
check('unsigned a[4];void check(void){__CPROVER_assert((unsigned long)a!=0,"address");}',124,False)
print("Global array distances and unsupported address constants passed")
