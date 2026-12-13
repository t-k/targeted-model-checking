"""Verify standalone execution independent of CBMC and cross-check verdicts on identical inputs."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()


def check(source, code=0, name="check", bound=8, reference=True, extra=()):
    case.write_text(source)
    args = [tmc, "--engine", "llvm", "--stats", "--timeout-ms", "15000",
            "--unwind", str(bound), *extra, case, name]
    p = run(args, cwd=tmp, env=env, capture_output=True, text=True)
    assert p.returncode == code, (source, p)
    assert not (work/"cbmc-invoked").exists()
    expected = {0: ("PASS ", "HIT "), 10: ("FAIL ",), 124: ("UNKNOWN",), 2: ("",)}
    assert any(t in p.stdout+p.stderr for t in expected[code]), p
    if reference:
        r = run(["cbmc", case, "--function", name, "--unwind", str(bound), "--unwinding-assertions",
                 "--slice-formula"], cwd=work, capture_output=True, text=True, timeout=30)
        assert r.returncode == code, (source, r)
    return p.stdout+p.stderr


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work / "sample.c"
    mock = work / "cbmc"
    mock.write_text("#!/bin/sh\ntouch cbmc-invoked\nexit 2\n")
    mock.chmod(0o700)
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}")
    demo = (root / "examples/memory.c").read_text()
    check(demo, name="valid")
    assert "HIT valid" in check(demo, name="valid")
    assert "Trace" in check(demo, 10, "invalid")
    for row in (root/"build/ir.tsv").read_text().splitlines()[1:]:
        storage, access, index = row.split()
        pre = "static unsigned at(unsigned *a, unsigned i) {return a[i];}\n"
        decl = "unsigned a[3]={3,4,5};"
        if storage=="global":
            pre += decl
            decl = ""
        if storage=="record":
            decl = "struct R {unsigned a[3];} r={{3,4,5}}; unsigned *a=r.a;"
        idx = {"zero":"0","last":"2","past":"3","symbolic":"(n%3u)"}[index]
        op = {"read":"unsigned y=a[i];", "write":"a[i]=3u+i;unsigned y=a[i];",
              "call":"unsigned y=at(a,i);"}[access]
        check(pre + "void check(unsigned n){" + decl + "unsigned i="+idx+";"+op+
              '__CPROVER_assert(y==3u+i,"element");}', 10 if index=="past" else 0)

    def body(code):
        return "void check(unsigned n){" + code + "}"

    check(body('unsigned a=1,b=2;unsigned *p=n?&a:&b; *p=3; __CPROVER_assert((n?a:b)==3,"alias");'))
    check(body('int *p=0; *p=2;'), 10)
    check(body('unsigned a[2];a[1]=n;unsigned *p=a+2;__CPROVER_assert(*(p-1)==n,"last");'))
    check(body('unsigned a[3];for(unsigned i=0;i<3;i++){a[i]=n+i;}__CPROVER_assert(a[2]==n+2u,"loop");'))
    check(body('unsigned a[3];for(unsigned i=0;i<3;i++){a[i]=n+i;}'), 10, bound=2)
    check(body('unsigned a[3]={0};__CPROVER_assume(n<3);a[n]=2;__CPROVER_assert(a[n]==1,"read");'),10)
    check('int plus(int x){return x+1;} void check(int n){int y=plus(n);}', 10)
    check(body('unsigned q=5/n;'), 10)
    check(body('unsigned q=1u<<n;'), 10)
    check('#include <assert.h>\n'+body('assert(n!=0);'), 10)
    check('#include <stdlib.h>\n'+body('int *p=malloc(sizeof(int)); if(p){*p=3;free(p);}'))
    check('#include <stdlib.h>\n'+body('int *p=malloc(sizeof(int)); if(p){free(p);*p=3;}'),10)
    check('#include <stdlib.h>\n'+body('int *p=malloc(sizeof(int)); if(p){free(p);free(p);}'),10)
    check(body('int *p; {int x=0; p=&x;} *p=3;'),10,reference=False)
    check('int *bad(void){int x=0;return &x;}void check(void){*bad()=1;}',10,reference=False)
    check('extern int other(int);'+body('int x=other(n);'),124,reference=False)
    check('void check(unsigned *p){*p=1;}',124,reference=False)
    check('void check(double x){__CPROVER_assert(x==x,"nan");}',10)
    check('unsigned rec(unsigned x){if(!x)return 1;return rec(x-1);}'
          +body('__CPROVER_assert(rec(2)==1,"rec");'))
    check('extern unsigned nondet_uint(void);'+body('unsigned x=nondet_uint(); __CPROVER_assert(x==0,"nd");'),10)
    source='extern unsigned twice(unsigned);'+body('__CPROVER_assert(twice(n)==2*n,"link");')
    helper=work/"helper.c"
    helper.write_text("unsigned twice(unsigned x){return x+x;}")
    check(source,extra=("--unit",helper),reference=False)
    helper.write_text("unsigned twice(unsigned x){return x;}")
    check(source,10,extra=("--unit",helper),reference=False)
print("LLVM memory, arithmetic, calls, linking and CBMC comparison passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"regress.c"
    check('void check(void){\n#ifdef __CPROVER__\n__CPROVER_assert(0,"bad");\n#endif\n}',10)
    check('void check(void){int a;int *p=&a;unsigned low;__builtin_memcpy(&low,&p,4);'
          '__CPROVER_assert(low==0,"addr");}',124,reference=False)
    check('void check(void){int a=4;int *p=&a;int *q;__builtin_memcpy(&q,&p,sizeof(p));'
          '__CPROVER_assert(*q==4,"copied");}',reference=False)
    check('struct S{int a[1],b;}; void check(void){struct S s;int *p=s.a;p[1]=1;}',10,reference=False)
    check('struct S{int a[2],b;}; void check(void){struct S s;int *p=s.a;p[1]=1;'
          '__CPROVER_assert(s.a[1]==1,"last");}')
    check('void check(void){int m[2][2]; int *p=m[0]; p[2]=1;}',10,reference=False)
    check('void check(void){int m[2][2]; int *p=m[1]; p[1]=1;'
          '__CPROVER_assert(m[1][1]==1,"row");}')
    check('void check(void){int a[2];int *q=a; *q=42; int *p=q+1;'
          '__CPROVER_assert(p-1==q,"same");}')
print("Conditional checks, provenance and subobject bounds passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"merge.c"
    branches = "".join(f"if(n & {1<<i}u){{v={i}u;}}" for i in range(24))
    out=check(body('unsigned v=0u;'+branches+'__CPROVER_assert(v<=23u,"join");'))
    assert "joins=24" in out and "paths=1 " in out, out
    check(body('unsigned v=0u;'+branches+'__CPROVER_assert(v<23u,"bad join");'),10)
    check(body('int a,b; int *p; if(n){p=&a;}else{p=&b;} *p=7;'
               '__CPROVER_assert((n?a:b)==7,"merged pointer");'))
    check(body('int a,b; int *p; if(n){p=&a;}else{p=&b;} *p=7;'
               '__CPROVER_assert((n?a:b)!=7,"merged pointer");'),10)
    check(body('unsigned a[1];unsigned *p=a; if(n){p[1]=1;}else{*p=2;}'),10)
    check(body('unsigned a[1];unsigned *p=a; if(n){p[0]=1;}else{p[1]=2;}'),10)
print("IR branch merging and both-side safety checks passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"program.c"
    case.write_text((root/"examples/memory.c").read_text())
    mock = work/"cbmc"
    mock.write_text("#!/bin/sh\ntouch cbmc-invoked\nexit 2\n")
    mock.chmod(0o700)
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}")
    for args in [[], ["--engine", "independent"]]:
        r=run([tmc,*args,case,"valid","invalid"],cwd=tmp,env=env,text=True,capture_output=True)
        assert r.returncode==10 and "FAIL invalid" in r.stdout and not (work/"cbmc-invoked").exists(),r
    r=run([tmc,"--engine","independent","-D__CPROVER__","--unwind","9","--unit",
           root/"src/reuse.c",root/"tests/kernel.c"],cwd=tmp,env=env,text=True,capture_output=True)
    assert r.returncode==0 and not (work/"cbmc-invoked").exists(),r
print("Standalone CLI and TMC's own C kernel passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"dispatch.c"
    functions = """typedef unsigned (*Op)(unsigned);
    unsigned inc(unsigned x){return x+1u;}
    unsigned dec(unsigned x){return x-1u;}
    unsigned apply(Op f,unsigned x){return f(x);}
    """
    for declaration, selection in [("", "Op f=n?inc:dec;"),
                                   ("Op ops[2]={dec,inc};", "Op f=ops[n!=0];")]:
        source = functions+declaration
        check(source+body(selection+'__CPROVER_assert(apply(f,n)==(n?n+1u:n-1u),"choice");'))
        for result in ["n+1u","n-1u"]:
            check(source+body(selection+f'__CPROVER_assert(apply(f,n)=={result},"wrong");'),10)
    check(functions+body("Op f=n?inc:0; apply(f,n);"),10)
    check(functions+body("Op f=n?inc:0; if(f)apply(f,n);"))
    check(functions+"extern unsigned missing(unsigned);"+body("apply(missing,n);"),124,reference=False)
    check(functions+"int wrong(void){return 0;}"+body("apply((Op)wrong,n);"),124,reference=False)
print("Guarded callback dispatch passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"transfer.c"
    for row in (root/"build/transfer.tsv").read_text().splitlines()[1:]:
        fn, count, storage = row.split()
        pre="#include <string.h>\n"
        decl="unsigned char a[4]={0}, b[4]={1,2,3,4};"
        if storage=="global":
            pre+=decl
            decl=""
        length={"zero":"0","symbolic":"n%5","full":"4","past":"5"}[count]
        value, src = ("7","7") if fn=="memset" else ("i+1","b")
        code = decl+f"unsigned k={length}, i=(n/5)%4; {fn}(a,{src},k);"
        check(pre+body(code+f'__CPROVER_assert(a[i]==(i<k?{value}:0),"bytes");'),10 if count=="past" else 0)
    pre="#include <string.h>\n"
    for fn, status in [("memmove",0),("memcpy",10)]:
        check(pre+body("char a[4]={1,2,3,4}; unsigned k=n%4;"+fn+'(a+1,a,k);'
                       '__CPROVER_assert(a[3]==(k==3?3:4),"overlap");'),status)
    check(pre+body('int x=2;int *p=&x,*q=0; unsigned k=n?sizeof(p):0; memcpy(&q,&p,k);'
                   '__CPROVER_assert(n?*q==2:q==0,"tag");'),reference=False)
    check(pre+body('char a[4]={0};memset(a,1,n%5);__CPROVER_assert(a[3]==0,"changed");'),10)
print("Range updates, overlap and pointer transfers passed")

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    case = work/"forward.c"
    env = dict(os.environ,PATH="/usr/bin:/bin")
    for row in (root/"build/forward.tsv").read_text().splitlines()[1:]:
        change, width, verdict = row.split()
        action, expected = {
            "same": ("","0x12345678u"),
            "partial": ("p[0]=1;","0x12345601u"),
            "fill": ("memset(&x,7,4);","0x07070707u"),
            "branch": ("if(n)x=2;","(n?2u:0x12345678u)"),
            "alias": ("unsigned *q=n?&x:&y;*q=3;","(n?3u:0x12345678u)"),
        }[change]
        read, value = {"word":("x",expected),"first":("p[0]",f"({expected}&255u)"),
                       "last":("p[3]",f"({expected}>>24)")}[width]
        op = "==" if verdict=="right" else "!="
        result = check(f"""#include <string.h>
void check(unsigned n){{ unsigned x=0x12345678u,y=0;unsigned char *p=(unsigned char*)&x;
{action} __CPROVER_assert({read}{op}{value},"value");}}""",0 if verdict=="right" else 10)
        if (change,width,verdict)==("same","word","right"):
            assert "forwarded=" in result and "forwarded=0 " not in result,result
    check('void check(void){int n=7;int *p=&n;__CPROVER_assert(*p==7,"pointer");}')
    check('void check(void){int n=7;int *p=&n;unsigned long x=*(unsigned long*)&p;'
          '__CPROVER_assert(x!=0,"bytes");}',124,reference=False)
print("Forwarding through scalar writes and invalidation passed")
