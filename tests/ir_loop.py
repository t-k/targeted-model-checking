"""Cross-check LLVM loop summaries against full CBMC unrolling on small inputs."""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(source, code=0, ref=True, summary=True, name="check", mode="batch"):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"test.c"
        path.write_text(source)
        args = [tmc, "--engine", "llvm", "--induct", "--stats", "--timeout-ms", "10000", path, name]
        p = subprocess.run(args, cwd=tmp, text=True, capture_output=True,
                           env=dict(os.environ, TMC_CLANG=mode, PATH="/usr/bin:/bin"))
        assert p.returncode==code, (source,p)
        if summary:
            assert "induction=1 " in p.stderr,p
        if summary is False:
            assert "induction=0 " in p.stderr,p
        if code:
            assert "Trace for" in p.stdout and not list((Path(tmp)/".tmc").glob("*.ir")),p
        if ref:
            r = subprocess.run(["cbmc",path,"--function",name,"--unwind","8","--unwinding-assertions",
                                "--slice-formula"],cwd=tmp,capture_output=True,text=True,timeout=20)
            assert r.returncode==code,(source,r.stdout[-600:],r.stderr)
        return p.stdout+p.stderr


rows = (root/"build/ir_loop.tsv").read_text().splitlines()[1:]
for row in rows:
    direction, step, target, expect = row.split()
    stride = {"one":1, "two":2, "three":3}[step]
    shape = (f"unsigned i=0;i<{6*stride}u;i+={stride}u" if direction=="up" else
             f"unsigned i={6*stride}u;i>0;i-={stride}u")
    pre, location, arg = {
        "pointer": ("unsigned a;","*p","&a"),
        "global": ("unsigned g;unsigned a;","g","&a"),
        "field": ("struct S {unsigned b,v;} a;", "*p","&a.v")
    }[target]
    assertion = f'__CPROVER_assert(i!={4*stride}u,"late");' if expect=="late" else ""
    src = f"""{pre}
void count(unsigned *p,unsigned seed){{{location}=seed;
for({shape}){{{assertion}{location}+=7u;}}
__CPROVER_assert({location}==seed+{41 if expect=="final" else 42}u,"total");}}
void check(unsigned seed){{count({arg},seed);}}"""
    check(src, 0 if expect=="exact" else 10)
print("LLVM induction differential cases passed",len(rows))

demo=(root/"examples/ir_loop.c").read_text()
for mode in ("batch","external"):
    check(demo,ref=False,mode=mode)
    assert "iteration" in check(demo,10,False,name="late",mode=mode)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"loop.c"
        path.write_text(demo)
        for options,code,verdict in [(["--induct"],0,"PASS"),([],10,"unwinding assertion"),
                                     (["--induct"],0,"HIT")]:
            p=subprocess.run([tmc,"--engine","independent","--unwind","3",*options,path,"check"],
                             cwd=tmp,capture_output=True,text=True,env=dict(os.environ,TMC_CLANG=mode))
            assert p.returncode==code and verdict in p.stdout,p

check('void check(void){unsigned x=1;for(unsigned i=0;i<6;i++){x+=x;}'
      '__CPROVER_assert(x==64,"nonlinear");}', summary=False)
check('void check(void){unsigned a[5];for(unsigned i=0;i<5;i++){a[i]=i;}'
      '__CPROVER_assert(a[4]==4,"moving");}',summary=False)
check('void check(void){unsigned x=0;for(unsigned i=0;i<6;i++){x+=i==4?2u:1u;}'
      '__CPROVER_assert(x==6,"changed");}',10,summary=False)
check('void check(void){unsigned x=0;for(unsigned i=0;i<0;i++){__CPROVER_assert(0,"unreachable");}}',
      summary=None)
check('void check(void){unsigned x=0;for(unsigned i=0;i<6;i++){x+=i;}'
      '__CPROVER_assert(x==15,"sum");}')
check('void f(unsigned *a,unsigned *b){for(unsigned i=0;i<6;i++){*a+=2u;*b+=3u;}}'
      'void check(void){unsigned x=0;f(&x,&x);__CPROVER_assert(x==30,"alias");}')
print("LLVM induction cache, counterexamples, alias and fallback passed")

check('void check(int n){int x=0;for(int i=0;i<n;++i){x++;}'
      '__CPROVER_assert(x==(n>0?n:0),"signed");}',ref=False)
check('void check(void){int x=-3;for(int i=-4;i<=1;i++){x+=2;}'
      '__CPROVER_assert(x==9,"signed");}')
check('void check(void){int x=2147483645;for(int i=0;i<4;i++){x+=1;}}',10)
out = check('void check(void){int x=0;for(int i=0;i<1100000000;++i){x+=2;}}',10,False)
assert "UBSan" in out and "iteration" in out,out
check('#include <assert.h>\nvoid check(void){unsigned x=0;for(unsigned i=0;i<6;i++){assert(i!=5u);x++;}}',10)
check('void check(void){unsigned x=0;for(unsigned i=0;i<6;i++){if(i==3)break;x++;}'
      '__CPROVER_assert(x==3,"break");}',summary=False)
check('void check(void){unsigned long long i=0,x=1;while(i<8589934592ull){x+=5ull;i++;}'
      '__CPROVER_assert(x==42949672961ull,"large");}',ref=False)
check('void check(void){unsigned n=6,i=0;while(i<n){n--;i++;}'
      '__CPROVER_assert(i==3,"changing limit");}')
check('void check(void){unsigned i=4294967294u;while(i!=2u){i++;}'
      '__CPROVER_assert(i==2u,"wrap");}')
check('void check(void){unsigned a=0;for(unsigned i=0;i<4;i++){a+=2;*(unsigned char*)&a=0;}'
      '__CPROVER_assert(a==0,"partial overlap");}',summary=False)
print("Signed loops, checked arithmetic, 64-bit counters and exits passed")

rows = (root/"build/stride.tsv").read_text().splitlines()[1:]
for row in rows:
    direction, compare, moving, expect = row.split()
    up = direction == "up"
    distance = (5 if compare=="inclusive" else 6) * (5 if moving=="both" else 3)
    a, b = (10,10+distance) if up else (10+distance,10)
    op = {"ne":"!=", "strict":"<" if up else ">", "inclusive":"<=" if up else ">="}[compare]
    left = "" if moving=="right" else f'a{"+" if up else "-"}=3u;'
    right = "" if moving=="left" else f'b{"-" if up else "+"}={2 if moving=="both" else 3}u;'
    test = '__CPROVER_assert(k!=5,"late");' if expect=="late" else ""
    check(f'void check(void){{unsigned a={a},b={b},k=0;while(a{op}b){{{left}{right}{test}++k;}}'
          f'__CPROVER_assert(k=={5 if expect=="final" else 6},"count");}}',0 if expect=="exact" else 10)
print("Relative stride differential cases passed",len(rows))
for name in ("check","inward"):
    check((root/"examples/stride.c").read_text(),ref=False,name=name)
assert 'unwinding assertion' in check('void check(void){unsigned i=0;while(i!=3u)i+=2;}',10,False,summary=False)
check('void check(void){unsigned i=5;while(i!=5u){i+=6;__CPROVER_assert(0,"zero");}}',summary=None)
check('void check(void){unsigned long long i=0,k=0;while(i!=1ull){i+=3ull;++k;}'
      '__CPROVER_assert(k==12297829382473034411ull,"inverse");}',ref=False)
out = check('void check(void){unsigned i=0,k=0;while(i!=2u){i+=6;++k;'
      '__CPROVER_assert(k!=715827883u,"late");}}',10,False)
assert "iteration = #x2aaaaaaa" in out,out
check('void check(unsigned n){unsigned i=0;while(i!=n)i+=3u;'
      '__CPROVER_assert(i==n,"symbolic");}',ref=False)
check('void check(void){int a=-5,b=6;while(a<b){++a;--b;}'
      '__CPROVER_assert(a==1 && b==0,"signed");}')
