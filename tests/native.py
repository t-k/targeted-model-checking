from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = root / "build/tmc"


def check(source, code=0, engine="native", bound="8", flags=(), entry="f", direct=True):
    case.write_text(source)
    args = [tmc, "--engine", engine, "--unwind", bound, "--stats", *flags, case, entry]
    p = subprocess.run(args, cwd=work, capture_output=True, text=True)
    assert p.returncode == code, (source, args, p)
    if direct:
        r = subprocess.run(["cbmc", case, "--function", entry, "--unwind", bound,
                            "--unwinding-assertions", "--slice-formula"], cwd=work, capture_output=True)
        assert r.returncode == code, (source, r)
    return p.stdout + p.stderr


with tempfile.TemporaryDirectory() as work:
    case = Path(work) / "sample.c"
    expressions = {"ok": "13u*x+17u*x==30u*x", "fail": "x+1u>x",
                   "divide": "x/y<=x", "wrap": "(x+1u)-1u==x"}
    for line in (root / "build/native.tsv").read_text().splitlines()[1:]:
        kind, engine, bound = line.split()
        src = 'void f(unsigned x,unsigned y){__CPROVER_assert(' + expressions[kind] + ',"p");}'
        check(src, 10 if kind in ("fail", "divide") else 0, engine, bound)

    def body(code):
        return "void f(unsigned x,unsigned y){" + code + "}"

    out = check(body('unsigned a=x&15u; __CPROVER_assert(a<16u,"bound");'))
    assert "interval=1" in out, out
    out = check(body('__CPROVER_assume(x<y); __CPROVER_assert(x!=y,"neq");'
                     '__CPROVER_assert(x<=y,"le");'))
    assert "queries=2" in out, out
    out = check(body('if(x<y){x=y;}else{y=x;} __CPROVER_assert(x==y,"join");'))
    assert "joins=1" in out, out
    check(body('if(x!=0u){y/=x;} __CPROVER_assert(y<=y,"guard");'))
    check(body('if(x==0u){y/=x;} __CPROVER_assert(y<=y,"guard");'), 10)
    check(body('unsigned a=x<<y; __CPROVER_assert(a==a,"shift");'), 10)
    check(body('unsigned a=x+1u; __CPROVER_assert(a>0u,"wrap");'), 10)
    check(body('unsigned a=x+1u; __CPROVER_assert(a>0u,"wrap");'), 10, "auto")
    check(body('unsigned a=(x&255u)*2u; __CPROVER_assert(a<=510u,"product");'))
    check(body('unsigned a=x; if(y>0u){a+=1u;} __CPROVER_assert(a==x,"branch");'), 10)
    check(body('int z=-1; __CPROVER_assert(z<0,"signed");'), 124, direct=False)
    check(body('int z=-1; __CPROVER_assert(z<0,"signed");'), engine="auto")
    loop = 'unsigned s=0u; for(unsigned i=0;i<x;i++){s+=3u;}'
    out = check(body(loop+'__CPROVER_assert(s==3u*x,"sum");'), flags=("--induct",), direct=False)
    assert "induction=1" in out, out
    check(body(loop+'__CPROVER_assert(s==3u*x,"sum");'), 10)
    check(body(loop+'__CPROVER_assert(s==2u*x,"wrong");'), 10, flags=("--induct",), direct=False)
    check(body(loop.replace('s+=3u;', 's+=3u; __CPROVER_assert(i<100u,"late");')),
          10, flags=("--induct",), direct=False)
    check(body(loop.replace('s=0u', 's=y').replace('s+=3u;', 's+=s;')), 124, flags=("--induct",), direct=False)
    check(body('unsigned s=0u;for(unsigned i=0;i<4u;++i){s+=y;}'
               '__CPROVER_assert(s==4u*y,"small");'))
    check(body('unsigned i=0u;while(i<x){i++;}__CPROVER_assert(i==x,"counter");'),
          flags=("--induct",), direct=False)
    check(body('__CPROVER_assert(x==0u,"bad");'), 10, direct=False)
    clean = body('__CPROVER_assert((x^y)==(y^x),"unchanged");')
    check(clean)
    assert 'HIT f' in check(clean+'void other(unsigned x){__CPROVER_assert(x>0u,"other");}')
    assert 'HIT f' not in check(clean.replace('==','!='), 10)
    assert 'HIT f' not in check(clean, bound="9")
    no_tools = subprocess.run([tmc, "--engine", "native", case, "f"], cwd=work,
                              env={"PATH": "/nonexistent"}, capture_output=True)
    assert no_tools.returncode == 0, no_tools
print("Native solver, interval, branch, loop and impact checks passed")

with tempfile.TemporaryDirectory() as work:
    case = Path(work)/"sample.c"
    check('int main(void){/* boundary */ unsigned a=1u; // test\n'
          '__CPROVER_assert(a==1u,"one"); return 0;}', entry="main")
    check(body('__CPROVER_assert(y==0u || x/y<=x,"guard");'))
    check(body('__CPROVER_assert(y!=0u && x/y<=x,"not total");'), 10)
    check(body('__CPROVER_assert(y!=0u || x/y<=x,"divide");'), 10)
    check(body('unsigned s=0; for(unsigned i=0;i<3u;i++){s=s+y;}'
               '__CPROVER_assert(s==3u*y,"sum");'))
    check(body('unsigned s=0; for(unsigned i=0;i<3u;i++){s++;}'
               '__CPROVER_assert(s==3u,"count");'))
    check(body('unsigned s=0; for(unsigned i=0;i<3u;i++){s=s+i;}'
               '__CPROVER_assert(s==3u,"changing delta");'))
    check(body('unsigned a=x; if(y<1u){a=1u;} else {a=2u;}'
               '__CPROVER_assert(a>=1u && a<=2u,"join");'))
    check(body('unsigned a=x; if(y<1u){a=1u;} else {a=2u;}'
               '__CPROVER_assert(a==1u,"join");'), 10)
    check(body('unsigned z=0; __CPROVER_assert(x==x,"a"); /*'), 124, direct=False)
print("Native syntax and short-circuit checks passed")

with tempfile.TemporaryDirectory() as work:
    case = Path(work)/"sample.c"
    check(body('__CPROVER_assert((x==0u || 1u/x<=1u),"guard");'))
    check(body('__CPROVER_assert((x!=0u || 1u/x<=1u),"wrong guard");'), 10)
    check(body('__CPROVER_assert(((x&1u)!=0u && (x&1u)==1u) || (x&1u)==0u,"low bit");'))
print("Parenthesized short-circuit checks passed")
