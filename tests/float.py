"""Compare floating-point verdicts against CBMC and concrete expected values."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import operator

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def check(source, code=0, reference=True):
    case.write_text(source)
    p = run([tmc,"--engine","independent","--timeout-ms","15000",case,"check"],
            cwd=work,text=True,capture_output=True)
    assert p.returncode == code,(source,p)
    if reference:
        r=run(["cbmc",case,"--function","check","--unwind","8","--unwinding-assertions"],
              cwd=work,text=True,capture_output=True,timeout=15)
        assert r.returncode == code,(source,r.returncode,r.stdout[-500:],r.stderr[-500:])


with TemporaryDirectory() as work:
    case = Path(work)/"float.c"
    check('void check(double x){__CPROVER_assert(x==x,"nan");}',10)
    rows=(root/"build/float.tsv").read_text().splitlines()[1:]
    for row in rows:
        ty, val, pred = row.split()
        suffix = "f" if ty=="float" else ""
        values = {"positive":("2.5",2.5), "negative":("-1.25",-1.25), "zero":("0.0",0.0),
                  "minuszero":("-0.0",-0.0), "infinity":("__builtin_inf"+suffix+"()",float("inf")),
                  "nan":('__builtin_nan'+suffix+'("")',float("nan")),
                  "tiny":("0x1p-149f" if suffix else "0x1p-1074",1e-40)}
        token, value = values[val]
        op = dict(eq="==",ne="!=",lt="<",le="<=",gt=">",ge=">=")[pred]
        expected = getattr(operator,pred)(value,0)
        check(f'void check(void){{{ty} x={token};__CPROVER_assert(x{op}0,"compare");}}',
              0 if expected else 10)
    for ty in ["float","double"]:
        def expr(statement):
            return f'void check({ty} x){{'+statement+'}'
        check(expr('__CPROVER_assert((x!=x)==__builtin_isnan(x),"NaN");'))
        check(expr('__CPROVER_assert(!(x<0 && x>=0),"order");'))
        check(expr('__CPROVER_assert(x+1!=x,"round");'),10)
        check(expr('__CPROVER_assume(x==3);__CPROVER_assert(-((x+2)*4-2)/3==-6,"arith");'))
        check(expr('__CPROVER_assume(x==-2.75);__CPROVER_assert((int)x==-2,"rtz");'))
        check(expr('__CPROVER_assume(x==-0.75);__CPROVER_assert((unsigned)x==0,"rtz");'))
        check(expr('__CPROVER_assume(x==2147483648.0);int y=(int)x;'),10,reference=False)
        check(expr('__CPROVER_assume(x!=x);unsigned y=(unsigned)x;'),10,reference=False)
        check(expr('__CPROVER_assert(__builtin_isfinite(x)||__builtin_isinf(x)||__builtin_isnan(x),"class");'),
              reference=False)
    check('void check(int x){double a=x;__CPROVER_assert((int)a==x,"exact");}')
    check('void check(unsigned x){float a=x;__CPROVER_assert((double)a==x,"loss");}',10)
    check('void check(float x){double y=x;__CPROVER_assert(x!=x||(float)y==x,"widen");}')
    check('float neg(float x){return -x;}void check(void){float x=-0.0f; unsigned u;'
          '__builtin_memcpy(&u,&x,4);__CPROVER_assert(u==0x80000000u && neg(x)==0,"negative zero");}',reference=False)
    check('void check(double x){__CPROVER_assume(x==4);'
          '__CPROVER_assert(__builtin_fma(x,2.0,1.0)==9,"fma");}',reference=False)
    check('void check(double x){__CPROVER_assume(x==9);'
          '__CPROVER_assert(__builtin_sqrt(x)==3,"sqrt");}',reference=False)
print(f"IEEE floating-point comparisons and arithmetic passed ({len(rows)} rows)")

with TemporaryDirectory() as work:
    case = Path(work)/"facts.c"
    check('void check(double x){__CPROVER_assume(x==0.0);unsigned long long bits;'
          '__builtin_memcpy(&bits,&x,8);__CPROVER_assert(bits==0,"minus zero");}',10,False)
    check('void check(double x){__CPROVER_assume(x!=3.0);__CPROVER_assert(x==3.0,"ne");}',10)
    check('void check(double x,unsigned n){if(n){__CPROVER_assume(3.0==x);}'
          '__CPROVER_assert(x==3.0,"scope");}',10)
    check('void check(double x){__CPROVER_assume(3.0==x);x=7;__CPROVER_assert(x==7,"write");}')
    check('void check(int x){double d=x;unsigned y=(unsigned)d;}',10,False)
    check('void check(int x){float d=x;__CPROVER_assume(x==16777217);'
          '__CPROVER_assert((int)d==x,"precision");}',10)
    check('void check(unsigned x){double d=x;__CPROVER_assert((unsigned)d==x,"unsigned");}')
    case.write_text('void check(double x){__CPROVER_assume(x==3);'
                    '__CPROVER_assert(-((x+2)*4-2)/3==-6,"arith");}')
    p = run([tmc, "--engine", "independent", "--stats", case, "check"], cwd=work,
            capture_output=True,text=True,timeout=30)
    assert p.returncode==0 and "fixed=1" in p.stderr,p
print("Floating-point equality scope and signed zero passed")

with TemporaryDirectory() as work:
    case = Path(work)/"roundtrip.c"
    for ty in ("int", "unsigned"):
        case.write_text(f'void check({ty} x){{double a=x;__CPROVER_assert(({ty})a==x,"exact");}}')
        p = run([tmc, "--engine", "llvm", "--stats", case, "check"], cwd=work,
                capture_output=True, text=True, timeout=15)
        assert p.returncode == 0 and "roundtrips=1" in p.stderr,p
print("Exact integer conversions through memory passed")
