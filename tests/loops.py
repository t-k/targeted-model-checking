"""Enumerate small loops independently and compare inductive summaries with CBMC unrolling."""
import os
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_NATIVE_TEST", root/"build/tmc")).resolve()

def check(body, code=0, direct=False, induct=True, bound=8):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"loops.c"
        path.write_text("void f(unsigned x,unsigned y){"+body+"}")
        args = ["--engine","native","--stats","--timeout-ms","10000","--unwind",str(bound)]
        if induct:
            args.append("--induct")
        p = subprocess.run([tmc,*args,path,"f"],cwd=work,capture_output=True,text=True,
                           env=dict(os.environ,PATH="/usr/bin:/bin"))
        assert p.returncode==code and "timeout" not in p.stderr,(body,p)
        if code:
            assert not list((Path(work)/".tmc").glob("*.native"))
        if direct:
            r = subprocess.run(["cbmc",path,"--function","f","--unwind",str(bound),
                                "--unwinding-assertions","--slice-formula"],
                               cwd=work,capture_output=True,text=True,timeout=20)
            assert r.returncode==code,(body,r.stdout[-600:],r.stderr)
        return p.stdout+p.stderr

rows = (root/"build/loops.tsv").read_text().splitlines()[1:]
for row in rows:
    direction, stride, guard, body, result = row.split()
    start, end, sign, test = (2,7,1,"<") if direction=="up" else (7,2,-1,">")
    step = sign*{"one":1,"two":2,"three":3}[stride]
    inclusive = guard=="inclusive"
    indices = list(range(start,end+sign*inclusive,step))
    changes = {
        "index": ("s+=i;",sum(indices)),
        "pair": ("a+=3u;s+=a;",sum(3*(i+1) for i in range(len(indices)))),
        "branch": ("if(y){s+=i;}else{s+=i+1u;}",f"{sum(indices)}u+(y==0u)*{len(indices)}u"),
        "nested": ("for(unsigned j=0;j<2u;j++){s+=i+j;}",sum(2*i+1 for i in indices))
    }
    update, expected = changes[body]
    code = f"""unsigned s=x;unsigned a=0;
for(unsigned i={start}u;i{test}{'=' if inclusive else ''}{end}u;i{'+' if sign>0 else '-'}={abs(step)}u){{
{update}
}}
__CPROVER_assert(s{'==' if result=='exact' else '!='}x+({expected}),"sum");"""
    check(code,0 if result=="exact" else 10,True)
print("Loop differential cases passed",len(rows),flush=True)

check('unsigned s=x;for(unsigned i=7;i<2;++i){s/=0u;}__CPROVER_assert(s==x,"zero");',direct=True)
check('unsigned i=7;while(i>1u){i-=2u;}__CPROVER_assert(i==1u,"end");',direct=True)
check('unsigned i=1;while(i<7u){i+=2u;}__CPROVER_assert(i==7u,"end");',direct=True)
check('unsigned s=0;for(unsigned i=4294967293u;i!=1u;i++){s++;}__CPROVER_assert(s==4,"wrap");',direct=True)
check('unsigned s=0;for(unsigned i=1;i!=4294967294u;i--){s++;}__CPROVER_assert(s==3,"wrap");',direct=True)
check('unsigned s=0;for(unsigned i=x;i<y;++i){s++;}__CPROVER_assert(x>=y||s==y-x,"diff");')
check('unsigned s=x;for(unsigned i=y;i>0;--i){s+=5u;}__CPROVER_assert(s==x+5u*y,"down");')
check('unsigned s=0;for(unsigned i=0;i<4294967295u;++i){s+=i;}__CPROVER_assert(s==2147483649u,"wide");')
check('unsigned s=0;for(unsigned i=0;i<4294967295u;++i){s+=i;}__CPROVER_assert(s==1u,"narrow");',10)
check('unsigned s=0;for(unsigned i=0;i<1000000u;++i){s+=i;}__CPROVER_assert(s==1783293664u,"sum");')
check('unsigned s=x;for(unsigned i=0;i<10;++i){s+=x;}',10,True,False)
check('unsigned s=x;for(unsigned i=1;i<7;i+=2u){s+=x;}',0,True,False,4)
check('unsigned s=x;for(unsigned i=1;i<7;i+=2u){s+=x;}',10,True,False,3)
check('unsigned s=0;for(unsigned i=0;i<5;i++){if(i==3u){s++;}}__CPROVER_assert(s==0,"late");',124)
check('for(unsigned i=0;i<x;i++){x++;}',124)
check('for(unsigned i=0;i<=4294967295u;i++){}',124)
check('for(unsigned i=0;i<4294967295u;i+=2u){}',124)
check('for(unsigned i=1;i>0;i-=2u){}',124)
check('for(unsigned i=0;i<4;i++){i++;}',124)
check('unsigned s=x;for(unsigned i=0;i<4;i++){s+=s;}',124)
check('unsigned i=0;while(i<y){i+=x;}',124)
check('unsigned i=0;while(i<y){if(i==2u){i+=3u;}else{i++;}}',124)
check('unsigned s=x;for(unsigned i=0;i<5;i++){s+=i;__CPROVER_assert(s==x,"inside");}',10,True)
out=check('for(unsigned i=0;i<x;++i){for(unsigned j=0;j<i;++j){__CPROVER_assert(j<100u,"inner");}}',10)
assert out.count("@iteration")>=2,out
check('for(unsigned i=0;i<4;++i){if(x){y/=i;}}',10,True)
print("Loop bounds, overflow, simultaneous recurrences and nested traces passed")
check('unsigned step=1;for(unsigned i=0;i<4;i+=step){step++;}',124)
check('for(unsigned i=1;i<4;i+=i){}',124)
check('unsigned s=x;for(unsigned i=0;i<4;i++){if(y){s+=i;}else{s+=1u;}}'
      '__CPROVER_assert(s==x+6u,"one arm");',10,True)
check('unsigned s=0;for(unsigned i=0;i<4;++i){for(unsigned j=0;j<=i;++j){s++;}}'
      '__CPROVER_assert(s==10u,"nested inclusive");',direct=True)
check('unsigned s=0;for(unsigned i=0;i<1000000u;++i){for(unsigned j=0;j<i;++j){s++;}}'
      '__CPROVER_assert(s==1783293664u,"nested large");')
check('unsigned s=0;for(unsigned i=0;i<2;++i){for(unsigned j=0;j<=x;++j){s++;}}',124)
check('unsigned s=0;for(unsigned i=0;i<x;++i){s+=i;}__CPROVER_assert(2u*s==x*(x-1u),"symbolic");')
check('unsigned s=0;for(unsigned i=0;i<x;++i){s+=i;}__CPROVER_assert(2u*s==x*(x+1u),"symbolic");',10)
check('unsigned s=0;for(unsigned i=0;i<x;++i){for(unsigned j=0;j<=i;++j){s++;}}'
      '__CPROVER_assert(2u*s==x*(x+1u),"nested");')
check('unsigned s=0u;for(unsigned i=0;i<x;i++){s+=s;}__CPROVER_assert(s==0,"zero invariant");')
check('unsigned s=0u;for(unsigned i=0;i<x;i++){s+=s;}__CPROVER_assert(s!=0,"zero invariant");',10)
check('__CPROVER_assume(x<4294967295u);unsigned s=0;for(unsigned i=0;i<=x;++i){s++;}'
      '__CPROVER_assert(s==x+1u,"assumed termination");')
