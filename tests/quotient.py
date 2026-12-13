"""Check equivalence, counterexamples, and division safety conditions for quotient comparisons."""
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def run(source,engine,expected,binary=tmc,reference=True):
    with tempfile.TemporaryDirectory() as work:
        case=Path(work)/"quotient.c"
        case.write_text(source)
        start=time.perf_counter()
        used=resource.getrusage(resource.RUSAGE_CHILDREN)
        p=subprocess.run([binary,"--engine",engine,"--stats",case,"check"],cwd=work,
                         capture_output=True,text=True,timeout=45)
        cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
        elapsed=time.perf_counter()-start,cpu.ru_utime+cpu.ru_stime-used.ru_utime-used.ru_stime
        assert p.returncode==expected,(case.read_text(),p)
        if reference:
            r=subprocess.run(["cbmc",case,"--function","check","--slice-formula"],cwd=work,
                             capture_output=True,text=True,timeout=30)
            assert r.returncode==expected,(source,r.stdout[-500:],r.stderr)
        return elapsed


def source(op,side,kind,bad=False,mask=15):
    threshold="4294967295u" if kind=="max" else f"(x&{mask}u)"
    d="(y&15u)" if kind=="zero" else f"((y&{mask}u)|1u)"
    left,right=("n/d","a") if side=="left" else ("a","n/d")
    strict=(op in ("lt","ge"))!=(side=="left")
    negate=(op in ("gt","ge"))!=(side=="left")
    symbol={"lt":"<","gt":">","le":"<=","ge":">="}[op]
    if kind=="max":
        pred="0u" if strict else "(d==1u && n==a)"
    else:
        pred="((a+1u)*d<=n)" if strict else "(a*d<=n)"
    if negate:
        pred="("+pred+"==0u)"
    return ("void check(unsigned x,unsigned y,unsigned z){"
            f"unsigned a={threshold};unsigned d={d};unsigned n=z&{(mask+1)**2-1 if kind!='max' else 4294967295}u;"
            f'__CPROVER_assert(({left}{symbol}{right}){"!=" if bad else "=="}{pred},"quotient");}}')


shared='void check(unsigned a,unsigned b,unsigned n,unsigned z){unsigned q=n/(z|1u);__CPROVER_assume(a<=b);__CPROVER_assume(b<=q);__CPROVER_assert(a<=q,"mono");}'

mixed=shared.replace('a<=q,"mono"', 'a<=q || a*b==0u,"mixed"')

if len(sys.argv)>1:
    for engine in ("native","llvm"):
        bins=[Path(x).resolve() for x in sys.argv[1:]]
        for label,case in [("product",source("le","right","low",mask=63)),("shared",shared),("mixed",mixed)]:
            samples={b:[] for b in bins}
            for i in range(5):
                for b in bins[::1 if i%2==0 else -1]:
                    samples[b].append(run(case,engine,0,b,False))
            for b,times in samples.items():
                print(engine,label,b,*map(statistics.median,zip(*times)),flush=True)
    sys.exit()

rows=(root/"build/quotient.tsv").read_text().splitlines()[1:]
for row in rows:
    op,side,kind,engine=row.split()
    run(source(op,side,kind),engine,10 if kind=="zero" else 0)
    if kind!="zero":
        run(source(op,side,kind,True),engine,10)
for engine in ("native","llvm"):
    run(shared,engine,0)
    run(mixed,engine,0)
    run('void check(unsigned x,unsigned y){__CPROVER_assert(y==0u||x/y<=x,"guard");}',engine,0)
    run('void check(unsigned x,unsigned d){__CPROVER_assume(d>1u);__CPROVER_assert((x<=0u/d)==(x*d<=0u),"variable wrap");}',engine,10)
    run('void check(unsigned x){__CPROVER_assert((x<=0u/2u)==(x*2u<=0u),"wrap");}',engine,10)
run('void check(int x,int y){__CPROVER_assume(y>0);__CPROVER_assert(x/y<=x,"signed");}',"llvm",10)
print("Quotient order checks passed",len(rows))
