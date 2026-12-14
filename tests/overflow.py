"""Check integer bounds, overflow flags, and wrapped values against CBMC."""
import os
from pathlib import Path
import re
import resource
import statistics
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def verify(source, status, binary=tmc, reference=True):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"check.c"
        path.write_text(source)
        start = time.perf_counter()
        cpu = resource.getrusage(resource.RUSAGE_CHILDREN)
        p = subprocess.run([binary,"--engine","independent","--stats",path,"check"],cwd=work,
                           text=True,capture_output=True,timeout=30)
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        elapsed = time.perf_counter()-start,usage.ru_utime+usage.ru_stime-cpu.ru_utime-cpu.ru_stime
        assert p.returncode==status,(source,p)
        if reference:
            other = subprocess.run(["cbmc",path,"--function","check","--slice-formula"],
                                   cwd=work,text=True,capture_output=True,timeout=30)
            assert other.returncode==status,(source,other.stdout[-600:],other.stderr)
        return {k:int(v) for k,v in re.findall(r"(\w+)=(\d+)",p.stderr)},elapsed


def chain(signed, bad, update="s++;"):
    code = "static "+("int" if signed else "unsigned")+" s;void check(unsigned x){s=0;"
    for i in range(24):
        code+=f'if(x&{1<<i}u){{__CPROVER_assert(x!=0,"arm");{update}}}'
    pred=">=" if update!="s++;" else "<="
    sign="-" if update!="s++;" else ""
    return code+f'__CPROVER_assert(s{pred}{sign}{23 if bad else 24},"total");}}'


if len(sys.argv)>1:
    for signed,bad,update in [(True,False,"s++;"),(True,True,"s++;"),(False,False,"s++;"),(True,False,"s--;")]:
        bins=[Path(x).resolve() for x in sys.argv[1:]]
        samples={b:[] for b in bins}
        for i in range(9):
            for b in bins[::1 if i%2==0 else -1]:
                stats,elapsed=verify(chain(signed,bad,update),10 if bad else 0,b,False)
                samples[b].append(elapsed)
                if i==0:
                    print(signed,bad,update,b,stats,flush=True)
        for b,times in samples.items():
            print(b,*map(statistics.median,zip(*times)),flush=True)
    sys.exit()


rows=(root/"build/overflow.tsv").read_text().splitlines()[1:]
for row in rows:
    op,sign,width,case=row.split()
    bits=int(width)
    signed=sign=="signed"
    typ=("" if signed else "u")+f"int{bits}_t"
    mask=(1<<bits)-1
    hi=mask>>signed
    lo=-hi-1 if signed else 0
    base={"safe":5,"mixed":{"add":hi-2,"sub":lo+1,"mul":hi//2}[op],
          "always":lo if op=="sub" else hi-1}[case]
    results=[{"add":a+2,"sub":a-2,"mul":a*2}[op] for a in (base,base+1)]
    flags=[int(v<lo or v>hi) for v in results]
    code=('#include <stdint.h>\nvoid check(unsigned x){'
          f'{typ} a=({typ})({base&mask}ULL+(x&1u)),out;'
          f'_Bool flag=__builtin_{op}_overflow(a,({typ})2,&out);')
    verify(code+f'__CPROVER_assert(flag==((x&1u)?{flags[1]}:{flags[0]}),"flag");'
           f'__CPROVER_assert(out==({typ})((x&1u)?{results[1]&mask}ULL:{results[0]&mask}ULL),"low");}}',0)
    verify(code+'__CPROVER_assert(!flag,"safe");}',0 if case=="safe" else 10)
print("Overflow flags and low bits passed",len(rows),flush=True)
for bad in (False,True):
    stats,_=verify(chain(True,bad),10 if bad else 0)
    assert stats["paths"]==1 and stats["joins"]==24 and stats["queries"]<=24,stats
print("Signed branch overflow checks discharged by intervals")

for update in ("s--;", "s+=((x>>27)&1u)?1:-1;"):
    stats,_=verify(chain(True,False,update),0)
    assert stats["paths"]==1 and stats["queries"]<=24,stats
print("Signed intervals across zero passed")

with tempfile.TemporaryDirectory() as work:
    path = Path(work)/"uovf.c"
    path.write_text(
        "#include <stdint.h>\n"
        "void wrap(uint64_t a){uint64_t b=a-1ULL;__CPROVER_assert(b==a-1ULL,\"id\");}\n"
        "void safe(uint64_t a){if(a>0){uint64_t b=a-1ULL;__CPROVER_assert(b<a,\"ok\");}}\n"
    )
    assert subprocess.run([tmc,"--engine","independent",path,"wrap","safe"],
                          cwd=work,text=True,capture_output=True,timeout=30).returncode==0
    assert subprocess.run([tmc,"--engine","independent","--unsigned-overflow-check",path,"safe"],
                          cwd=work,text=True,capture_output=True,timeout=30).returncode==0
    assert subprocess.run([tmc,"--engine","independent","--unsigned-overflow-check",path,"wrap"],
                          cwd=work,text=True,capture_output=True,timeout=30).returncode==10
print("Unsigned overflow check option passed")
