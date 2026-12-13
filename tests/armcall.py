"""Join in-branch assumptions and assertions and verify their effect on sibling arms and subsequent assertions."""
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


def run(source, expected, binary=tmc, reference=True, engine="llvm"):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"arm.c"
        path.write_text(source)
        start = time.perf_counter()
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        p = subprocess.run([binary,"--engine",engine,"--stats",path,"check"],cwd=work,
                           capture_output=True,text=True,timeout=45)
        used = resource.getrusage(resource.RUSAGE_CHILDREN)
        elapsed = time.perf_counter()-start,used.ru_utime+used.ru_stime-usage.ru_utime-usage.ru_stime
        assert p.returncode==expected,(source,p)
        if reference:
            other = subprocess.run(["cbmc",path,"--function","check","--slice-formula"],cwd=work,
                                   capture_output=True,text=True,timeout=30)
            assert other.returncode==expected,(source,other.stdout[-500:],other.stderr)
        return {k:int(v) for k,v in re.findall(r"(\w+)=(\d+)",p.stderr)},elapsed


def chain(n,bad=False):
    code = "static unsigned s; void check(unsigned x){s=0;"
    for i in range(n):
        code+=f'if(x&{1<<i}u){{__CPROVER_assert(x!=0,"arm");s++;}}'
    return code+f'__CPROVER_assert(s<={n-int(bad)},"total");}}'


if len(sys.argv)>1:
    for n in (8,):
        for bad in (False,True):
            bins=[Path(x).resolve() for x in sys.argv[1:]]
            samples={b:[] for b in bins}
            for i in range(5):
                for b in bins[::1 if i%2==0 else -1]:
                    stats,elapsed=run(chain(n,bad),10 if bad else 0,b,False,"independent")
                    samples[b].append(elapsed)
                    if i==0:
                        print(n,bad,b,stats,flush=True)
            for b,times in samples.items():
                print(b,*map(statistics.median,zip(*times)),flush=True)
    sys.exit()

rows=(root/"build/armcall.tsv").read_text().splitlines()[1:]
for row in rows:
    shape,call,result=row.split()
    inside="y!=3" if result=="inside" else "k==1"
    body='s=7;'
    if call!="assert":
        body+='__CPROVER_assume(y<4);'
    if call!="assume" or result=="inside":
        body+=f'__CPROVER_assert({inside},"inside");'
    branch=('if(k==1){'+body+'}else{s=2;}' if shape=="branch" else
            'switch(k){case 1:'+body+'break;case 2:s=2;break;default:s=2;}')
    post='s==(k==1?7u:2u)'
    if call!="assert":
        post+=' && (k!=1 || y<4)'
    if result=="after":
        post+=' && (k!=2 || y!=9)'
    source='void check(unsigned x,unsigned y){unsigned k=x&3,s=0;'+branch+f'__CPROVER_assert({post},"after");}}'
    stats,_=run(source,0 if result=="valid" else 10)
    if result=="valid":
        assert stats["paths"]==1 and stats["joins"]>=1,(row,stats)
print("Branch contracts passed",len(rows),flush=True)
for body,status in [
    ('if(x){__CPROVER_assume(0);}else{__CPROVER_assert(0,"live");}',10),
    ('if(x){__CPROVER_assert(0,"first");__CPROVER_assume(0);}',10),
    ('if(x){__CPROVER_assume(0);__CPROVER_assert(0,"dead");}__CPROVER_assert(!x,"live");',0),
    ('if(x){__CPROVER_assume(0);}else{__CPROVER_assume(0);}__CPROVER_assert(0,"dead");',0),
    ('if(x){__CPROVER_assume(y==1);}else{__CPROVER_assume(y==2);}__CPROVER_assert(y==(x?1:2),"filter");',0),
    ('if(x){__CPROVER_assume(y==1);__CPROVER_assume(y==2);}__CPROVER_assert(x,"other");',10),
]:
    run('void check(unsigned x,unsigned y){'+body+'}',status)
# When both arms are infeasible, stop after querying the two assumptions without re-selecting arms.
stats,_=run('void check(unsigned x){if(x<10){__CPROVER_assume(x==20);}else{__CPROVER_assume(x==3);}'
            '__CPROVER_assert(0,"dead");}',0)
assert stats["queries"]==2,stats
run('void check(unsigned x,double y){if(x){__CPROVER_assume(y==1.0);}else{__CPROVER_assume(y==2.0);}'
    '__CPROVER_assert(y==1.0,"local");}',10)
for bad in (False,True):
    # Restore memory and path conditions of surviving arms even when leading or middle arms are pruned.
    result='y==4' if bad else 'y==3'
    run('void check(unsigned x){unsigned y=0;switch(x){case 0:y=1;__CPROVER_assume(0);break;'
        'case 1:y+=3;break;case 2:y=2;__CPROVER_assume(0);break;default:__CPROVER_assume(0);}'
        f'__CPROVER_assert(x==1 && {result},"only");}}',10 if bad else 0)
    stats,_=run(chain(24,bad),10 if bad else 0,engine="independent")
    assert stats["paths"]==1 and stats["joins"]==24 and stats["steps"]<1000,stats
for op in "+-*":
    run('void check(int x){if(x==2147483647){__CPROVER_assert(x>0,"pos");'
        f'int y=x{op}({-2 if op=="-" else 2});(void)y;}}}}',10)
    run('void check(int x){if(x==2147483647){__CPROVER_assume(x<10);'
        f'int y=x{op}({-2 if op=="-" else 2});(void)y;}}}}',0)
for bad in (False,True):
    signed=chain(6,bad).replace("static unsigned s","static int s")
    stats,_=run(signed,10 if bad else 0,engine="independent")
    assert stats["paths"]==1 and stats["joins"]==6,stats
print("Local guards and 24 conditional checks passed")

# Exclude an arm only when an unsupported instruction is unreachable; still check sibling arms and post-join assertions.
cast='if(x){__CPROVER_assert(1,"dead");g=(unsigned long)&check;}'
head='unsigned long g; void check(unsigned x){'
for condition,status in (("!x",10),("x",124)):
    run(head+f'__CPROVER_assume({condition});'+cast+'__CPROVER_assert(0,"live");}',status,reference=status!=124)
run(head+'__CPROVER_assume(!x);'+cast+'__CPROVER_assert(!x,"live");}',0)
run(head+'__CPROVER_assume(!x);'+cast+'else{__CPROVER_assert(0,"sibling");}}',10)
print("Infeasible arm with unsupported cast passed")
