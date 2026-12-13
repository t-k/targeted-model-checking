"""Check multi-way branch joins and per-branch assertions independently."""
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile
import time
import statistics
import sys

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(source, expected=0, reference=True, binary=tmc):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"switch.c"
        path.write_text(source)
        start = time.perf_counter()
        p = subprocess.run([binary, "--engine", "llvm", "--stats", "--timeout-ms", "15000", path, "check"],
                           cwd=work, text=True, capture_output=True, timeout=20,
                           env=dict(os.environ, PATH="/usr/bin:/bin"))
        elapsed = 1000*(time.perf_counter()-start)
        assert p.returncode == expected and ("Trace for check" if expected else "PASS check") in p.stdout, (source,p)
        if reference:
            other = subprocess.run(["cbmc",path,"--function","check","--unwind","8",
                                    "--unwinding-assertions","--slice-formula"], cwd=work,
                                   capture_output=True,text=True,timeout=20)
            assert other.returncode == expected, (source,other.stdout[-600:])
        return dict((k,int(v)) for k,v in re.findall(r"(\w+)=(\d+)",p.stderr)), p.stdout, elapsed


def sequence(count, limit):
    body = "".join(f"switch((x>>{2*i})&3u){{case 0:break;case 1:s+=1;break;"
                   "case 2:s+=2;break;default:s+=3;}" for i in range(count))
    return 'void check(unsigned x){unsigned s=0;'+body+f'__CPROVER_assert(s<={limit},"sum");}}'


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def scale():
    for limit in (48,47):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/"switch.c"
            path.write_text(sequence(16,limit))
            commands = {
                "independent":[tmc,"--engine","independent","--stats","--timeout-ms","15000",path,"check"],
                "tmc":[tmc,"--engine","llvm","--stats","--timeout-ms","15000",path,"check"],
                "cbmc":["cbmc",path,"--function","check","--unwind","8","--unwinding-assertions",
                        "--slice-formula","--trace"],
            }
            runs = {name:[] for name in commands}
            for i in range(5):
                for name in list(commands)[i%3:]+list(commands)[:i%3]:
                    with tempfile.TemporaryDirectory() as work:
                        start,used = time.perf_counter(),cpu()
                        p = subprocess.run(commands[name],cwd=work,capture_output=True,text=True,timeout=20)
                        runs[name].append((1000*(time.perf_counter()-start),1000*(cpu()-used)))
                        assert p.returncode==(0 if limit==48 else 10),p
                        if name=="independent":
                            assert "native check queries=0 " in p.stderr and "joins=48 " in p.stderr,p
                            assert ("PASS check" if limit==48 else "x = #xffffffff") in p.stdout,p
                        elif name=="tmc":
                            assert "paths=1 joins=48 " in p.stderr,p
                            assert ("PASS check" if limit==48 else "#xffffffff") in p.stdout,p
                        else:
                            assert ("VERIFICATION SUCCESSFUL" if limit==48 else "4294967295u") in p.stdout,p
            for name,values in runs.items():
                wall,used = map(statistics.median,zip(*values))
                print(f"{limit} {name} wall={wall:.2f}ms cpu={used:.2f}ms",flush=True)


if sys.argv[1:]==["--scale"]:
    scale()
    sys.exit(0)

if len(sys.argv)==2:
    before = Path(sys.argv[1]).resolve()
    for limit in (18,17):
        runs = {before:[],tmc:[]}
        for i in range(3):
            for binary in ([before,tmc] if i%2==0 else [tmc,before]):
                stats,out,elapsed = check(sequence(6,limit),0 if limit==18 else 10,False,binary)
                if limit==17:
                    assert "#x00000fff" in out,out
                runs[binary].append(elapsed)
                if i==0:
                    print(limit,binary,stats,flush=True)
        print(limit,[round(statistics.median(v),2) for v in runs.values()],flush=True)
    sys.exit(0)

rows = (root/"build/switch.tsv").read_text().splitlines()[1:]
for row in rows:
    shape,effect,expect = row.split()
    decl,target,read = {
        "scalar":("unsigned y=0;","y","y"),
        "pointer":("unsigned a[]={0,1,2,3,4};unsigned *p=a;","p","*p"),
        "array":("unsigned a[2]={0,0};","a[x&1]","a[x&1]")}[effect]
    one = "case 1:" + ("case 3:" if shape=="shared" else "") + target+"+=1;"
    two = "case 2:"+target+"+=2;break;"
    default = "" if shape=="implicit" else "default:"+target+"+=4;"
    values = [4 if default else 0,3 if shape=="fall" else 1,2,1 if shape=="shared" else (4 if default else 0)]
    if expect!="correct":
        values[1 if expect=="caseBad" else 0] += 1
    source = ("void check(unsigned n){unsigned x=n&3;"+decl+"switch(x){"+one+
              ("" if shape=="fall" else "break;")+two+default+"}"+
              "unsigned expected[]={"+",".join(map(str,values))+"};"+
              f'__CPROVER_assert({read}==expected[x],"value");}}')
    stats,_,_ = check(source,0 if expect=="correct" else 10)
    assert stats["paths"]==1 and stats["joins"]>=2,stats
print("Switch differential cases passed",len(rows),flush=True)

check('void check(unsigned x){unsigned y=0;switch(x){case 1:y=8/x;break;'
      'case 2:y=1;break;}__CPROVER_assert(x!=1||y==8,"guard");}')
check('void check(unsigned x){unsigned y=0;switch(x){case 0:y=8/x;break;'
      'case 2:y=1;break;}__CPROVER_assert(y!=77,"guard");}',10)
check('void check(unsigned x){unsigned y=0;switch(x){case 1:__CPROVER_assume(0);break;'
      'case 2:y=1;break;}__CPROVER_assert(x!=1,"call");}')
check('void check(unsigned x){unsigned y=0;switch(x){case 1:__CPROVER_assert(0,"arm");break;'
      'case 2:y=1;break;}__CPROVER_assert(y<2,"call");}',10)
check('void check(unsigned x){unsigned y=0;for(unsigned i=0;i<3;i++){switch((x+i)&3){'
      'case 1:y++;continue;case 2:y+=2;break;default:y+=3;}y++;}__CPROVER_assert(y<=12,"loop");}')
check('void check(void){unsigned y=0,x=2;switch(x){case 1:__CPROVER_assert(0,"dead");break;'
      'case 2:y=1;break;}__CPROVER_assert(y==1,"constant");}')
for limit in (48,47):
    stats,out,_ = check(sequence(16,limit),0 if limit==48 else 10)
    assert stats["paths"]==1 and stats["joins"]==48 and stats["steps"]<1000,stats
    if limit==47:
        assert "#xffffffff" in out,out
    print("16 switches",limit,stats,flush=True)

for index,result in (("x",10),("x-2",0)):
    stats,out,_ = check('void check(unsigned x){unsigned a[2]={0};switch(x){case 2:a['+index+']=1;break;'
                      'case 3:a[0]=1;break;}__CPROVER_assert(x!=2||a[0]==1,"bounds");}',result)
    if result==0:
        assert stats["paths"]==1 and stats["joins"]==3,stats
    else:
        assert "UBSan 18" in out and "#x00000002" in out,out
print("Guarded switch bounds passed")

stats,_,_ = check('void check(unsigned x){unsigned a[2]={0};switch(x){case 2:a[x-2]=1;break;'
                  'case 3:a[0]=1;break;}__CPROVER_assert(a[0]==(unsigned)(x-2u<=1u),"all");}')
assert stats["paths"]==1 and stats["joins"]==2,stats
for bound,result in ((2,0),(3,10)):
    stats,_,_ = check('void check(unsigned x){unsigned a[2]={1,1};'
                      f'__CPROVER_assert(x>={bound}||a[x],"short");}}',result)
    if result==0:
        assert stats["paths"]==1 and stats["joins"]>=1,stats
print("Short circuit and guarded array reads passed")

stats,_,_ = check('void check(unsigned x){unsigned y=0;switch(x){case 1:y=1;break;'
                  'case 2:case 3:y=2;break;default:y=4;}'
                  '__CPROVER_assert(y==(x==1?1:x-2u<=1u?2:4),"shared later");}')
assert stats["joins"]>=2,stats
print("Shared noninitial destination passed")
