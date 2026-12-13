"""構造体とポインタの検査で起動方式を交互に変え、結果と統計の一致を確認する。"""
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time

root=Path(__file__).resolve().parents[1]
binaries=[Path(arg).resolve() for arg in sys.argv[1:]]
if len(binaries)<2:
    raise SystemExit("usage: python3 tests/startup.py before/tmc after/tmc [other/tmc ...]")


def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime


def compare(name,source,entries,code):
    samples={}
    reference={}
    for i in range(9):
        for j in range(len(binaries)):
            binary=binaries[(i+j)%len(binaries)]
            with tempfile.TemporaryDirectory() as tmp:
                for phase in (["cold","reuse"] if not code else ["cold"]):
                    start,used=time.perf_counter(),cpu()
                    p=subprocess.run([binary,"--engine","independent","--timeout-ms","15000",
                                      "--stats",source,*entries],cwd=tmp,text=True,capture_output=True,timeout=20)
                    samples.setdefault((binary,phase),[]).append(((time.perf_counter()-start)*1000,
                                                                   (cpu()-used)*1000))
                    assert p.returncode==code and "clang batch " in p.stderr,p
                    marker={0:"PASS " if phase=="cold" else "HIT ",10:"Trace for ",124:"UNKNOWN "}[code]
                    assert all(marker+entry in p.stdout for entry in entries),p
                    assert reference.setdefault(phase,(p.stdout,p.stderr))==(p.stdout,p.stderr),p
    for (binary,phase),rows in samples.items():
        wall,used=map(statistics.median,zip(*rows))
        print(f"{name} {binary.parent.name} {phase} wall={wall:.2f}ms cpu={used:.2f}ms",flush=True)


for entry,code in [("valid",0),("invalid",10)]:
    compare(entry,root/"examples/memory.c",[entry],code)
with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/"items.c"
    names=[f"check{i}" for i in range(8)]
    src.write_text("struct Item { unsigned value; };"+
                   "".join(f'void {name}(unsigned x){{struct Item a={{x}};struct Item *p=&a;'
                           '__CPROVER_assert(p->value==x,"read");}' for name in names))
    compare("eight",src,names,0)
    src.write_text('extern void unknown(void);void check(void){unknown();}')
    compare("unknown",src,["check"],124)
