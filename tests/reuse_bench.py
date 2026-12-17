"""Check verdicts across all entry points and link counts on cold, unchanged, and single-entry-edit batch runs."""
from pathlib import Path
import os
import resource
import statistics
import subprocess
import sys
import tempfile
import time


def cpu():
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return used.ru_utime + used.ru_stime


def measure(work, files, entries, binary, current):
    args = [binary, "--engine", "independent", "--stats", "--timeout-ms", "30000"]
    for unit in files[1:]:
        args.extend(["--unit", unit])
    args.extend([files[0], *entries])
    samples = []
    for stage in ("cold", "warm", "edit", "repeat"):
        if stage == "edit":
            files[-1].write_text(files[-1].read_text().replace("x+7u", "x+8u"))
        start, used = time.perf_counter(), cpu()
        p = subprocess.run(args, cwd=work, text=True, capture_output=True,
                           env=dict(os.environ,TMC_CLANG="batch"), timeout=35)
        samples.append(((time.perf_counter()-start)*1000, (cpu()-used)*1000))
        changed = stage in ("edit","repeat")
        assert p.returncode == (10 if changed else 0),p
        lines = p.stdout.splitlines()
        for i, entry in enumerate(entries):
            expected = "PASS" if stage=="cold" else "FAIL" if changed and i==7 else "HIT"
            if expected == "FAIL":
                assert f"FAIL {entry}" in lines, p
            elif current:
                assert f"{expected} {entry} (bounded, unwind=8)" in lines, p
            else:
                assert any(l == f"{expected} {entry}" or l.startswith(f"{expected} {entry} (") for l in lines), p
        if current:
            assert p.stderr.count("llvm link units=")==int(stage!="warm"),p
        if stage=="edit":
            assert p.stderr.count("llvm slice hit")==len(entries)-1,p
        if changed:
            assert "Trace for check7" in p.stdout,p
    return samples


root=Path(__file__).resolve().parents[1]
binaries={"current":root/"build/tmc"}
if len(sys.argv)>1:
    binaries["before"]=Path(sys.argv[1]).resolve()
entries=[f"check{i}" for i in range(32)]
with tempfile.TemporaryDirectory() as tmp:
    files=[Path(tmp)/f"unit{i}.c" for i in range(9)]
    files[0].write_text("".join(f"unsigned f{i}(unsigned);" for i in range(8))+"".join(
        f'void {entry}(unsigned x){{__CPROVER_assert('+
        (f"f{i}(x)==x+{i}u" if i<8 else f"f0(x)+{i}u==x+{i}u")+
        ',"value");}' for i,entry in enumerate(entries)))
    for i,unit in enumerate(files[1:-1]):
        unit.write_text(f"unsigned f{i}(unsigned x){{return x+{i}u;}}")
    runs={key:[] for key in binaries}
    for turn in range(6):
        for key in list(binaries)[::(-1 if turn%2 else 1)]:
            files[-1].write_text("unsigned f7(unsigned x){return x+7u;}")
            with tempfile.TemporaryDirectory() as work:
                runs[key].append(measure(work,files,entries,binaries[key],key=="current"))
    for key,results in runs.items():
        for stage,rows in zip(("cold","warm","edit","repeat"),zip(*results)):
            wall,used=map(statistics.median,zip(*rows))
            print(f"{key} {stage} wall={wall:.2f}ms cpu={used:.2f}ms")
