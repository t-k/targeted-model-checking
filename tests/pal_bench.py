"""Measure fresh PAL proofs, cache reuse, and single-module edits separately."""
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
binary = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"build/tmc"


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    modules = ["scale.c","pal_mix.c","pal_guard.c"]
    command = [binary,"--engine","independent","--stats"]
    for name in modules:
        (work/name).write_text((root/"examples"/name).read_text())
        command.extend(["--pal",name])
    command.extend([root/"examples/guard_caller.c","bounded"])

    def measure(stage, proved, count):
        times = []
        for _ in range(count):
            start,used = time.perf_counter(),cpu()
            p = subprocess.run(command,cwd=work,capture_output=True,text=True,timeout=90)
            times.append((time.perf_counter()-start,cpu()-used))
            assert p.returncode==0 and p.stdout.count("PROVED ")==proved,p
            assert p.stdout.count("PAL HIT ")==len(modules)-proved,p
            assert ("PASS bounded" if stage=="cold" else "HIT bounded") in p.stdout,p
        wall,usage = map(statistics.median,zip(*times))
        print(f"{stage} wall={wall:.5f}s cpu={usage:.5f}s n={count}",flush=True)

    measure("cold",3,1)
    measure("warm",0,9)
    guard = work/"pal_guard.c"
    guard.write_text(guard.read_text().replace("uint32_t result = x / d;", "uint32_t result = (x / d);"))
    measure("edit",1,1)
    # Measure an edit that changes the generated Pulse separately from a parenthesization-only edit.
    guard.write_text(guard.read_text().replace("result = (x / d);","result = (x + 0u) / d;"))
    measure("expression",1,1)
