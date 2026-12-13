"""Compare cold wall-clock and CPU seconds on the same checks and header."""
import resource
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
bins=[Path(binary).resolve() for binary in sys.argv[1:]] or [root/"build/tmc"]
for name in ("check_offset","check_disjoint","check_product"):
    samples={binary:[] for binary in bins}
    for i in range(5):
        for binary in bins[::1 if i%2==0 else -1]:
            with tempfile.TemporaryDirectory() as work:
                before=resource.getrusage(resource.RUSAGE_CHILDREN)
                start=time.perf_counter()
                r=subprocess.run([binary,"--engine","independent","--stats","-I"+str(root/"src"),
                                  root/"tests/core.c",name],cwd=work,text=True,capture_output=True,check=True)
                elapsed=time.perf_counter()-start
                after=resource.getrusage(resource.RUSAGE_CHILDREN)
                assert "PASS "+name in r.stdout,(name,r)
                cpu=after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
                samples[binary].append((elapsed,cpu))
    for binary,times in samples.items():
        print(name,binary,*map(statistics.median,zip(*times)),flush=True)
