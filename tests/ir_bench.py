"""節比較カーネルのIR検査を、キャッシュを空にして測定する。"""
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
tmc = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"build/tmc"
args = ["--engine", "independent", "--timeout-ms", "30000", "--stats", "--unit",
        root/"src/reuse.c", "-D__CPROVER__", "--unwind", "9", root/"tests/kernel.c", "main"]
samples = []
for _ in range(3):
    with tempfile.TemporaryDirectory() as work:
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter()
        result = subprocess.run([tmc, *args], capture_output=True, cwd=work, text=True)
        elapsed = time.perf_counter()-start
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert result.returncode==0 and "PASS main" in result.stdout, result
        samples.append((elapsed, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
print(result.stderr.strip())
print("kernel wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))))
