import resource
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

tmc = Path(__file__).resolve().parents[1] / "build/tmc"
source = """void multiply(unsigned x) {
    __CPROVER_assert(13u*x + 17u*x == 30u*x, "distribute");
}
void bit(unsigned x) {
    __CPROVER_assert((x & MASK) == x%2u, "low bit");
}
"""
entries = ("multiply", "bit")
samples = {}


def measure(label, commands, expected, reused=False):
    start = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    results = [subprocess.run(cmd, cwd=work, capture_output=True, text=True) for cmd in commands]
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    elapsed = time.perf_counter() - start
    cpu = after.ru_utime + after.ru_stime - before.ru_utime - before.ru_stime
    for result, rc in zip(results, expected):
        assert result.returncode == rc, (label, result)
    if len(results) == 1:
        lines = results[0].stdout.splitlines()
        for entry in entries:
            verdict = "FAIL" if entry == "bit" and expected[-1] == 10 else "PASS"
            if label.endswith("warm") or (label == "edit" and entry=="multiply"):
                verdict = "HIT"
            assert f"{verdict} {entry}" in lines, (label, lines)
        if reused:
            assert "UNSAT reuse" in results[0].stderr
    samples.setdefault(label, []).append((elapsed, cpu))


for _ in range(5):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        case = work / "bench.c"
        case.write_text(source.replace("MASK", "1u"))
        direct = [["cbmc", "bench.c", "--function", f, "--unwind", "8",
                   "--unwinding-assertions", "--slice-formula", "--trace"] for f in entries]
        incremental = [[tmc, "bench.c", *entries]]
        measure("direct", direct, [0, 0])
        legacy = [[tmc, "--engine", "cbmc", "bench.c", *entries]]
        measure("cbmc-cold", legacy, [0])
        measure("cbmc-warm", legacy, [0])
        measure("cold", incremental, [0])
        measure("warm", incremental, [0])
        case.write_text(source.replace("MASK", "3u"))
        measure("direct-edit", direct, [0, 10])
        measure("cbmc-edit", legacy, [10], reused=True)
        measure("edit", incremental, [10])

print("median seconds (5 runs)   wall     cpu")
for label, pairs in samples.items():
    wall, cpu = map(statistics.median, zip(*pairs))
    print(f"{label:23} {wall:7.4f} {cpu:7.4f}")
