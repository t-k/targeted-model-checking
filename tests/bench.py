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
            if verdict == "FAIL":
                assert f"FAIL {entry}" in lines, (label, lines)
            else:
                assert f"{verdict} {entry} (bounded, unwind=8)" in lines, (label, lines)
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

# Compare unrolling vs. inductive summary cost on examples where both handle the same iteration count.
for _ in range(5):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        branches = "".join(f"if(x & {1<<i}u){{s+=1u;}}" for i in range(32))
        (work/"stress.c").write_text(
            'void steps(unsigned x){unsigned s=x; for(unsigned i=0;i<64u;i++){s++;}'
            '__CPROVER_assert(s==x+64u,"steps");}\n'
            'void paths(unsigned x){unsigned s=0u;' + branches +
            '__CPROVER_assert(s<=32u,"paths");}\n')
        for name in ["steps", "paths"]:
            for mode in ["cbmc", "native"]:
                cmd = (["cbmc", "stress.c", "--unwind", "65", "--unwinding-assertions",
                        "--slice-formula", "--function", name] if mode=="cbmc" else
                       [tmc, "--engine", "native", "--induct", "--stats", "stress.c", name])
                start = time.perf_counter()
                result = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=30)
                elapsed = time.perf_counter() - start
                assert result.returncode == 0, result
                if mode=="native":
                    assert "PASS " + name in result.stdout
                    assert ("induction=1" if name=="steps" else "joins=32") in result.stderr
                samples.setdefault((name, mode), []).append(elapsed)
for name in ["steps", "paths"]:
    print(name, *(f"{mode}={statistics.median(samples[name, mode]):.5f}s"
                   for mode in ["cbmc", "native"]))
