"""Compare nested fixed-size and variable-length arrays with an empty cache."""
import argparse
import resource
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binaries", type=Path, nargs="*", default=[Path("build/tmc")])
parser.add_argument("--baseline", type=Path, help="Legacy binary without variable-length array support")
args = parser.parse_args()
binaries = [p.resolve() for p in args.binaries]
baseline = args.baseline.resolve() if args.baseline else None
if baseline:
    binaries.insert(0, baseline)
for size in ("1000", "n"):
    samples = {binary: [] for binary in binaries}
    for i in range(15):
        for binary in binaries[::1 if i%2==0 else -1]:
            with tempfile.TemporaryDirectory() as work:
                src = Path(work)/"arrays.c"
                src.write_text("""void check(unsigned n) {
    __CPROVER_assume(n>0 && n<1000);
    unsigned a[N]; a[n-1]=n;
    { unsigned b[N]; b[0]=a[n-1]; __CPROVER_assert(b[0]==n,"ok"); }
    __CPROVER_assert(a[n-1]==n,"ok");
}""".replace("[N]", "["+size+"]"))
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                start = time.perf_counter()
                result = subprocess.run([binary, "--engine", "independent", "--stats", src, "check"],
                                        cwd=work, text=True, capture_output=True, timeout=30)
                wall = time.perf_counter()-start
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                if binary == baseline and size == "n":
                    assert result.returncode == 124 and "llvm.stacksave" in result.stdout+result.stderr, result
                else:
                    assert result.returncode == 0 and "PASS check" in result.stdout, result
                cpu = after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime
                samples[binary].append((wall*1000, cpu*1000))
    for binary, times in samples.items():
        wall, cpu = map(statistics.median, zip(*times))
        status = "UNKNOWN" if binary == baseline and size == "n" else "PASS"
        print(f"a[{size}] {binary} {status} wall={wall:.2f}ms cpu={cpu:.2f}ms", flush=True)
