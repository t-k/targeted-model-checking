"""Record timeouts and successful checks separately on high-unrolling-cost examples."""
import re
import subprocess
import tempfile
import time
from pathlib import Path

root = Path(__file__).resolve().parents[1]
tmc = root/"build/tmc"
with tempfile.TemporaryDirectory() as work:
    path = Path(work)/"stress.c"
    path.write_text('void steps(unsigned x){unsigned s=x; for(unsigned i=0;i<4096u;i++){s++;}'
                    '__CPROVER_assert(s==x+4096u,"steps");}\n' +
                    'void paths(unsigned x){unsigned s=0u;' +
                    "".join(f"if(x & {1<<i}u){{s+=1u;}}" for i in range(32)) +
                    '__CPROVER_assert(s<=32u,"paths");}\n')
    for mode, args in [
        ("native", ["--engine", "native", "--stats", "--induct", path, "steps"]),
        ("cbmc", ["--cbmc", path, "--unwind", "4097", "--unwinding-assertions",
                  "--slice-formula", "--function", "steps"])
    ]:
        start = time.perf_counter()
        result = subprocess.run([tmc, "--timeout-ms", "30000", *args], cwd=work,
                                capture_output=True, text=True)
        elapsed = time.perf_counter()-start
        if mode=="native":
            assert result.returncode==0 and "induction=1" in result.stderr, result
        elif result.returncode==124:
            assert "UNKNOWN timeout" in result.stderr
        else:
            assert result.returncode==0 and "VERIFICATION SUCCESSFUL" in result.stdout, result
        print(mode, "UNKNOWN" if result.returncode else "PASS", f"{elapsed:.4f}s")
    late = subprocess.run([tmc, "--timeout-ms", "30000", "--engine", "native", "--induct",
                           root/"examples/induction.c", "late"], cwd=work, capture_output=True, text=True)
    assert late.returncode==10 and "@iteration" in late.stdout, late
    print(late.stdout)

# Measure a symbolic bound and a large fixed bound separately without caching.
for kind in ("symbolic","million"):
    with tempfile.TemporaryDirectory() as work:
        source=(root/"examples/series.c").read_text()
        if kind=="million":
            source=source.replace("unsigned n) {","void) { unsigned n=1000000u;")
        path=Path(work)/"series.c"
        path.write_text(source)
        start=time.perf_counter()
        result=subprocess.run([tmc,"--timeout-ms","30000","--engine","native","--induct",
                               "--stats",path,"series"],cwd=work,capture_output=True,text=True)
        elapsed=time.perf_counter()-start
        assert result.returncode==0 and "PASS series" in result.stdout, result
        assert "induction=2" in result.stderr and "quadratic=1" in result.stderr,result
        print(kind,"PASS",f"{elapsed:.4f}s",result.stderr.strip())

# Check destination inversion, untouched regions, and previous-element dependencies in an empty working directory.
with tempfile.TemporaryDirectory() as work:
    start=time.perf_counter()
    result=subprocess.run([tmc,"--timeout-ms","30000","--engine","independent","--induct",
                           "--stats",root/"examples/arrays.c","copy","series"],
                          cwd=work,capture_output=True,text=True)
    elapsed=time.perf_counter()-start
    assert result.returncode==0 and "PASS copy" in result.stdout and "PASS series" in result.stdout,result
    assert "arrays=2" in result.stderr and "prefixes=1" in result.stderr,result
    print("arrays PASS",f"{elapsed:.4f}s",result.stderr.strip())

# Check the transposed region and remaining zeros across all coordinates for arbitrary row counts.
source = (root/"examples/grid.c").read_text()
counts = []
for rows in (10, 1000, 1000000):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"grid.c"
        path.write_text(source.replace("1000", str(rows)))
        start = time.perf_counter()
        result = subprocess.run([tmc, "--timeout-ms", "30000", "--engine", "independent", "--induct",
                                 "--stats", path, "transpose"], cwd=work, capture_output=True, text=True)
        elapsed = time.perf_counter() - start
        assert result.returncode == 0 and "PASS transpose" in result.stdout, result
        assert "grids=2" in result.stderr and "induction=6" in result.stderr, result
        counts.append(int(re.search(r"queries=(\d+)", result.stderr)[1]))
        print("transpose", rows, "PASS", f"{elapsed:.4f}s", result.stderr.strip())
assert len(set(counts)) == 1, counts

# Check arbitrary iteration counts, pointer updates, and violations beyond the unwind bound in LLVM.
for entry, expected in (("check", 0), ("late", 10)):
    with tempfile.TemporaryDirectory() as work:
        start = time.perf_counter()
        p = subprocess.run([tmc, "--engine", "independent", "--induct", "--stats", "--unwind", "8",
                            "--timeout-ms", "15000", root/"examples/ir_loop.c", entry],
                           cwd=work, text=True, capture_output=True)
        seconds = time.perf_counter()-start
        assert p.returncode == expected and "induction=1 " in p.stderr, p
        if expected:
            assert "iteration = #x000f4240" in p.stdout and "unwinding assertion" not in p.stdout, p
        else:
            assert "PASS check" in p.stdout, p
        print("llvm", entry, f"{seconds:.4f}s", p.stderr.splitlines()[-1])
