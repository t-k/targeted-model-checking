"""展開コストの大きな例で時間切れと検査成功を別に記録する。"""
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
