from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = root / "build/tmc"


def execute(*args, code=0):
    r = run([tmc, "--timeout-ms", "10000", *args], cwd=tmp, capture_output=True, text=True)
    assert r.returncode == code, r
    return r.stdout + r.stderr


with TemporaryDirectory() as tmp:
    case = Path(tmp)/"case.c"
    source = (root/"examples/annotated.c").read_text()
    for line in (root/"build/backend.tsv").read_text().splitlines()[1:]:
        interval, solver, prop = line.split()
        case.write_text(source.replace("i<=n", "i<n") if prop=="invariant" else
                        source.replace('s==3u*n','s==4u*n') if prop=="wrong" else source)
        opts = ["--loop-contracts", "--engine", solver]
        if interval=="yes":
            opts.append("--interval")
        code = 0 if prop=="correct" else 10
        out = execute(*opts, case, "sum", code=code)
        assert "HIT" not in out
        if prop=="invariant":
            assert "invariant" in out
        if code==0:
            assert "HIT sum" in execute(*opts, case, "sum")
    case.write_text(source)
    execute("--cbmc", case, "--unwind", "8", "--function", "sum", code=10)
    helper = Path(tmp)/"other.c"
    helper.write_text("int other(int x){return x;}")
    case.write_text('int other(int); void f(int x){__CPROVER_assert(other(x)==x,"call");}')
    for mode in ["cbmc", "smt"]:
        args=["--engine",mode,"--unit",helper,"--function","f",case]
        execute(*args)
        assert "HIT f" in execute(*args)
    helper.write_text("int other(int x){return x+1;}")
    for mode in ["cbmc", "smt"]:
        execute("--engine",mode,"--unit",helper,case,"f",code=10)
    case.write_text('#include "value.h"\nvoid test(void){__CPROVER_assert(VALUE==MASK,"mask");}')
    (Path(tmp)/"inc").mkdir()
    (Path(tmp)/"inc/value.h").write_text("#define VALUE 1\n")
    execute("-Iinc","-DMASK=1",case,"test")
    execute("-Iinc","-DMASK=2",case,"test",code=10)

    # Reject CBMC older than 6.11 rather than silently returning PASS.
    import os
    fake_bin = Path(tmp) / "fakebin"
    fake_bin.mkdir()
    fake_cbmc = fake_bin / "cbmc"
    fake_cbmc.write_text("#!/bin/sh\necho '6.10.0 (cbmc-6.10.0) 64-bit'\n")
    fake_cbmc.chmod(0o755)
    env = dict(os.environ, PATH=f"{fake_bin}:{os.environ.get('PATH', '')}")
    r_old = run([tmc, "--engine", "cbmc", case, "test"], cwd=tmp, env=env, capture_output=True, text=True)
    assert r_old.returncode == 2 and "cbmc 6.11 or newer is required" in (r_old.stdout + r_old.stderr), r_old
print("GOTO contracts, intervals, incremental SMT and linked units passed")
