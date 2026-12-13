"""Verify generated Pulse reuse separately from C equivalence checking."""
import os
from pathlib import Path
import shutil
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_TEST",root/"build/tmc")).resolve()
original = (root/"examples/pal_guard.c").read_text()
caller = root/"examples/guard_caller.c"
grouped = original.replace("result = x / d;", "result = (x / d);")
changed = original.replace("result = x / d;", "result = (x + 0u) / d;")


def verify(work, source, env, engine="independent", status=0):
    module = work/"guard.c"
    module.write_text(source)
    p = run([tmc,"--engine",engine,"--stats","--pal",module,caller,"bounded"],env=env,
            cwd=work,text=True,capture_output=True,timeout=90)
    assert p.returncode==status,(p.args,p.stdout,p.stderr)
    return p.stdout+p.stderr


with TemporaryDirectory() as tmp:
    work = Path(tmp)
    out = verify(work,original,os.environ)
    assert "PROVED quotient" in out and "PULSE HIT" not in out,out
    out = verify(work,grouped,os.environ)
    assert "PULSE HIT quotient" in out and "PROVED quotient" in out and "HIT bounded" in out,out
    assert "tmc_compare" in out,out
    out = verify(work,changed,os.environ)
    assert "PULSE HIT" not in out and "PROVED quotient" in out,out
    assert "PAL HIT quotient" in verify(work,changed,os.environ)
    assert len(list((work/".tmc").glob("*.pulse")))==2

# Run real PAL on all rows and observe only verifier invocation counts via an isolated stub.
for row in (root/"build/pulse_cache.tsv").read_text().splitlines()[1:]:
    pulse,environment,engine,record = row.split()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        log = work/"calls"
        stub = work/"fstar.exe"
        stub.write_text("""#!/bin/sh
if [ "$1" = --version ]; then echo "$TEST_VERSION"; exit 0; fi
echo proof >>calls
exit "${TEST_EXIT:-0}"
""")
        stub.chmod(0o700)
        env = dict(os.environ,PATH=f"{work}:{os.environ['PATH']}",TEST_VERSION="one")
        verify(work,original,env)
        receipt, = (work/".tmc").glob("*.pulse")
        if record=="missing":
            receipt.unlink()
        if record=="corrupt":
            receipt.write_text("broken")
        if environment=="changed":
            env["TEST_VERSION"]="two"
        out = verify(work,grouped if pulse=="same" else changed,env,engine)
        hit = pulse==environment=="same" and record=="valid"
        assert ("PULSE HIT quotient" in out)==hit,(row,out)
        assert log.read_text().count("proof")==2-int(hit),(row,out)
        assert "PROVED quotient" in out and "PAL HIT" not in out,out
        if pulse==environment=="same":
            assert receipt.read_bytes()!=b"broken"
        # Even if a translator maps a buggy implementation to the same Pulse, do not publish if C equivalence fails.
        if hit:
            pal = work/"pal"
            real = shutil.which("pal")
            env["REAL_PAL"]=real
            pal.write_text("""#!/bin/sh
for arg do
  case "$arg" in *.c) cp template "$arg";; esac
done
exec "$REAL_PAL" "$@"
""")
            pal.chmod(0o700)
            (work/"template").write_text(original)
            verify(work,original+"\n",env,engine)
            before = set((work/".tmc").glob("*.pal"))
            out = verify(work,original.replace("result = x / d;","result = 0u;"),env,engine,2)
            assert "PULSE HIT" in out and "equivalence proof failed" in out,out
            assert before==set((work/".tmc").glob("*.pal"))
        before = set((work/".tmc").glob("*.pulse"))
        env.update(TEST_VERSION="failed",TEST_EXIT="1")
        assert "proof failed" in verify(work,original,env,engine,2)
        assert before==set((work/".tmc").glob("*.pulse"))
print("Pulse reuse, environment, invalidation and independent C equivalence passed")
