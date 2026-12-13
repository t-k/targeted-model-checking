import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

tmc = Path(__file__).resolve().parents[1] / "build/tmc"

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    source = work / "case.c"
    command = [tmc, "--timeout-ms", "10000", "--full", source, "check"]
    for body, code in [("1", 0), ("0", 10), ("1 + ", 2)]:
        source.write_text(f'void check(void) {{ __CPROVER_assert({body},"test"); }}')
        result = subprocess.run(command, cwd=work, capture_output=True, timeout=15)
        assert result.returncode == code, result

    # Make even monitored grandchild processes ignore SIGTERM, and test both timeout and external interruption.
    source.write_text('void check(void) { __CPROVER_assert(1,"test"); }')
    mock = work / "cbmc"
    mock.write_text("""#!/usr/bin/python3
import os, signal, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
if not os.fork():
    with open("descendant.new", "w") as out:
        print(os.getpid(), file=out)
    os.rename("descendant.new", "descendant")
time.sleep(6)
""")
    mock.chmod(0o700)
    env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}")
    marker = work / "descendant"
    for event, code in [("timeout", 124), ("interrupt", 130), ("crash", 2)]:
        command[2] = "800" if event == "timeout" else "10000"
        with subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as job:
            if event != "timeout":
                deadline = time.monotonic() + 3
                while not marker.exists() and job.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.01)
                if event == "interrupt":
                    job.send_signal(signal.SIGINT)
                else:
                    # Verify the spawned verification worker's PID and command line before terminating it.
                    leader = os.getpgid(int(marker.read_text()))
                    child = subprocess.check_output(
                        ["ps", "-p", str(leader), "-o", "ppid=,comm=,args="], text=True)
                    parent, name, args = child.strip().split(None, 2)
                    assert int(parent) == job.pid and (name == "tmc" or str(tmc).startswith(name))
                    assert args.startswith(str(tmc)) and str(source) in args
                    os.kill(leader, signal.SIGTERM)
            stdout, stderr = job.communicate(timeout=5)
            assert job.returncode == code, (job.returncode, stderr)
            if event == "crash":
                assert b"signal" in stderr, stderr
            if event == "timeout":
                assert b"UNKNOWN" in stdout + stderr
            assert b"PASS" not in stdout
        pid = int(marker.read_text())
        for _ in range(100):
            try:
                os.kill(pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.01)
        else:
            raise AssertionError(f"descendant {pid} survived")
        marker.unlink()
    assert not list((work / ".tmc").glob("*.ok"))
    assert not list((work / ".tmc").glob("tmp.*"))
    assert not list((work / ".tmc").glob("run.*"))
print("Timeout, cancellation and process group checks passed")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work/".tmc").write_text("file")
    p = subprocess.run([tmc,"--timeout-ms","5000","input.c"],cwd=work,capture_output=True)
    assert p.returncode == 2 and b".tmc" in p.stderr,p
