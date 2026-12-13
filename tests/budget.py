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

    # 監視対象の孫プロセスまでSIGTERMを無視させ、時間切れと外部中断の両方を検査する。
    source.write_text('void check(void) { __CPROVER_assert(1,"test"); }')
    mock = work / "cbmc"
    mock.write_text("""#!/usr/bin/python3
import os, signal, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
if not os.fork():
    with open("descendant", "w") as out:
        print(os.getpid(), file=out)
time.sleep(6)
""")
    mock.chmod(0o700)
    env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}")
    marker = work / "descendant"
    for interrupt in [False, True]:
        command[2] = "10000" if interrupt else "800"
        with subprocess.Popen(command, cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as job:
            if interrupt:
                deadline = time.monotonic() + 3
                while not marker.exists() and job.poll() is None and time.monotonic() < deadline:
                    time.sleep(0.01)
                job.send_signal(signal.SIGINT)
            stdout, stderr = job.communicate(timeout=5)
            assert job.returncode == (130 if interrupt else 124), (job.returncode, stderr)
            if not interrupt:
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
print("Timeout, cancellation and process group checks passed")
