"""Verify process-group cleanup, parent-death watchdog, and helper wall-clock timeout."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
bin_dir = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve().parent
tmc = bin_dir / "tmc"
tmc_clang = bin_dir / "tmc-clang"
tmc_ir = bin_dir / "tmc-ir"
clang_bin = Path(os.environ.get("LLVM_ROOT", "/opt/homebrew/opt/llvm@22")) / "bin/clang"

HEAVY_C = """
unsigned fib(unsigned n) {
    if (n <= 1) return 1;
    return fib(n - 1) + fib(n - 2);
}
void check(unsigned n) {
    if (n > 20) return;
    __CPROVER_assert(fib(n) > 0, "pos");
}
"""

SIMPLE_C = 'void check(void) { __CPROVER_assert(1, "ok"); }\n'


def list_procs():
    out = subprocess.check_output(["ps", "-ax", "-o", "pid=,ppid=,args="], text=True)
    procs = []
    for line in out.splitlines():
        parts = line.strip().split(None, 2)
        if len(parts) == 3:
            procs.append((int(parts[0]), int(parts[1]), parts[2]))
    return procs


def find_descendants(root_pid):
    procs = list_procs()
    by_parent = {}
    info = {}
    for pid, ppid, args in procs:
        by_parent.setdefault(ppid, []).append(pid)
        info[pid] = (ppid, args)
    found = []
    stack = list(by_parent.get(root_pid, []))
    while stack:
        pid = stack.pop()
        found.append((pid, info[pid][0], info[pid][1]))
        stack.extend(by_parent.get(pid, []))
    return found


def wait_for_helper(sup_pid, target_name, timeout=5.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        desc = find_descendants(sup_pid)
        worker_pid = None
        helper_pid = None
        for pid, ppid, args in desc:
            if ppid == sup_pid and "tmc" in args and "tmc-clang" not in args and "tmc-ir" not in args:
                worker_pid = pid
            if target_name in args:
                helper_pid = pid
        if worker_pid and helper_pid:
            return worker_pid, helper_pid
        time.sleep(0.02)
    raise AssertionError(f"timed out waiting for {target_name} under {sup_pid}")


def assert_pid_gone(pid, timeout=5.0):
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return
        time.sleep(0.02)
    raise AssertionError(f"process {pid} survived")


def run_pict_row(timeout_mode, helper_limit, event, target):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "case.c"
        is_heavy = event != "normal"
        src.write_text(HEAVY_C if is_heavy else SIMPLE_C)
        cmd = [str(tmc), "--engine", "independent"]
        if timeout_mode == "short":
            cmd.extend(["--timeout-ms", "400"])
        elif timeout_mode == "long":
            cmd.extend(["--timeout-ms", "15000"])
        if is_heavy:
            cmd.extend(["--unwind", "30"])
        cmd.extend([str(src), "check"])

        env = dict(os.environ)
        env["TMC_CLANG"] = "batch" if target == "tmc_clang" else "external"
        env.pop("TMC_INDEP_TIMEOUT_MS", None)
        if helper_limit == "default":
            env.pop("TMC_HELPER_TIMEOUT_MS", None)
        elif helper_limit == "zero":
            env["TMC_HELPER_TIMEOUT_MS"] = "0"
        elif helper_limit == "short":
            env["TMC_HELPER_TIMEOUT_MS"] = "300"
        elif helper_limit == "invalid":
            env["TMC_HELPER_TIMEOUT_MS"] = "not-a-number"

        target_name = "tmc-clang" if target == "tmc_clang" else "tmc-ir"

        if event == "normal":
            p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=15)
            assert p.returncode == 0 and "PASS check" in p.stdout, (p.returncode, p.stdout, p.stderr)
            return

        if event == "helper_hang":
            p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=15)
            if timeout_mode == "short" and helper_limit != "short":
                assert p.returncode == 124 and "UNKNOWN timeout" in p.stderr, (p.returncode, p.stdout, p.stderr)
            elif helper_limit == "short" and timeout_mode != "short":
                expected_rc = 2 if target == "tmc_clang" else 124
                assert p.returncode == expected_rc and "helper wall timeout exceeded" in p.stderr, (
                    p.returncode, p.stdout, p.stderr
                )
            elif timeout_mode == "short" and helper_limit == "short":
                assert p.returncode in (2, 124) and (
                    "UNKNOWN timeout" in p.stderr or "helper wall timeout exceeded" in p.stderr
                ), (p.returncode, p.stdout, p.stderr)
            else:
                raise AssertionError(f"unexpected hang row: {(timeout_mode, helper_limit, event, target)}")
            assert "PASS check" not in p.stdout
            assert not list((work / ".tmc").glob("*.ir"))
            assert not list((work / ".tmc").glob("*.ok"))
            return

        proc = subprocess.Popen(cmd, cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        try:
            worker_pid, helper_pid = wait_for_helper(proc.pid, target_name)
            if event == "parent_sigterm":
                proc.send_signal(signal.SIGTERM)
                stdout, stderr = proc.communicate(timeout=5)
                assert proc.returncode == 128 + signal.SIGTERM, (proc.returncode, stdout, stderr)
            elif event == "supervisor_sigkill":
                proc.send_signal(signal.SIGKILL)
                proc.communicate(timeout=5)
                assert proc.returncode == -signal.SIGKILL
                assert_pid_gone(worker_pid)
            elif event == "worker_crash":
                os.kill(worker_pid, signal.SIGKILL)
                stdout, stderr = proc.communicate(timeout=5)
                assert proc.returncode == 2 and "signal" in stderr, (proc.returncode, stdout, stderr)
            else:
                raise AssertionError(f"unknown event: {event}")
            assert_pid_gone(helper_pid)
            assert not list((work / ".tmc").glob("*.ir"))
            assert not list((work / ".tmc").glob("*.ok"))
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


rows = (root / "build/watchdog.tsv").read_text().splitlines()[1:]
for row in rows:
    t_mode, h_lim, ev, tgt = row.split("\t")
    assert not (ev == "helper_hang" and t_mode != "short" and h_lim != "short"), row
    run_pict_row(t_mode, h_lim, ev, tgt)
print(f"Watchdog PICT matrix passed ({len(rows)}/{len(rows)} rows executed)")

# Direct test 1: stale TMC_PARENT_PID (parent died between fork and exec) causes immediate exit 143.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, TMC_PARENT_PID="999999", TMC_HELPER_TIMEOUT_MS="0")
    p = subprocess.run(
        [str(tmc_clang), "8", "0", "1", "1", str(clang_bin), str(work / "a.c"), str(work / "a.bc"), "main", str(work / "r.out")],
        cwd=work, env=env, capture_output=True, text=True, timeout=5,
    )
    assert p.returncode == 128 + signal.SIGTERM and "parent exited" in p.stderr, (p.returncode, p.stderr)

    p2 = subprocess.run(
        [str(tmc_ir), "8", "0", "main", str(work / "a.bc")],
        cwd=work, env=env, capture_output=True, text=True, timeout=5,
    )
    assert p2.returncode == 128 + signal.SIGTERM and "parent exited" in p2.stderr, (p2.returncode, p2.stderr)
print("Stale TMC_PARENT_PID orphan-on-exec check passed")

# Direct test 2: tmc-clang blocked on stdin (+1 parallel SDK pipe) stops on helper wall timeout.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    env = dict(os.environ, TMC_HELPER_TIMEOUT_MS="250")
    env.pop("TMC_PARENT_PID", None)
    env.pop("TMC_SUPERVISOR_PID", None)
    start = time.monotonic()
    proc = subprocess.Popen(
        [str(tmc_clang), "8", "0", "3", "+1", str(clang_bin), "-isysroot", "", str(work / "a.c"), str(work / "a.bc"), "main", str(work / "r.out")],
        cwd=work, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    )
    try:
        proc.wait(timeout=5)
        elapsed = time.monotonic() - start
        stderr = proc.stderr.read()
        assert proc.returncode == 124 and "helper wall timeout exceeded" in stderr, (proc.returncode, stderr)
        assert elapsed < 3.0, elapsed
    finally:
        if proc.stdin:
            proc.stdin.close()
        if proc.stdout:
            proc.stdout.close()
        if proc.stderr:
            proc.stderr.close()
        if proc.poll() is None:
            proc.kill()
            proc.wait()
print("Blocked-stdin tmc-clang wall timeout check passed")

# Direct test 3: standalone parent dies via SIGKILL while test runner holds stdin write end open
# so EOF cannot close stdin; child must exit purely via parent-death watchdog.
# Test both with TMC_PARENT_PID (race-free even during dyld startup) and without TMC_PARENT_PID (after startup).
for with_parent_env in (True, False):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        pid_file = work / "child.pid"
        r_fd, w_fd = os.pipe()
        launcher = work / "launcher.py"
        set_parent = 'env["TMC_PARENT_PID"] = str(os.getpid())' if with_parent_env else 'env.pop("TMC_PARENT_PID", None)'
        launcher.write_text(f"""import os, subprocess, time
env = dict(os.environ, TMC_HELPER_TIMEOUT_MS="0")
{set_parent}
env.pop("TMC_LIFETIME_FD", None)
p = subprocess.Popen(
    [{str(tmc_clang)!r}, "8", "0", "3", "+1", {str(clang_bin)!r}, "-isysroot", "",
     {str(work / "a.c")!r}, {str(work / "a.bc")!r}, "main", {str(work / "r.out")!r}],
    stdin={r_fd}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env=env, close_fds=True
)
with open({str(pid_file)!r} + ".tmp", "w") as f:
    f.write(str(p.pid))
os.replace({str(pid_file)!r} + ".tmp", {str(pid_file)!r})
time.sleep(30)
""")
        parent = subprocess.Popen([sys.executable, str(launcher)], cwd=work, pass_fds=(r_fd,))
        os.close(r_fd)
        try:
            deadline = time.monotonic() + 5.0
            while not pid_file.exists() and time.monotonic() < deadline:
                time.sleep(0.02)
            assert pid_file.exists(), "launcher did not record child pid"
            child_pid = int(pid_file.read_text().strip())
            if not with_parent_env:
                time.sleep(0.3)
            # Keep w_fd open so stdin never sees EOF when parent dies.
            parent.send_signal(signal.SIGKILL)
            parent.wait(timeout=5)
            assert_pid_gone(child_pid)
        finally:
            os.close(w_fd)
            if parent.poll() is None:
                parent.kill()
                parent.wait()
print("Standalone parent-SIGKILL (open stdin write end) orphan detection checks passed")

# Direct test 4: full stderr pipe does not block helper wall-clock termination.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    err_r, err_w = os.pipe()
    os.set_blocking(err_w, False)
    try:
        chunk = b"x" * 4096
        while True:
            try:
                os.write(err_w, chunk)
            except BlockingIOError:
                break
    finally:
        os.set_blocking(err_w, True)
    in_r, in_w = os.pipe()
    env = dict(os.environ, TMC_HELPER_TIMEOUT_MS="250")
    env.pop("TMC_PARENT_PID", None)
    env.pop("TMC_LIFETIME_FD", None)
    start = time.monotonic()
    proc = subprocess.Popen(
        [str(tmc_clang), "8", "0", "3", "+1", str(clang_bin), "-isysroot", "",
         str(work / "a.c"), str(work / "a.bc"), "main", str(work / "r.out")],
        cwd=work, env=env, stdin=in_r, stdout=subprocess.DEVNULL, stderr=err_w,
    )
    os.close(in_r)
    os.close(err_w)
    try:
        proc.wait(timeout=5)
        elapsed = time.monotonic() - start
        assert proc.returncode == 124, proc.returncode
        assert elapsed < 3.0, elapsed
    finally:
        os.close(in_w)
        os.close(err_r)
        if proc.poll() is None:
            proc.kill()
            proc.wait()
print("Full-stderr-pipe non-blocking helper wall timeout check passed")

# Direct test 5: supervisor SIGKILL stops worker and external SIGTERM-ignoring CBMC stub
# even when caller ignores SIGTERM.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "case.c"
    src.write_text(SIMPLE_C)
    marker = work / "stub.pid"
    stub = work / "cbmc"
    stub.write_text(f"""#!/usr/bin/python3
import os, signal, sys, time
if "--version" in sys.argv:
    print("6.11.0 (cbmc-6.11.0)")
    sys.exit(0)
if "--preprocess" in sys.argv:
    print('# 1 "case.c"')
    print('void check(void) {{}}')
    sys.exit(0)
signal.signal(signal.SIGTERM, signal.SIG_IGN)
with open({str(marker)!r} + ".tmp", "w") as f:
    f.write(str(os.getpid()))
os.replace({str(marker)!r} + ".tmp", {str(marker)!r})
time.sleep(30)
""")
    stub.chmod(0o700)
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}")

    def ignore_sigterm():
        signal.signal(signal.SIGTERM, signal.SIG_IGN)

    proc = subprocess.Popen(
        [str(tmc), "--engine", "cbmc", "--full", str(src), "check"],
        cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
        preexec_fn=ignore_sigterm,
    )
    try:
        deadline = time.monotonic() + 5.0
        while not marker.exists() and proc.poll() is None and time.monotonic() < deadline:
            time.sleep(0.02)
        assert marker.exists(), "cbmc stub did not start"
        stub_pid = int(marker.read_text().strip())
        worker_pids = [pid for pid, ppid, _ in find_descendants(proc.pid) if ppid == proc.pid]
        proc.send_signal(signal.SIGKILL)
        proc.wait(timeout=5)
        assert_pid_gone(stub_pid)
        for wp in worker_pids:
            assert_pid_gone(wp)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
print("Supervisor SIGKILL with SIGTERM-ignoring external stub check passed")

# Direct test 6: worker exiting normally (code 0) still stops stray SIGTERM-ignoring descendant
# while preserving exit code 0.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "case.c"
    src.write_text(SIMPLE_C)
    marker = work / "stray.pid"
    stub = work / "cbmc"
    stub.write_text(f"""#!/usr/bin/python3
import os, signal, sys, time
if "--version" in sys.argv:
    print("6.11.0 (cbmc-6.11.0)")
    sys.exit(0)
if "--preprocess" in sys.argv:
    print('# 1 "case.c"')
    print('void check(void) {{}}')
    sys.exit(0)
pid = os.fork()
if pid == 0:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    with open({str(marker)!r} + ".tmp", "w") as f:
        f.write(str(os.getpid()))
    os.replace({str(marker)!r} + ".tmp", {str(marker)!r})
    time.sleep(30)
    os._exit(0)
# Wait briefly so stray child records its PID before parent returns success.
deadline = time.monotonic() + 3.0
while not os.path.exists({str(marker)!r}) and time.monotonic() < deadline:
    time.sleep(0.01)
print("VERIFICATION SUCCESSFUL")
sys.exit(0)
""")
    stub.chmod(0o700)
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}")
    p = subprocess.run(
        [str(tmc), "--engine", "cbmc", "--full", str(src), "check"],
        cwd=work, env=env, capture_output=True, text=True, timeout=10,
    )
    assert p.returncode == 0 and "PASS check" in p.stdout, (p.returncode, p.stdout, p.stderr)
    assert marker.exists(), "stray child did not record PID"
    stray_pid = int(marker.read_text().strip())
    assert_pid_gone(stray_pid)
print("Normal worker exit stray SIGTERM-ignoring descendant cleanup check passed")

# Direct test 7: out-of-range TMC_PARENT_PID passed directly to tmc-ir is rejected safely
# (does not wrap around to a low PID like 2), while a valid mismatched PID exits 143.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "ok.c"
    src.write_text("void check(void) {}\n")
    bc = work / "ok.bc"
    subprocess.run([str(clang_bin), "-emit-llvm", "-c", "-O1", "-Xclang", "-disable-llvm-passes",
                    "-o", str(bc), str(src)], cwd=work, check=True)
    for bad_pid in ("2147483648", "4294967298", "99999999999999999999999"):
        env = dict(os.environ, TMC_PARENT_PID=bad_pid, TMC_HELPER_TIMEOUT_MS="5000")
        env.pop("TMC_LIFETIME_FD", None)
        p = subprocess.run([str(tmc_ir), "8", "0", "check", str(bc)],
                           cwd=work, env=env, capture_output=True, text=True, timeout=10)
        assert p.returncode == 0 and "PASS check" in p.stdout, (bad_pid, p.returncode, p.stdout, p.stderr)
    env = dict(os.environ, TMC_PARENT_PID="999999", TMC_HELPER_TIMEOUT_MS="5000")
    env.pop("TMC_LIFETIME_FD", None)
    p = subprocess.run([str(tmc_ir), "8", "0", "check", str(bc)],
                       cwd=work, env=env, capture_output=True, text=True, timeout=10)
    assert p.returncode == 128 + signal.SIGTERM, (p.returncode, p.stderr)
print("Direct helper out-of-range TMC_PARENT_PID safety check passed")

# Direct test 8: closed stderr pipe does not trigger SIGPIPE; exit codes remain 124 (timeout) and 143 (parent dead).
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    # 8a: wall timeout with closed stderr read end
    err_r, err_w = os.pipe()
    os.close(err_r)
    in_r, in_w = os.pipe()
    env = dict(os.environ, TMC_HELPER_TIMEOUT_MS="200")
    env.pop("TMC_PARENT_PID", None)
    env.pop("TMC_LIFETIME_FD", None)
    proc = subprocess.Popen(
        [str(tmc_clang), "8", "0", "3", "+1", str(clang_bin), "-isysroot", "",
         str(work / "a.c"), str(work / "a.bc"), "main", str(work / "r.out")],
        cwd=work, env=env, stdin=in_r, stdout=subprocess.DEVNULL, stderr=err_w,
    )
    os.close(in_r)
    os.close(err_w)
    try:
        proc.wait(timeout=5)
        assert proc.returncode == 124, proc.returncode
    finally:
        os.close(in_w)
        if proc.poll() is None:
            proc.kill()
            proc.wait()
    # 8b: parent-dead with closed stderr read end
    err_r, err_w = os.pipe()
    os.close(err_r)
    env = dict(os.environ, TMC_PARENT_PID="999999", TMC_HELPER_TIMEOUT_MS="0")
    env.pop("TMC_LIFETIME_FD", None)
    proc2 = subprocess.Popen(
        [str(tmc_ir), "8", "0", "main", str(work / "a.bc")],
        cwd=work, env=env, stdout=subprocess.DEVNULL, stderr=err_w,
    )
    os.close(err_w)
    proc2.wait(timeout=5)
    assert proc2.returncode == 128 + signal.SIGTERM, proc2.returncode
print("Closed-stderr-pipe SIGPIPE-free exit code checks passed")

# Direct test 9: supervisor SIGKILLed mid-shutdown (right after sending SIGTERM to worker group)
# still results in guardian stopping SIGTERM-ignoring external stub.
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "case.c"
    src.write_text(SIMPLE_C)
    ready = work / "ready.pid"
    got_term = work / "got_term"
    stub = work / "cbmc"
    stub.write_text(f"""#!/usr/bin/python3
import os, signal, sys, time
if "--version" in sys.argv:
    print("6.11.0 (cbmc-6.11.0)")
    sys.exit(0)
if "--preprocess" in sys.argv:
    print('# 1 "case.c"')
    print('void check(void) {{}}')
    sys.exit(0)
def on_term(signum, frame):
    with open({str(got_term)!r}, "w") as f:
        f.write("1")
signal.signal(signal.SIGTERM, on_term)
with open({str(ready)!r} + ".tmp", "w") as f:
    f.write(str(os.getpid()))
os.replace({str(ready)!r} + ".tmp", {str(ready)!r})
time.sleep(30)
""")
    stub.chmod(0o700)
    env = dict(os.environ, PATH=f"{work}:{os.environ['PATH']}")
    proc = subprocess.Popen(
        [str(tmc), "--engine", "cbmc", "--full", str(src), "check"],
        cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        deadline = time.monotonic() + 5.0
        while not ready.exists() and proc.poll() is None and time.monotonic() < deadline:
            time.sleep(0.01)
        assert ready.exists(), "stub did not start"
        stub_pid = int(ready.read_text().strip())
        desc_pids = [pid for pid, _, _ in find_descendants(proc.pid)]
        # Trigger supervisor stop() via SIGTERM, then immediately SIGKILL supervisor once stub sees SIGTERM.
        proc.send_signal(signal.SIGTERM)
        deadline = time.monotonic() + 3.0
        while not got_term.exists() and time.monotonic() < deadline:
            time.sleep(0.002)
        assert got_term.exists(), "stub did not observe SIGTERM before grace window ended"
        assert proc.poll() is None, f"supervisor exited before SIGKILL: {proc.returncode}"
        proc.send_signal(signal.SIGKILL)
        proc.wait(timeout=5)
        assert proc.returncode == -signal.SIGKILL, proc.returncode
        assert_pid_gone(stub_pid)
        for dp in desc_pids:
            assert_pid_gone(dp)
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
print("Mid-shutdown supervisor SIGKILL guardian takeover check passed")
