"""Batches of entries give the same results for every worker count, and worker processes never outlive their parent."""
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import tempfile
import time

from tmc_run import PRELUDE, TMC, parallel

SOURCE = PRELUDE + """
int missing(int);
#define SUM unsigned char a[4]; unsigned s = 0; for (int i = 0; i < 4; i++) { a[i] = __VERIFIER_nondet_uchar(); s += a[i]; }
void pass_a(void) { SUM CHECK(s <= 1020); }
void fail_a(void) { SUM CHECK(s < 1020); }
void unknown_a(void) { CHECK(missing(1)); }
void pass_b(void) { SUM CHECK(s >= a[0]); }
void fail_b(void) { SUM CHECK(s > a[0]); }
void pass_c(void) { SUM CHECK((s & 1) == ((a[0] ^ a[1] ^ a[2] ^ a[3]) & 1)); }
void vacuous(void) { __CPROVER_assume(0); CHECK(0); }
void pass_d(void) { SUM CHECK(s != 1021); }
void hard(void) {
    unsigned long a = __VERIFIER_nondet_uint(), b = __VERIFIER_nondet_uint();
    __CPROVER_assume(a > 1 && b > 1 && a <= b); CHECK(a * b != 4611686018427387847ul); // The largest prime below 2^62.
}
void hard_too(void) { hard(); }
"""
ENTRIES = ["pass_a", "fail_a", "unknown_a", "pass_b", "fail_b", "pass_c", "vacuous", "pass_d"]


def tmc(work, *options, entries=ENTRIES, **env):
    return subprocess.run([TMC, "--engine", "llvm", *options, "t.c", *entries], cwd=work, text=True, capture_output=True,
                          timeout=120, env=dict(os.environ, **env))


def fresh(check):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "t.c").write_text(SOURCE)
        return check(tmp)


def results(workers, *options, entries=ENTRIES):
    def check(work):
        first, second = (tmc(work, *options, entries=entries, TMC_ENTRY_WORKERS=workers) for _ in range(2))
        assert first.returncode == second.returncode == 10, (workers, first, second)
        # Passing entries come from the cache the second time; the rest are verified again.
        assert second.stdout.replace("HIT ", "PASS ") == first.stdout and second.stdout.count("HIT ") == 5, (workers, second)
        return first.stdout
    return fresh(check)


def processes():
    """Map every running process to its parent and command; zombies have already ended."""
    lines = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,stat=,comm="], text=True, capture_output=True, check=True).stdout
    rows = (line.split(None, 3) for line in lines.splitlines())
    return {int(row[0]): (int(row[1]), row[3]) for row in rows if len(row) == 4 and not row[2].startswith("Z")}


def wait_for(condition, seconds=20):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        if found := condition():
            return found
        time.sleep(0.05)
    raise AssertionError("timed out")


def clang_processes(tool):
    """The worker processes of a run and the process that started them."""
    table = processes()
    known = {tool.pid}
    for _ in range(5):
        known |= {pid for pid, (parent, _) in table.items() if parent in known}
    clang = {pid for pid in known if "tmc-clang" in table.get(pid, (0, ""))[1]}
    workers = {pid for pid in clang if table[pid][0] in clang}
    return workers, clang - workers


def start(work, *options, entries, workers):
    return subprocess.Popen([TMC, "--engine", "llvm", *options, "t.c", *entries], cwd=work, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, text=True,
                            env=dict(os.environ, TMC_ENTRY_WORKERS=workers, TMC_QUERY_RLIMIT="0"))


def kill_parent():
    """No worker outlives the process that started it, and nothing passes."""
    def check(work):
        tool = start(work, entries=["hard", "hard_too"], workers="2")
        try:
            workers, parents = wait_for(lambda: (found := clang_processes(tool)) and len(found[0]) == 2 and found)
            os.kill(min(parents), signal.SIGKILL)
            out, err = tool.communicate(timeout=30)
            wait_for(lambda: not (workers | parents) & processes().keys())
        finally:
            tool.kill()
            tool.wait()
        assert tool.returncode == 2 and "PASS" not in out, (tool.returncode, out, err)
    fresh(check)


def kill_worker(workers, *options):
    """An entry whose worker dies is reported as such; the others keep their verdicts and cache records."""
    names, why = ["fail_a", "hard", "pass_a", "unknown_a"], "worker terminated by signal 9 (SIGKILL), possibly out of memory"

    def check(work):
        tool = start(work, "--stats", *options, entries=names, workers=workers)
        try:
            # The quick entries are done once they printed their statistics and only the worker of `hard` is left.
            # With one worker, `hard` starts second and holds up the rest.
            finished = 1 if workers == "1" else 3
            while finished:
                line = tool.stderr.readline()
                assert line, "ended early"
                finished -= "llvm steps=" in line
            time.sleep(1)
            victim = wait_for(lambda: len(found := clang_processes(tool)[0]) == 1 and found)
            os.kill(min(victim), signal.SIGKILL)
            out, err = tool.communicate(timeout=60)
        finally:
            tool.kill()
            tool.wait()
        assert tool.returncode == 2, (tool.returncode, out, err)
        if "--json" in options:
            report = json.loads(out)
            got = {e["entry"]: (e["verdict"], e["reason"]) for e in report["entries"]}
            assert list(got) == names and report["exit_code"] == 2, out
            assert got["hard"] == ("ERROR", "tool_error") and report["entries"][1]["detail"] == why, out
            assert [got[n][0] for n in names if n != "hard"] == ["FAIL", "PASS", "UNKNOWN"], out
        else:
            assert f"ERROR hard ({why})" in out and "FAIL fail_a\nTrace for fail_a" in out, (out, err)
            assert "PASS pass_a" in out and "UNKNOWN unknown_a" in out and "PASS hard" not in out, (out, err)
        # The proof was cached; the entry without a result was not.
        again = tmc(work, entries=["pass_a"], TMC_QUERY_RLIMIT="0")
        assert again.returncode == 0 and again.stdout.startswith("HIT pass_a"), again
        again = tmc(work, "--timeout-ms", "1500", entries=["hard"], TMC_QUERY_RLIMIT="0")
        assert again.returncode == 124 and "HIT" not in again.stdout, again
    fresh(check)


def broken_entry(mode):
    """An entry that cannot be verified at all does not hide the verdicts of the others either."""
    def check(work):
        p = tmc(work, entries=["fail_a", "nowhere", "pass_a"], TMC_CLANG=mode)
        assert p.returncode == 2 and "entry not defined: nowhere" in p.stderr, p
        assert "FAIL fail_a" in p.stdout and "ERROR nowhere (" in p.stdout and "PASS pass_a" in p.stdout, p
        assert tmc(work, entries=["pass_a"], TMC_CLANG=mode).stdout.startswith("HIT pass_a")
    fresh(check)


serial, *others = parallel([lambda w=w: results(w) for w in ("1", "2", "3", "8", "0", "junk", "-1", "99999999999999999999999")])
order = [line.split()[1] for line in serial.splitlines() if line.startswith(("PASS ", "FAIL ", "UNKNOWN "))]
assert sorted(order) == sorted(ENTRIES), serial
assert all(other == serial for other in others), (serial, others)


def workers(value):
    env = {} if value is None else {"TMC_ENTRY_WORKERS": value}
    p = fresh(lambda work: tmc(work, "--stats", **env))
    return int(re.search(r"^entry workers=(\d+)$", p.stderr, re.M).group(1))


# Whatever is not a positive number that fits selects the default instead of one process per entry.
default, three, *malformed = parallel([lambda v=v: workers(v) for v in
                                       (None, "3", "-1", "+8", " 8", "8x", "", "0", "99999999999999999999999")])
assert three == 3 and default <= 4 < len(ENTRIES) and set(malformed) == {default}, (default, three, malformed)


def partial(workers):
    """A global timeout keeps the entries that workers finished next to one that never ends."""
    p = fresh(lambda work: tmc(work, "--timeout-ms", "6000", entries=["hard", *ENTRIES], TMC_ENTRY_WORKERS=workers,
                               TMC_QUERY_RLIMIT="0"))
    assert p.returncode == 10 and "UNKNOWN hard (global timeout exceeded)" in p.stdout, p
    for name in ENTRIES:
        assert name in p.stdout and f"UNKNOWN {name} (global" not in p.stdout, (name, p)


parallel([lambda: partial("2"), lambda: partial("4"), kill_parent, lambda: kill_worker("1"), lambda: kill_worker("4"),
          lambda: kill_worker("4", "--json"), lambda: kill_worker("4", "--json", "--timeout-ms", "100000"),
          lambda: kill_worker("1", "--timeout-ms", "100000"), lambda: broken_entry("batch"), lambda: broken_entry("serial"),
          lambda: broken_entry("external")])
print(f"Parallel entry checks passed {len(ENTRIES)}")
