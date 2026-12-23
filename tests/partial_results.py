"""Regression tests for results that must survive a global timeout or a missing CBMC installation."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()

# The sum of three cubes is never 4 modulo 9; proving it bit-precisely takes far longer than any budget here.
SOURCE = """
typedef unsigned long long u64;
void __CPROVER_assert(_Bool, const char *);
void __CPROVER_assume(_Bool);
int external_only(int);
void fast_fail(int x) { int t[2] = {x, x}; __CPROVER_assert(t[0] != t[1], "boom"); }
void fast_pass(int x) { int t[2] = {x, x}; __CPROVER_assert(t[0] == t[1], "ok"); }
void unknown(void) { __CPROVER_assert(external_only(1) == 1, "external"); }
void slow(u64 a, u64 b, u64 c) {
    __CPROVER_assume(a < 1000000 && b < 1000000 && c < 1000000);
    __CPROVER_assert((a * a * a + b * b * b + c * c * c) % 9 != 4, "cubes");
}
"""
TIMEOUT = "4000"


def verify(work, entries, *options, env=None):
    return subprocess.run([tmc, *options, "case.c", *entries], cwd=work, text=True, capture_output=True, timeout=60,
                          env=dict(os.environ, **(env or {})))


def verdicts(p):
    report = json.loads(p.stdout)
    assert report["exit_code"] == p.returncode, p
    return report, [(e["entry"], e["verdict"]) for e in report["entries"]]


def global_timeout(case):
    names, code, mode = case
    expected = {"fast_fail": "FAIL", "fast_pass": "PASS", "slow": "UNKNOWN"}
    # External mode checks entries one at a time in order, so nothing after `slow` gets to start.
    if mode == "external" and names[0] == "slow":
        expected, code = dict.fromkeys(names, "UNKNOWN"), 124
    budget = ("--engine", "independent", "--timeout-ms", TIMEOUT)
    env = {"TMC_CLANG": mode}
    with tempfile.TemporaryDirectory() as text, tempfile.TemporaryDirectory() as structured:
        for work in (text, structured):
            (Path(work) / "case.c").write_text(SOURCE)
        p = verify(text, names, *budget, env=env)
        assert p.returncode == code and "UNKNOWN timeout" in p.stderr, (case, p)
        lines = [line for line in p.stdout.splitlines() if line.startswith(("PASS", "FAIL", "UNKNOWN"))]
        assert [line.split()[:2] for line in lines] == [[expected[n], n] for n in names], (case, p)
        assert "UNKNOWN slow (global timeout exceeded)" in lines, (case, p)

        p = verify(structured, names, *budget, "--json", env=env)
        report, found = verdicts(p)
        assert p.returncode == code and found == [(n, expected[n]) for n in names], (case, p)
        assert report["error"] == "global timeout exceeded", (case, p)
        slow = next(e for e in report["entries"] if e["entry"] == "slow")
        assert slow["reason"] == "timeout" and "global timeout exceeded" in slow["detail"], (case, p)

        for work in (text, structured):
            assert not [f for f in (Path(work) / ".tmc").iterdir() if f.name.startswith(("tmp.", "run."))], case
        if "fast_pass" in names:
            for work in (text, structured):
                p = verify(work, ["fast_pass"], *budget, env=env)
                assert p.returncode == 0 and p.stdout.startswith("HIT fast_pass"), (case, p)
        # An unfinished entry must never be cached as proved.
        p = verify(text, ["slow"], "--engine", "independent", "--timeout-ms", "1000", env=env)
        assert p.returncode == 124 and "HIT" not in p.stdout, (case, p)


cases = [(names, code, mode) for mode in ("batch", "external") for names, code in
         [(["fast_fail", "slow"], 10), (["slow", "fast_fail"], 10), (["fast_pass", "slow"], 124)]]
# Leave spare cores, so solver load cannot starve the fast entries of their budget.
with ThreadPoolExecutor(max(2, min(6, (os.cpu_count() or 2) // 3))) as pool:
    list(pool.map(global_timeout, cases))
print(f"Global timeout kept finished results {len(cases)}")

NOTE = "tmc: cbmc not found in PATH"
with tempfile.TemporaryDirectory() as tmp:
    work, empty = Path(tmp), Path(tmp) / "bin"
    empty.mkdir()
    (work / "case.c").write_text(SOURCE)
    for mode in ("batch", "external"):
        env = {"PATH": str(empty), "TMC_CLANG": mode}
        p = verify(work, ["fast_pass", "unknown", "fast_fail"], "--engine", "auto", "--json", env=env)
        report, found = verdicts(p)
        assert p.returncode == 10 and "error" not in report, (mode, p)
        assert found == [("fast_pass", "PASS"), ("unknown", "UNKNOWN"), ("fast_fail", "FAIL")], (mode, p)
        assert "external: external_only" in report["entries"][1]["detail"], (mode, p)
        assert p.stderr.count(NOTE) == 1, (mode, p)

        p = verify(work, ["unknown"], "--engine", "auto", "--json", env=env)
        assert p.returncode == 124 and verdicts(p)[1] == [("unknown", "UNKNOWN")] and p.stderr.count(NOTE) == 1, (mode, p)
        # A per-entry budget overrun also wants the fallback.
        p = verify(work, ["slow"], "--engine", "auto", "--indep-timeout-ms", "500", "--json", env=env)
        assert p.returncode == 124 and verdicts(p)[1] == [("slow", "UNKNOWN")] and NOTE in p.stderr, (mode, p)
        # Stay silent when nothing needed CBMC.
        p = verify(work, ["fast_fail"], "--engine", "auto", env=env)
        assert p.returncode == 10 and NOTE not in p.stderr, (mode, p)
        # An explicitly requested CBMC is a hard requirement.
        for options in (("--engine", "cbmc"), ("--engine", "smt"), ("--cbmc",)):
            p = verify(work, ["unknown"] if options[0] == "--engine" else [], *options, env=env)
            assert p.returncode == 2 and "cbmc" in p.stderr, (mode, options, p)
print("Missing CBMC kept independent results")
