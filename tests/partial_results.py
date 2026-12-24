"""Regression tests for results that must survive a global timeout or a missing CBMC installation."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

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


def start(work, *options, **streams):
    (Path(work) / "case.c").write_text(SOURCE)
    return subprocess.Popen([tmc, "--engine", "independent", *options], cwd=work, stderr=subprocess.PIPE, **streams)


def blocked_output():
    """Time out between two verdicts: the first one waits for a reader, the second is known but was never reported."""
    with tempfile.TemporaryDirectory() as work:
        reader, writer = os.pipe()
        os.set_blocking(writer, False)
        filler = 0
        for size in (4096, 1):
            try:
                while True:
                    filler += os.write(writer, b"." * size)
            except BlockingIOError:
                pass
        os.set_blocking(writer, True)
        p = start(work, "--timeout-ms", "3000", "case.c", "fast_pass", "fast_fail", stdout=writer)
        os.close(writer)
        time.sleep(4.5)  # Past the timeout; nothing was read so far.
        with os.fdopen(reader, "rb") as stream:
            out = stream.read()[filler:].decode()
        err = p.stderr.read().decode()
        p.stderr.close()
        assert p.wait(timeout=30) == 10 and "UNKNOWN timeout" in err, (p.returncode, out, err)
        assert out.startswith("PASS fast_pass") and "FAIL fast_fail\nTrace for fast_fail" in out, (out, err)


def read_only_cache():
    """A verdict stands even if it cannot be cached: the cache turns read-only once the fast entries have finished."""
    with tempfile.TemporaryDirectory() as work:
        cache = Path(work) / ".tmc"
        p = start(work, "--timeout-ms", TIMEOUT, "--json", "case.c", "fast_pass", "fast_fail", "slow",
                  stdout=subprocess.PIPE)

        def finished():
            texts = []
            for path in cache.rglob("tmp.*"):
                try:
                    texts.append(path.read_bytes())
                except OSError:
                    pass  # Renamed or removed in the meantime.
            return all(any(want in text for text in texts) for want in (b"PASS fast_pass", b"FAIL fast_fail"))
        try:
            while not finished():
                assert p.poll() is None, p.communicate()
                time.sleep(0.02)
            cache.chmod(0o555)
            out, err = (stream.decode() for stream in p.communicate(timeout=30))
        finally:
            p.kill()
            cache.chmod(0o755)
        report = json.loads(out)
        assert p.returncode == report["exit_code"] == 10, (out, err)
        assert [(e["entry"], e["verdict"]) for e in report["entries"]] == \
            [("fast_pass", "PASS"), ("fast_fail", "FAIL"), ("slow", "UNKNOWN")], (out, err)
        assert "cannot cache the result of fast_pass" in err and "Trace for fast_fail" in report["entries"][1]["detail"], (out, err)
        # The proof was not cached, so it is found again rather than taken from an incomplete record.
        p = verify(work, ["fast_pass"], "--engine", "independent")
        assert p.returncode == 0 and p.stdout.startswith("PASS fast_pass"), p


def prompt_result(mode):
    """A long exploration reports as soon as it is over instead of freeing its solver terms first."""
    with tempfile.TemporaryDirectory() as work:
        (Path(work) / "case.c").write_text("""
void spin(void) { unsigned char a[16] = {1}; for (int i = 0; i < 1500; i++) a[i & 15] ^= (unsigned char)(a[(i + 1) & 15] + i); }
""")
        began = time.monotonic()
        p = subprocess.Popen([tmc, "--engine", "llvm", "--stats", "--unwind", "2000", "--max-steps", "1000000", "case.c", "spin"],
                             cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                             env=dict(os.environ, TMC_CLANG=mode))
        explored = next(time.monotonic() for line in p.stderr if line.startswith("llvm steps="))
        out, err = p.communicate(timeout=120)
        ended = time.monotonic()
        assert p.returncode == 0 and out.startswith("PASS spin"), (out, err)
        # The tail took about twice as long as the exploration with the solver of the oldest supported Linux.
        assert ended - explored < 2 + (explored - began) / 4, (mode, explored - began, ended - explored)


cases = [(names, code, mode) for mode in ("batch", "external") for names, code in
         [(["fast_fail", "slow"], 10), (["slow", "fast_fail"], 10), (["fast_pass", "slow"], 124)]]
# Permissions do not restrict the superuser.
late = [blocked_output, lambda: prompt_result("batch"), lambda: prompt_result("external")] + ([read_only_cache] if os.geteuid() else [])
# Leave spare cores, so solver load cannot starve the fast entries of their budget.
with ThreadPoolExecutor(max(2, min(8, (os.cpu_count() or 2) // 3))) as pool:
    running = [pool.submit(global_timeout, case) for case in cases] + [pool.submit(check) for check in late]
    for each in running:
        each.result()
print(f"Global timeout kept finished results {len(cases)} + {len(late)}")

NOTE = "tmc: cbmc not found in PATH"

def missing_cbmc(mode):
    with tempfile.TemporaryDirectory() as tmp:
        work, empty = Path(tmp), Path(tmp) / "bin"
        empty.mkdir()
        (work / "case.c").write_text(SOURCE)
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


# A CBMC that is too old is as good as none for the automatic fallback, and still an error where CBMC was asked for.
OLD_NOTE = "skipping the CBMC fallback and keeping UNKNOWN results"

def outdated_cbmc(version):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "case.c").write_text(SOURCE)
        tools = work / version.split()[0]
        tools.mkdir()
        for name in ("cbmc", "goto-cc", "goto-instrument", "cadical"):
            (tools / name).write_text(f"#!/bin/sh\n[ \"$*\" = --version ] || echo $0 >>'{work}/called'\necho '{version}'\n")
            (tools / name).chmod(0o755)
        env = {"PATH": f"{tools}:/usr/bin:/bin"}
        p = verify(work, ["fast_pass", "unknown", "fast_fail"], "--engine", "auto", "--json", env=env)
        report, found = verdicts(p)
        assert p.returncode == 10 and "error" not in report, (version, p)
        assert [verdict for _, verdict in found] == ["PASS", "UNKNOWN", "FAIL"], (version, p)
        assert p.stderr.count(OLD_NOTE) == 1 and "6.11" in p.stderr, (version, p)
        p = verify(work, ["unknown"], "--engine", "auto", env=env)
        assert p.returncode == 124 and "UNKNOWN unknown (external" in p.stdout and OLD_NOTE in p.stderr, (version, p)
        # Nobody asks for the version while nothing needs the fallback.
        p = verify(work, ["fast_fail"], "--engine", "auto", env=env)
        assert p.returncode == 10 and "CBMC" not in p.stderr, (version, p)
        p = verify(work, ["unknown"], "--engine", "cbmc", env=env)
        assert p.returncode == 2 and "6.11" in p.stderr, (version, p)
        assert not (work / "called").exists(), (work / "called").read_text()


with ThreadPoolExecutor(5) as pool:
    running = [pool.submit(missing_cbmc, mode) for mode in ("batch", "external")]
    running += [pool.submit(outdated_cbmc, version) for version in ("6.10.0 (cbmc-6.10.0)", "5.95.1 (cbmc-5.95.1)", "unknown")]
    for each in running:
        each.result()
print("Missing and outdated CBMC kept independent results")
