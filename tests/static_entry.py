"""Regression tests for verifying `static` functions directly, whether or not anything else references them."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()

SOURCE = """
void __CPROVER_assert(_Bool, const char *);
int external_only(int);
#define BODY(cond) int t[2] = {x, x}; __CPROVER_assert(cond, "static"); return x;
static int used_pass(int x) { BODY(t[0] == t[1]) }
static int used_fail(int x) { BODY(t[0] != t[1]) }
static int used_unknown(int x) { return external_only(x); }
static int unused_pass(int x) { BODY(t[0] == t[1]) }
static int unused_fail(int x) { BODY(t[0] != t[1]) }
static int unused_unknown(int x) { return external_only(x); }
static inline int inline_pass(int x) { BODY(t[0] == t[1]) }
static int recursive(int n) { return n <= 0 ? 0 : recursive(n > 3 ? 3 : n - 1); }
int caller(int x) { return used_pass(x) + used_fail(x) + used_unknown(x); }
"""
CASES = {"used_pass": 0, "used_fail": 10, "used_unknown": 124, "unused_pass": 0, "unused_fail": 10,
         "unused_unknown": 124, "inline_pass": 0, "recursive": 0}
VERDICTS = {0: "PASS", 10: "FAIL", 124: "UNKNOWN"}


def verify(work, entries, mode, *options):
    return subprocess.run([tmc, "--engine", "llvm", *options, "static.c", *entries], cwd=work, text=True,
                          capture_output=True, timeout=60, env=dict(os.environ, TMC_CLANG=mode))


for mode in ("batch", "external"):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "static.c").write_text(SOURCE)
        # External compilation has no hook to retain unreferenced statics; they must still end cleanly.
        names = [name for name in CASES if mode == "batch" or name.startswith("used")]
        for name in names:
            p = verify(tmp, [name], mode)
            assert p.returncode == CASES[name] and f"{VERDICTS[CASES[name]]} {name}" in p.stdout, (mode, name, p)
        # One batch shares a module between entries, so internalizing one entry must not drop another.
        p = verify(tmp, names, mode)
        assert p.returncode == 10, (mode, p)
        for name in names:
            assert f"{VERDICTS[CASES[name]]} {name}" in p.stdout or CASES[name] == 0 and f"HIT {name}" in p.stdout, (name, p)
        if mode == "external":
            p = verify(tmp, ["unused_pass"], mode)
            assert p.returncode == 2 and "entry not defined: unused_pass" in p.stderr, p

with tempfile.TemporaryDirectory() as tmp:
    (Path(tmp) / "static.c").write_text(SOURCE)
    (Path(tmp) / "unit.c").write_text("static int unused_pass(int x) { return x; }\nint external_only(int x) { return x; }\n")
    p = verify(tmp, ["used_unknown", "unused_pass"], "batch", "--unit", "unit.c")
    assert p.returncode == 0 and "PASS used_unknown" in p.stdout and "PASS unused_pass" in p.stdout, p
print(f"Static entry checks passed {len(CASES)}")
