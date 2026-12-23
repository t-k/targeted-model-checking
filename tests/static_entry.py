"""Regression tests for verifying `static` functions directly, whether or not anything else references them."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tmc_run import parallel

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

# The entry is the function of FILE.c. A function of the same name in another unit must never be verified in its place,
# whichever of them the linker renames and whether or not anything refers to the static one.
DECL = "#include <string.h>\nvoid __CPROVER_assert(_Bool, const char *);\n"
BAD, GOOD = '{ __CPROVER_assert(0, "wrong"); }', '{ __CPROVER_assert(1, "right"); }'
USE = "void use(void) { check(); }"
UNITS = [  # FILE.c, --unit files, exit code, expected text
    (f"static void check(void) {BAD}", [f"void check(void) {GOOD}"], 10, "FAIL check"),
    (f"static void check(void) {BAD} {USE}", [f"void check(void) {GOOD}"], 10, "FAIL check"),
    (f"static void check(void) {BAD}", [f"static void check(void) {GOOD}"], 10, "FAIL check"),
    (f"static void check(void) {BAD}", ["void other(void) {}", f"void check(void) {GOOD}"], 10, "FAIL check"),
    (f"static void check(void) {GOOD}", [f"void check(void) {BAD}"], 0, "PASS check"),
    (f"static void check(void) {GOOD}", [f"static void check(void) {BAD}"], 0, "PASS check"),
    (f"void check(void) {BAD}", [f"static void check(void) {GOOD} {USE}"], 10, "FAIL check"),
    (f"void check(void) {GOOD}", [f"static void check(void) {BAD} {USE}"], 0, "PASS check"),
    # Calls keep going to the function that the language selects.
    (f"void check(void); static void inner(void) {GOOD} void check(void) {{ inner(); }}", [f"void inner(void) {BAD}"], 0,
     "PASS check"),
    # FILE.c does not define the entry: a single definition elsewhere is used, several are told apart by nothing.
    ("void other(void) {}", [f"static void check(void) {BAD} {USE}"], 10, "FAIL check"),
    ("void other(void) {}", [f"static void check(void) {BAD}"], 2, "entry not defined: check"),
    ("void other(void) {}", [f"static void check(void) {GOOD}", f"void check(void) {BAD}"], 2, "ambiguous entry: check"),
    ("void other(void) {}", [f"static void check(void) {GOOD}", f"static void check(void) {BAD}"], 2, "ambiguous entry: check"),
]


def verify_units(mode, row):
    main, units, code, text = row
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "static.c").write_text(DECL + main)
        options = []
        for i, unit in enumerate(units):
            (Path(tmp) / f"unit{i}.c").write_text(DECL + unit)
            options += ["--unit", f"unit{i}.c"]
        first = verify(tmp, ["check"], mode, *options)
        assert first.returncode == code and text in first.stdout + first.stderr, (mode, row, first)
        again = verify(tmp, ["check"], mode, *options)
        assert again.returncode == code, (mode, row, again)


# The summary of a proved PAL module is linked like another unit and must not replace the entry either.
def verify_with_module(mode, body, code):
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "module.c").write_text((root / "examples/pal_guard.c").read_text())
        (Path(tmp) / "static.c").write_text(
            f"{DECL}#include <stdint.h>\nstatic uint32_t quotient(uint32_t x, uint32_t d) {{ {body} return x + d; }}\n")
        p = verify(tmp, ["quotient"], mode, "--pal", "module.c")
        # The summary itself fails for arbitrary arguments, so a FAIL must come from this file.
        assert p.returncode == code and f"{VERDICTS[code]} quotient" in p.stdout, (mode, body, p)
        assert code == 0 or "static.c:" in p.stdout, (mode, body, p)


if shutil.which("fstar.exe"):
    parallel([lambda m=mode, c=case: verify_with_module(m, *c) for mode in ("batch", "external") for case in ((BAD, 10), (GOOD, 0))])

checked = parallel([lambda m=mode, r=row: verify_units(m, r) for mode in ("batch", "external") for row in UNITS])
print(f"Static entry checks passed {len(CASES)} + {len(checked)}")
