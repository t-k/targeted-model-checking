"""Regression tests for UBSan descriptions, CLI errors, contract diagnostics, and unsupported-construct names."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

import cross_target

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()


def run(work, *args, **env):
    return subprocess.run([tmc, *args], cwd=work, text=True, capture_output=True, timeout=60, env=dict(os.environ, **env))


# (handler, description, body); the faulty expression always sits on line 2.
UBSAN = {
    "add": (0, "undefined behavior: signed integer overflow in addition", "int add(int a, int b) {\n  return a + b; }"),
    "merged": (0, "undefined behavior: signed integer overflow in addition",
               "int merged(int a, int b) {\n  int x = a + b; return x + a; }"),
    "quotient": (3, "undefined behavior: division by zero or signed overflow in division/remainder",
                 "int quotient(int a, int b) {\n  return a / b; }"),
    "mul": (12, "undefined behavior: signed integer overflow in multiplication", "int mul(int a) {\n  return a * 3; }"),
    "neg": (13, "undefined behavior: signed integer overflow in negation", "int neg(int a) {\n  return -a; }"),
    "index": (18, "undefined behavior: out-of-bounds index", "int index(int i) { int t[4] = {0};\n  return t[i]; }"),
    "shift": (20, "undefined behavior: invalid shift", "int shift(int a, int b) {\n  return a << b; }"),
    "sub": (21, "undefined behavior: signed integer overflow in subtraction", "int sub(int a, int b) {\n  return a - b; }"),
    "wrap_add": (0, "unsigned integer overflow in addition", "unsigned wrap_add(unsigned a, unsigned b) {\n  return a + b; }"),
    "wrap_sub": (21, "unsigned integer overflow in subtraction", "unsigned wrap_sub(unsigned a, unsigned b) {\n  return a - b; }"),
    "wrap_mul": (12, "unsigned integer overflow in multiplication", "unsigned wrap_mul(unsigned a, unsigned b) {\n  return a * b; }"),
}
with tempfile.TemporaryDirectory() as tmp:
    for name, (handler, text, source) in UBSAN.items():
        (Path(tmp) / f"{name}.c").write_text(source + "\n")
        p = run(tmp, "--engine", "llvm", "--unsigned-overflow-check", f"{name}.c", name)
        lines = p.stdout.splitlines()
        assert p.returncode == 10 and f"{text} (UBSan {handler})" in lines, (name, p)
        assert re.search(rf"{name}\.c:2:[1-9]", p.stdout), (name, p)
        assert not text.startswith("unsigned") or "undefined behavior" not in p.stdout, (name, p)
print(f"UBSan descriptions and source lines passed {len(UBSAN)}")

# Inductive summaries report the same descriptions as bounded runs.
LOOPS = {
    "sum": (0, UBSAN["add"][1], "int sum(int n) { int s = 0; for (int i = 0; i < n; i++)\n  s += 1000000007;\n return s; }"),
    "scale": (12, UBSAN["mul"][1], "int scale(int n) { int s = 1; for (int i = 0; i < n; i++)\n  s *= 3;\n return s; }"),
}
with tempfile.TemporaryDirectory() as tmp:
    for name, (handler, text, source) in LOOPS.items():
        (Path(tmp) / f"{name}.c").write_text(source + "\n")
        for options in ((), ("--induct",)):
            p = run(tmp, "--engine", "llvm", *options, "--unwind", "24", f"{name}.c", name)
            assert p.returncode == 10 and f"{text} (UBSan {handler})" in p.stdout.splitlines(), (name, options, p)

# A trap without a location of its own, as optimizers leave behind when they merge traps, is placed at the check that
# led to it.
with tempfile.TemporaryDirectory() as tmp:
    (Path(tmp) / "add.c").write_text(UBSAN["add"][2] + "\n")
    subprocess.run([cross_target.CLANG, "-S", "-emit-llvm", "-O1", "-Xclang", "-disable-llvm-passes", "-gline-tables-only",
                    "-fsanitize=signed-integer-overflow", "-fsanitize-trap=all", "-o", "add.ll", "add.c"], cwd=tmp, check=True)
    text = (Path(tmp) / "add.ll").read_text()
    bare = re.sub(r"(call void @llvm\.ubsantrap\(i8 0\)[^,\n]*|\bunreachable), !dbg !\d+(, !nosanitize)?", r"\1\2", text)
    assert bare != text and "ubsantrap(i8 0)" in bare, text
    (Path(tmp) / "bare.ll").write_text(bare)
    for name in ("add.ll", "bare.ll"):
        p = subprocess.run([cross_target.BIN / "tmc-ir", "8", "0", "add", name], cwd=tmp, text=True, capture_output=True,
                           timeout=60)
        assert p.returncode == 10 and f"{UBSAN['add'][1]} (UBSan 0)" in p.stdout, (name, p)
        assert re.search(r"add\.c:2:[1-9]", p.stdout), (name, p)
print(f"UBSan descriptions held in loops and without locations {len(LOOPS)}")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work / "ok.c").write_text("void check(void) {}\n")
    p = run(work, "--help")
    assert p.returncode == 0 and not p.stderr, p
    # Every option the parser accepts must be documented.
    parsed = set(re.findall(r'"(--[a-z][a-z-]+)"', (root / "src/tmc.cpp").read_text()))
    for option in {"--function", "--version", "--cbmc", "--json", "--engine", "--timeout-ms", "-I", "-D"}:
        assert option in p.stdout, option
    internal = {"--no-unsigned-overflow-check"}
    missing = [o for o in parsed - internal if o not in p.stdout]
    assert not missing, missing
    for code in ("0 ", "2 ", "10 ", "124 "):
        assert re.search(rf"^  {code}", p.stdout, re.M), code

    ERRORS = [
        ((), "missing input file"),
        (("--bogus", "ok.c"), "--bogus"),
        (("--engine", "foo", "ok.c"), "invalid --engine: foo"),
        (("--unwind", "0", "ok.c"), "invalid --unwind: 0"),
        (("-I", "inc", "ok.c"), "-Iinclude"),
        (("ok.c", "check", "--json"), "option --json must be placed before the input file ok.c"),
        (("ok.c", "--unwind", "4"), "option --unwind must be placed before the input file ok.c"),
        (("absent.c", "check"), "cannot open file: absent.c"),
        (("--unit", "gone.c", "ok.c", "check"), "cannot open file: gone.c"),
    ]
    for args, why in ERRORS:
        p = run(work, *args)
        assert p.returncode == 2 and why in p.stderr and p.stderr.startswith("tmc: "), (args, p)
        assert not p.stdout, (args, p)
print(f"CLI help and error messages passed {len(ERRORS)}")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    # Contracts are unsupported: say so once instead of relaying Clang's cascade of syntax errors.
    (work / "contract.c").write_text("int f(int x)\n__CPROVER_requires(x > 0)\n__CPROVER_ensures(__CPROVER_return_value > 0)\n"
                                     "{ return x; }\nvoid check(int x) { f(x); }\n")
    # A project may define the clauses away itself; that must keep compiling.
    (work / "defined.c").write_text("#define __CPROVER_requires(x)\nint f(int x) __CPROVER_requires(x > 0) { return x; }\n"
                                    "void check(int x) { f(x); }\n")
    (work / "syntax.c").write_text("void check(int x) { x = ; }\n")
    for mode in ("batch", "external"):
        p = run(work, "--engine", "independent", "contract.c", "check", TMC_CLANG=mode)
        lines = [line for line in p.stderr.splitlines() if "__CPROVER_requires" in line]
        assert p.returncode == 2 and len(lines) == 1 and "contract.c:2" in lines[0] and "error: expected" not in p.stderr, (mode, p)
        assert run(work, "--engine", "independent", "defined.c", "check", TMC_CLANG=mode).returncode == 0, mode
        p = run(work, "--engine", "independent", "syntax.c", "check", TMC_CLANG=mode)
        assert p.returncode == 2 and "expected expression" in p.stderr, (mode, p)
print("Function contract diagnostics passed")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    units = [f"unit{i}.c" for i in range(8)]
    for i, unit in enumerate(units):
        (work / unit).write_text("".join(f"int unit{i}_bad{j}(void) {{ return missing_{i}_{j}; }}\n" for j in range(12)))
    (work / "main.c").write_text("void check(void) {}\n")
    options = [arg for unit in units for arg in ("--unit", unit)]
    for mode in ("batch", "external"):
        for _ in range(5):
            p = run(work, "--engine", "independent", *options, "main.c", "check", TMC_CLANG=mode)
            assert p.returncode == 2, (mode, p)
            # Each unit's report must be contiguous.
            order = [m.group(1) for line in p.stderr.splitlines() if (m := re.match(r".*?unit(\d)\.c:\d+:\d+: error:", line))]
            runs = [u for i, u in enumerate(order) if i == 0 or order[i - 1] != u]
            assert order and len(runs) == len(set(runs)), (mode, runs, p)
            for line in p.stderr.splitlines():
                assert line.count("error:") <= 1, (mode, line)
print("Parallel compiler diagnostics stayed separate")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    (work / "names.c").write_text("""#include <pthread.h>
void __CPROVER_assert(_Bool, const char *);
extern int table[];
int helper_limit(int);
void global(void) { __CPROVER_assert(table[0] == 1, "g"); }
void call(void) { __CPROVER_assert(helper_limit(1) == 1, "c"); }
void barrier(void) { pthread_key_t k; pthread_key_create(&k, 0); }
""")
    for name, parts in {"global": ["unresolved global: table", "--unit"], "call": ["external: helper_limit", "--unit"],
                        "barrier": ["pthread_key_create"]}.items():
        p = run(work, "--engine", "independent", "--json", "names.c", name)
        assert p.returncode == 124 and '"reason":"unsupported"' in p.stdout, (name, p)
        assert all(part in p.stdout for part in parts), (name, p)
print("Unsupported constructs are reported by name")
