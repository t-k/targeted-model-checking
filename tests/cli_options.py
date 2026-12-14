import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = root / "build/tmc"


def many_objects_source():
    decls = "\n".join(f"    int o{i} = {i & 1};" for i in range(260))
    cases = "\n".join(f"    case {i}: p = &o{i}; break;" for i in range(260))
    return f"""
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(int idx) {{
{decls}
    __CPROVER_assume(idx == 0 || idx == 259);
    int *p = &o0;
    switch (idx) {{
{cases}
    default: break;
    }}
    __CPROVER_assert(*p == (idx & 1), "obj");
}}
"""


def heavy_recursive_source():
    return """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
static int rec(int x, int y, int fuel) {
    if (fuel <= 0)
        return (x ^ y) & 1;
    int a = (x & 1) ? rec(x + 1, y, fuel - 1) : rec(x, y + 1, fuel - 1);
    int b = (y & 1) ? rec(x, y + 2, fuel - 1) : rec(x + 2, y, fuel - 1);
    return (a ^ b) & 1;
}
void check(int x, int y) {
    __CPROVER_assume(x >= 0 && x <= 3 && y >= 0 && y <= 3);
    int r = rec(x, y, 3);
    __CPROVER_assert(r == 0 || r == 1, "rec");
}
"""


def simple_source():
    return """
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    if (x > 0 && x < 10)
        __CPROVER_assert(x * x < 100, "sq");
}
"""


def multi_entry_source():
    return """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void fast_entry(int x) {
    if (x > 0 && x < 5)
        __CPROVER_assert(x + 1 <= 5, "fast");
}
static int rec(int x, int y, int fuel) {
    if (fuel <= 0)
        return (x ^ y) & 1;
    int a = (x & 1) ? rec(x + 1, y, fuel - 1) : rec(x, y + 1, fuel - 1);
    int b = (y & 1) ? rec(x, y + 2, fuel - 1) : rec(x + 2, y, fuel - 1);
    int c = ((x + y) & 1) ? rec(x + 3, y, fuel - 1) : rec(x, y + 3, fuel - 1);
    return (a ^ b ^ c) & 1;
}
void slow_entry(int x, int y) {
    __CPROVER_assume(x >= 0 && x <= 7 && y >= 0 && y <= 7);
    int r = rec(x, y, 4);
    __CPROVER_assert(r == 0 || r == 1, "slow");
}
"""


def execute(cwd, *args, env=None, code=0):
    run_env = os.environ.copy()
    run_env.pop("TMC_INDEP_TIMEOUT_MS", None)
    if env:
        run_env.update(env)
    r = run([tmc, *args], cwd=cwd, env=run_env, capture_output=True, text=True, timeout=60)
    assert r.returncode == code, f"args={args} expected={code} got={r.returncode}\nstdout={r.stdout}\nstderr={r.stderr}"
    return r.stdout, r.stderr


# 1. Execute all PICT rows from build/cli_options.tsv
rows = (root / "build/cli_options.tsv").read_text().splitlines()[1:]
for idx, line in enumerate(rows):
    engine, obj_bits, indep_to, workload = line.split()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        src = work / "case.c"
        if workload == "simple":
            src.write_text(simple_source())
        elif workload == "many_objects":
            src.write_text(many_objects_source())
        elif workload == "heavy_recursive":
            src.write_text(heavy_recursive_source())
        else:
            raise AssertionError(f"unknown workload {workload}")

        opts = ["--engine", engine]
        if obj_bits == "valid12":
            opts += ["--object-bits", "12"]
        elif obj_bits == "invalid0":
            opts += ["--object-bits", "0"]
        elif obj_bits == "invalid64":
            opts += ["--object-bits", "64"]

        if indep_to == "zero":
            opts += ["--indep-timeout-ms", "0"]
        elif indep_to == "short":
            opts += ["--indep-timeout-ms", "1"]
        elif indep_to == "long":
            opts += ["--indep-timeout-ms", "30000"]
        elif indep_to == "invalid":
            opts += ["--indep-timeout-ms", "abc"]

        invalid = obj_bits in ("invalid0", "invalid64") or indep_to == "invalid"
        if invalid:
            execute(work, *opts, src, "check", code=2)
            continue

        if workload == "many_objects":
            if obj_bits == "none" and (engine == "cbmc" or (engine == "auto" and indep_to == "short")):
                out, err = execute(work, *opts, src, "check", code=2)
                assert "object-bits" in out + err, (out, err)
            else:
                # auto with independent engine or cbmc with --object-bits 12 both pass
                out, err = execute(work, *opts, src, "check", code=0)
                assert "PASS check" in out, (out, err)
        elif workload == "heavy_recursive":
            if engine == "independent" and indep_to == "short":
                out, err = execute(work, *opts, src, "check", code=124)
                assert "UNKNOWN check (independent timeout)" in out, (out, err)
            elif engine == "auto" and indep_to == "short":
                out, err = execute(work, *opts, src, "check", code=0)
                assert "PASS check" in out, (out, err)
                assert "CBMC fallback for check" in err and "independent timeout" in err, (out, err)
            else:
                # long/zero/default on heavy_recursive finishes within 30s (or falls back in auto)
                out, err = execute(work, *opts, src, "check", code=0)
                assert "PASS check" in out, (out, err)
        else:
            out, err = execute(work, *opts, src, "check", code=0)
            assert "PASS check" in out, (out, err)

# 2. Cache key isolation for --object-bits
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "many.c"
    src.write_text(many_objects_source())
    out, _ = execute(work, "--engine", "cbmc", "--object-bits", "12", src, "check", code=0)
    assert "PASS check" in out
    out, _ = execute(work, "--engine", "cbmc", "--object-bits", "12", src, "check", code=0)
    assert "HIT check" in out
    # Different object-bits must not hit the 12-bit cache
    out, err = execute(work, "--engine", "cbmc", "--object-bits", "8", src, "check", code=2)
    assert "HIT" not in out and "object-bits" in out + err
    out, _ = execute(work, "--engine", "cbmc", "--object-bits", "10", src, "check", code=0)
    assert "PASS check" in out and "HIT" not in out
    out, _ = execute(work, "--engine", "cbmc", "--object-bits", "10", src, "check", code=0)
    assert "HIT check" in out

# 3. Option ordering with --timeout-ms and malformed flags
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "simple.c"
    src.write_text(simple_source())
    out, _ = execute(work, "--object-bits", "12", "--timeout-ms", "15000", "--engine", "cbmc", src, "check", code=0)
    assert "PASS check" in out
    out, _ = execute(work, "--indep-timeout-ms", "5000", "--timeout-ms", "15000", "--engine", "auto", src, "check", code=0)
    assert "PASS check" in out
    for bad in [
        ["--object-bits", "--timeout-ms", "5000", src, "check"],
        ["--indep-timeout-ms", "--timeout-ms", "5000", src, "check"],
        ["--object-bits", "01", src, "check"],
        ["--object-bits", "abc", src, "check"],
        ["--indep-timeout-ms", "00", src, "check"],
        ["--indep-timeout-ms", "1000000000", src, "check"],
        ["--object-bits"],
        ["--indep-timeout-ms"],
    ]:
        execute(work, *bad, code=2)

# 4. Multi-entry partial fallback: fast_entry passes in independent, slow_entry falls back to CBMC
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "multi.c"
    src.write_text(multi_entry_source())
    out, err = execute(
        work, "--engine", "auto", "--indep-timeout-ms", "100", "--object-bits", "12",
        src, "fast_entry", "slow_entry", code=0,
    )
    assert "PASS fast_entry" in out and "PASS slow_entry" in out, (out, err)
    assert "CBMC fallback for slow_entry" in err and "independent timeout" in err, (out, err)
    assert "CBMC fallback for fast_entry" not in err, (out, err)

# 5. Environment variable TMC_INDEP_TIMEOUT_MS and CLI override
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "rec.c"
    src.write_text(heavy_recursive_source())
    out, _ = execute(work, "--engine", "independent", src, "check", env={"TMC_INDEP_TIMEOUT_MS": "1"}, code=124)
    assert "UNKNOWN check (independent timeout)" in out
    out, _ = execute(
        work, "--engine", "independent", "--indep-timeout-ms", "0", src, "check",
        env={"TMC_INDEP_TIMEOUT_MS": "1"}, code=0,
    )
    assert "PASS check" in out
    # Empty or malformed TMC_INDEP_TIMEOUT_MS must not crash or disable --engine auto default
    for bad_env in ["", "abc", "00", "-5"]:
        with TemporaryDirectory() as sub:
            s = Path(sub) / "rec.c"
            s.write_text(heavy_recursive_source())
            out, _ = execute(Path(sub), "--engine", "auto", s, "check", env={"TMC_INDEP_TIMEOUT_MS": bad_env}, code=0)
            assert "PASS check" in out and "HIT" not in out
        with TemporaryDirectory() as sub:
            s = Path(sub) / "rec.c"
            s.write_text(heavy_recursive_source())
            out, _ = execute(Path(sub), "--engine", "independent", s, "check", env={"TMC_INDEP_TIMEOUT_MS": bad_env}, code=0)
            assert "PASS check" in out and "HIT" not in out

# 6. Cache compatibility across --indep-timeout-ms values
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    src = work / "simple.c"
    src.write_text(simple_source())
    out, _ = execute(work, "--engine", "independent", src, "check", code=0)
    assert "PASS check" in out
    out, _ = execute(work, "--engine", "auto", src, "check", code=0)
    assert "HIT check" in out

print(f"CLI options (--object-bits, --indep-timeout-ms) and {len(rows)} PICT cases passed")
