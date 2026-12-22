"""Regression and PICT tests for --json, --fail-on-vacuous, and --unwind-as-unknown."""
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
TMC = str(ROOT / "tmc")
HAS_CBMC = shutil.which("cbmc") is not None


def run_tmc(code, engine="independent", entries=("check",), extra_args=(), workdir=None):
    def _exec(d):
        p = pathlib.Path(d) / "test.c"
        p.write_text(code)
        cmd = [TMC, "--engine", engine, *extra_args, str(p), *entries]
        return subprocess.run(cmd, cwd=d, capture_output=True, text=True, timeout=60)

    if workdir is not None:
        return _exec(workdir)
    with tempfile.TemporaryDirectory() as d:
        return _exec(d)


BOUNDED_NATIVE = """
void check(unsigned x) {
    __CPROVER_assert((x & 1u) == (x % 2u), "parity");
}
"""

BOUNDED_IR = """
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    int a[2] = {x, x};
    __CPROVER_assert(a[0] == a[1], "eq");
}
"""

INDUCT_NATIVE = """
void check(unsigned n) {
    unsigned s = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        s += 1u;
    }
    __CPROVER_assert(s == n, "count");
}
"""

INDUCT_IR = (ROOT / "examples" / "ir_loop.c").read_text()

VACUOUS_NATIVE = """
void check(unsigned x) {
    __CPROVER_assume(x == 0u);
    __CPROVER_assume(x == 1u);
    __CPROVER_assert(x == 2u, "unreachable");
}
"""

VACUOUS_IR = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    int *p = &x;
    __CPROVER_assume(*p == 0);
    __CPROVER_assume(*p == 1);
    __CPROVER_assert(*p == 2, "unreachable");
}
"""

UNWIND_NATIVE = """
void check(unsigned n) {
    unsigned s = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        s += 1u;
    }
    __CPROVER_assert(s == n, "unwind");
}
"""

UNWIND_IR = """
void __CPROVER_assert(_Bool, const char *);
void check(unsigned n) {
    unsigned s = 0u;
    unsigned *p = &s;
    for (unsigned i = 0u; i < n; ++i) {
        *p += 1u;
    }
    __CPROVER_assert(*p == n, "unwind");
}
"""

ASSERT_NATIVE = """
void check(unsigned x) {
    __CPROVER_assert(x < 10u, "small");
}
"""

ASSERT_IR = """
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    int *p = &x;
    __CPROVER_assert(*p < 10, "small");
}
"""

UNKNOWN_NATIVE = """
void check(int *p) {
    __CPROVER_assert(p != 0, "ptr");
}
"""

UNKNOWN_IR = """
extern int ext_unknown(int);
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    __CPROVER_assert(ext_unknown(x) == 0, "ext");
}
"""


def check_pict_row(engine, scenario, fmt, fail_vac, unwind_unk, cache):
    if engine == "cbmc" and not HAS_CBMC:
        return
    extra = []
    if scenario == "inductive_pass":
        extra.append("--induct")
    if fmt == "json":
        extra.append("--json")
    if fail_vac == "on":
        extra.append("--fail-on-vacuous")
    if unwind_unk == "on":
        extra.append("--unwind-as-unknown")

    use_native_code = engine == "native"
    if scenario == "bounded_pass":
        code = BOUNDED_NATIVE if use_native_code else BOUNDED_IR
    elif scenario == "inductive_pass":
        code = INDUCT_NATIVE if use_native_code else INDUCT_IR
    elif scenario == "vacuous":
        code = VACUOUS_NATIVE if use_native_code else VACUOUS_IR
    elif scenario == "unwind_fail":
        code = UNWIND_NATIVE if use_native_code else UNWIND_IR
        extra.extend(["--unwind", "4"])
    elif scenario == "assert_fail":
        code = ASSERT_NATIVE if use_native_code else ASSERT_IR
    elif scenario == "unknown":
        code = UNKNOWN_NATIVE if use_native_code else UNKNOWN_IR
    else:
        raise AssertionError(f"unknown scenario: {scenario}")

    label = f"{engine}/{scenario}/{fmt}/vac={fail_vac}/unk={unwind_unk}/{cache}"
    with tempfile.TemporaryDirectory() as d:
        if cache == "hit":
            # Warm cache with default flags to verify cached verdicts still honor CI flags.
            warm_extra = ["--induct"] if scenario == "inductive_pass" else []
            r_warm = run_tmc(code, engine=engine, extra_args=warm_extra, workdir=d)
            assert r_warm.returncode == 0, (label, "warm failed", r_warm)
        res = run_tmc(code, engine=engine, extra_args=extra, workdir=d)

    is_cbmc = engine == "cbmc"
    expected_engine = "native" if use_native_code else ("cbmc" if is_cbmc else "llvm")
    expected_bound = 4 if scenario == "unwind_fail" else 8

    if scenario == "bounded_pass":
        exp_rc = 0
        exp_verdict = "HIT" if cache == "hit" else "PASS"
        exp_proof = "bounded"
        exp_reach = "unchecked" if is_cbmc else "reachable"
        exp_reason = "bounded_safe"
    elif scenario == "inductive_pass":
        exp_rc = 0
        exp_verdict = "HIT" if cache == "hit" else "PASS"
        exp_proof = "inductive"
        exp_reach = "reachable"
        exp_reason = "proved_inductive"
    elif scenario == "vacuous":
        if is_cbmc:
            exp_rc = 0
            exp_verdict = "HIT" if cache == "hit" else "PASS"
            exp_proof = "bounded"
            exp_reach = "unchecked"
            exp_reason = "bounded_safe"
        elif fail_vac == "on":
            exp_rc = 10
            exp_verdict = "FAIL"
            exp_proof = "none"
            exp_reach = "vacuous"
            exp_reason = "vacuous_assumptions"
        else:
            exp_rc = 0
            exp_verdict = "HIT" if cache == "hit" else "PASS"
            exp_proof = "none"
            exp_reach = "vacuous"
            exp_reason = "vacuous_assumptions"
    elif scenario == "unwind_fail":
        if unwind_unk == "on":
            exp_rc = 124
            exp_verdict = "UNKNOWN"
        else:
            exp_rc = 10
            exp_verdict = "FAIL"
        exp_proof = "none"
        exp_reach = "reachable"
        exp_reason = "unwinding_assertion"
    elif scenario == "assert_fail":
        exp_rc = 10
        exp_verdict = "FAIL"
        exp_proof = "none"
        exp_reach = "reachable"
        exp_reason = "assertion_violation"
    elif scenario == "unknown":
        exp_rc = 124
        exp_verdict = "UNKNOWN"
        exp_proof = "none"
        exp_reach = "unknown"
        exp_reason = "unsupported"
    else:
        raise AssertionError(scenario)

    assert res.returncode == exp_rc, (label, f"rc={res.returncode} != {exp_rc}", res.stdout, res.stderr)
    if fmt == "json":
        data = json.loads(res.stdout)
        assert data["version"] == 1, (label, data)
        assert data["exit_code"] == exp_rc, (label, data)
        assert data["unwind_bound"] == expected_bound, (label, data)
        assert data["induct"] == (scenario == "inductive_pass"), (label, data)
        assert data["fail_on_vacuous"] == (fail_vac == "on"), (label, data)
        assert data["unwind_as_unknown"] == (unwind_unk == "on"), (label, data)
        assert len(data["entries"]) == 1, (label, data)
        e = data["entries"][0]
        assert e["entry"] == "check", (label, e)
        assert e["verdict"] == exp_verdict, (label, e)
        assert e["engine"] == expected_engine, (label, e)
        assert e["cached"] == (cache == "hit"), (label, e)
        assert e["proof_method"] == exp_proof, (label, e)
        assert e["reachability"] == exp_reach, (label, e)
        assert e["reason"] == exp_reason, (label, e)
        assert e["unwind_bound"] == expected_bound, (label, e)
    else:
        if exp_verdict in ("PASS", "HIT"):
            assert f"{exp_verdict} check (" in res.stdout, (label, res.stdout)
        elif exp_verdict == "FAIL":
            if scenario == "vacuous":
                assert "FAIL check (vacuous)" in res.stdout, (label, res.stdout)
            else:
                assert "FAIL check" in res.stdout, (label, res.stdout)
        else:
            combined_out = res.stdout + res.stderr
            assert "UNKNOWN" in combined_out, (label, res.stdout, res.stderr)


# 1. Execute PICT matrix.
pict_file = ROOT / "tests" / "ci_verdicts.pict"
seed_file = ROOT / "tests" / "ci_verdicts.seed.tsv"
if shutil.which("pict"):
    tsv = subprocess.check_output(["pict", str(pict_file), f"/e:{seed_file}"], text=True)
    if shutil.which("pict-check"):
        with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False) as tf:
            tf.write(tsv)
            tf_path = tf.name
        try:
            subprocess.check_call(["pict-check", str(pict_file), str(seed_file), tf_path])
        finally:
            pathlib.Path(tf_path).unlink(missing_ok=True)
    rows = [line.split("\t") for line in tsv.strip().splitlines()[1:]]
else:
    rows = [line.split("\t") for line in seed_file.read_text().strip().splitlines()[1:]]

for row in rows:
    check_pict_row(*row)


# 2. Direct regression: user assertion message "unwinding assertion" must NOT be misclassified.
FAKE_UNWIND_NATIVE = """
void check(unsigned x) {
    __CPROVER_assert(x < 0u, "unwinding assertion");
}
"""
FAKE_UNWIND_IR = """
void __CPROVER_assert(_Bool, const char *);
void check(int x) {
    int *p = &x;
    __CPROVER_assert(*p != *p, "unwinding assertion");
}
"""
for eng, code in (("native", FAKE_UNWIND_NATIVE), ("independent", FAKE_UNWIND_IR)) + (
    (("cbmc", FAKE_UNWIND_IR),) if HAS_CBMC else ()
):
    r = run_tmc(code, engine=eng, extra_args=("--json", "--unwind-as-unknown"))
    assert r.returncode == 10, (eng, r.returncode, r.stdout, r.stderr)
    data = json.loads(r.stdout)
    assert data["entries"][0]["verdict"] == "FAIL", (eng, data)
    assert data["entries"][0]["reason"] == "assertion_violation", (eng, data)


# 3. Direct regression: LLVM recursion bound classified as recursion_bound and converted to UNKNOWN.
RECURSION_IR = """
void __CPROVER_assert(_Bool, const char *);
int rec(int n) {
    if (n <= 0) return 0;
    return 1 + rec(n - 1);
}
void check(int n) {
    int *p = &n;
    if (*p >= 0 && *p <= 10)
        __CPROVER_assert(rec(*p) == *p, "rec");
}
"""
r_rec = run_tmc(RECURSION_IR, engine="independent", extra_args=("--unwind", "3", "--json", "--unwind-as-unknown"))
assert r_rec.returncode == 124, (r_rec.returncode, r_rec.stdout, r_rec.stderr)
d_rec = json.loads(r_rec.stdout)
assert d_rec["entries"][0]["verdict"] == "UNKNOWN", d_rec
assert d_rec["entries"][0]["reason"] == "recursion_bound", d_rec
assert d_rec["entries"][0]["reachability"] == "reachable", d_rec


# 4. Direct regression: mixed entries (vacuous + bounded, unwind + assert).
MIXED_IR = """
void __CPROVER_assume(_Bool);
void __CPROVER_assert(_Bool, const char *);
void ok_entry(int x) {
    int *p = &x;
    __CPROVER_assert(*p == x, "ok");
}
void vac_entry(int x) {
    int *p = &x;
    __CPROVER_assume(*p == 0);
    __CPROVER_assume(*p == 1);
    __CPROVER_assert(*p == 2, "vac");
}
void unwind_entry(unsigned n) {
    unsigned s = 0u;
    unsigned *p = &s;
    for (unsigned i = 0u; i < n; ++i) *p += 1u;
    __CPROVER_assert(*p == n, "unw");
}
void fail_entry(int x) {
    int *p = &x;
    __CPROVER_assert(*p < 0, "neg");
}
"""
with tempfile.TemporaryDirectory() as d:
    r1 = run_tmc(MIXED_IR, engine="independent", entries=("ok_entry", "vac_entry"),
                 extra_args=("--json", "--fail-on-vacuous"), workdir=d)
    assert r1.returncode == 10, (r1.returncode, r1.stdout, r1.stderr)
    j1 = json.loads(r1.stdout)
    assert [e["verdict"] for e in j1["entries"]] == ["PASS", "FAIL"], j1
    assert [e["reachability"] for e in j1["entries"]] == ["reachable", "vacuous"], j1

    # Second run hits cache for both, still fails on vac_entry.
    r2 = run_tmc(MIXED_IR, engine="independent", entries=("ok_entry", "vac_entry"),
                 extra_args=("--json", "--fail-on-vacuous"), workdir=d)
    assert r2.returncode == 10, (r2.returncode, r2.stdout, r2.stderr)
    j2 = json.loads(r2.stdout)
    assert [e["verdict"] for e in j2["entries"]] == ["HIT", "FAIL"], j2
    assert [e["cached"] for e in j2["entries"]] == [True, True], j2
    assert [e["reachability"] for e in j2["entries"]] == ["reachable", "vacuous"], j2

r3 = run_tmc(MIXED_IR, engine="independent", entries=("unwind_entry", "fail_entry"),
             extra_args=("--unwind", "3", "--json", "--unwind-as-unknown"))
assert r3.returncode == 10, (r3.returncode, r3.stdout, r3.stderr)
j3 = json.loads(r3.stdout)
assert [e["verdict"] for e in j3["entries"]] == ["UNKNOWN", "FAIL"], j3
assert [e["reason"] for e in j3["entries"]] == ["unwinding_assertion", "assertion_violation"], j3

r3_rev = run_tmc(MIXED_IR, engine="independent", entries=("fail_entry", "unwind_entry"),
                 extra_args=("--unwind", "3", "--json", "--unwind-as-unknown"))
assert r3_rev.returncode == 10, (r3_rev.returncode, r3_rev.stdout, r3_rev.stderr)
j3_rev = json.loads(r3_rev.stdout)
assert [e["verdict"] for e in j3_rev["entries"]] == ["FAIL", "UNKNOWN"], j3_rev


# 5. Direct regression: CBMC mixed unwinding + real assertion failure in same entry must stay FAIL (10).
if HAS_CBMC:
    CBMC_BOTH_FAIL = """
    void __CPROVER_assert(_Bool, const char *);
    void check(unsigned n) {
        unsigned s = 0u;
        for (unsigned i = 0u; i < n; ++i) s += 1u;
        __CPROVER_assert(s == n + 1u, "always_false");
    }
    """
    r_both = run_tmc(CBMC_BOTH_FAIL, engine="cbmc", extra_args=("--unwind", "3", "--json", "--unwind-as-unknown"))
    assert r_both.returncode == 10, (r_both.returncode, r_both.stdout, r_both.stderr)
    j_both = json.loads(r_both.stdout)
    assert j_both["entries"][0]["verdict"] == "FAIL", j_both
    assert j_both["entries"][0]["reason"] == "assertion_violation", j_both

    # 6. Direct regression: --engine auto --json combines LLVM and CBMC fallback into one JSON document
    # and preserves command-line entry order even when the first entry falls back to CBMC.
    AUTO_MIXED = """
    void __CPROVER_assert(_Bool, const char *);
    void llvm_ok(int x) {
        int *p = &x;
        __CPROVER_assert(*p == x, "ok");
    }
    void cbmc_fallback(int x) {
        __CPROVER_assert(__CPROVER_exists { int i; (0u <= i && i < 2) && i == 0 }, "q");
    }
    """
    r_auto = run_tmc(AUTO_MIXED, engine="auto", entries=("cbmc_fallback", "llvm_ok"), extra_args=("--json",))
    assert r_auto.returncode == 0, (r_auto.returncode, r_auto.stdout, r_auto.stderr)
    j_auto = json.loads(r_auto.stdout)
    assert [e["entry"] for e in j_auto["entries"]] == ["cbmc_fallback", "llvm_ok"], j_auto
    assert j_auto["entries"][0]["engine"] == "cbmc" and j_auto["entries"][0]["reachability"] == "unchecked", j_auto
    assert j_auto["entries"][1]["engine"] == "llvm" and j_auto["entries"][1]["reachability"] == "reachable", j_auto


# 7. Direct regression: --json on compilation error emits valid JSON with exit 2 and error field.
BAD_SYNTAX = "void check( { invalid syntax"
r_err = run_tmc(BAD_SYNTAX, engine="independent", extra_args=("--json",))
assert r_err.returncode == 2, (r_err.returncode, r_err.stdout, r_err.stderr)
j_err = json.loads(r_err.stdout)
assert j_err["exit_code"] == 2 and "error" in j_err, j_err


# 8. Direct regression: native single-entry real counterexample takes precedence over unwinding assertion,
# AND a subsequent loop after an unwinding-bound loop must not produce a false counterexample.
NATIVE_BOTH_FAIL = """
void check(unsigned n) {
    unsigned s = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        s += 1u;
    }
    __CPROVER_assert(s != 0u, "nonzero");
}
"""
r_nb = run_tmc(NATIVE_BOTH_FAIL, engine="native", extra_args=("--unwind", "4", "--json", "--unwind-as-unknown"))
assert r_nb.returncode == 10, (r_nb.returncode, r_nb.stdout, r_nb.stderr)
j_nb = json.loads(r_nb.stdout)
assert j_nb["entries"][0]["verdict"] == "FAIL" and j_nb["entries"][0]["reason"] == "assertion_violation", j_nb

NATIVE_SECOND_LOOP_SAFE = """
void check(unsigned n) {
    unsigned t = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        t += 1u;
    }
    unsigned s = 0u;
    for (unsigned j = 0u; j < 1u; ++j) {
        s += 1u;
    }
    __CPROVER_assert(s == 1u, "second_loop_ok");
}
"""
r_ns = run_tmc(NATIVE_SECOND_LOOP_SAFE, engine="native", extra_args=("--unwind", "4", "--json", "--unwind-as-unknown"))
assert r_ns.returncode == 124, (r_ns.returncode, r_ns.stdout, r_ns.stderr)
j_ns = json.loads(r_ns.stdout)
assert j_ns["entries"][0]["verdict"] == "UNKNOWN" and j_ns["entries"][0]["reason"] == "unwinding_assertion", j_ns

NATIVE_SECOND_LOOP_FAIL = """
void check(unsigned n) {
    unsigned t = 0u;
    for (unsigned i = 0u; i < n; ++i) {
        t += 1u;
    }
    unsigned s = 0u;
    for (unsigned j = 0u; j < 2u; ++j) {
        s += 1u;
        __CPROVER_assert(s < 2u, "second_iter_fail");
    }
}
"""
r_nf = run_tmc(NATIVE_SECOND_LOOP_FAIL, engine="native", extra_args=("--unwind", "4", "--json", "--unwind-as-unknown"))
assert r_nf.returncode == 10, (r_nf.returncode, r_nf.stdout, r_nf.stderr)
j_nf = json.loads(r_nf.stdout)
assert j_nf["entries"][0]["verdict"] == "FAIL" and j_nf["entries"][0]["reason"] == "assertion_violation", j_nf


# 9. Direct regression: invalid CLI arguments with --json always emit valid JSON with exit 2,
# including when --json immediately follows an option missing its value.
for bad_args in (
    ["--json", "--unwind", "0", "nonexistent.c"],
    ["--unwind", "0", "--json", "nonexistent.c"],
    ["--json", "--timeout-ms", "0", "nonexistent.c"],
    ["--timeout-ms", "--json", "nonexistent.c"],
    ["--unwind", "--json", "nonexistent.c"],
    ["--unwind", "--json", "--version"],
    ["--json", "--engine", "invalid", "nonexistent.c"],
):
    env_polluted = dict(os.environ, TMC_JSON_OUT_FILE="/tmp/should_not_be_used_by_tmc")
    r_bad = subprocess.run([TMC, *bad_args], env=env_polluted, capture_output=True, text=True, timeout=30)
    assert r_bad.returncode == 2, (bad_args, r_bad.returncode, r_bad.stdout, r_bad.stderr)
    j_bad = json.loads(r_bad.stdout)
    assert j_bad["exit_code"] == 2 and "error" in j_bad, (bad_args, j_bad)


# 10. Direct regression: global --timeout-ms expiry with --json emits valid JSON (exit 124).
HEAVY_IR = """
void __CPROVER_assert(_Bool, const char *);
void check(unsigned x) {
    unsigned s = 0u;
    unsigned *p = &s;
    for (unsigned i = 0u; i < 64u; ++i) {
        if (x & (1u << (i & 31u))) *p += i;
        else *p += 1u;
    }
    __CPROVER_assert(*p == *p, "ok");
}
"""
r_to = run_tmc(HEAVY_IR, engine="independent", extra_args=("--timeout-ms", "1", "--unwind", "100", "--json"))
assert r_to.returncode == 124, (r_to.returncode, r_to.stdout, r_to.stderr)
j_to = json.loads(r_to.stdout)
assert j_to["exit_code"] == 124 and "error" in j_to, j_to


# 11. Direct regression: valid UTF-8 is preserved and invalid UTF-8 sequences are replaced with U+FFFD.
with tempfile.TemporaryDirectory() as d:
    p_utf = pathlib.Path(d) / "bad_utf8.c"
    payload = (
        b'void check(unsigned x) { __CPROVER_assert(x < 0u, '
        b'"\xe3\x81\x82'           # valid 3-byte UTF-8 ('あ')
        b'\xff'                    # stray byte
        b'\xc0\xaf'                # overlong 2-byte
        b'\xed\xa0\x80'            # UTF-16 surrogate
        b'\xe3\x81"); }\n'         # truncated 3-byte
    )
    p_utf.write_bytes(payload)
    r_utf = subprocess.run([TMC, "--engine", "native", "--json", str(p_utf), "check"],
                           cwd=d, capture_output=True, timeout=30)
    assert r_utf.returncode == 10, (r_utf.returncode, r_utf.stdout, r_utf.stderr)
    decoded = r_utf.stdout.decode("utf-8")
    j_utf = json.loads(decoded)
    assert "\u3042" in j_utf["entries"][0]["detail"] and "\ufffd" in j_utf["entries"][0]["detail"], j_utf


# 12. Direct regression: legacy qualifier-less .ir and .slice cache markers report reachability=unchecked
# under normal --json, and are rejected & re-verified under --fail-on-vacuous in both batch and external modes.
for clang_mode in ("batch", "external"):
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, TMC_CLANG=clang_mode)
        p_src = pathlib.Path(d) / "test.c"
        p_src.write_text(VACUOUS_IR)
        r_cold = subprocess.run([TMC, "--engine", "independent", str(p_src), "check"],
                                cwd=d, env=env, capture_output=True, text=True, timeout=60)
        assert r_cold.returncode == 0, (clang_mode, r_cold)
        # Rewrite both .ir and .slice markers to authentic legacy qualifier-less format: sha256("pass:" + stem).
        for ext in ("*.ir", "*.slice"):
            for marker in (pathlib.Path(d) / ".tmc").glob(ext):
                legacy_mac = hashlib.sha256(("pass:" + marker.stem).encode("utf-8")).hexdigest()
                marker.write_text(legacy_mac)
        # Normal --json accepts legacy cache with reachability="unchecked".
        r_leg = subprocess.run([TMC, "--engine", "independent", "--json", str(p_src), "check"],
                               cwd=d, env=env, capture_output=True, text=True, timeout=60)
        assert r_leg.returncode == 0, (clang_mode, r_leg.returncode, r_leg.stdout, r_leg.stderr)
        j_leg = json.loads(r_leg.stdout)
        assert j_leg["entries"][0]["verdict"] == "HIT" and j_leg["entries"][0]["reachability"] == "unchecked", (clang_mode, j_leg)
        # --fail-on-vacuous rejects legacy qualifier-less markers and re-verifies -> FAIL (10), vacuous.
        r_vac = subprocess.run([TMC, "--engine", "independent", "--json", "--fail-on-vacuous", str(p_src), "check"],
                               cwd=d, env=env, capture_output=True, text=True, timeout=60)
        assert r_vac.returncode == 10, (clang_mode, r_vac.returncode, r_vac.stdout, r_vac.stderr)
        j_vac = json.loads(r_vac.stdout)
        assert j_vac["entries"][0]["verdict"] == "FAIL" and j_vac["entries"][0]["reachability"] == "vacuous", (clang_mode, j_vac)
        assert j_vac["entries"][0]["cached"] is False, (clang_mode, j_vac)

print("ci_verdicts: all tests passed")
