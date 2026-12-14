"""Verify C11 6.7.2.1p15 first-member parent-struct conversion and --strict-subobject-bounds."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()


def run_tmc(cwd, path, entry, extra=(), env_extra=None, code=0, expect="", bound="4"):
    env = os.environ.copy()
    env.pop("TMC_STRICT_SUBOBJECT_BOUNDS", None)
    env.pop("TMC_CLANG", None)
    if env_extra:
        env.update(env_extra)
    cmd = [tmc, "--engine", "independent", "--unwind", bound, *extra, path, entry]
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, timeout=30)
    out = p.stdout + p.stderr
    assert p.returncode == code, f"cmd={cmd} env={env_extra} expected={code} got={p.returncode}\n{out}"
    if expect:
        assert expect in out, f"expected {expect!r} in output:\n{out}"
    return out


def case_source(member, access):
    if member == "first_struct":
        head = """
#include <assert.h>
#include <string.h>
typedef struct { int tag; } head_t;
typedef struct { head_t head; unsigned refs; } owner_t;
"""
        if access == "parent_field":
            return head + """
static void retain(head_t *h) { ((owner_t *)h)->refs++; }
void check(void) {
    owner_t o = {{7}, 1U};
    retain(&o.head);
    assert(o.refs == 2U && o.head.tag == 7);
}
"""
        if access == "whole_copy":
            return head + """
static void copy_out(head_t *h, owner_t *dst) { memcpy(dst, (owner_t *)h, sizeof(owner_t)); }
void check(void) {
    owner_t o = {{5}, 9U}, dst = {{0}, 0U};
    copy_out(&o.head, &dst);
    assert(dst.head.tag == 5 && dst.refs == 9U);
}
"""
        return head + """
static void bad_read(head_t *h) { (void)((owner_t *)h)->refs; }
void check(void) {
    head_t h = {1};
    bad_read(&h);
}
"""
    if member == "nested_first":
        head = """
#include <assert.h>
#include <string.h>
typedef struct { unsigned x; unsigned y; } inner_t;
typedef struct { inner_t in; unsigned z; } outer_t;
"""
        if access == "parent_field":
            return head + """
static unsigned read_z(unsigned *px) { return ((outer_t *)px)->z; }
void check(void) {
    outer_t o = {{1U, 2U}, 3U};
    assert(read_z(&o.in.x) == 3U);
}
"""
        if access == "whole_copy":
            return head + """
static void copy_outer(unsigned *px, outer_t *dst) { *dst = *(outer_t *)px; }
void check(void) {
    outer_t o = {{1U, 2U}, 3U}, dst = {{0U, 0U}, 0U};
    copy_outer(&o.in.x, &dst);
    assert(dst.in.x == 1U && dst.in.y == 2U && dst.z == 3U);
}
"""
        return head + """
void check(void) {
    outer_t o = {{1U, 2U}, 3U};
    unsigned *q = &o.in.x;
    (void)q[3];
}
"""
    if member == "first_array":
        head = """
#include <assert.h>
#include <string.h>
typedef struct { int a[1]; int b; } arr_owner_t;
"""
        if access == "parent_field":
            return head + """
void check(void) {
    arr_owner_t s = {{1}, 2};
    int *p = s.a;
    p[1] = 3;
}
"""
        if access == "whole_copy":
            return head + """
static void copy_owner(int (*ap)[1], arr_owner_t *dst) { memcpy(dst, (arr_owner_t *)ap, sizeof(arr_owner_t)); }
void check(void) {
    arr_owner_t s = {{4}, 8}, dst = {{0}, 0};
    copy_owner(&s.a, &dst);
    assert(dst.a[0] == 4 && dst.b == 8);
}
"""
        return head + """
void check(void) {
    arr_owner_t s = {{1}, 2};
    int *p = s.a;
    (void)p[2];
}
"""
    # non_first: non-first struct member whose own first member can convert back to the inner struct,
    # but never escape into the outer struct's sibling fields.
    head = """
#include <assert.h>
#include <string.h>
typedef struct { unsigned x; unsigned y; } inner_t;
typedef struct { unsigned pad; inner_t in; unsigned tail; } box_t;
"""
    if access == "parent_field":
        return head + """
static unsigned read_y(unsigned *px) { return ((inner_t *)px)->y; }
void check(void) {
    box_t b = {10U, {20U, 30U}, 40U};
    assert(read_y(&b.in.x) == 30U);
}
"""
    if access == "whole_copy":
        return head + """
static void copy_in(unsigned *px, inner_t *dst) { *dst = *(inner_t *)px; }
void check(void) {
    box_t b = {10U, {20U, 30U}, 40U};
    inner_t dst = {0U, 0U};
    copy_in(&b.in.x, &dst);
    assert(dst.x == 20U && dst.y == 30U);
}
"""
    return head + """
void check(void) {
    box_t b = {10U, {20U, 30U}, 40U};
    unsigned *px = &b.in.x;
    (void)px[2];
}
"""


def expected_code(mode, member, access):
    if access == "oob_beyond_parent":
        return 10
    if member == "first_array" and access == "parent_field":
        return 10
    if mode == "strict":
        return 10
    return 0


rows = (root / "build/subobject.tsv").read_text().splitlines()[1:]
for idx, row in enumerate(rows):
    mode, member, access = row.split()
    code = expected_code(mode, member, access)
    extra = ("--strict-subobject-bounds",) if mode == "strict" else ()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / f"case_{idx}.c"
        src.write_text(case_source(member, access))
        run_tmc(tmp, src, "check", extra=extra, code=code)
print("Subobject PICT cases passed", len(rows))

# 1. Exact reproducer from issue 2026-12-14-first-member-container-of, plus cache isolation and env handling.
repro = """
#include <assert.h>
typedef struct { int tag; } head_t;
typedef struct { head_t head; unsigned refs; } owner_t;

static void retain(head_t *h) { ((owner_t *)h)->refs++; }

void proof_first_member(void) {
  owner_t o = {{0}, 1U};
  retain(&o.head);
  assert(o.refs == 2U);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "first_member.c"
    src.write_text(repro)
    out = run_tmc(tmp, src, "proof_first_member", bound="2", code=0, expect="PASS proof_first_member")
    # Strict mode must NOT reuse default mode's cached PASS and must fail with subobject outside parent.
    run_tmc(tmp, src, "proof_first_member", extra=("--strict-subobject-bounds",), bound="2",
            code=10, expect="subobject outside parent")
    # Default mode should still hit its own cache.
    run_tmc(tmp, src, "proof_first_member", bound="2", code=0, expect="HIT proof_first_member")
    # Environment variable TMC_STRICT_SUBOBJECT_BOUNDS=1 enables strict mode; other values do not.
    run_tmc(tmp, src, "proof_first_member", env_extra={"TMC_STRICT_SUBOBJECT_BOUNDS": "1"}, bound="2",
            code=10, expect="subobject outside parent")
    for non_strict in ("", "0", "false"):
        run_tmc(tmp, src, "proof_first_member", env_extra={"TMC_STRICT_SUBOBJECT_BOUNDS": non_strict}, bound="2",
                code=0, expect="HIT proof_first_member")

# 2. Reverse-order cache isolation and env-delimiter cache-key collision regression (both tmc-clang and external).
for clang_mode in (None, "external"):
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "cache_collision.c"
        src.write_text(repro)
        base_env = {"TMC_CLANG": clang_mode} if clang_mode else {}
        # Strict FAIL first, then default PASS, then strict FAIL again.
        run_tmc(tmp, src, "proof_first_member", extra=("--strict-subobject-bounds",),
                env_extra=base_env, bound="2", code=10, expect="subobject outside parent")
        run_tmc(tmp, src, "proof_first_member", env_extra=base_env, bound="2", code=0, expect="PASS proof_first_member")
        run_tmc(tmp, src, "proof_first_member", extra=("--strict-subobject-bounds",),
                env_extra=base_env, bound="2", code=10, expect="subobject outside parent")
        # Delimiter injection in TMC_MAX_OBJECTS must never collide with strict mode's cache key.
        inj_env = dict(base_env, TMC_MAX_OBJECTS="65536:TMC_STRICT_SUBOBJECT_BOUNDS=1")
        run_tmc(tmp, src, "proof_first_member", env_extra=inj_env, bound="2", code=0)
        strict_env = dict(base_env, TMC_MAX_OBJECTS="65536")
        run_tmc(tmp, src, "proof_first_member", extra=("--strict-subobject-bounds",),
                env_extra=strict_env, bound="2", code=10, expect="subobject outside parent")

# 3. Engine compatibility: --strict-subobject-bounds / TMC_STRICT_SUBOBJECT_BOUNDS=1 rejected for non-LLVM engines,
# and --engine auto does not fall back to CBMC or dispatch to native.
with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "engines.c"
    src.write_text(repro)
    clean_env = os.environ.copy()
    clean_env.pop("TMC_STRICT_SUBOBJECT_BOUNDS", None)
    clean_env.pop("TMC_CLANG", None)
    for bad_args in (
        ("--engine", "cbmc"),
        ("--engine", "smt"),
        ("--engine", "native"),
        ("--full",),
        ("--engine", "auto", "--interval"),
    ):
        p = subprocess.run([tmc, *bad_args, "--strict-subobject-bounds", src, "proof_first_member"],
                           cwd=tmp, env=clean_env, text=True, capture_output=True, timeout=15)
        assert p.returncode == 2, ("cli", bad_args, p.returncode, p.stdout, p.stderr)
        p_env = subprocess.run([tmc, *bad_args, src, "proof_first_member"],
                               cwd=tmp, env=dict(clean_env, TMC_STRICT_SUBOBJECT_BOUNDS="1"),
                               text=True, capture_output=True, timeout=15)
        assert p_env.returncode == 2, ("env", bad_args, p_env.returncode, p_env.stdout, p_env.stderr)
    for mode_args, mode_env in (
        (("--strict-subobject-bounds",), clean_env),
        ((), dict(clean_env, TMC_STRICT_SUBOBJECT_BOUNDS="1")),
    ):
        p = subprocess.run([tmc, "--engine", "auto", *mode_args, "--unwind", "2", src, "proof_first_member"],
                           cwd=tmp, env=mode_env, text=True, capture_output=True, timeout=30)
        assert p.returncode == 10 and "subobject outside parent" in (p.stdout + p.stderr), (mode_args, p.returncode, p.stdout, p.stderr)
        unk = Path(tmp) / "unk.c"
        unk.write_text("extern int ext_fn(void); void check(void) { (void)ext_fn(); }\n")
        p = subprocess.run([tmc, "--engine", "auto", *mode_args, unk, "check"],
                           cwd=tmp, env=mode_env, text=True, capture_output=True, timeout=30)
        assert p.returncode == 124, (mode_args, p.returncode, p.stdout, p.stderr)
        # Strict mode bypasses native and runs through LLVM even on integer-only inputs.
        arith = Path(tmp) / "arith.c"
        arith.write_text("void check(unsigned x) { if (x < 4u) __CPROVER_assert(x + 1u <= 4u, \"ok\"); }\n")
        p = subprocess.run([tmc, "--engine", "auto", "--stats", *mode_args, arith, "check"],
                           cwd=tmp, env=mode_env, text=True, capture_output=True, timeout=30)
        assert p.returncode == 0 and "llvm:" in (p.stdout + p.stderr), (mode_args, p.returncode, p.stdout, p.stderr)

# 4. Array of structs: &arr[0].head and &arr[1].head -> (owner_t *) work in default mode, fail in strict mode; past-end OOB fails in both.
arr_struct = """
#include <assert.h>
typedef struct { int tag; } head_t;
typedef struct { head_t head; unsigned refs; } owner_t;
static void retain(head_t *h) { ((owner_t *)h)->refs++; }
void check_mid(void) {
    owner_t arr[2] = {{{1}, 10U}, {{2}, 20U}};
    retain(&arr[0].head);
    assert(arr[0].refs == 11U && arr[1].refs == 20U);
}
void check_last(void) {
    owner_t arr[2] = {{{1}, 10U}, {{2}, 20U}};
    retain(&arr[1].head);
    assert(arr[0].refs == 10U && arr[1].refs == 21U);
}
void check_oob(void) {
    owner_t arr[2] = {{{1}, 10U}, {{2}, 20U}};
    owner_t *p = (owner_t *)&arr[1].head;
    (void)p[1].refs;
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "arr_struct.c"
    src.write_text(arr_struct)
    for fn in ("check_mid", "check_last"):
        run_tmc(tmp, src, fn, code=0, expect=f"PASS {fn}")
        run_tmc(tmp, src, fn, extra=("--strict-subobject-bounds",), code=10, expect="subobject outside parent")
    run_tmc(tmp, src, "check_oob", code=10)
    run_tmc(tmp, src, "check_oob", extra=("--strict-subobject-bounds",), code=10)

# 5. Direct cross-member OOB via &o.in.x[1] is caught under --strict-subobject-bounds.
cross_member = """
struct Inner { unsigned x; unsigned y; };
struct Outer { struct Inner in; unsigned z; };
void check(void) {
    struct Outer o = {{1U, 2U}, 3U};
    unsigned *q = &o.in.x;
    (void)q[1];
}
"""
with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp) / "cross.c"
    src.write_text(cross_member)
    run_tmc(tmp, src, "check", code=0, expect="PASS check")
    run_tmc(tmp, src, "check", extra=("--strict-subobject-bounds",), code=10, expect="invalid read")

print("First-member container-of and --strict-subobject-bounds checks passed")
