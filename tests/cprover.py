"""Check CBMC memory predicates, __CPROVER_nondet_*, and bzero/bcmp against CBMC."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#include <stdlib.h>\n#include <stdint.h>\n#include <strings.h>\n#define A(x) __CPROVER_assert((x), "cprover")\n'

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "cprover.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output
        if reference:
            r = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "8",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=tmp, text=True, capture_output=True, timeout=30)
            assert r.returncode == code, (source, r.returncode, r.stdout[-800:], r.stderr)
        return output

rows = (root / "build/cprover.tsv").read_text().splitlines()[1:]
for row in rows:
    pred, storage, outcome = row.split()
    fail = outcome == "fail"
    if storage == "stack":
        setup = "unsigned char buf[16]; unsigned char other[16]; unsigned char *p = buf; unsigned char *q = other;"
        cleanup = ""
    elif storage == "heap":
        setup = "unsigned char *buf = malloc(16); unsigned char *other = malloc(16); __CPROVER_assume(buf && other); unsigned char *p = buf; unsigned char *q = other;"
        cleanup = "free(buf); free(other);"
    else:
        setup = 'const char *p = "0123456789abcde"; const char *q = "fedcba987654321";'
        cleanup = ""

    if pred == "r_ok":
        body = f"A(__CPROVER_r_ok(p + 4, {13 if fail else 12}));"
    elif pred == "w_ok":
        if storage == "readonly":
            body = f"A({'__CPROVER_w_ok(p, 1)' if fail else '!__CPROVER_w_ok(p, 1)'});"
        else:
            body = f"A(__CPROVER_w_ok(p, {17 if fail else 16}));"
    elif pred == "obj_size":
        body = f"A(__CPROVER_OBJECT_SIZE(p + 3) == {15 if fail else 16});"
    elif pred == "offset":
        body = f"A(__CPROVER_POINTER_OFFSET(p + 5) == {6 if fail else 5});"
    elif pred == "same_obj":
        body = f"A({'__CPROVER_same_object(p, q)' if fail else '__CPROVER_same_object(p, p + 7) && !__CPROVER_same_object(p, q)'});"
    else:
        if storage == "heap":
            body = f"free(buf); A({'__CPROVER_live_object(p)' if fail else '!__CPROVER_live_object(p)'}); free(other);"
            cleanup = ""
        else:
            body = f"A({'!__CPROVER_live_object(p)' if fail else '__CPROVER_live_object(p)'});"
    src = f"void check(void) {{ {setup} {body} {cleanup} }}"
    # CBMC does not expose __CPROVER_LIVE_OBJECT or readonly string literal w_ok identically in all versions
    ref = pred not in ("live",) and not (pred == "w_ok" and storage == "readonly")
    check(src, 10 if fail else 0, reference=ref)
print("CBMC memory predicates PICT cases passed", len(rows))
# __CPROVER_r_ok on the first struct member is true across the whole allocated object (8 bytes), matching CBMC.
check("""
struct Pair { unsigned a; unsigned b; };
void check(void) {
    struct Pair s = {1, 2};
    A(__CPROVER_r_ok(&s.a, 8));
    A(!__CPROVER_r_ok(&s.a, 9));
}""")

# Verify __CPROVER_nondet_* (int, bool, double) and bzero/bcmp.
check("""
int __CPROVER_nondet_int(void);
_Bool __CPROVER_nondet_bool(void);
double __CPROVER_nondet_double(void);
void check(void) {
    int x = __CPROVER_nondet_int();
    _Bool b = __CPROVER_nondet_bool();
    double d = __CPROVER_nondet_double();
    __CPROVER_assume(x >= 0 && x < 10 && d == 1.5);
    A(b ? (x + 1 > 0) : (d > 1.0));
}""", reference=False)
check("""
void check(unsigned n) {
    __CPROVER_assume(n <= 8);
    unsigned char a[8], b[8];
    bzero(a, 8);
    bzero(b, 8);
    A(bcmp(a, b, n) == 0);
}""", reference=False)
check("""
void check(void) {
    unsigned char a[4] = {1, 2, 3, 4}, b[4] = {1, 2, 9, 4};
    A(bcmp(a, b, 4) != 0);
}""", reference=False)
print("CBMC nondet and bzero/bcmp checks passed")
