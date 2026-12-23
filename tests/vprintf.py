"""Check vsnprintf/vsprintf wrappers on the host and on code compiled for both Linux va_list ABIs."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import tempfile

import cross_target

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()

COMMON = """#include <stdarg.h>
#define A(x) __CPROVER_assert((x), "vprintf")
static int put(char *d, unsigned long n, const char *f, ...) {
    va_list ap; va_start(ap, f); int r = vsnprintf(d, n, f, ap); va_end(ap); return r;
}
static int put_all(char *d, const char *f, ...) {
    va_list ap; va_start(ap, f); int r = vsprintf(d, f, ap); va_end(ap); return r;
}
"""
HOST = "#include <stdio.h>\n#include <string.h>\n" + COMMON
LINUX = """int vsnprintf(char *, unsigned long, const char *, __builtin_va_list);
int vsprintf(char *, const char *, __builtin_va_list);
int __vsnprintf_chk(char *, unsigned long, int, unsigned long, const char *, __builtin_va_list);
int __vsprintf_chk(char *, int, unsigned long, const char *, __builtin_va_list);
int strcmp(const char *, const char *);
""" + COMMON

CASES = [
    ('char d[16]; int r = put(d, sizeof d, "%s=%d", "n", 42); A(r == 4 && strcmp(d, "n=42") == 0);', 0, ""),
    ('char d[16]; put(d, sizeof d, "%s=%d", "n", 42); A(strcmp(d, "n=43") == 0);', 10, "assertion"),
    ('char d[4]; int r = put(d, sizeof d, "%s", "abcdef"); A(r == 6 && strcmp(d, "abc") == 0);', 0, ""),
    ('char d[4]; int r = put(d, sizeof d, "%s", "abcdef"); A(r == 3);', 10, "assertion"),
    ('A(put((char *)0, 0, "%u", 123u) == 3);', 0, ""),
    ('char d[32]; put(d, sizeof d, "%ld %x %c%%", -5l, 255, 65); A(strcmp(d, "-5 ff A%") == 0);', 0, ""),
    ('char d[32]; int r = put_all(d, "%d-%d", 1, 2); A(r == 3 && strcmp(d, "1-2") == 0);', 0, ""),
    ('char d[3]; put_all(d, "%s", "abc");', 10, "bounds"),
    ('char d[4]; put(d, 8, "%s", "abcdef");', 10, "bounds"),
    ('char d[16]; put(d, sizeof d, "%d %d", 1);', 10, "format argument mismatch"),
    ('char d[16]; put(d, sizeof d, "%d", 1l);', 10, "format integer type mismatch"),
    ('char d[16]; put(d, sizeof d, "%s", 7);', 10, "format %s type mismatch"),
    # More arguments than the ABIs pass in registers.
    ('char d[32]; put(d, sizeof d, "%d%d%d%d%d%d%d%d%d", 1, 2, 3, 4, 5, 6, 7, 8, 9); A(strcmp(d, "123456789") == 0);', 0, ""),
]
# vsnprintf must start at the current position of a list that va_arg already advanced.
PARTIAL = """
static int tail(char *d, unsigned long n, ...) {
    va_list ap; va_start(ap, n);
    const char *f = va_arg(ap, const char *);
    int r = vsnprintf(d, n, f, ap); va_end(ap); return r;
}
void check(void) { char d[8]; tail(d, sizeof d, "%d", 7); A(strcmp(d, "7") == 0); }
"""
COPY = """
static int twice(char *d, unsigned long n, const char *f, ...) {
    va_list ap, again; va_start(ap, f); va_copy(again, ap);
    int need = vsnprintf((char *)0, 0, f, ap); va_end(ap);
    int r = vsnprintf(d, n, f, again); va_end(again);
    return need == r;
}
void check(void) { char d[8]; A(twice(d, sizeof d, "%s%d", "a", 5)); A(strcmp(d, "a5") == 0); }
"""
FORTIFIED = """
static int chk(char *d, unsigned long n, unsigned long size, const char *f, ...) {
    va_list ap; va_start(ap, f); int r = __vsnprintf_chk(d, n, 0, size, f, ap); va_end(ap); return r;
}
static int chk_all(char *d, unsigned long size, const char *f, ...) {
    va_list ap; va_start(ap, f); int r = __vsprintf_chk(d, 0, size, f, ap); va_end(ap); return r;
}
"""
# Reusing a list after vsnprintf consumed it is indeterminate. Only SysV passes the caller's own list, so only
# there can the reuse be attributed to it; AAPCS64 and Darwin pass a copy.
REUSE = """
static int reuse(char *d, unsigned long n, const char *f, ...) {
    va_list ap; va_start(ap, f); vsnprintf(d, n, f, ap); int r = va_arg(ap, int); va_end(ap); return r;
}
void check(void) { char d[8]; reuse(d, sizeof d, "%d", 7, 8); }
"""
sources = [(f"void check(void) {{ {body} }}", code, why) for body, code, why in CASES] + [(PARTIAL, 0, ""), (COPY, 0, "")]
linux = [(FORTIFIED + 'void check(void) { char d[8]; A(chk(d, 8, 8, "%d", 5) == 1 && d[0] == 53 && chk_all(d, 8, "%s", "xy") == 2 && d[1] == 121); }', 0, ""),
         (FORTIFIED + 'void check(void) { char d[8]; chk(d, 9, 8, "%d", 5); }', 10, ""),
         ]


def host(case):
    source, code, why = case
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "v.c").write_text(HOST + source)
        p = subprocess.run([tmc, "--engine", "independent", "--unwind", "16", "v.c", "check"], cwd=tmp, text=True,
                           capture_output=True, timeout=60)
        assert p.returncode == code and why in p.stdout + p.stderr, (source, p)


def cross(job):
    (source, code, why), target = job
    with tempfile.TemporaryDirectory() as tmp:
        rc, out = cross_target.verify(LINUX + source, target, tmp)
        assert rc == code and why in out, (target, source, rc, out)


with ThreadPoolExecutor(4) as pool:
    list(pool.map(host, sources))
    jobs = [(case, target) for case in sources + linux for target in cross_target.LINUX_TARGETS]
    jobs.append(((REUSE, 10, "va_arg"), "x86_64-unknown-linux-gnu"))
    list(pool.map(cross, jobs))
print(f"vsnprintf/vsprintf checks passed host={len(sources)} linux={len(jobs)}")
