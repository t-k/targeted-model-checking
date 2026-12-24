"""Check vsnprintf/vsprintf wrappers on the host and on code compiled for both Linux va_list ABIs."""
from concurrent.futures import ThreadPoolExecutor
import os
import random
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
COMMON = "char __VERIFIER_nondet_char(void);\nstatic char nondet_char(void) { return __VERIFIER_nondet_char(); }\nstatic double zero(void) { return 0; }\n" + COMMON
# How the library ends the text for a null pointer: "0x0" on Darwin and "(nil)" with glibc.
HOST = "#include <stdio.h>\n#include <string.h>\n#ifdef __APPLE__\n#define NULL_END 48\n#else\n#define NULL_END 41\n#endif\n" + COMMON
LINUX = """#define NULL_END 41
int vsnprintf(char *, unsigned long, const char *, __builtin_va_list);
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
    # Width and precision, also from arguments; the text is cut and measured as usual.
    ('char d[16]; int r = put(d, sizeof d, "%5d|%-4s|%02x", 42, "ab", 7); A(r == 13 && strcmp(d, "   42|ab  |07") == 0);', 0, ""),
    ('char d[16]; put(d, sizeof d, "%5d", 42); A(strcmp(d, "42") == 0);', 10, "assertion"),
    ('char d[16]; int r = put(d, sizeof d, "%*d|%-*d", 4, 7, 3, 8); A(r == 8 && strcmp(d, "   7|8  ") == 0);', 0, ""),
    ('char d[16]; put(d, sizeof d, "%*d", -4, 7); A(strcmp(d, "7   ") == 0);', 0, ""),
    ('char d[16]; put(d, sizeof d, "%*d", -4, 7); A(strcmp(d, "   7") == 0);', 10, "assertion"),
    ('char d[16]; put(d, sizeof d, "%.*s|%.*s", 2, "abcd", -1, "xyz"); A(strcmp(d, "ab|xyz") == 0);', 0, ""),
    ('char d[16]; put(d, sizeof d, "%*d", 4l, 7);', 10, "format field type mismatch"),
    ('char d[16]; put(d, sizeof d, "%.*s", 4);', 10, "format argument mismatch"),
    ('char d[4]; int r = put(d, sizeof d, "%8d", 5); A(r == 8 && strcmp(d, "   ") == 0);', 0, ""),
    ('char d[8]; put_all(d, "%8d", 5);', 10, "bounds"),
    ('char d[9]; A(put_all(d, "%8d", 5) == 8 && d[7] == 53 && d[8] == 0);', 0, ""),
    # A precision limits how much of an unterminated string is read.
    ('char s[3] = {97, 98, 99}, d[8]; int r = put(d, sizeof d, "%.3s", s); A(r == 3 && strcmp(d, "abc") == 0);', 0, ""),
    ('char s[3] = {97, 98, 99}, d[8]; put(d, sizeof d, "%.4s", s);', 10, "string read out of bounds"),
    ('char s[3] = {97, 98, 99}, d[8]; put(d, sizeof d, "%.*s", -3, s);', 10, "string read out of bounds"),
    ('char d[8]; put(d, sizeof d, "%.0s", (char *)0);', 10, "string read out of bounds"),
    ('char d[8]; d[1] = 65; d[2] = 0; put(d, 7, "%5.1s", d + 1);', 10, "overlapping"),
    # Length modifiers select the argument's type and convert its value.
    ('char d[32]; put(d, sizeof d, "%hhd %hhu %hd %hx", 300, -1, 65537, -1); A(strcmp(d, "44 255 1 ffff") == 0);', 0, ""),
    ('char d[32]; put(d, sizeof d, "%hhd", 300); A(strcmp(d, "300") == 0);', 10, "assertion"),
    ('char d[64]; put(d, sizeof d, "%zu %jd %td %lld", 1ul << 40, -1l, -2l, -3ll); A(strcmp(d, "1099511627776 -1 -2 -3") == 0);', 0, ""),
    ('char d[32]; put(d, sizeof d, "%jd", 1);', 10, "format integer type mismatch"),
    ('char d[32]; put(d, sizeof d, "%hhd", 1l);', 10, "format integer type mismatch"),
    ('char d[32]; put(d, sizeof d, "%.2f %e %G", 3.14159, 1234.5, 1e-10); A(strcmp(d, "3.14 1.234500e+03 1E-10") == 0);', 0, ""),
    ('char d[32]; put(d, sizeof d, "%.1f", 0.25); A(strcmp(d, "0.3") == 0);', 10, "assertion"),
    ('char d[8]; put_all(d, "%f", 1e10);', 10, "bounds"),
    ('char d[32]; put(d, sizeof d, "%f", 1);', 10, "format floating-point type mismatch"),
    ('char d[32]; put(d, sizeof d, "%d", 1.0);', 10, "format integer type mismatch"),
    # A character of unknown value is padded like any other.
    ('char c, d[8]; put(d, sizeof d, "%3c%-3c|", c = nondet_char(), 66); A(d[0] == 32 && d[2] == c && strcmp(d + 3, "B  |") == 0);', 0, ""),
    ('char c, d[8]; put(d, sizeof d, "%3c", c = nondet_char()); A(d[2] == 65);', 10, "assertion"),
    # Undefined, implementation-defined, and unimplemented conversions never get a verdict.
    *[(f'char d[64]; int n; put(d, sizeof d, "{text}", {args});', 124, "") for text, args in
      [("%05s", '"a"'), ("%#d", "1"), ("%+u", "1u"), ("%5%", "1"), ("%.1c", "65"), ("%n", "&n"), ("%1$d", "1"), ("%'d", "1"),
       ("%a", "1.0"), ("%Lf", "1.0l"), ("%ls", 'L"a"'), ("%lc", "65"), ("%hs", '"a"'), ("%5000d", "1"), ("%.5000f", "1.0"),
       ("%d %y", "1, 2"), ("%f", "1.0 / zero()"), ("%-", "1"), ("%.", "1"), ("%l", "1l"), ("%d", "nondet_char()"), ("%*d", "nondet_char(), 1")]],
    # Addresses: only null has fixed digits; otherwise the length varies, but the same address always prints the same.
    ('int x; char d[24], e[24]; int r = put(d, sizeof d, "<%p>", &x), q = put(e, sizeof e, "<%p>", &x); A(r == q && r >= 5 && r <= 20 && d[1] == 48 && d[2] == 120 && d[3] != 48 && d[r - 1] == 62 && strcmp(d, e) == 0);', 0, ""),
    ('int x; char d[24]; A(put(d, sizeof d, "%p", &x) <= 17);', 10, "assertion"),
    ('int x; char d[24]; A(put(d, sizeof d, "%p", &x) >= 4);', 10, "assertion"),
    ('int x; char d[18]; put_all(d, "%p", &x);', 10, "bounds"),
    ('int x; char d[19]; put_all(d, "%p", &x);', 0, ""),
    ('int x[2]; char d[24], e[24]; put(d, sizeof d, "%p", &x[0]); put(e, sizeof e, "%p", &x[1]); A(strcmp(d, e) != 0);', 0, ""),
    ('char d[24]; int r = put(d, sizeof d, "%7p", (void *)0); A(r == 7 && d[6] == NULL_END);', 0, ""),
    ('char d[24]; put(d, sizeof d, "%p", 1);', 10, "format %p type mismatch"),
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
def random_formats(count):
    """Compare with what the library of this machine prints for random formats whose result the C standard fixes."""
    rng = random.Random(20261224)
    calls = []
    for _ in range(count):
        text, args = "", []
        for _ in range(rng.randrange(1, 4)):
            kind = rng.choice("dixXuo" * 2 + "csfeEgG")
            flags = {"d": "-+ 0", "i": "-+ 0", "u": "-0", "c": "-", "s": "-"}.get(kind, "-#0" if kind in "xXo" else "-+ #0")
            spec = "%" + "".join(rng.sample(flags, rng.randrange(0, min(3, len(flags) + 1))))
            if rng.random() < 0.6:
                star = rng.random() < 0.3
                spec += "*" if star else str(rng.randrange(1, 13))
                args += [str(rng.randrange(-12, 13))] if star else []
            if kind != "c" and rng.random() < 0.5:
                star = rng.random() < 0.3
                spec += ".*" if star else rng.choice([".", f".{rng.randrange(0, 9)}"])
                args += [str(rng.randrange(-3, 9))] if star else []
            if kind == "s":
                args.append(f'"{rng.choice(["", "a", "hello", "0123456789"])}"')
            elif kind == "c":
                args.append(str(rng.randrange(33, 127)))
            elif kind in "feEgG":
                args.append(repr(rng.choice([0.0, -0.0, 0.5, 2.5, 1e15, -1.0 / 3, 9.995, 1e-7, 123456.789, rng.uniform(-1e6, 1e6)])))
            else:
                length = rng.choice(["", "", "hh", "h", "l", "ll", "z", "j", "t"])
                wide = length in ("l", "ll", "z", "j", "t")
                value = rng.choice([0, 1, -1, 127, 128, 255, -129, 65535, rng.randrange(-2**31 + 1, 2**31), rng.randrange(-2**62, 2**62) if wide else 7])
                spec += length
                args.append(f"{value}{ {'': '', 'l': 'l', 'll': 'll'}.get(length, 'l' if wide else '') }".replace(" ", ""))
            text += spec + kind + rng.choice(["", " ", "%%", "x"])
        calls.append(f'"{text}", {", ".join(args)}')
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "t.c").write_text(HOST + "char __VERIFIER_nondet_char(void) { return 0; }\n#undef A\nint main(void) { char d[256]; int r;\n" +
                                       "".join(f'r = put(d, sizeof d, {call}); printf("%d:%s\\n", r, d);\n' for call in calls) + "}")
        subprocess.run([os.environ.get("CC", "cc"), "-w", "-o", "t", "t.c"], cwd=tmp, check=True, timeout=60)
        lines = subprocess.run([Path(tmp) / "t"], text=True, capture_output=True, check=True, timeout=20).stdout.split("\n")
    out = []
    for call, line in zip(calls, lines):
        length, text = line.split(":", 1)
        assert len(text) == int(length), (call, line)
        at = rng.randrange(len(text) + 1)
        wrong = text[:at] + ("!" if text[at:at + 1] != "!" else "?") + text[at + 1:]
        for expected, code, why in ((text, 0, ""), (wrong, 10, "assertion")):
            out.append((f'char d[256]; int r = put(d, sizeof d, {call}); A(strcmp(d, "{expected}") == 0 && r == {length});', code, why))
    return out


sources = [(f"void check(void) {{ {body} }}", code, why) for body, code, why in CASES + random_formats(40)] + [(PARTIAL, 0, ""), (COPY, 0, "")]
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
    # Random formats need no second architecture.
    fixed = len(CASES)
    jobs = [(case, target) for case in sources[:fixed] + sources[-2:] + linux for target in cross_target.LINUX_TARGETS]
    jobs += [(case, cross_target.LINUX_TARGETS[at // 2 % 2]) for at, case in enumerate(sources[fixed:-2])]
    jobs.append(((REUSE, 10, "va_arg"), "x86_64-unknown-linux-gnu"))
    list(pool.map(cross, jobs))
print(f"vsnprintf/vsprintf checks passed host={len(sources)} linux={len(jobs)}")
