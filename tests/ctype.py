"""Character classification: direct calls on the host, and glibc's lookup tables as its <ctype.h> uses them on Linux."""
import tempfile

import cross_target
from tmc_run import expect_all, parallel

CLASSES = {
    "upper": "c >= 'A' && c <= 'Z'", "lower": "c >= 'a' && c <= 'z'", "digit": "c >= '0' && c <= '9'",
    "alpha": "(c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')",
    "alnum": "(c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9')",
    "xdigit": "(c >= 'A' && c <= 'F') || (c >= 'a' && c <= 'f') || (c >= '0' && c <= '9')",
    "blank": "c == ' ' || c == '\\t'", "space": "c == ' ' || (c >= 9 && c <= 13)", "print": "c >= 32 && c <= 126",
    "graph": "c >= 33 && c <= 126", "cntrl": "(c >= 0 && c < 32) || c == 127",
    "punct": "(c >= 33 && c <= 47) || (c >= 58 && c <= 64) || (c >= 91 && c <= 96) || (c >= 123 && c <= 126)",
}
MAPS = {"tolower": "c >= 'A' && c <= 'Z' ? c + 32 : c", "toupper": "c >= 'a' && c <= 'z' ? c - 32 : c"}
# One character on the wrong side of a boundary of the class.
WRONG = {"upper": 'Z', "lower": 'a', "digit": '9', "alpha": 'z', "alnum": '0', "xdigit": 'f', "blank": ' ', "space": ' ',
         "print": '~', "graph": '!', "cntrl": '\\0', "punct": '@'}
DECLARE = "".join(f"int is{name}(int);\n" for name in CLASSES) + "int tolower(int); int toupper(int);\n"
# What glibc's header expands to, with its bit numbers on a little-endian target.
BITS = {"upper": 8, "lower": 9, "alpha": 10, "digit": 11, "xdigit": 12, "space": 13, "print": 14, "graph": 15, "blank": 0,
        "cntrl": 1, "punct": 2, "alnum": 3}
GLIBC = """const unsigned short **__ctype_b_loc(void) __attribute__((__nothrow__, __const__));
const int **__ctype_tolower_loc(void) __attribute__((__nothrow__, __const__));
const int **__ctype_toupper_loc(void) __attribute__((__nothrow__, __const__));
static inline int tolower(int c) { return c >= -128 && c < 256 ? (*__ctype_tolower_loc())[c] : c; }
static inline int toupper(int c) { return c >= -128 && c < 256 ? (*__ctype_toupper_loc())[c] : c; }
""" + "".join(f"#define is{name}(c) ((*__ctype_b_loc())[(int)(c)] & (unsigned short)(1 << {bit}))\n" for name, bit in BITS.items())
# The shape of glibc's macros: a wider argument that is not constant leaves `llvm.is.constant` in the code.
MACRO = """#define MAPPED(c, f) (__extension__({ int res; if (sizeof(c) > 1) { \\
    if (__builtin_constant_p(c)) { int k = (c); res = k < -128 || k > 255 ? k : f(k); } else res = f(c); } \\
    else res = f((int)(c)); res; }))
"""
INPUT = "int c = __VERIFIER_nondet_int(); __CPROVER_assume(c >= -1 && c <= 255);"
ASSERT = "#define CHECK(x) __CPROVER_assert(x, #x)\nint __VERIFIER_nondet_int(void);\n"

SHARED = {}


def case(name, code, body):
    SHARED[name] = (code, body)


for name, meaning in CLASSES.items():
    case(f"is_{name}", 0, f"{INPUT} CHECK((is{name}(c) != 0) == ({meaning}));")
    case(f"is_{name}_wrong", 10, f"{INPUT} CHECK((is{name}(c) != 0) == (({meaning}) && c != '{WRONG[name]}'));")
for name, meaning in MAPS.items():
    case(f"map_{name}", 0, f"{INPUT} CHECK({name}(c) == ({meaning}));")
    case(f"map_{name}_wrong", 10, f"{INPUT} CHECK({name}(c) == (c == 'Q' || c == 'q' ? c : {meaning}));")
    case(f"macro_{name}", 0, f"{INPUT} CHECK(MAPPED(c, {name}) == ({meaning}));")
    case(f"macro_{name}_wrong", 10, f"{INPUT} CHECK(MAPPED(c, {name}) == (c == 'Q' || c == 'q' ? c : {meaning}));")
case("macro_known", 0, "const char *p = \"Ab\"; int c = *p; CHECK(MAPPED(c, tolower) == 'a' && MAPPED('b', toupper) == 'B');")
case("macro_known_wrong", 10, "const char *p = \"Ab\"; int c = *p; CHECK(MAPPED(c, tolower) == 'A');")
case("macro_wide", 0, "long c = __VERIFIER_nondet_int() & 127; if (__builtin_constant_p(c + 1) || c == 'a') CHECK(MAPPED(c, toupper) == 'A');")
case("macro_wide_wrong", 10, "long c = __VERIFIER_nondet_int() & 127; if (__builtin_constant_p(c + 1) || c >= 'a') CHECK(MAPPED(c, toupper) == 'A');")
# The typical uses: a buffer changed in place, a number parser, and a scan that must not run past the end.
case("fold", 0, """char s[4]; for (int i = 0; i < 4; i++) s[i] = __VERIFIER_nondet_int() & 127; s[3] = 0;
    for (int i = 0; s[i]; i++) s[i] = (char)tolower((unsigned char)s[i]);
    for (int i = 0; i < 3 && s[i]; i++) CHECK(!isupper((unsigned char)s[i]));""")
case("fold_wrong", 10, """char s[4]; for (int i = 0; i < 4; i++) s[i] = __VERIFIER_nondet_int() & 127; s[3] = 0;
    for (int i = 0; s[i]; i++) s[i] = (char)tolower((unsigned char)s[i]);
    for (int i = 0; i < 3 && s[i]; i++) CHECK(!islower((unsigned char)s[i]));""")
case("parse", 0, """char s[3]; for (int i = 0; i < 3; i++) s[i] = __VERIFIER_nondet_int() & 127; int i = 0, n = 0;
    while (i < 3 && isdigit((unsigned char)s[i])) n = n * 10 + (s[i++] - '0'); CHECK(n >= 0 && n <= 999);""")
case("parse_wrong", 10, """char s[3]; for (int i = 0; i < 3; i++) s[i] = __VERIFIER_nondet_int() & 127; int i = 0, n = 0;
    while (i < 3 && isdigit((unsigned char)s[i])) n = n * 10 + (s[i++] - '0'); CHECK(n <= 998);""")
case("past_end", 10, """char s[3]; for (int i = 0; i < 3; i++) s[i] = __VERIFIER_nondet_int() & 127; int i = 0;
    while (isspace((unsigned char)s[i])) i++; CHECK(i <= 3);""")

# Only for the functions: the value of "true" is unspecified, and other arguments are undefined.
DIRECT = {
    "nonzero": (0, f"{INPUT} int d = isdigit(c); CHECK(d == 0 || (c >= '0' && c <= '9'));"),
    "one": (10, f"{INPUT} int d = isdigit(c); CHECK(d == 0 || d == 1);"),
    "sum": (10, f"{INPUT} CHECK(isdigit(c) + isalpha(c) <= 1);"),
    "negative_char": (10, "signed char c = (signed char)__VERIFIER_nondet_int(); CHECK(isalpha(c) || 1);"),
    "too_large": (10, "int c = __VERIFIER_nondet_int(); __CPROVER_assume(c >= 0 && c <= 256); CHECK(tolower(c) || 1);"),
    "end_of_file": (0, "CHECK(!isalpha(-1) && !iscntrl(-1) && tolower(-1) == -1 && toupper(-1) == -1);"),
}
# Only for the tables: they reach from -128 to 255 and cannot be written.
TABLES = {
    "negative_char": (0, "signed char c = (signed char)__VERIFIER_nondet_int(); CHECK(c >= 0 || c == -1 || (!isalpha(c) && tolower(c) == c + 256));"),
    "end_of_file": (0, "CHECK(!isalpha(-1) && !iscntrl(-1) && tolower(-1) == -1 && toupper(-1) == -1);"),
    "too_small": (10, "int c = __VERIFIER_nondet_int(); __CPROVER_assume(c >= -129 && c <= 255); CHECK(isalpha(c) || 1);"),
    "too_large": (10, "int c = __VERIFIER_nondet_int(); __CPROVER_assume(c >= -128 && c <= 256); CHECK(isalpha(c) || 1);"),
    "written": (10, "((unsigned short *)*__ctype_b_loc())['a'] = 0;"),
    "redirected": (10, "static const unsigned short own[1]; *__ctype_b_loc() = own;"),
}


def direct(names):
    cases = {**SHARED, **DIRECT}
    source = "".join(f"void {name}(void) {{ {cases[name][1]} }}\n" for name in names)
    expect_all(DECLARE + MACRO + source, {name: cases[name][0] for name in names}, "--unwind", "5")


def table(target, name, code, body):
    with tempfile.TemporaryDirectory() as tmp:
        rc, out = cross_target.verify(f"{ASSERT}{GLIBC}{MACRO}void check(void) {{ {body} }}", target, tmp)
        assert rc == code, (target, name, code, rc, out[-1500:])


functions, tables = [*SHARED, *DIRECT], [(name, *case) for name, case in [*SHARED.items(), *TABLES.items()]]
jobs = [lambda part=functions[at::4]: direct(part) for at in range(4)]
# The tables do not depend on the architecture, so every target gets its share of the cases.
targets = cross_target.LINUX_TARGETS
jobs += [lambda item=item, target=targets[at // 2 % 2]: table(target, *item) for at, item in enumerate(tables)]
parallel(jobs)
print(f"Character classification passed direct={len(functions)} tables={len(tables)}")
