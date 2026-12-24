"""Constant tables read at symbolic indices, and reads that skip over unrelated earlier writes."""
import random
import re

from tmc_run import expect, expect_all, parallel, run


def aes_sbox():
    def multiply(a, b):
        out = 0
        while b:
            out ^= a if b & 1 else 0
            a = (a << 1 ^ 0x11b) if a & 128 else a << 1
            b >>= 1
        return out
    box = []
    for x in range(256):
        inverse = next((y for y in range(256) if multiply(x, y) == 1), 0)
        rotated = inverse
        for shift in range(1, 5):
            rotated ^= (inverse << shift | inverse >> (8 - shift)) & 255
        box.append(rotated ^ 0x63)
    return box


def table(name, values, kind="unsigned char", qualifier="static const"):
    return f"{qualifier} {kind} {name}[{len(values)}] = {{{', '.join(map(str, values))}}};\n"


SBOX = aes_sbox()
INVERSE = [SBOX.index(x) for x in range(256)]
assert SBOX[:4] == [99, 124, 119, 123]


def sbox_source():
    changed = list(INVERSE)
    changed[41] ^= 1
    source = table("sbox", SBOX) + table("inverse", INVERSE) + table("changed", changed)
    source += table("wide", [x * 0x01010101 for x in SBOX], "unsigned") + table("plain", INVERSE, qualifier="static")
    source += """
#define X unsigned char x = __VERIFIER_nondet_uchar()
void roundtrip(void) { X; CHECK(inverse[sbox[x]] == x); }
void roundtrip_back(void) { X; CHECK(sbox[inverse[x]] == x); }
void altered(void) { X; CHECK(changed[sbox[x]] == x); }
void words(void) { X; CHECK((unsigned char)(wide[x] >> 16) == sbox[x]); }
void words_wrong(void) { X; CHECK((wide[x] >> 16) == sbox[x]); }
void split_word(void) { X; unsigned w; __CPROVER_assume(x < 253); memcpy(&w, sbox + x, 4); CHECK((unsigned char)w == sbox[x] && w >> 24 == sbox[x + 3]); }
void split_word_wrong(void) { X; unsigned w; __CPROVER_assume(x < 253); memcpy(&w, sbox + x, 4); CHECK(w >> 24 == sbox[x + 2]); }
void past_end(void) { X; CHECK(inverse[x + 1u] == inverse[x + 1u]); }
void past_word(void) { X; unsigned w; memcpy(&w, sbox + x, 4); CHECK(w == w); }
void written(void) { X; X1; plain[x] = 7; CHECK(plain[y] == inverse[y] || y == x); }
void written_wrong(void) { X; X1; plain[x] = 7; CHECK(plain[y] == inverse[y]); }
void const_written(void) { X; *(unsigned char *)&sbox[x] = 1; }
""".replace("X1", "unsigned char y = __VERIFIER_nondet_uchar()")
    return source, {"roundtrip": 0, "roundtrip_back": 0, "altered": 10, "words": 0, "words_wrong": 10, "split_word": 0,
                    "split_word_wrong": 10, "past_end": 10, "past_word": 10, "written": 0, "written_wrong": 10,
                    "const_written": 10}


def random_tables(rng):
    """A table never holds a value exactly when asserting its absence passes."""
    source, wanted = "", {}
    for i in range(24):
        kind, low, high = rng.choice([("unsigned char", 0, 255), ("short", -32768, 32767), ("int", -2**31 + 1, 2**31 - 1),
                                      ("unsigned long", 0, 2**63 - 1)])
        size = rng.choice([1, 2, 3, 5, 17, 64, 100, 255])
        values = [rng.choice([low, high, rng.randint(low, high), rng.randint(0, 9)]) for _ in range(size)]
        present = rng.random() < 0.5
        value = rng.choice(values) if present else next(v for v in iter(lambda: rng.randint(0, high), None) if v not in values)
        source += table(f"t{i}", values, kind)
        source += f"void r{i}(void) {{ unsigned x = __VERIFIER_nondet_uint(); __CPROVER_assume(x < {size}); CHECK(t{i}[x] != {value}); }}\n"
        wanted[f"r{i}"] = 10 if present else 0
    return source, wanted


def chain_source():
    """Every lookup result selects the next element, as in the rounds of a block cipher."""
    changed = list(INVERSE)
    changed[41] ^= 1
    source = table("sbox", SBOX) + table("inverse", INVERSE) + table("changed", changed) + table("loose", SBOX, qualifier="")
    source += """
#define STAGES(T) unsigned char x = __VERIFIER_nondet_uchar(), y = __VERIFIER_nondet_uchar(); \\
    for (int i = 0; i < N; i++) { unsigned char t = T[x] ^ y; y = x; x = t; }
void chain(void) { STAGES(sbox) CHECK(sbox[x] < 256); }
void chain_wrong(void) { STAGES(sbox) CHECK(sbox[x] != 7); }
void chain_past_end(void) { STAGES(sbox) CHECK(sbox[x + y] < 256); }
void chain_loose(void) { STAGES(loose) CHECK(x < 256); }
#define THERE_AND_BACK(T) unsigned char x = __VERIFIER_nondet_uchar(), old = x; \\
    for (int i = 0; i < 6; i++) x = sbox[x]; \\
    for (int i = 0; i < 6; i++) x = (i == 3 ? T : inverse)[x]; CHECK(x == old);
void there_and_back(void) { THERE_AND_BACK(inverse) }
void there_and_back_wrong(void) { THERE_AND_BACK(changed) }
static unsigned char twice(unsigned char x) { return x << 1 ^ (x >> 7 & 1) * 0x1b; }
static void encrypt(unsigned char *s) {
    for (int r = 1; r <= 10; r++) {
        unsigned char t[16];
        for (int i = 0; i < 16; i++) t[i] = sbox[s[i * 5 % 16]];
        for (int c = 0; c < 16 && r < 10; c += 4) {
            unsigned char *p = t + c, a = p[0], e = p[0] ^ p[1] ^ p[2] ^ p[3];
            p[0] ^= e ^ twice(p[0] ^ p[1]); p[1] ^= e ^ twice(p[1] ^ p[2]);
            p[2] ^= e ^ twice(p[2] ^ p[3]); p[3] ^= e ^ twice(p[3] ^ a);
        }
        for (int i = 0; i < 16; i++) s[i] = t[i] ^ (unsigned char)(r * 17 + i);
    }
}
#define BLOCK unsigned char s[16], old[16]; for (int i = 0; i < 16; i++) old[i] = s[i] = __VERIFIER_nondet_uchar();
void cipher(void) { BLOCK encrypt(s); CHECK(sbox[s[0]] < 256); }
void cipher_past_end(void) { BLOCK encrypt(s); CHECK(sbox[s[0] + s[1]] < 256); }
#define BYTES(T) BLOCK for (int i = 0; i < 16; i++) s[i] = sbox[s[i]]; \\
    for (int i = 0; i < 16; i++) s[i] = T[s[i]]; for (int i = 0; i < 16; i++) CHECK(s[i] == old[i]);
void bytes(void) { BYTES(inverse) }
void bytes_wrong(void) { BYTES(changed) }
"""
    return source


def random_programs(rng):
    """Random computations on table lookups, checked against every value of their input."""
    small, big = [rng.randrange(256) for _ in range(256)], [rng.randrange(65536) for _ in range(300)]
    signs = [rng.randint(-128, 127) for _ in range(64)]
    source = table("small", small) + table("big", big, "unsigned short") + table("signs", signs, "signed char")
    source += "static unsigned char ram[256]; static unsigned char pick(unsigned v) { return v > 1000 ? small[v & 255] : v % 7; }\n"
    wanted = {}
    mask = 0xffffffff
    steps = [
        ("v = small[v & 255];", lambda v, x: small[v & 255]),
        ("v = big[v % 300];", lambda v, x: big[v % 300]),
        ("v = signs[v & 63];", lambda v, x: signs[v & 63] & mask),
        ("v = v * 3 + x;", lambda v, x: v * 3 + x & mask),
        ("v ^= x << 3;", lambda v, x: v ^ x << 3),
        ("v = v % 7 + small[x];", lambda v, x: v % 7 + small[x]),
        ("if (small[v & 255] & 1) v += 5; else v = big[x];", lambda v, x: v + 5 & mask if small[v & 255] & 1 else big[x]),
        ("if (signs[v & 63] < 0) v = small[x];", lambda v, x: small[x] if signs[v & 63] < 0 else v),
        ("v = pick(v);", lambda v, x: small[v & 255] if v > 1000 else v % 7),
        ("ram[7] = small[v & 255]; { unsigned char c[256]; memcpy(c, ram, 256); v += c[7]; }", lambda v, x: v + small[v & 255] & mask),
    ]
    for i in range(16):
        chosen = [steps[0]] + [rng.choice(steps) for _ in range(rng.randint(2, 6))]
        rng.shuffle(chosen)
        results = set()
        for x in range(256):
            v = x
            for _, apply in chosen:
                v = apply(v, x)
            results.add(v)
        body = " ".join(text for text, _ in chosen)
        absent = next(v for v in iter(lambda: rng.choice(sorted(results)) ^ 1 << rng.randrange(16), None) if v not in results)
        for name, value, code in ((f"p{i}", absent, 0), (f"p{i}_wrong", rng.choice(sorted(results)), 10)):
            source += f"void {name}(void) {{ unsigned x = __VERIFIER_nondet_uchar(), v = x; {body} CHECK(v != {value}u); }}\n"
            wanted[name] = code
    return source, wanted


FORWARDING = """
struct head { unsigned len, cap; unsigned char flags; char data[8]; };
#define MAKE struct head *h = malloc(sizeof *h); if (!h) return; \\
    unsigned n = __VERIFIER_nondet_uint(); __CPROVER_assume(n < 8); memset(h, 0, sizeof *h)
void header(void) { MAKE; h->len = 5; h->cap = 8; h->flags = 1; h->data[5] = 0; CHECK(h->len == 5 && h->cap == 8 && h->flags == 1); }
void header_wrong(void) { MAKE; h->len = 5; h->cap = 8; h->flags = 1; h->data[5] = 0; CHECK(h->len == 6); }
void overwritten(void) { MAKE; h->len = 5; h->cap = 8; h->len = 6; CHECK(h->len == 6); }
void overwritten_wrong(void) { MAKE; h->len = 5; h->cap = 8; h->len = 6; CHECK(h->len == 5); }
void partial(void) { MAKE; h->len = 0x01020304; h->cap = 8; *((unsigned char *)&h->len + 1) = 9; CHECK(h->len == 0x01020904); }
void partial_wrong(void) { MAKE; h->len = 0x01020304; h->cap = 8; *((unsigned char *)&h->len + 1) = 9; CHECK(h->len == 0x01020304); }
void straddling_wrong(void) { MAKE; h->len = 1; h->cap = 2; unsigned v = 0; memcpy((char *)h + 2, &v, 4); CHECK(h->cap == 2); }
void symbolic(void) { MAKE; h->len = 5; h->flags = 3; h->data[n] = 9; CHECK(h->len == 5 && h->flags == 3 && h->data[n] == 9); }
void symbolic_wrong(void) { MAKE; h->data[2] = 5; h->data[3] = 6; h->data[n] = 9; CHECK(h->data[2] == 5); }
void symbolic_header_wrong(void) { MAKE; h->len = 5; h->cap = 8; ((unsigned char *)h)[n] = 9; CHECK(h->cap == 8); }
void copied(void) { MAKE; h->len = 5; h->cap = 8; memcpy(h->data, "abcdefg", 8); CHECK(h->len == 5 && h->data[6] == 'g'); }
void copied_wrong(void) { MAKE; h->len = 5; h->cap = 8; unsigned v[2] = {7, 8}; memcpy(h, v, n); CHECK(h->len == 5); }
void moved_wrong(void) { MAKE; h->len = 5; h->cap = 8; memmove(&h->len, &h->cap, 4); CHECK(h->len == 5); }
void joined(void) { MAKE; if (n > 3) h->len = 1; else h->len = 2; h->cap = 8; CHECK(h->len == (n > 3 ? 1 : 2)); }
void joined_wrong(void) { MAKE; h->len = 1; if (n > 3) h->len = 2; h->cap = 8; CHECK(h->len == 1); }
void joined_side_wrong(void) { MAKE; h->len = 1; h->cap = 8; if (n > 3) h->data[0] = 1; else h->cap = 9; CHECK(h->cap == 8); }
void grown(void) { MAKE; h->len = 5; h->cap = 8; struct head *g = realloc(h, 64); if (!g) return; CHECK(g->len == 5 && g->cap == 8); }
void grown_wrong(void) { MAKE; h->len = 5; h->cap = 8; struct head *g = realloc(h, 64); if (!g) return; g->cap = 9; CHECK(g->cap == 8); }
void shrunk(void) { MAKE; h->len = 5; h->cap = 8; unsigned *g = realloc(h, 4); if (!g) return; CHECK(*g == 5); }
void shrunk_wrong(void) { MAKE; h->len = 5; h->cap = 8; unsigned *g = realloc(h, 4); if (!g) return; CHECK(g[1] == 8); }
void released_wrong(void) { MAKE; h->len = 5; h->cap = 8; free(h); CHECK(h->len == 5); }
void many(void) { MAKE; h->len = 5; for (int i = 0; i < 8; i++) h->data[i] = i; h->flags = 1; h->cap = 3; CHECK(h->len == 5 && h->data[0] == 0 && h->data[7] == 7); }
void many_wrong(void) { MAKE; h->len = 5; for (int i = 0; i < 8; i++) h->data[i] = i; h->flags = 1; h->cap = 3; CHECK(h->data[0] == 1); }
"""


def random_writes(rng):
    """Replay concrete writes of mixed widths, with one symbolic byte, against a byte array kept here."""
    source, wanted = "", {}
    kinds = {1: "unsigned char", 2: "unsigned short", 4: "unsigned", 8: "unsigned long"}
    for i in range(24):
        memory = [0] * 16
        body = ""
        for _ in range(rng.randint(3, 14)):
            width = rng.choice([1, 2, 4, 8])
            at = rng.randrange(0, 17 - width)
            value = rng.getrandbits(8 * width)
            if rng.random() < 0.15:
                # Both outcomes of a symbolic branch write the same bytes in different ways.
                body += f"if (s & 1) {{ {kinds[width]} v = {value}u; memcpy(b + {at}, &v, {width}); }} else "
            body += f"{{ {kinds[width]} v = {value}u; __builtin_memcpy(b + {at}, &v, {width}); }}\n"
            memory[at:at + width] = value.to_bytes(width, "little")
        width = rng.choice([1, 2, 4, 8])
        at = rng.randrange(0, 17 - width)
        value = int.from_bytes(bytes(memory[at:at + width]), "little")
        for name, claim in ((f"w{i}", value), (f"w{i}_wrong", value ^ 1 << rng.randrange(8 * width))):
            source += (f"void {name}(void) {{ unsigned char s = __VERIFIER_nondet_uchar(), *b = calloc(16, 1); if (!b) return;\n"
                       f"{body}{kinds[width]} r; __builtin_memcpy(&r, b + {at}, {width}); CHECK(r == {claim}u); }}\n")
            wanted[name] = 10 if name.endswith("wrong") else 0
    return source, wanted


HARD = """
void factor(void) {
    unsigned long a = __VERIFIER_nondet_uint(), b = __VERIFIER_nondet_uint();
    __CPROVER_assume(a > 1 && b > 1 && a <= b);
    CHECK(a * b != 4611686018427387847ul); // The largest prime below 2^62.
}
void divisor(void) { unsigned a = __VERIFIER_nondet_uint(); CHECK(a * a != 49u); }
"""

ORDER = """
void order(void) {
    unsigned a = __VERIFIER_nondet_uint(), b = __VERIFIER_nondet_uint(); __CPROVER_assume(a < b); CHECK(a + 1 <= b);
}
"""


# These multiplications defeat the incremental solver and need the bit-vector tactics.
NONLINEAR = """
void guarded_quotient(void) { unsigned x = __VERIFIER_nondet_uint(), y = __VERIFIER_nondet_uint(); CHECK(y == 0u || x / y <= x); }
void guarded_quotient_wrong(void) { unsigned x = __VERIFIER_nondet_uint(), y = __VERIFIER_nondet_uint(); CHECK(y == 0u || x / y < x); }
void looped_quotient(void) {
    unsigned x = __VERIFIER_nondet_uint(), y = __VERIFIER_nondet_uint();
    for (int i = 0; i < 2; i++) CHECK(y == 0u || x / y <= x);
}
"""


# A single query, which the integer relaxation is tried on first but cannot decide.
LINEAR = """
void balance(void) {
    unsigned x = __VERIFIER_nondet_uint(), y = __VERIFIER_nondet_uint(), z = __VERIFIER_nondet_uint(), n = __VERIFIER_nondet_uint();
    CHECK(!(x <= n && (y < z ? z - y <= x : y - z <= n - x) && (x & 1) && x * 3 + y * 5 == 1000003u && z * 7 == 700007u && y > z && (y ^ z) != 5));
}
"""


def check_linear_budget():
    """What the integer relaxation consumes is no longer available to the other solvers of the same query."""
    free = expect(LINEAR, "balance", 10, env={"TMC_QUERY_RLIMIT": "0"})
    units = free.stat("linearUnits")
    assert free.stat("queries") == free.stat("linearAttempts") == 1 and free.stat("linear") == 0 and units > 0, free
    # One unit remains after the relaxation, which decides nothing whatever the version of Z3.
    limited = expect(LINEAR, "balance", 124, env={"TMC_QUERY_RLIMIT": str(units + 1)}, contains="query budget")
    assert limited.stat("linearAttempts") == 1 and limited.stat("linearUnits") <= units + 1, limited


def check_query_budget():
    small = {"TMC_QUERY_RLIMIT": "200000"}
    limited = expect(HARD, "factor", 124, env=small, contains="query budget; raise TMC_QUERY_RLIMIT")
    assert limited.stat("maxQueryMs") < 20000 and "maxQueryAt=" in limited.err, limited
    # A budget may only turn a verdict into UNKNOWN, never into a proof.
    for units in ("1", "100", "10000", "0"):
        assert run(HARD, ["divisor"], env={"TMC_QUERY_RLIMIT": units}).code in ((10,) if units == "0" else (10, 124))
    # The very first check of a query already obeys the budget, although the incremental solver has a limit of its own.
    for source, entry, code in ((HARD, "divisor", 10), (ORDER, "order", 0)):
        expect(source, entry, code)
        first = expect(source, entry, 124, env={"TMC_QUERY_RLIMIT": "50"}, contains="query budget; raise TMC_QUERY_RLIMIT")
        assert first.stat("queries") <= 2, first
    timed = expect(HARD, "factor", 124, "--indep-timeout-ms", "1000", env={"TMC_QUERY_RLIMIT": "0"}, contains="timeout")
    assert timed.stat("maxQueryMs") < 10000, timed


source, wanted = sbox_source()
tables, table_verdicts = random_tables(random.Random(20261223))
writes, write_verdicts = random_writes(random.Random(20261224))
programs, program_verdicts = random_programs(random.Random(20261225))
chains = chain_source()
written = {"written": wanted.pop("written")}  # Slow on its own; the other entries must not wait for it.
forwarding = {name: 10 if name.endswith("_wrong") else 0
              for name in re.findall(r"^void (\w+)\(", FORWARDING, re.M)}
results = parallel([lambda: expect_all(source, wanted), lambda: expect_all(tables, table_verdicts),
                    lambda: expect_all(FORWARDING, forwarding, "--unwind", "9"), lambda: expect_all(writes, write_verdicts),
                    lambda: expect(source, "roundtrip", 0), lambda: expect(FORWARDING, "header", 0), check_query_budget, check_linear_budget,
                    lambda: expect_all(NONLINEAR, {"guarded_quotient": 0, "guarded_quotient_wrong": 10,
                                                   "looped_quotient": 0}, timeout=60),
                    lambda: expect_all(source, written, timeout=300),
                    lambda: expect_all(programs, program_verdicts, timeout=300),
                    lambda: expect_all(chains, {"there_and_back": 0, "there_and_back_wrong": 10, "cipher": 0,
                                                "cipher_past_end": 10, "bytes": 0, "bytes_wrong": 10},
                                       "-DN=1", "--unwind", "17"),
                    lambda: expect_all(chains, {"chain_wrong": 10, "chain_past_end": 10}, "-DN=48", "--unwind", "49")])
# The table lookup must not reach the solver as one store per element: that took seconds for a single query.
assert results[4].stat("maxQueryMs") < 2000, results[4]
# Every further stage costs the same: bounds are settled without looking into the table, whose definition is shared.
stages = {n: expect(chains, "chain", 0, f"-DN={n}", "--unwind", "49") for n in (16, 32, 48)}
loose = expect(chains, "chain_loose", 0, "-DN=48", "--unwind", "49")
for n, result in stages.items():
    assert result.stat("tables") == n + 1, (n, result)
growth = [stages[b].stat("resources") - stages[a].stat("resources") for a, b in ((16, 32), (32, 48))]
assert growth[1] < 2 * growth[0] + 100000, (growth, stages)
# Concrete fields written next to each other are read back without the solver.
assert results[5].stat("forwarded") >= 3, results[5]
print(f"Constant table and forwarding checks passed {len(wanted) + len(table_verdicts) + len(forwarding) + len(write_verdicts) + len(program_verdicts) + 13}")
