"""Deterministic differential fuzzer: exhaustive ground-truth evaluation vs tmc."""
import concurrent.futures
import os
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TMC = Path(os.environ.get("TMC_IR_TEST", ROOT / "build/tmc")).resolve()
COUNT = int(os.environ.get("TMC_DIFF_FUZZ_COUNT", "60"))
SEED = int(os.environ.get("TMC_DIFF_FUZZ_SEED", "20261222"))


def u32(v):
    return v & 0xFFFFFFFF


def gen_native_program(rng):
    """Generate an unsigned-int program (4-bit inputs x, y) with exact Python ground truth."""
    k1 = rng.randint(1, 7)
    k2 = rng.randint(0, 5)
    lim = rng.randint(1, 5)
    mode = rng.choice(("add", "xor", "branch", "loop"))
    thresh = rng.randint(0, 20)

    def eval_py(x, y):
        if mode == "add":
            r = u32(x * k1 + y + k2)
        elif mode == "xor":
            r = u32((x ^ (y + k1)) + k2)
        elif mode == "branch":
            r = u32(x + k1) if (x & 1) else u32(y + k2)
        else:
            s = k2
            n = x & 3
            for i in range(n):
                s = u32(s + (y & 3) + (1 if i < lim else 0))
            r = s
        return r <= thresh

    truth = all(eval_py(x, y) for x in range(16) for y in range(16))

    if mode == "add":
        body = f"unsigned r = x * {k1}u + y + {k2}u;"
    elif mode == "xor":
        body = f"unsigned r = (x ^ (y + {k1}u)) + {k2}u;"
    elif mode == "branch":
        body = f"unsigned r = 0u; if (x & 1u) {{ r = x + {k1}u; }} else {{ r = y + {k2}u; }}"
    else:
        body = (
            f"unsigned s = {k2}u; unsigned n = x & 3u;\n"
            f"    for (unsigned i = 0u; i < n; ++i) {{ s += (y & 3u); if (i < {lim}u) {{ s += 1u; }} }}\n"
            f"    unsigned r = s;"
        )

    src = (
        "void check(unsigned x, unsigned y) {\n"
        "    __CPROVER_assume(x < 16u && y < 16u);\n"
        f"    {body}\n"
        f"    __CPROVER_assert(r <= {thresh}u, \"diff\");\n"
        "}\n"
    )
    return src, truth, "native"


def gen_ir_program(rng):
    """Generate a pointer/array/struct program (4-bit input x) with exact Python ground truth."""
    a0, a1, a2, a3 = [rng.randint(0, 10) for _ in range(4)]
    delta = rng.randint(1, 5)
    target = rng.randint(0, 18)
    kind = rng.choice(("array", "struct", "ptr_write"))

    def eval_py(x):
        arr = [a0, a1, a2, a3]
        idx = x & 3
        if kind == "array":
            arr[idx] = arr[idx] + delta
            return arr[idx] <= target
        if kind == "struct":
            s_a = arr[idx]
            s_b = arr[(idx + 1) & 3]
            if x & 4:
                s_a += delta
            else:
                s_b += delta
            return (s_a + s_b) <= target
        # ptr_write
        arr[idx] = delta if (x & 4) else (arr[idx] + 1)
        return arr[0] + arr[idx] <= target

    truth = all(eval_py(x) for x in range(16))

    if kind == "array":
        src = (
            "void check(unsigned x) {\n"
            "    __CPROVER_assume(x < 16u);\n"
            f"    int a[4] = {{{a0}, {a1}, {a2}, {a3}}};\n"
            "    unsigned idx = x & 3u;\n"
            f"    a[idx] += {delta};\n"
            f"    __CPROVER_assert(a[idx] <= {target}, \"arr\");\n"
            "}\n"
        )
    elif kind == "struct":
        src = (
            "struct Pair { int a; int b; };\n"
            "void check(unsigned x) {\n"
            "    __CPROVER_assume(x < 16u);\n"
            f"    int arr[4] = {{{a0}, {a1}, {a2}, {a3}}};\n"
            "    unsigned idx = x & 3u;\n"
            "    struct Pair s = { arr[idx], arr[(idx + 1u) & 3u] };\n"
            f"    if (x & 4u) s.a += {delta}; else s.b += {delta};\n"
            f"    __CPROVER_assert(s.a + s.b <= {target}, \"st\");\n"
            "}\n"
        )
    else:
        src = (
            "void check(unsigned x) {\n"
            "    __CPROVER_assume(x < 16u);\n"
            f"    int a[4] = {{{a0}, {a1}, {a2}, {a3}}};\n"
            "    unsigned idx = x & 3u;\n"
            "    int *p = &a[idx];\n"
            f"    *p = (x & 4u) ? {delta} : (*p + 1);\n"
            f"    __CPROVER_assert(a[0] + a[idx] <= {target}, \"pw\");\n"
            "}\n"
        )
    return src, truth, "independent"


def run_one(item):
    idx, src, truth, engine = item
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / f"fuzz_{idx}.c"
        path.write_text(src)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([TMC, "--engine", engine, "--unwind", "8", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=20)
        expected = 0 if truth else 10
        if p.returncode == 124:
            return ("unknown", idx, expected, p.returncode, src, p.stdout + p.stderr)
        if p.returncode != expected:
            return ("mismatch", idx, expected, p.returncode, src, p.stdout + p.stderr)
        return ("ok", idx, expected, p.returncode, "", "")


def main():
    rng = random.Random(SEED)
    cases = []
    for i in range(COUNT):
        src, truth, engine = gen_native_program(rng) if i % 2 == 0 else gen_ir_program(rng)
        cases.append((i, src, truth, engine))

    unknowns = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 4)) as ex:
        for status, idx, expected, got, src, out in ex.map(run_one, cases):
            if status == "mismatch":
                raise AssertionError(
                    f"diff_fuzz case {idx} mismatch: expected={expected} got={got}\n{src}\n{out}"
                )
            if status == "unknown":
                unknowns += 1
    assert unknowns <= COUNT // 4, f"too many unknowns: {unknowns}/{COUNT}"
    print(f"Differential fuzz passed: {COUNT} programs (0 mismatches, {unknowns} unknown)")


if __name__ == "__main__":
    main()
