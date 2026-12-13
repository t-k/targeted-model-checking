"""Compare small fixed-seed C programs against standalone CBMC."""
from pathlib import Path
import random
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
rng = random.Random(742)
terms = ["x", "y", "0u", "1u", "16u", "2147483648u", "4294967295u"]
comparisons = ["<", ">", "==", "!=", "<=", ">="]


def compare():
    return rng.choice(comparisons) + rng.choice(terms)


cases = []
for op in ["+", "-", "*", "&", "|", "^", "<<", ">>", "/", "%"]:
    for rhs in ["y", "1u", "32u", "4294967295u"]:
        expr = f"x {op} {rhs}"
        cases.append(f"unsigned v={expr};" + '__CPROVER_assert(v' + compare() + ',"v");')
for _ in range(20):
    cases.append(f"if(x{compare()}){{y+=x;}}else{{y=x&3u;}}" +
                 '__CPROVER_assert(y' + compare() + ',"branch");')
for n in [0, 1, 3, 7, 8, 9]:
    for op in ["+=", "-="]:
        cases.append(f"unsigned s=x;for(unsigned i=0;i<{n}u;i++){{s{op}y;}}" +
                     f'__CPROVER_assert(s==x{op[0]}{n}u*y,"loop");')

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/"compare.c"
    counts = {0: 0, 10: 0}
    for body in cases:
        path.write_text("void f(unsigned x,unsigned y){" + body + "}")
        result = subprocess.run([root/"build/tmc", "--engine", "native", path, "f"],
                                cwd=tmp, capture_output=True, timeout=60)
        ref = subprocess.run(["cbmc", path, "--function", "f", "--unwind", "8",
                              "--unwinding-assertions", "--slice-formula"],
                             cwd=tmp, capture_output=True, timeout=60)
        assert ref.returncode in counts and result.returncode == ref.returncode, (body, result, ref)
        counts[ref.returncode] += 1
print(f"Native/CBMC agreement: {counts}")
