import pathlib
import subprocess
import tempfile

root = pathlib.Path(__file__).resolve().parents[1]
tmc = root / "build/tmc"
sat = root / "build/tmc-sat"


def run(*args, code=0):
    p = subprocess.run(args, capture_output=True, text=True, cwd=work)
    out = p.stdout + p.stderr
    assert p.returncode == code, (args, p.returncode, out)
    return out


def check(bound="8", code=0, slice_hit=False):
    args = ["case.c", "--function", "check", "--unwind", bound,
            "--unwinding-assertions", "--slice-formula"]
    run("cbmc", *args, code=code)
    direct=run(tmc, "--unwind", bound, "case.c", "check", code=code)
    legacy=run(tmc, "--engine", "cbmc", "--unwind", bound, "case.c", "check", code=code)
    assert ("HIT check" in direct) == (slice_hit or "HIT check" in legacy), (direct,legacy)
    return legacy


source = '''#include "mask.h"
void check(unsigned x){ __CPROVER_assert((x & MASK)==x%2u,"low bit"); }
void other(void){ __CPROVER_assert(0,"other"); }
'''
for row in (root / "build/cases.tsv").read_text().splitlines()[1:]:
    edit, bound, record = row.split()
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        c = work / "case.c"
        h = work / "mask.h"
        c.write_text(source)
        h.write_text("#define MASK 1u\n")
        if record != "cold":
            check()
        if record == "broken":
            for f in (work / ".tmc").rglob("*"):
                if f.is_file():
                    f.write_text("broken")
        if edit == "header":
            h.write_text("#define MASK 2u\n")
        if edit == "unrelated":
            c.write_text(source.replace('0,"other"', '1,"other"'))
        out = check("8" if bound == "same" else "9", 10 if edit == "header" else 0,
                    slice_hit=row.split() == ["unrelated", "same", "warm"])
        assert ("HIT check" in out) == (row.split() == ["same", "same", "warm"]), out
        if edit == "unrelated" and record == "warm":
            assert "UNSAT reuse" in out, out
        if edit == "header":
            assert "Trace for" in out and "HIT" not in check(code=10)
        c.write_text(source)
        h.write_text("#define MASK 1u\n")
        run(tmc, "case.c", "check", "other", code=10)
        c.write_text("void check(){int i=0; while(i<5) i++; __CPROVER_assert(i==5,\"count\");}")
        check("8")
        check("2", 10)
        c.write_text("bad syntax")
        run(tmc, "case.c", "check", code=2)

with tempfile.TemporaryDirectory() as tmp:
    work = pathlib.Path(tmp)
    def solve(body, code):
        (work / "input.cnf").write_text(f"p cnf 2 {len(body)}\n" + "".join(x+" 0\n" for x in body))
        return run(sat, "input.cnf", code=code)
    solve(["1", "-1"], 20)
    assert "UNSAT reuse" in solve(["-1", "2", "1"], 20)
    assert "UNSAT reuse" not in solve(["-1", "2"], 10)
    assert "UNSAT reuse" not in solve(["1 2", "-1"], 10)
print("CBMC differential and SAT reuse checks passed")

with tempfile.TemporaryDirectory() as tmp:
    from concurrent.futures import ThreadPoolExecutor
    from itertools import combinations, product

    work = pathlib.Path(tmp)
    (work / "case.c").write_text(source.replace('#include "mask.h"', '#define MASK 1u'))
    with ThreadPoolExecutor(4) as pool:
        for engine in ("auto", "cbmc"):
            list(pool.map(lambda _: run(tmc, "--engine", engine, "case.c", "check"), range(4)))
    assert "HIT check" in check()
    run(tmc, "case.c", "missing", code=2)
    run(tmc, "--unwind", "0", "case.c", code=2)
    run(tmc, "--full", "case.c", "check")
    assert not list((work / ".tmc").glob("tmp.*"))

    assert "UNSAT reuse" not in solve(["1", "-1"], 20)
    assert "UNSAT reuse" in solve(["1", "-1"], 20)
    universe = [(1,), (-1,), (2,), (-2,), (1, 2), (-1, -2)]
    for n in range(1, len(universe)+1):
        for formula in combinations(universe, n):
            possible = any(all(any(bits[abs(l)-1] == (l > 0) for l in clause)
                               for clause in formula) for bits in product((False, True), repeat=2))
            solve([" ".join(map(str, clause)) for clause in formula], 10 if possible else 20)
print("Parallel publication and 63 CNF truth tables passed")
