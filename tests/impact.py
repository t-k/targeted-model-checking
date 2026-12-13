"""Verify per-entry reuse and re-checking when dependencies change."""
import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(status=0, bound=8, name="check"):
    p = run([tmc, "--engine", "independent", "--stats", "--timeout-ms", "15000",
             "--unwind", str(bound), "--unit", unit, case, name],
            capture_output=True, text=True, cwd=work, env=dict(os.environ, PATH="/usr/bin:/bin"))
    assert p.returncode == status, (p, unit.read_text(), case.read_text())
    reference = run(["cbmc", case, unit, "--function", name, "--unwind", str(bound),
                     "--unwinding-assertions", "--slice-formula"],
                    cwd=work, capture_output=True, text=True, timeout=30)
    assert reference.returncode == status, (status, reference.stdout[-500:], reference.stderr[-500:])
    return p.stdout + p.stderr


rows = (root/"build/impact.tsv").read_text().splitlines()[1:]
for row in rows:
    call, edit, cache = row.split()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        case, unit = work/"test.c", work/"ops.c"
        unit.write_text("""unsigned v=1;
unsigned inc(unsigned x){return x+v;}
unsigned twice(unsigned x){return 2*x;}
unsigned unrelated(unsigned x){return x+2;}
""")
        expr = {"direct":"inc(n)", "table":"ops[n%2](n)", "indirect":"(n?inc:ops[0])(n)"}[call]
        case.write_text("""unsigned inc(unsigned), twice(unsigned), unrelated(unsigned);
unsigned (*ops[2])(unsigned)={inc,inc};
unsigned noise(void){return 0;}
void other(unsigned n){__CPROVER_assert(unrelated(n)==n+2,"other");}
""" + f'void check(unsigned n){{__CPROVER_assert({expr}==n+1,"value");}}')
        if cache != "absent":
            assert "PASS check" in check()
            assert "HIT check" in check()
            if cache == "corrupt":
                for path in (work/".tmc").iterdir():
                    path.write_text("bad")
        unit.write_text(unit.read_text().replace("x+2", "x+3").replace(
            "x+v", "x-v" if edit=="target" else "x+v").replace(
            "v=1", "v=2" if edit=="initial" else "v=1"))
        if edit == "source":
            case.write_text("\n\n" + case.read_text().replace("return 0", "return 22"))
        result = check(10 if edit in ("initial","target") else 0, 9 if edit=="bound" else 8)
        reuse = cache=="warm" and edit in ("unrelated","source")
        assert ("HIT check" in result) == reuse, (row,result)
        if reuse:
            assert "slice hit" in result and "llvm steps=" not in result, result
        else:
            assert "llvm steps=" in result, result
        assert "FAIL other" in check(10,name="other")
        if call=="table" and reuse:
            case.write_text(case.read_text().replace("{inc,inc}", "{inc,twice}"))
            assert "FAIL check" in check(10)
print(f"IR dependency checks passed ({len(rows)} rows)")
