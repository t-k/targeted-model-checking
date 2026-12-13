"""Compare bit widths, wrap-around, region disjointness, and counterexamples for addition/subtraction."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

root=Path(__file__).resolve().parents[1]
binary=Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()
rows=(root/"build/linear.tsv").read_text().splitlines()[1:]
for row in rows:
    prop,width,result=row.split()
    t={"16":"unsigned short","32":"unsigned","64":"unsigned long long"}[width]
    wide="__int128" if width=="64" else "long long"
    eq="==" if result=="pass" else "!="
    expr={
        "offset": f"(x<=limit && (y<z ? z-y<=x : y-z<=limit-x)) {eq} (x<=limit && s>=0 && s<=limit)",
        "separate": f"(x<y ? z<=y-x : y<x ? limit<=x-y : z==0 || limit==0) {eq} ((W)x+z<=y || (W)y+limit<=x)",
        "wrap": f"((T)(x+y)<x) {eq} ((W)x+y>(T)-1)"
    }[prop]
    source=f"""typedef {t} T;
typedef {wide} W;
void check(T x,T y,T z,T limit){{
    W s=(W)x+y-z;
    __CPROVER_assert({expr},"linear");
}}"""
    with tempfile.TemporaryDirectory() as work:
        p=Path(work)/"case.c"
        p.write_text(source)
        for command in [[binary,"--engine","llvm","--stats",p,"check"],
                        ["cbmc",p,"--function","check","--slice-formula"]]:
            r=subprocess.run(command,cwd=work,text=True,capture_output=True,timeout=60)
            assert r.returncode==(0 if result=="pass" else 10),(row,command,r.stdout[-400:],r.stderr)
            if command[0]==binary:
                tried=int(re.search(r"linearAttempts=(\d+)",r.stderr)[1])
                saved=int(re.search(r"linear=(\d+)",r.stderr)[1])
                assert 0<=tried-saved<=4,(row,r)
                if result=="fail":
                    assert "Trace for check" in r.stdout,(row,r)
                if result=="pass" and (prop,width) in {("offset","32"),("separate","64")}:
                    assert re.search(r"linear=[1-9]",r.stderr),r
print("Linear checks passed",len(rows))
