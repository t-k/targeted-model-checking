"""Check driver publication conditions using bitcode compiled by real Clang."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
prefix = Path(os.environ.get("PREFIX", "/opt/homebrew"))
llvm = Path(os.environ.get("LLVM_ROOT", prefix / "opt/llvm@22"))

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    program = work / "driver"
    wrapper = work / "wrapper.cpp"
    wrapper.write_text('''#include "ir_driver.hpp"
int main(int argc,char **argv) {
    std::vector<string> entries(argv+2,argv+argc);
    return ir::drive({"main.c","other unit.c"},{"-Iinc","-DNUMBER=4"},entries,argv[1],true,".");
}
''')
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-Wall", "-Wextra",
                    f'-DLLVM_ROOT="{llvm}"', "-I"+str(root/"src"), "-I"+str(prefix/"include"),
                    wrapper, "-L"+str(prefix/"lib"), "-lcrypto", "-lz3", "-o", program], check=True)
    runner = work / "tmc-ir"
    runner.write_text(f"#!{sys.executable}\n" + '''from pathlib import Path
import sys
import shutil
_, bound, stats, entry, *files = sys.argv
assert len(files)==2 and bound in ("8","9") and stats=="1"
for path in files:
    assert Path(path).read_bytes()[:4] in (b"BC\\xc0\\xde", bytes.fromhex("dec0170b"))
if not Path("sample.bc").exists():
    shutil.copyfile(files[0], "sample.bc")
with open("runs","a") as log:
    print(entry, file=log)
if entry=="fail":
    print("FAIL fail\\nTrace for fail")
    sys.exit(10)
if entry=="unknown":
    print("UNKNOWN")
    sys.exit(124)
if entry=="error":
    print("PASS error")
    sys.exit(2)
print(("HIT " if entry=="unproved" else "PASS ") + ("wrong" if entry=="malformed" else entry))
if entry!="bare":
    print(("z" if entry=="invalid" else "a")*(63 if entry=="short" else 64))
''')
    runner.chmod(0o700)
    (work/"inc").mkdir()
    header = work/"inc/value.h"
    unit = work/"other unit.c"
    source = work/"main.c"
    source.write_text('''#include <assert.h>
#include "value.h"
void pass(int x) {
  int values[3]={1,2,3};
  __CPROVER_assume(x>=0);
  __CPROVER_assert(x==VALUE, "x");
  assert(values[x+1] < NUMBER);
}
''')

    env = dict(os.environ, PATH="/usr/bin:/bin")
    def drive(*names, code=0, bound="8"):
        result = subprocess.run([program, bound, *names], cwd=work, env=env, capture_output=True, text=True)
        assert result.returncode == code, result
        assert not list((work/".tmc").glob("tmp.*"))
        return result.stdout

    rows = ["same same pass", "header same pass", "unit same pass", "same changed pass",
            "same same fail", "same same unknown", "same same malformed", "same same error"]
    if len(sys.argv)>1:
        rows += Path(sys.argv[1]).read_text().splitlines()[1:]
    for i, row in enumerate(rows):
        edit, limit, outcome = row.split()
        header.write_text(f"#define VALUE {i+1}\n")
        unit.write_text("int helper(void){return 0;}\n")
        rc = {"pass":0, "unknown":124, "error":2, "fail":10, "malformed":2}[outcome]
        drive(outcome, code=rc)
        before = (work/"runs").read_text().count("\n")
        if edit=="header":
            header.write_text(f"#define VALUE {321+i}\n")
        if edit=="unit":
            unit.write_text("int helper(void){return 1;}\n")
        output = drive(outcome, code=rc, bound="9" if limit=="changed" else "8")
        hit = edit=="same" and limit=="same" and rc==0
        assert ("HIT pass" in output) == hit, (output, row)
        assert (work/"runs").read_text().count("\n") == before + int(not hit)
    for verdict in ("unproved","invalid","short","bare"):
        drive(verdict,code=2)
        drive(verdict,code=2)
    assert "Trace for fail" in drive("fail", "pass", code=10)
    assert "HIT pass" in drive("pass")
    runner.write_text(runner.read_text()+"\n")
    assert "PASS pass" in drive("pass")
    for record in (work/".tmc").iterdir():
        record.write_text("corrupt")
    assert "PASS pass" in drive("pass")
    assert "PASS second" in drive("second")
    assert "UNKNOWN" in drive("fail", "unknown", code=124)
    assert "UNKNOWN" in drive("unknown", "fail", code=124)
    scratch = work / "private scratch"
    scratch.mkdir()
    env.update(TMC_TEMP=str(scratch), TMPDIR=str(scratch))
    assert "HIT pass" in drive("pass")
    assert not list(scratch.iterdir())
    ir = subprocess.check_output([llvm / "bin/llvm-dis", work/"sample.bc", "-o", "-"], text=True)
    for intrinsic in ["llvm.lifetime.start", "llvm.lifetime.end", "llvm.ubsantrap",
                      "llvm.sadd.with.overflow", "__CPROVER_assert", "__CPROVER_assume", "__assert"]:
        assert intrinsic in ir, intrinsic
    source.write_text("invalid C")
    drive("pass", code=2)
    print(f"Clang bitcode and driver result checks passed ({len(rows)} rows)")

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    (work/"bin").mkdir()
    wrapper = work/"parallel.cpp"
    wrapper.write_text('''#include "ir_driver.hpp"
int main() {
    std::vector<fs::path> units;
    for(int i=0;i<6;++i) units.emplace_back(std::to_string(i)+".c");
    return ir::drive(units,{},{"check"},"8",true,".");
}''')
    subprocess.run([os.environ.get("CXX","c++"), "-std=c++17", f'-DLLVM_ROOT="{work}"',
                    "-I"+str(root/"src"), "-I"+str(prefix/"include"), wrapper,
                    "-L"+str(prefix/"lib"), "-lcrypto", "-lz3", "-o", work/"driver"], check=True)
    clang = work/"bin/clang"
    clang.write_text(f"#!{sys.executable}\n"+'''from pathlib import Path
import time,sys
i=int(Path(sys.argv[-1]).stem)
Path(f"start{i}").touch()
if i<4:
    for _ in range(200):
        if all(Path(f"start{j}").exists() for j in range(4)): break
        time.sleep(.01)
    else: sys.exit(2)
    if Path("start4").exists(): sys.exit(2)
if i==1 and Path("fail").exists(): sys.exit(2)
if i==3: time.sleep(.1)
Path(sys.argv[sys.argv.index("-o")+1]).write_bytes(b"BC\\xc0\\xde"+bytes([i]))
Path(f"done{i}").touch()
''')
    clang.chmod(0o700)
    solver=work/"tmc-ir"
    solver.write_text(f"#!{sys.executable}\n"+'''import sys
from pathlib import Path
assert [Path(f).read_bytes()[-1] for f in sys.argv[4:]] == list(range(6))
print("PASS check")
print("c"*64)
''')
    solver.chmod(0o700)
    flag=work/"fail"
    flag.touch()
    p=subprocess.run([work/"driver"],cwd=work,capture_output=True)
    assert p.returncode==2 and (work/"done3").exists() and not (work/"start4").exists(),p
    assert not list((work/".tmc").iterdir())
    for f in work.glob("start*"):
        f.unlink()
    flag.unlink()
    p=subprocess.run([work/"driver"],cwd=work,capture_output=True)
    assert p.returncode==0 and p.stdout==b"PASS check\n",p
print("Parallel translation, ordered linking and failure cleanup passed")
