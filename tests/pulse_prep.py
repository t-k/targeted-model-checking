"""Check preparation publication, corruption, and dependency changes in an isolated test toolchain."""
import os
from pathlib import Path
import shutil
from subprocess import run
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
with TemporaryDirectory() as directory:
    work = Path(directory)
    binary = work/"bin"
    binary.mkdir()
    shutil.copy2(root/"build/tmc",binary)
    for name in ("tmc-prove","tmc-ir"):
        (binary/name).symlink_to(root/"build"/name)
    pal = work/"pal-root"
    shutil.copytree(Path(os.environ.get("PAL_ROOT",Path.home()/".local/share/toolchains/pal"))/"pulse",pal/"pulse")
    (pal/"test").symlink_to(Path(os.environ.get("PAL_ROOT",Path.home()/".local/share/toolchains/pal"))/"test")
    stub = binary/"fstar.exe"
    stub.write_text("""#!/bin/sh
set -eu
if [ "$1" = --version ]; then echo "$TEST_VERSION"; exit 0; fi
prev=
for arg do
  if [ "$prev" = --cache_dir ]; then cache=$arg; fi
  if [ "$prev" = --include ]; then echo "$arg" >>"$LOG_DIR/includes"; fi
  prev=$arg
done
case "$prev" in
  *Func_*) exit 0;;
esac
test "$TEST_VERSION" != fail
echo "$TEST_VERSION" >"$cache/$(basename "$prev").checked"
echo checked >>"$CALLS"
""")
    stub.chmod(0o700)
    calls = work/"calls"
    env = dict(os.environ,PATH=f"{binary}:{os.environ['PATH']}",PAL_ROOT=str(pal),
               LOG_DIR=str(work),CALLS=str(calls),TEST_VERSION="one",TMC_CLANG="external")
    recipe = binary/"tmc-prepare-pal"
    shutil.copy2(root/"tools/prepare_pal.py",recipe)
    prep = [sys.executable,recipe,binary]
    command = [binary/"tmc","--engine","independent","--pal",root/"examples/scale.c",
               "--stats",root/"examples/caller.c","correct"]

    def active(expected):
        with TemporaryDirectory(dir=work) as tmp:
            (work/"includes").write_text("")
            p = run(command,env=env,cwd=tmp,capture_output=True,text=True,timeout=20)
            assert ("pal-checked/" in (work/"includes").read_text())==expected,p
            assert p.returncode==0 and ("pal dependencies=checked" in p.stderr)==expected,p

    active(False)
    run(prep,env=env,cwd=work,check=True)
    active(True)
    count = len(calls.read_text().splitlines())
    assert count>0
    run(prep,env=env,cwd=work,check=True)
    assert len(calls.read_text().splitlines())==count
    env["TEST_VERSION"]="fail"
    active(False)
    assert run(prep,env=env,cwd=work,capture_output=True).returncode!=0
    env["TEST_VERSION"]="one"
    active(True)
    extra = pal/"pulse/Changed.fst"
    extra.write_text("module Changed")
    active(False)
    extra.unlink()
    old = next((binary/"pal-checked").iterdir())
    recipe.write_text(recipe.read_text()+"\n# Modify preparation settings\n")
    active(False)
    run(prep,env=env,cwd=work,check=True)
    new, = set((binary/"pal-checked").iterdir())-{old}
    active(True)
    shutil.copytree(old,new,dirs_exist_ok=True)
    active(False)
    run(prep,env=env,cwd=work,check=True)
    active(True)
    target = next(new.glob("*.checked"))
    target.write_text("broken")
    active(False)
    run(prep,env=env,cwd=work,check=True)
    active(True)
print("Pulse dependency cache publication, damage and invalidation passed")
