"""Check private library contents, relocated execution, and cache isolation."""
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

root=Path(__file__).resolve().parents[1]
directory=Path(sys.argv[1]).resolve()
expected=sys.argv[2]
helper=directory/"tmc-clang"
if sys.platform=="darwin":
    libs=subprocess.check_output(["otool","-L",helper],text=True)
    packaged="@rpath/libtmc-llvm.dylib" in libs
    assert packaged==(expected=="local"),libs
else:
    assert expected=="shared"
    packaged=False

with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    for name in ("tmc","tmc-clang"):
        shutil.copy2(directory/name,work/name)
    if packaged:
        assert "libLLVM" not in libs and "libclang-cpp" not in libs,libs
        metadata=subprocess.check_output(["otool","-l",helper],text=True)
        paths=[line.split("@loader_path/")[1].split()[0] for line in metadata.splitlines()
               if "path @loader_path/llvm-" in line]
        assert len(paths)==1,paths
        folder=paths[0]
        lib=directory/folder/"libtmc-llvm.dylib"
        assert folder=="llvm-"+hashlib.sha256(lib.read_bytes()).hexdigest(),folder
        shutil.copytree(lib.parent,work/folder)
    args=[work/"tmc","--engine","llvm","--stats",root/"examples/memory.c","valid"]
    def run(marker):
        p=subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=15)
        assert p.returncode==0 and marker+" valid" in p.stdout and "clang batch" in p.stderr,p
    run("PASS")
    run("HIT")
    if len(sys.argv)>3:
        shutil.copy2(Path(sys.argv[3])/"tmc-clang",work/"tmc-clang")
        run("PASS")
        run("HIT")
        shutil.copy2(helper,work/"tmc-clang")
        run("HIT")
print("Toolchain relocation and cache checks passed",expected)


# Test relinking from the same object files without modifying the active build.
if packaged:
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for name in ("src","tools","Makefile"):
            (work/name).symlink_to(root/name)
        output=work/"build"
        output.mkdir()
        for name in ("clang.o","ir.o","clang-link.mode","clang-library.path","tmc-clang"):
            shutil.copy2(directory/name,output/name)
        def link(mode):
            subprocess.run(["make","build/tmc-clang","CLANG_LINK="+mode],cwd=work,check=True,
                           capture_output=True,timeout=60)
        program=output/"tmc-clang"
        link("local")
        restored=output/folder/lib.name
        assert restored.read_bytes()==lib.read_bytes()
        first=program.stat().st_mtime_ns
        link("local")
        assert program.stat().st_mtime_ns==first
        link("shared")
        assert b"libclang-cpp" in subprocess.check_output(["otool","-L",program])
        assert restored.is_file()
        link("local")
        assert program.read_bytes()==helper.read_bytes()
        print("Missing library rebuild, mode switch and unchanged build passed")
