"""同じ場所と引数で通常のClangと一括起動のビットコードおよび判定を比較する。"""
import os
from pathlib import Path
from subprocess import run, check_output
import tempfile

root = Path(__file__).resolve().parents[1]
bin_dir = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve().parent
clang = Path(os.environ.get("LLVM_ROOT","/opt/homebrew/opt/llvm@22"))/"bin/clang"
sdk = [ "-isysroot",check_output(["/usr/bin/xcrun","--show-sdk-path"],text=True).strip()] if os.uname().sysname=="Darwin" else []
rows = (root/"build/clang.tsv").read_text().splitlines()[1:]
with tempfile.TemporaryDirectory() as temp:
    work=Path(temp)
    inc=work/"user headers"
    inc.mkdir()
    (inc/"num.h").write_text("#define K 17u\n")
    decl=work/"declarations.h"
    decl.write_text("void __CPROVER_assert(_Bool,const char *);")
    base=[clang,"-emit-llvm","-c","-O1","-Xclang","-disable-llvm-passes","-D__CPROVER__=1",
          "-ffp-contract=off","-fno-builtin","-fno-discard-value-names","-gline-tables-only",
          "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero",
          "-fsanitize-trap=all","-include",decl,*sdk]
    for index,row in enumerate(rows):
        units,kind,outcome=row.split()
        count={"one":1,"two":2,"many":6}[units]
        flags={"ordinary":[],"macro":["-DK=17u"],"include":["-I"+str(inc)]}[kind]
        options=base+flags
        head={"ordinary":"#define K 17u\n","macro":"","include":'#include "num.h"\n'}[kind]
        files=[work/f"part {j}.c" for j in range(count)]
        op="!=" if outcome=="fail" else "=="
        body="unsigned unknown(void);void check(void){unknown();}" if outcome=="unknown" else (
            f'void check(unsigned x){{__CPROVER_assert(f(x){op}x+17u,"K");}}')
        files[0].write_text(head+'#include <stdint.h>\nunsigned f(uint32_t x);\n'+body+
                            'void ok(void){__CPROVER_assert(K==17u,"ok");}')
        with files[-1].open("a" if count==1 else "w") as f:
            f.write(('' if count==1 else head)+'unsigned f(unsigned x){return x+K;}')
        for j in range(1,count-1):
            files[j].write_text(head+f'unsigned extra{j}(void){{return K+{j};}}')
        paths=[work/f"{j}.bc" for j in range(count)]
        expected=[]
        for src,bc in zip(files,paths):
            run([*options,"-o",bc,"-x","c",src],cwd=work,check=True)
            expected.append(bc.read_bytes())
            bc.unlink()
        cmd=[bin_dir/"tmc-clang","8","1",str(len(options)),str(count),*options]
        for src,bc in zip(files,paths):
            cmd.extend([src,bc])
        cmd.extend(["ok",work/"ok.out","check",work/"check.out"])
        run(cmd,cwd=work,check=True,capture_output=True)
        for bc,data in zip(paths,expected):
            assert bc.read_bytes()==data,(row,bc)
        for name in ["ok","check"]:
            single=run([bin_dir/"tmc-ir","8","1",name,*paths],cwd=work,capture_output=True)
            assert single.returncode==(0 if name=="ok" else {"pass":0,"fail":10,"unknown":124}[outcome])
            assert (work/(name+".out")).read_bytes()==str(single.returncode).encode()+b"\n"+single.stdout,row
print("Clang bitcode and verification parity passed",len(rows))
