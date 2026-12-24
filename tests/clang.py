"""Compare bitcode and verdicts between regular Clang and batch invocation with identical paths and arguments."""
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
          "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero,vla-bound",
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
        serial = run(cmd,cwd=work,check=True,capture_output=True,env=dict(os.environ,TMC_CLANG="serial"))
        baseline = [(work/(name+".out")).read_bytes() for name in ("ok","check")]
        for bc,data in zip(paths,expected):
            assert bc.read_bytes()==data,(row,bc)
            bc.unlink()
        result = run(cmd,cwd=work,check=True,capture_output=True,env=dict(os.environ,TMC_CLANG="batch"))
        assert result.stderr.count(b"llvm link units=")==1,result
        assert b"clang workers=1" in serial.stderr,serial
        assert f"clang workers={min(count,4)}".encode() in result.stderr,result
        assert baseline==[(work/(name+".out")).read_bytes() for name in ("ok","check")]
        for bc,data in zip(paths,expected):
            assert bc.read_bytes()==data,(row,bc)
        for name in ["ok","check"]:
            single=run([bin_dir/"tmc-ir","8","1",name,*paths],cwd=work,capture_output=True)
            assert single.returncode==(0 if name=="ok" else {"pass":0,"fail":10,"unknown":124}[outcome])
            assert (work/(name+".out")).read_bytes()==str(single.returncode).encode()+b"\n"+single.stdout,row
    later=work/"later.out"
    invalid=run([*cmd[:-4],"undefined_entry",work/"error.out","check",later],cwd=work,capture_output=True)
    # A broken entry is reported as such and costs the others nothing.
    assert invalid.returncode==0 and (work/"error.out").read_text()=="2\nERROR undefined_entry (verifier error)\n",invalid
    assert later.read_bytes()==(work/"check.out").read_bytes(),invalid
    # Rebuilding a summary under another name produces identical bitcode; caller-only macros are not forwarded.
    caller = work/"caller.c"
    caller.write_text("unsigned divide(unsigned);void test(void){(void)divide(ARG);}")
    previous = None
    for index,(mode,divisor) in enumerate((("serial",1),("batch",1),("batch",0))):
        module = work/f"summary-{index}.c"
        module.write_text("unsigned divide(unsigned d){return 5u/d;}")
        options = [*base,"-Dd=0",f"-DARG={divisor}"]
        summary_bc = work/"summary.bc"
        reply = work/"answer"
        command = [bin_dir/"tmc-clang","8","1",f"pal:{len(base)}:{len(options)}","2",*options,
                   caller,work/"caller.bc",module,summary_bc,"test",reply]
        result = run(command,cwd=work,env=dict(os.environ,TMC_CLANG=mode),capture_output=True)
        assert result.returncode==0,result
        if previous is not None:
            assert summary_bc.read_bytes()==previous
        previous = summary_bc.read_bytes()
        assert reply.read_text().startswith("0\nPASS test" if divisor else "10\nFAIL test"),reply.read_text()
    module.write_text("unsigned divide(unsigned d){return d;}")
    run(command,cwd=work,capture_output=True,check=True)
    assert reply.read_text().startswith("0\nPASS test") and summary_bc.read_bytes()!=previous
print("Clang bitcode and verification parity passed",len(rows))

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    source = work/"many.c"
    source.write_text("void ok(void){} void fail(void){__CPROVER_assert(0,\"bad\");}"
                      "void missing(void); void unknown(void){missing();}")
    args = [bin_dir/"tmc","--engine","llvm","--stats",source,"ok","fail","unknown"]
    for mode in ("external","batch"):
        env = dict(os.environ,TMC_CLANG=mode)
        p = run(args, cwd=work, env=env, capture_output=True)
        assert p.returncode==10 and b"PASS ok" in p.stdout and b"FAIL fail" in p.stdout,p
        if mode=="external":
            baseline=p.stdout
        else:
            assert p.stdout==baseline and b"clang batch" in p.stderr,p
        q = run(args,cwd=work,env=env,capture_output=True)
        assert q.returncode==10 and q.stdout==p.stdout.replace(b"PASS ok",b"HIT ok"),q
    assert b"clang cached ok" in q.stderr,q
    single=run(args[:-2],cwd=work,env=env,capture_output=True)
    assert single.returncode==0 and b"llvm functions=" not in single.stderr,single
    for marker in (work/".tmc").glob("*.ir"):
        marker.write_text("bad")
    repaired=run(args[:-2],cwd=work,env=env,capture_output=True)
    assert b"llvm slice hit" in repaired.stderr and b"clang cached ok" not in repaired.stderr,repaired
    assert not list((work/".tmc").glob("tmp.*"))
    source.write_text("invalid C")
    assert run(args,cwd=work,env=env,capture_output=True).returncode==2
    assert not list((work/".tmc").glob("tmp.*"))
print("Multi-entry warm reuse, error and status parity passed")

# Do not publish any entry's success until the parent confirms clean exit and all replies.
with tempfile.TemporaryDirectory() as temp:
    import shutil
    import sys
    work=Path(temp)
    shutil.copy2(bin_dir/"tmc",work/"tmc")
    helper=work/"tmc-clang"
    helper.write_text(f"#!{sys.executable}\n"+"""from pathlib import Path
import sys
mode=Path('mode').read_text()
Path(sys.argv[-5]).write_bytes(b'BC\\xc0\\xde')
Path(sys.argv[-3]).write_text('0\\nPASS first\\n'+'e'*64+'\\n')
if mode=='crash': sys.exit(1)
Path(sys.argv[-1]).write_text({'bad':'0\\nPASS second\\ninvalid\\n','fake':'0\\nHIT second\\n'+'b'*64+'\\n','warm':'CACHED second\\n','empty':''}[mode])
""")
    helper.chmod(0o700)
    (work/"test.c").write_text("void first(void){} void second(void){}")
    for mode in ("bad","crash","fake","warm","empty"):
        (work/"mode").write_text(mode)
        p=run([work/"tmc","--engine","llvm","test.c","first","second"],cwd=work,
              env=dict(os.environ,TMC_CLANG="batch"),capture_output=True)
        assert p.returncode==2 and not list((work/".tmc").iterdir()),p
print("Malformed batch and interrupted publication checks passed")

with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    shutil.copy2(bin_dir/"tmc",work/"tmc")
    helper=work/"tmc-clang"
    helper.write_text(f"#!{sys.executable}\n"+"""from pathlib import Path
import sys
Path(sys.argv[-5]).write_bytes(b'BC\\xc0\\xde')
Path(sys.argv[-3]).write_text('0\\nPASS x\\n'+'e'*64+'\\n')
Path(sys.argv[-1]).write_bytes(Path('response').read_bytes())
""")
    helper.chmod(0o700)
    (work/"test.c").write_text("void x(void){}")
    for response,expected in [("10\nFAIL x\nTrace for x\nassertion\n",10),
                              ("124\nUNKNOWN x (reason)\n",124),
                              ("124\nUNKNOWN x (\n",2),("124\nUNKNOWN x ()\n",2),
                              ("10\nFAIL x\nTrace for x\n",2),("10\nFAIL x\nTrace for x\nreason",2)]:
        (work/"response").write_text(response)
        p=run([work/"tmc","--engine","llvm","test.c","x","x"],cwd=work,
              env=dict(os.environ,TMC_CLANG="batch"),capture_output=True)
        assert p.returncode==expected and not list((work/".tmc").iterdir()),p
print("Conflicting duplicate and truncated replies rejected")

with tempfile.TemporaryDirectory() as temp:
    work=Path(temp)
    src=work/"main.c"
    src.write_text("void check(void){}")
    others=[work/f"part {i}.c" for i in range(9)]
    args=[bin_dir/"tmc","--engine","llvm","--stats"]
    for i,path in enumerate(others):
        args.extend(["--unit",path])
        path.write_text(f"unsigned f{i}(void){{return {i};}}")
    args.extend([src,"check"])
    for bad in (0,4,8):
        original=others[bad].read_text()
        others[bad].write_text("invalid C")
        p=run(args,cwd=work,capture_output=True,timeout=15)
        assert p.returncode==2 and not list((work/".tmc").iterdir()),p
        others[bad].write_text(original)
    if sdk:
        p=run(args,cwd=work,capture_output=True,timeout=15,
              env=dict(os.environ,DEVELOPER_DIR=str(work/"missing"),TMC_CLANG="batch"))
        assert p.returncode==2 and not list((work/".tmc").iterdir()),p
    p=run(args,cwd=work,capture_output=True,timeout=15,env=dict(os.environ,TMC_CLANG="batch"))
    assert p.returncode==0 and b"clang workers=4" in p.stderr,p
    if sdk:
        assert b"parallel sdk" in p.stderr,p
    q=run(args,cwd=work,capture_output=True,timeout=15,env=dict(os.environ,TMC_CLANG="serial"))
    assert q.stdout==b"HIT check (bounded, unwind=8)\n" and b"clang workers=1" in q.stderr,q
print("Parallel compilation, SDK failures and ordered cache reuse passed")

if sdk:
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp)
        source=work/"stdin.c"
        source.write_text('#include <stdint.h>\nvoid check(uint32_t x){__CPROVER_assert(x==x,"sdk");}')
        args=[bin_dir/"tmc","--engine","llvm","--stats",source,"check"]
        p=run(args,cwd=work,capture_output=True,timeout=15,preexec_fn=lambda:os.close(0),
              env=dict(os.environ,TMC_CLANG="batch"))
        assert p.returncode==0 and p.stdout==b"PASS check (bounded, unwind=8)\n" and b"parallel sdk" in p.stderr,p
        assert not list((work/".tmc").glob("tmp.*"))
    print("SDK pipe with closed standard input passed")

# Block reading on a named pipe so the timeout expires before translation finishes.
with tempfile.TemporaryDirectory() as temp:
    work=Path(temp)
    src=work/"first.c"
    src.write_text('void check(void){}')
    os.mkfifo(work/"pending.h")
    blocked=work/"blocked.c"
    blocked.write_text('#include "pending.h"\n')
    args=[bin_dir/"tmc","--engine","llvm","--timeout-ms","500","--stats","--unit",blocked,src,"check"]
    p=run(args,cwd=work,capture_output=True,timeout=10,env=dict(os.environ,TMC_CLANG="batch"))
    assert p.returncode==124 and b"UNKNOWN timeout" in p.stderr,p
    assert p.stdout==b"UNKNOWN check (global timeout exceeded)\n",p
    assert b"clang workers=2" in p.stderr and not list((work/".tmc").iterdir()),p
print("Interrupted parallel translation left no cache entries")

with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    source,unit=work/"main.c",work/"unit.c"
    source.write_text("""struct V{unsigned x;}; extern struct V table[];
unsigned f(unsigned);
void stable(unsigned n){__CPROVER_assert(f(n)==n+1,"same");}
void changed(void){__CPROVER_assert(table[1].x==42,"value");}
void other(void){__CPROVER_assert(table[0].x==0,"zero");}
""")
    data="struct V{unsigned x;};struct V table[]={{0},{42}};unsigned f(unsigned x){return x+1;}"
    unit.write_text(data)
    def verify(names, status, links):
        p=run([bin_dir/"tmc","--engine","independent","--stats","--unit",unit,source,*names],
              env=dict(os.environ,TMC_CLANG="batch"),cwd=work,capture_output=True,text=True,timeout=15)
        assert p.returncode==status and p.stderr.count("llvm link units=2")==links,p
        return p
    names=["stable","changed","other"]
    assert verify(names,0,1).stdout.splitlines()==[f"PASS {n} (bounded, unwind=8)" for n in names]
    assert verify(names[::-1],0,0).stdout.splitlines()==[f"HIT {n} (bounded, unwind=8)" for n in names[::-1]]
    unit.write_text(data.replace("42","43"))
    p=verify(names[::-1],10,1)
    assert "FAIL changed" in p.stdout,p
    assert "HIT stable" in p.stdout and p.stderr.count("llvm slice hit")==1,p
    assert "PASS other" in p.stdout,p
    p=verify(names,10,1)
    assert p.stderr.count("clang cached")==2 and "FAIL changed" in p.stdout,p
    assert verify(["stable","other"],0,0).stdout=="HIT stable (bounded, unwind=8)\nHIT other (bounded, unwind=8)\n"
print("Shared linking, reversed entries, partial cache and changed globals passed")

with tempfile.TemporaryDirectory() as tmp:
    work=Path(tmp)
    src,unit=work/"read.c",work/"def.c"
    src.write_text("""extern unsigned table[];
void valid(unsigned i){__CPROVER_assert(table[i&1]==(i&1),"index");}
void end(void){__CPROVER_assert(table[2]==2,"end");}
void negative(void){__CPROVER_assert(table[-1]==0,"negative");}""")
    for values,name,expected in [("0,1,2","end",0),("0,1","end",10),("0,1","valid",0),("0,1","negative",10)]:
        unit.write_text("unsigned table[]={"+values+"};")
        p=run([bin_dir/"tmc","--engine","independent","--unit",unit,src,name],
              cwd=work,capture_output=True,timeout=15)
        assert p.returncode==expected,p
        if expected:
            assert b"Trace for" in p.stdout,p
        ref=run(["cbmc",src,unit,"--function",name,"--unwind","8","--unwinding-assertions"],
                cwd=work,capture_output=True,timeout=20)
        assert ref.returncode==expected,ref
print("Linked incomplete arrays, changed extent and boundary cases passed")
