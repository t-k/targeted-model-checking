"""Assume PAL preconditions during equivalence checking and verify them at every caller."""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_TEST",root/"build/tmc")).resolve()
original = (root/"examples/pal_guard.c").read_text()
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    module = work/"guard.c"
    module.write_text(original)
    caller = work/"caller.c"

    def verify(engine, entry, expected=0, flags=(), extra_env=None):
        env = dict(os.environ)
        env.pop("TMC_CLANG",None)
        if engine=="external":
            env["TMC_CLANG"]="external"
        env.update(extra_env or {})
        options = ["--full"] if engine=="full" else ["--engine","independent" if engine=="external" else engine]
        p = subprocess.run([tmc,*options,"--stats",*flags,"--pal",module,caller,entry],cwd=work,env=env,
                           capture_output=True,text=True,timeout=90)
        out = p.stdout+p.stderr
        assert p.returncode==expected,(p.args,caller.read_text(),out)
        if expected==10:
            assert "FAIL "+entry in out and ("assertion" in out or "requires" in out),out
        return out

    header = "#include <stdint.h>\nuint32_t quotient(uint32_t,uint32_t);\n"
    for i,row in enumerate((root/"build/palguard.tsv").read_text().splitlines()[1:]):
        engine,value,mode = row.split()
        d = {"zero":0,"one":1,"last":16,"over":17}[value]
        guard = {"direct":"", "guarded":"if (d && d<=16)", "skipped":"if (d>17)"}[mode]
        caller.write_text(header+f"void test(uint32_t x){{uint32_t d={d};{guard} (void)quotient(x,d);}}")
        status = 10 if mode=="direct" and not 1<=d<=16 else 0
        out = verify(engine,"test",status)
        if not i:
            assert "PROVED quotient" in out,out
    caller.write_text((root/"examples/guard_caller.c").read_text())
    for engine in ("independent","cbmc","full"):
        verify(engine,"bounded")
        verify(engine,"unchecked",10)
    assert "PAL HIT quotient" in verify("independent","bounded")
    # Assertions in a published summary must not be silenced by an empty stub in another translation unit.
    caller.write_text(header+"void test(void){quotient(4,17);}")
    shadow = work/"shadow.c"
    shadow.write_text("void __CPROVER_assert(_Bool v,const char *s){}")
    for engine in ("independent","external"):
        out = verify(engine,"test",2,("--unit",shadow))
        assert "reserved verification function" in out,out
    caller.write_text(header+"void __CPROVER_assume(_Bool v){} void test(void){quotient(4,17);}")
    assert "reserved verification function" in verify("independent","test",2)
    # Place conflicting calls in the same entry point; a passing first call must not skip subsequent checks.
    caller.write_text(header+"void test(void){quotient(2,1);quotient(4,16);}")
    verify("independent","test")
    module.write_text(original.replace("d <= 16u","d <= 15u"))
    assert "PROVED quotient" in verify("independent","test",10)
    # Summary equivalent to the body only when the precondition holds.
    module.write_text(original.replace("_requires(d != 0u)","_requires(d == 1u)")
                      .replace("return == (x / d)","return == (x)"))
    caller.write_text(header+"void test(uint32_t x){__CPROVER_assert(quotient(x,1)==x,\"result\");}")
    assert "PROVED quotient" in verify("independent","test")
    caller.write_text(header+"void test(void){quotient(5,2);}")
    verify("independent","test",10)
    for expr in ("d++","unknown != 0u","x = d","f(d)","d; return x",""):
        module.write_text(original.replace("d != 0u",expr))
        assert "unsupported" in verify("full","test",2)
print("PAL precondition boundaries, scope and invalidation passed")

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    module,other,caller = (work/name for name in ("first.c","other.c","caller.c"))
    module.write_text(original)
    other.write_text((root/"examples/scale.c").read_text())
    caller.write_text(header+"""uint32_t tmc_scale(uint32_t);
void test(uint32_t a){__CPROVER_assert(quotient(tmc_scale(a),1)==30u*a,"scale");}""")
    command = [tmc,"--engine","independent","--stats","-Dx=0","-Dd=0","--pal",module,"--pal",other,caller,"test"]

    def multi(status=0,mode="batch"):
        p = subprocess.run(command,cwd=work,env=dict(os.environ,TMC_CLANG=mode),
                           capture_output=True,text=True,timeout=90)
        assert p.returncode==status,(p.stdout,p.stderr)
        assert all(f.suffix in (".ir",".slice",".pal",".pulse") for f in (work/".tmc").iterdir()),list((work/".tmc").iterdir())
        return p.stdout+p.stderr

    out = multi()
    assert "clang batch units=2" in out and "pal workers=2" in out,out
    assert out.index("PROVED quotient") < out.index("PROVED tmc_scale")
    for mode in ("batch","serial","external"):
        out = multi(mode=mode)
        assert out.count("PAL HIT ")==2,out
        if mode!="external":
            assert "clang cached test" in out,out
    other.write_text(other.read_text().replace("30u * x","x"))
    assert "proof failed" in multi(2)
    assert len(list((work/".tmc").glob("*.pal")))==2
    other.write_text(original)
    assert "duplicate PAL" in multi(2)
print("PAL concurrent proofs, isolated macros and cache reuse passed")

with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    caller = work/"caller.c"
    caller.write_text(header+"void test(void){quotient(5,1);}")
    # Modify only the 5th module and verify 4 cached successes plus cleanup on failure.
    command = [tmc,"--engine","independent","--stats"]
    for i in range(5):
        mod = work/f"part{i}.c"
        name = "quotient" if i==4 else f"divide{i}"
        mod.write_text(original.replace("quotient",name))
        command.extend(["--pal",mod])
    compound = original.replace("d != 0u)\n    _requires(d <= 16u","d != 0u && d <= 16u")
    mod.write_text(compound.replace("return == (x / d)","return == (0u)"))
    command.extend([caller,"test"])
    p = subprocess.run(command,cwd=work,capture_output=True,text=True,timeout=120)
    assert p.returncode==2 and "proof failed" in p.stderr and "pal workers=4" in p.stderr,p
    assert len(list((work/".tmc").glob("*.pal")))==4,p
    mod.write_text(compound)
    p = subprocess.run(command,cwd=work,capture_output=True,text=True,timeout=90)
    assert p.returncode==0 and p.stdout.count("PAL HIT ")==4 and "PROVED quotient" in p.stdout,p
    # Reject a header that disables preconditions while preserving the verified expression.
    pal = Path(os.environ.get("PAL_ROOT",Path.home()/".local/share/toolchains/pal"))
    fake = work/"fake"
    (fake/"test/include").mkdir(parents=True)
    (fake/"pulse").symlink_to(pal/"pulse")
    (fake/"test/include/pal.h").write_text((pal/"test/include/pal.h").read_text()+
                                           "\n#undef _requires\n#define _requires(p)\n")
    p = subprocess.run([tmc,"--engine","independent","--pal",mod,caller,"test"],env=dict(os.environ,PAL_ROOT=str(fake)),
                       cwd=work,capture_output=True,text=True,timeout=90)
    assert p.returncode==2 and "proof failed" in p.stderr,p
print("PAL bounded workers, partial failure and missing requirements passed")
