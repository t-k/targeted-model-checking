"""PALの事前条件は等価性の検査で仮定し、呼び出し元では毎回検査する。"""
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
    # 相反する呼び出しを同じ入口に置く。1回目の成功で次の呼び出しを省略しない。
    caller.write_text(header+"void test(void){quotient(2,1);quotient(4,16);}")
    verify("independent","test")
    module.write_text(original.replace("d <= 16u","d <= 15u"))
    assert "PROVED quotient" in verify("independent","test",10)
    # 事前条件を満たす場合だけ本体と等価な要約。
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
