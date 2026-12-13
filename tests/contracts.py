import os
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
source = (root / "examples/scale.c").read_text()
with TemporaryDirectory() as tmp:
    module = Path(tmp) / "scale.c"

    def check(entry, code=0, full=False):
        cmd = [root / "build/tmc", "--pal", module, root / "examples/caller.c", entry]
        if full:
            cmd.insert(1, "--full")
        p = run(cmd, cwd=tmp, text=True, capture_output=True)
        assert p.returncode == code, (p.returncode, p.stdout, p.stderr)
        return p.stdout + p.stderr

    module.write_text(source)
    check("correct", full=True)
    check("incorrect", 10, full=True)
    assert "PROVED" in check("correct")
    assert "PAL HIT" in check("incorrect", 10)
    shadow = Path(tmp) / "pal.h"
    shadow.write_text("#define _ensures(p)\n")
    assert "unsupported" in check("correct", 2)
    shadow.unlink()
    fake = Path(tmp) / "fake"
    (fake / "test/include").mkdir(parents=True)
    (fake / "test/include/pal.h").write_text("#define _ensures(p)\n")
    original = os.environ.get("PAL_ROOT", str(Path.home()/".local/share/toolchains/pal"))
    (fake / "pulse").symlink_to(Path(original) / "pulse")
    os.environ["PAL_ROOT"] = str(fake)
    assert "proof failed" in check("correct", 2)
    os.environ["PAL_ROOT"] = original
    module.write_text(source.replace("30u * x", "x"))
    assert "proof failed" in check("correct", 2)
    for bad in ["x++", "x / 0u", "x; return x", "x + 4294967296u", "f(x)", "x && x"]:
        module.write_text(source.replace("(13u * x) + (17u * x)", bad))
        assert "unsupported" in check("correct", 2)
print("PAL contract checks passed")

with TemporaryDirectory() as tmp:
    module = Path(tmp) / "mix.c"
    caller = Path(tmp) / "caller.c"

    def verify(entry, code=0, full=False):
        args = [root / "build/tmc", "--pal", module, caller, entry]
        if full:
            args.insert(1, "--full")
        p = run(args, cwd=tmp, text=True, capture_output=True)
        assert p.returncode == code, (module.read_text(), p.returncode, p.stdout, p.stderr)
        return p.stdout + p.stderr

    good = (root / "examples/pal_mix.c").read_text()
    module.write_text(good)
    caller.write_text((root / "examples/pal_caller.c").read_text())
    verify("check_mix", full=True)
    assert "PROVED" in verify("check_mix")
    assert "PAL HIT" in verify("bad_mix", 10)
    for replacement in ["left++", "f(right)", "left = right", "missing", "value", "left && right"]:
        module.write_text(good.replace("value = left ^ right", "value = " + replacement))
        assert "unsupported" in verify("check_mix", 2)
    for width in [8, 16, 32, 64]:
        for arity in [1, 2]:
            ty = f"uint{width}_t"
            params = f"{ty} a" + (f", {ty} b" if arity == 2 else "")
            args = "a, b" if arity == 2 else "a"
            expr = "a & b" if arity == 2 else "a"
            module.write_text(f'''#include <stdint.h>
#include "pal.h"
{ty} join({params}) _ensures(return == ({expr})) {{ return {expr}; }}''')
            caller.write_text(f'''#include <stdint.h>
{ty} join({params});
void valid({params}) {{ __CPROVER_assert(join({args}) == ({expr}), "result"); }}
void invalid({params}) {{ __CPROVER_assert(join({args}) == 0, "zero"); }}
''')
            verify("valid", full=True)
            verify("invalid", 10, full=True)
            if arity == 2:
                if width < 32:
                    # Bitwise ops on small integers promote to int, so cast back to the original width in the postcondition.
                    module.write_text(module.read_text().replace(
                        "return == (a & b)", f"return == (({ty})(a & b))"))
                assert "PROVED" in verify("valid")
                assert "PAL HIT" in verify("invalid", 10)
    module.write_text('''#include <stdint.h>
#include "pal.h"
int32_t largest(int32_t a, int32_t b)
_ensures(return == ((a > b) ? a : b)) { return a > b ? a : b; }
''')
    caller.write_text('''#include <stdint.h>
int32_t largest(int32_t, int32_t);
void valid(int32_t a, int32_t b) { __CPROVER_assert(largest(a,b) >= b, "largest"); }
void invalid(int32_t a, int32_t b) { __CPROVER_assert(largest(a,b) == b, "b"); }
''')
    verify("valid", full=True)
    assert "PROVED" in verify("valid")
    assert "PAL HIT" in verify("invalid", 10)
print("PAL multiple widths and arities passed")

with TemporaryDirectory() as tmp:
    caller = Path(tmp)/"multiple.c"
    caller.write_text((root/"examples/pal_caller.c").read_text())
    p = run([root/"build/tmc", "--full", "--pal", root/"examples/scale.c",
             "--pal", root/"examples/pal_mix.c", caller, "check_mix"],
            cwd=tmp, text=True, capture_output=True)
    assert p.returncode==0, p
print("PAL joint linking passed")

with TemporaryDirectory() as tmp:
    mock = Path(tmp)/"cbmc"
    mock.write_text("#!/bin/sh\ntouch cbmc-invoked\nexit 2\n")
    mock.chmod(0o700)
    env = dict(os.environ, PATH=f"{tmp}:{os.environ['PATH']}")
    for entry, status in [("check_mix", 0), ("bad_mix", 10), ("check_mix", 0)]:
        p=run([root/"build/tmc","--engine","independent","--pal",root/"examples/pal_mix.c",
               root/"examples/pal_caller.c",entry],cwd=tmp,env=env,capture_output=True,text=True)
        assert p.returncode==status and not (Path(tmp)/"cbmc-invoked").exists(),p
    assert "PAL HIT mix" in p.stdout and "HIT check_mix" in p.stdout,p
print("Independent PAL equivalence and caller checks passed")
