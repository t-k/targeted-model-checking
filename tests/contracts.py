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
    module.write_text(source.replace("30u * x", "x"))
    assert "proof failed" in check("correct", 2)
    for bad in ["x++", "x / 0u", "x; return x", "x + 4294967296u", "f(x)", "x && x"]:
        module.write_text(source.replace("(13u * x) + (17u * x)", bad))
        assert "unsupported" in check("correct", 2)
print("PAL contract checks passed")
