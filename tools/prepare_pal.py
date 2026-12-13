"""Pre-verify the shared PAL library; target functions themselves are verified separately per run."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile

# Files in the same layer are independent; verify the next layer after each layer completes.
layers = [
    "Bytes.fsti ConstSeq.fsti Float.fsti Target.fsti",
    "Encoding.fst Etype.fst Ptr.fsti",
    "FnPtr.fsti Nullable.fst fsti",
    "Alloc.fsti Array.fst Empty.fst Expose.fsti",
    "Scalar.fsti",
    "CTypes.fsti",
    "Machine.fsti Pun.fst",
    "Local.fst Unaligned.fst Word.fst",
]
pulse = Path(os.environ.get("PAL_ROOT",Path.home()/".local/share/toolchains/pal"))/"pulse"
pulse = pulse.absolute()
fstar = Path(shutil.which("fstar.exe")).resolve()


def digest(data):
    return sha256(data).hexdigest()


def key():
    hashes = digest(subprocess.check_output([fstar,"--version"]))
    for path in sorted([fstar]+[p for p in pulse.rglob("*") if p.is_file()],key=str):
        hashes += digest(os.fsencode(path))+digest(path.read_bytes())
    return digest((digest(hashes.encode())+digest(Path(__file__).read_bytes())).encode())


def fingerprint(directory,identity):
    files = sorted(directory.glob("*.checked"))
    return digest((identity+"".join(digest(p.name.encode())+digest(p.read_bytes()) for p in files)).encode())


def prepare():
    parent = Path(sys.argv[1]).resolve()/"pal-checked"
    parent.mkdir(parents=True,exist_ok=True)
    identity = key()
    dest = parent/identity
    marker = dest/"complete"
    names = ["Pulse.Lib.C.Palow."+name for layer in layers for name in layer.split()]
    expected = {name+".checked" for name in names}
    if marker.is_file() and not dest.is_symlink() and all(p.is_file() and not p.is_symlink() for p in dest.iterdir()) and {p.name for p in dest.iterdir()}==expected|{"complete"}:
        if marker.read_bytes()==fingerprint(dest,identity).encode():
            print("PAL dependencies already verified")
            return
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        cache = Path(tmp)

        def verify(name):
            filename = "Pulse.Lib.C.Palow."+name
            subprocess.run([fstar,"--report_assumes","error","--z3rlimit","40",
                            "--warn_error","-241-247-271-288","--include",pulse,
                            "--cache_checked_modules","--cache_dir",cache,pulse/filename],
                           cwd=tmp,check=True)
            if not (cache/(filename+".checked")).stat().st_size:
                raise RuntimeError(filename)

        with ThreadPoolExecutor(max_workers=4) as pool:
            for layer in layers:
                list(pool.map(verify,layer.split()))
        if key()!=identity or {p.name for p in cache.iterdir()}!=expected:
            raise RuntimeError("PAL dependency set changed")
        (cache/"complete").write_text(fingerprint(cache,identity))
        # Normally publish the whole directory; on partial failure, replace only the verified files.
        try:
            cache.rename(dest)
        except OSError:
            if not dest.is_dir() or dest.is_symlink() or any(p.name not in expected|{"complete"} for p in dest.iterdir()):
                raise
            for name in sorted(expected):
                (cache/name).replace(dest/name)
            (cache/"complete").replace(marker)
        print(f"Verified {len(expected)} PAL dependencies")


if __name__=="__main__":
    prepare()
