"""Run the LLVM engine on code compiled for Linux targets, so both struct va_list ABIs are covered on any host."""
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BIN = Path(os.environ.get("TMC_IR_TEST", ROOT / "build/tmc")).resolve().parent
DEFAULT_LLVM = "/opt/homebrew/opt/llvm@22" if sys.platform == "darwin" else "/usr/lib/llvm-22"
CLANG = Path(os.environ.get("LLVM_ROOT", DEFAULT_LLVM)) / "bin/clang"
DARWIN_TARGET = "arm64-apple-macosx15"
LINUX_TARGETS = ("aarch64-unknown-linux-gnu", "x86_64-unknown-linux-gnu")
PRELUDE = """void __CPROVER_assert(_Bool, const char *);
void __CPROVER_assume(_Bool);
"""
# Only Clang's builtin headers are available for foreign targets.
PTHREAD = """typedef unsigned long pthread_t;
int pthread_create(pthread_t *, const void *, void *(*)(void *), void *);
int pthread_join(pthread_t, void **);
"""


def verify(source, target, work, entry="check", rewrite=None):
    """Return (exit code, output) of tmc-ir for `source` compiled with the driver's flags for `target`.

    `rewrite` edits the textual IR first, to imitate a producer other than the Clang that the driver runs.
    """
    path, bitcode = Path(work) / "cross.c", Path(work) / "cross.bc"
    path.write_text(PRELUDE + source.replace("#include <pthread.h>\n", PTHREAD))
    subprocess.run([CLANG, f"--target={target}", "-emit-llvm", "-S" if rewrite else "-c", "-O1", "-Xclang", "-disable-llvm-passes",
                    "-ffp-contract=off", "-fno-builtin", "-fno-discard-value-names", "-gline-tables-only",
                    "-fsanitize=array-bounds,signed-integer-overflow,shift,integer-divide-by-zero,vla-bound",
                    "-fsanitize-trap=all", "-o", bitcode, path], check=True, cwd=work)
    if rewrite:
        text = Path(work) / "cross.ll"
        text.write_text(rewrite(bitcode.read_text()))
        subprocess.run([CLANG, f"--target={target}", "-emit-llvm", "-c", "-Xclang", "-disable-llvm-passes", "-o", bitcode, text],
                       check=True, cwd=work)
    p = subprocess.run([BIN / "tmc-ir", "8", "0", entry, bitcode], cwd=work, text=True, capture_output=True, timeout=60)
    return p.returncode, p.stdout + p.stderr
