"""Run tmc on generated C and check verdicts and solver statistics; shared by the regression suites."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TMC = Path(os.environ.get("TMC_IR_TEST", ROOT / "build/tmc")).resolve()
VERDICTS = {0: "PASS", 10: "FAIL", 124: "UNKNOWN"}
PRELUDE = """#include <stdlib.h>
#include <string.h>
#include <pthread.h>
void __CPROVER_assert(_Bool, const char *);
void __CPROVER_assume(_Bool);
unsigned char __VERIFIER_nondet_uchar(void);
int __VERIFIER_nondet_int(void);
unsigned __VERIFIER_nondet_uint(void);
unsigned long __VERIFIER_nondet_ulong(void);
#define CHECK(x) __CPROVER_assert(x, #x)
"""


class Run:
    def __init__(self, process):
        self.code, self.out, self.err = process.returncode, process.stdout, process.stderr

    def __repr__(self):
        return f"rc={self.code}\n{self.out[-3000:]}\n{self.err[-3000:]}"

    def stat(self, name):
        """Return one counter from --stats; valid for single-entry runs."""
        found = re.findall(rf"\b{name}=(\d+)", self.err)
        assert len(found) == 1, (name, self)
        return int(found[0])

    def verdicts(self):
        return {name: verdict for verdict, name in re.findall(r"^(PASS|HIT|FAIL|UNKNOWN) (\w+)", self.out, re.M)}


def run(source, entries, *options, env=None, prelude=PRELUDE, timeout=120, engine="llvm"):
    """Verify entries of one source text in a fresh directory, so that no cached result is reused."""
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "t.c").write_text(prelude + source)
        return Run(subprocess.run([TMC, "--engine", engine, "--stats", *options, "t.c", *entries], cwd=tmp, text=True,
                                  capture_output=True, timeout=timeout, env=dict(os.environ, **(env or {}))))


def expect(source, entry, code, *options, contains="", **kwargs):
    """Check one entry's exit code and that its report contains the given text."""
    result = run(source, [entry], *options, **kwargs)
    assert result.code == code and result.verdicts() == {entry: VERDICTS[code]} and contains in result.out, \
        (entry, options, kwargs.get("env"), code, contains, result)
    return result


def expect_all(source, wanted, *options, **kwargs):
    """Check a batch of entries: `wanted` maps each entry to its exit code. An exhausted bound never counts as a FAIL."""
    result = run(source, list(wanted), *options, **kwargs)
    actual = result.verdicts()
    wrong = {name: (actual.get(name), VERDICTS[code]) for name, code in wanted.items()
             if actual.get(name) != VERDICTS[code]}
    assert not wrong and "unwinding assertion" not in result.out, (wrong, options, kwargs.get("env"), result)
    return result


def parallel(jobs):
    """Run independent callables concurrently and return their results in order; the first failure propagates."""
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        return [job.result() for job in [pool.submit(job) for job in jobs]]
