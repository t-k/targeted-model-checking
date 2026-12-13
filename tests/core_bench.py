"""Compare outputs before and after F* migration, alternating launch order to measure cold checks."""
from pathlib import Path
import resource
import statistics
import subprocess
import sys
import tempfile
import time


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def compare(name, args, expected, engine="independent"):
    times = {"before": [], "after": []}
    baseline = {}
    for i in range(10):
        for label in (list(times) if i % 2 == 0 else list(reversed(times))):
            binary = before if label == "before" else after
            with tempfile.TemporaryDirectory() as work:
                start, used = time.perf_counter(), cpu()
                p = subprocess.run([binary, "--engine", engine, "--stats",
                                    "--timeout-ms", "25000", *args],
                                   cwd=work, capture_output=True, text=True, timeout=30)
                times[label].append(((time.perf_counter()-start)*1000, (cpu()-used)*1000))
                assert p.returncode == expected, p
                assert ("n.0 = #x000fffff" if expected else "PASS") in p.stdout, p
                assert baseline.setdefault(label, (p.stdout,p.stderr)) == (p.stdout,p.stderr), p
    stdout, stderr = baseline["before"]
    if name in ("limit=30","limit=29") and "ranges=0 returns=0 queries=61 " in stderr:
        # Interval narrowing and direct counterexample evaluation save one final query.
        count = 11 if name == "limit=30" else 10
        stderr = stderr.replace("ranges=0 returns=0 queries=61 ",
                                f"ranges={count} returns=0 queries=60 ")
    assert (stdout,stderr) == baseline["after"], (name,baseline)
    for label, rows in times.items():
        wall, used = map(statistics.median, zip(*rows))
        print(f"{name} {label} wall={wall:.2f}ms cpu={used:.2f}ms", flush=True)


root = Path(__file__).resolve().parents[1]
before = Path(sys.argv[1]).resolve()
after = root/"build/tmc"
if "--flex" in sys.argv[2:]:
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"tail.c"
        path.write_text("""#include <stdlib.h>
struct Row { unsigned a, b, c; };
struct F { unsigned len; struct Row v[]; };
void check(unsigned n) {
    struct F *p = malloc(sizeof *p + 256 * sizeof(struct Row));
    __CPROVER_assume(p != 0);
    for (unsigned i = 0; i < 256; i++) {
        p->v[i].a = n + i;
        __CPROVER_assert(p->v[i].a == n + i, "same");
    }
    free(p);
}""")
        compare("flex", ["--unwind", "257", path, "check"], 0, "llvm")
    sys.exit(0)

compare("kernel", ["--unit", root/"src/reuse.c", "-D__CPROVER__", "--unwind", "9",
                   root/"tests/kernel.c", "main"], 0)
compare("induct", ["--induct", root/"examples/ir_loop.c", "check"], 0)
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/"sequence.c"
    prefix = 'void check(unsigned n){unsigned sum=0;'+''.join(
        f'for(unsigned j=0;j<((n>>{2*i})&3);++j)sum++;' for i in range(10))
    for limit, result in [(30,0), (29,10)]:
        path.write_text(prefix+f'__CPROVER_assert(sum<={limit},"many");}}')
        compare(f"limit={limit}", [path,"check"], result)
    path.write_text('void check(unsigned n){unsigned a[256];for(unsigned i=0;i<256;i++){'
                    'a[i]=n+i;__CPROVER_assert(a[i]==n+i,"same");}}')
    compare("access", ["--unwind", "257", path, "check"], 0, "llvm")

    if "--scale" in sys.argv[2:]:
        prefix += "".join(f'for(unsigned j=0;j<((n>>{2*i})&3);++j)sum++;' for i in range(10,16))
        for limit, result in [(48,0), (47,10)]:
            path.write_text(prefix+f'__CPROVER_assert(sum<={limit},"many");}}')
            commands = [[binary, "--engine", "llvm", "--timeout-ms", "25000", "--stats", path, "check"]
                        for binary in (before,after)]
            commands.append(["cbmc",path,"--function","check","--unwind","8",
                             "--unwinding-assertions","--slice-formula","--trace"])
            samples = [[],[],[]]
            output = None
            for i in range(3):
                for j in (i,(i+1)%3,(i+2)%3):
                    with tempfile.TemporaryDirectory() as work:
                        start, used = time.perf_counter(), cpu()
                        p = subprocess.run(commands[j], cwd=work, capture_output=True, text=True, timeout=30)
                        samples[j].append(((time.perf_counter()-start)*1000, (cpu()-used)*1000))
                        assert p.returncode == result, p
                        if j == 2:
                            assert ("4294967295u" if result else "VERIFICATION SUCCESSFUL") in p.stdout, p
                        else:
                            assert ("n.0 = #xffffffff" if result else "PASS") in p.stdout, p
                            assert "paths=1 " in p.stderr and "exits=48 " in p.stderr, p
                            if output is None:
                                output = p.stdout
                            assert output == p.stdout, p
            for label, rows in zip(("before","after","cbmc"),samples):
                wall, used = map(statistics.median, zip(*rows))
                print(f"limit={limit} {label} wall={wall:.2f}ms cpu={used:.2f}ms", flush=True)
