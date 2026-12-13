"""Compare cold-run performance before and after using path conditions and write forwarding for realloc."""
from pathlib import Path
import re
import resource
import statistics
import subprocess
import sys
import tempfile
import time


def cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


binaries = [Path(sys.argv[1]).resolve(), Path(__file__).resolve().parents[1]/"build/tmc"]
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp)/"resize.c"
    body = '#include <stdlib.h>\nvoid check(unsigned x){unsigned *p=malloc(4096);'
    body += '__CPROVER_assume(p!=0);*p=x;'
    for i in range(32):
        body += f'p=realloc(p,{4096-64*(i+1)});__CPROVER_assume(p!=0);'
        body += f'__CPROVER_assert(*p==x+{i}u,"prefix");(*p)++;'
    for expected in (0,10):
        source.write_text(body + '__CPROVER_assert(*p==x+' + ('32' if not expected else '31') + 'u,"last");free(p);}')
        times = [[],[]]
        reference = {}
        for i in range(3):
            for j in (i%2,1-i%2):
                with tempfile.TemporaryDirectory() as work:
                    start, used = time.perf_counter(), cpu()
                    p = subprocess.run([binaries[j],"--engine","llvm","--stats","--timeout-ms","30000",source,"check"],
                                       cwd=work,text=True,capture_output=True,timeout=35)
                    times[j].append(((time.perf_counter()-start)*1000,(cpu()-used)*1000))
                    assert p.returncode == expected, p
                    assert ("Trace for check" if expected else "PASS check") in p.stdout, p
                    assert reference.setdefault(j,(p.stdout,p.stderr)) == (p.stdout,p.stderr), p
        old, new = reference[0], reference[1]
        assert old[0] == new[0], (old,new)
        counts = r"(queries|forwarded)=(\d+)"
        assert re.sub(counts,"",old[1]) == re.sub(counts,"",new[1]), (old,new)
        before, after = (dict(re.findall(counts, output)) for output in (old[1],new[1]))
        assert int(after["queries"]) < int(before["queries"]), (before,after)
        assert int(after["forwarded"]) > int(before["forwarded"]), (before,after)
        print(before,after,flush=True)
        for name, rows in zip(("before","after"),times):
            wall, used = map(statistics.median,zip(*rows))
            print(f"status={expected} {name} wall={wall:.2f}ms cpu={used:.2f}ms",flush=True)
