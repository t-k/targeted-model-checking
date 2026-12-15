"""Measure cold verification on identical inputs with the custom engine and CBMC."""
from pathlib import Path
import os
import resource
import statistics
import subprocess
import sys
import tempfile
import time

def reference(label, sources, entry="check", bound=8, repeats=3):
    times = []
    for _ in range(repeats):
        with tempfile.TemporaryDirectory() as cwd:
            start = time.perf_counter()
            p = subprocess.run(["cbmc", *sources, "--function", entry, "--unwind", str(bound),
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=cwd, capture_output=True, text=True, timeout=30)
            times.append(time.perf_counter()-start)
            assert p.returncode == 0 and "VERIFICATION SUCCESSFUL" in p.stdout, p
    print(f"{label} cbmc={statistics.median(times):.5f}s")


root = Path(__file__).resolve().parents[1]
tmc = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"build/tmc"
args = ["--engine", "independent", "--timeout-ms", "30000", "--stats", "--unit",
        root/"src/reuse.c", "-D__CPROVER__", "--unwind", "9", root/"tests/kernel.c", "main"]
samples = []
for _ in range(3):
    with tempfile.TemporaryDirectory() as work:
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter()
        result = subprocess.run([tmc, *args], capture_output=True, cwd=work, text=True)
        elapsed = time.perf_counter()-start
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert result.returncode==0 and "PASS main" in result.stdout, result
        samples.append((elapsed, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
reference("kernel", [root/"tests/kernel.c", root/"src/reuse.c"], "main", 9)
print(result.stderr.strip())
print("kernel wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))))

with tempfile.TemporaryDirectory() as work:
    path = Path(work)/"range.c"
    path.write_text('#include <string.h>\nvoid check(unsigned n){unsigned char a[4096];'
                    'memset(a,42,sizeof a);__CPROVER_assert(a[n%4096]==42,"all");}')
    samples = []
    for i in range(3):
        cwd = Path(work)/str(i)
        cwd.mkdir()
        start = time.perf_counter()
        p = subprocess.run([tmc, "--engine", "llvm", "--timeout-ms", "15000", path, "check"],
                           capture_output=True, cwd=cwd, text=True)
        assert p.returncode==0 and "PASS check" in p.stdout,p
        samples.append(time.perf_counter()-start)
    reference("range", [path])
    print("range wall=%.5fs" % statistics.median(samples))

with tempfile.TemporaryDirectory() as work:
    units = []
    body = ""
    prototypes = ""
    for i in range(8):
        other = Path(work)/f"part {i}.c"
        other.write_text(f"#include <stdint.h>\nuint32_t fn{i}(uint32_t n){{return n+{i}u;}}")
        units.extend(["--unit",other])
        prototypes += f"unsigned fn{i}(unsigned);"
        body += f"n=fn{i}(n);"
    path = Path(work)/"entry.c"
    path.write_text(prototypes+"void check(unsigned n){unsigned start=n;"+body+
                    '__CPROVER_assert(n==start+28u,"sum");}')
    samples = []
    for i in range(5):
        cwd = Path(work)/str(i)
        cwd.mkdir()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter()
        p = subprocess.run([tmc, "--engine", "independent", "--timeout-ms", "15000", *units, path, "check"],
                           capture_output=True, cwd=cwd, text=True)
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert p.returncode==0 and "PASS check" in p.stdout,p
        samples.append((time.perf_counter()-start, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
    reference("units", [path, *units[1::2]], repeats=5)
    print("units wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))))

samples = []
for _ in range(5):
    with tempfile.TemporaryDirectory() as work:
        unit = Path(work)/"library.c"
        cmd = [tmc, "--engine", "independent", "--stats", "--unwind", "9", "--unit", unit,
               root/"tests/kernel.c"]
        source = (root/"src/reuse.c").read_text()
        for value in [1, 2]:
            unit.write_text(source + f"\nunsigned other(unsigned x){{return x+{value}u;}}")
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.perf_counter()
            p = subprocess.run(cmd, cwd=work, capture_output=True, text=True, timeout=30)
            elapsed = time.perf_counter()-start
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            assert p.returncode == 0, p
            if value == 1:
                assert "PASS main" in p.stdout, p
            else:
                if len(sys.argv)==1:
                    assert "HIT main" in p.stdout and "slice hit" in p.stderr, p
                samples.append((elapsed, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
print("unrelated edit wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))))

for label, body, counter in [
    ("assume", 'void check(double x){__CPROVER_assume(x==3);__CPROVER_assert(-((x+2)*4-2)/3==-6,"arith");}', "fixed=1"),
    ("convert", 'void check(int x){double a=x;__CPROVER_assert((int)a==x,"exact");}', "roundtrips=1"),
]:
    samples = []
    for _ in range(3):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work)/"numeric.c"
            source.write_text(body)
            before = resource.getrusage(resource.RUSAGE_CHILDREN)
            start = time.perf_counter()
            p = subprocess.run([tmc, "--engine", "independent", "--stats", "--timeout-ms", "30000",
                                source, "check"], cwd=work, capture_output=True, text=True)
            elapsed = time.perf_counter()-start
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            assert p.returncode == 0 and "PASS check" in p.stdout,p
            if len(sys.argv)==1:
                assert counter in p.stderr,p
            samples.append((elapsed,after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
    print(label+" wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))),flush=True)

# Two workers write to the same shared value; require the same PASS even before joining.
samples = []
for _ in range(5):
    with tempfile.TemporaryDirectory() as work:
        case = Path(work)/"pair.c"
        case.write_text("""#include <pthread.h>
#include <stdatomic.h>
atomic_uint count;
void *worker(void *p){atomic_fetch_add(&count,1);return p;}
void check(void){pthread_t t0;pthread_create(&t0,0,worker,0);pthread_t t1;pthread_create(&t1,0,worker,0);pthread_join(t0,0);pthread_join(t1,0);__CPROVER_assert(count==2,"counter");}
""")
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.perf_counter()
        p = subprocess.run([tmc, "--engine", "independent", "--stats", "--timeout-ms", "15000",
                            case, "check"], cwd=work, capture_output=True, text=True)
        elapsed = time.perf_counter()-start
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert p.returncode == 0 and "PASS check" in p.stdout,p
        if len(sys.argv)==1:
            assert "revisits=" in p.stderr and "revisits=0" not in p.stderr,p
        samples.append((elapsed,after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
print(p.stderr.strip())
print("threads wall=%.5fs cpu=%.5fs" % tuple(map(statistics.median,zip(*samples))))

# Join consecutive returns and check both ends of the conditional sum.
for count in (8, 20):
    times = []
    for _ in range(3):
        with tempfile.TemporaryDirectory() as work:
            source = Path(work)/"returns.c"
            calls = "".join(f"s+=f((x>>{i})&1u);" for i in range(count))
            source.write_text("unsigned f(unsigned x){switch(x){case 1:return 7;default:return 4;}}"
                              "void check(unsigned x){unsigned s=0;" + calls +
                              f'__CPROVER_assert(s>={4*count} && s<={7*count},"range");}}')
            start = time.perf_counter()
            p = subprocess.run([tmc, "--engine", "llvm", "--stats", "--timeout-ms", "15000",
                                source, "check"], cwd=work, capture_output=True, text=True)
            times.append(time.perf_counter()-start)
            assert p.returncode == 0 and "PASS check" in p.stdout, p
            assert f"returns={count} " in p.stderr and "ranges=2 " in p.stderr, p
            if len(times) == 3:
                reference(f"calls={count}", [source])
    print(f"calls={count} wall={statistics.median(times):.5f}s", p.stderr.splitlines()[-1])

# Only the combination where all 20 calls return 7 violates the assertion; extract a concrete counterexample from the joined formula.
with tempfile.TemporaryDirectory() as work:
    source = Path(work)/"late.c"
    calls = "".join(f"s+=f((x>>{i})&1u);" for i in range(20))
    source.write_text("unsigned f(unsigned x){switch(x){case 1:return 7;default:return 4;}}"
                      "void check(unsigned x){unsigned s=0;" + calls +
                      '__CPROVER_assert(s<140,"upper");}')
    for command, trace in (([tmc, "--engine", "llvm", "--stats", source, "check"], "Trace for check"),
                           (["cbmc", source, "--function", "check", "--unwind", "8",
                             "--unwinding-assertions", "--slice-formula"], "VERIFICATION FAILED")):
        p = subprocess.run(command, cwd=work, capture_output=True, text=True, timeout=30)
        assert p.returncode == 10 and trace in p.stdout, p
    print("Counterexample after 20 calls confirmed")

# Switch only process topology on identical inputs to measure cold and unchanged re-verification pairs.
for units, count in [(1, 1), (2, 1), (9, 1), (33, 1), (1, 8)]:
    with tempfile.TemporaryDirectory() as tmp:
        files = [Path(tmp)/f"unit{i}.c" for i in range(units)]
        args = []
        for i, src in enumerate(files[1:]):
            src.write_text(f"#include <stdint.h>\nuint32_t f{i}(uint32_t x){{return x+1;}}")
            args.extend(["--unit", src])
        entries = [f"check{j}" for j in range(count)]
        proto = "".join(f"unsigned f{i}(unsigned);" for i in range(units-1))
        calls = "".join(f"x=f{i}(x);" for i in range(units-1))
        files[0].write_text(proto+"".join(
            f'void {name}(unsigned x){{unsigned y=x;{calls}__CPROVER_assert(x==y+{units-1}u,"sum");}}'
            for name in entries))
        for mode in ("external", "serial", "batch"):
            samples = {"PASS": [], "HIT": []}
            for _ in range(5):
                with tempfile.TemporaryDirectory() as cwd:
                    for verdict, times in samples.items():
                        before = resource.getrusage(resource.RUSAGE_CHILDREN)
                        start = time.perf_counter()
                        p = subprocess.run([tmc, "--engine", "llvm", "--stats", *args, files[0], *entries],
                                           env=dict(os.environ, TMC_CLANG=mode), cwd=cwd,
                                           capture_output=True, text=True, timeout=30)
                        wall = time.perf_counter()-start
                        after = resource.getrusage(resource.RUSAGE_CHILDREN)
                        assert p.returncode == 0 and p.stdout.splitlines() == [
                            f"{verdict} {name} (bounded, unwind=8)" for name in entries], p
                        assert ("clang batch" in p.stderr) == (mode != "external"), p
                        times.append((wall, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
            print(f"units={units} entries={count} {mode} cold/warm wall,cpu ms",
                  *(round(1000*statistics.median(xs), 2) for times in samples.values() for xs in zip(*times)))

# Compare LLVM inductive summaries on an identical input that completes under normal unrolling.
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp)/"counter.c"
    original = (root/"examples/ir_loop.c").read_text()
    assert original.count("advance(&c, n);") == 1
    source.write_text(original.replace("advance(&c, n);","n=256; advance(&c, n);"))
    reference("counter", [source], bound=257, repeats=5)
    for induction in (False, True):
        times = []
        for _ in range(5):
            with tempfile.TemporaryDirectory() as cwd:
                command = [tmc, "--engine", "llvm", "--timeout-ms", "15000", "--unwind", "257", "--stats"]
                if induction:
                    command.append("--induct")
                before = resource.getrusage(resource.RUSAGE_CHILDREN)
                start = time.perf_counter()
                p = subprocess.run([*command,source,"check"], cwd=cwd, capture_output=True, text=True)
                elapsed = time.perf_counter()-start
                after = resource.getrusage(resource.RUSAGE_CHILDREN)
                expected_line = "PASS check (inductive)\n" if induction else "PASS check (bounded, unwind=257)\n"
                assert p.returncode == 0 and p.stdout == expected_line,p
                assert f"induction={int(induction)} " in p.stderr,p
                times.append((elapsed, after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime))
        print(f"counter induction={induction} wall,cpu ms",
              *(round(1000*statistics.median(xs),2) for xs in zip(*times)),p.stderr.splitlines()[-1])

# Each loop runs 0 to 3 iterations independently; only inputs reaching the maximum trigger the trailing counterexample.
with tempfile.TemporaryDirectory() as tmp:
    src = Path(tmp)/"sequence.c"
    prefix = 'void check(unsigned n){unsigned sum=0;'+''.join(
        f'for(unsigned j=0;j<((n>>{2*i})&3);++j)sum++;' for i in range(10))
    for limit,expected in [(30,0),(29,10)]:
        src.write_text(prefix+f'__CPROVER_assert(sum<={limit},"many");}}')
        samples = []
        for _ in range(3):
            with tempfile.TemporaryDirectory() as cwd:
                start = time.perf_counter()
                result = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","30000",src,"check"],
                                        cwd=cwd,text=True,capture_output=True,timeout=35)
                samples.append(time.perf_counter()-start)
                assert result.returncode==expected,result
                if expected:
                    assert "n.0 = #x000fffff" in result.stdout,result
                if len(sys.argv)==1:
                    assert "exits=30 " in result.stderr and "paths=1 " in result.stderr,result
        print(f"sequence limit={limit} wall={statistics.median(samples):.5f}s",result.stderr.splitlines()[-1])

# Vary length, terminator representation, and buffer size for comparison against sequential execution.
for label, body in [
    ("full", "char a[4096]; memset(a,1,4096); A(strnlen(a,4096)==4096);"),
    ("short", "char a[4096]; memset(a,1,4096); __CPROVER_assume(n<4); A(strnlen(a,n)==n);"),
    ("last", "char a[4096]; memset(a,1,4096); a[4095]=0; A(strlen(a)==4095);"),
    ("symbol", "char a[8192]; memset(a,1,8192); size_t i=5000+n%1024; a[i]=0; A(strlen(a)==i);"),
    ("long", "char a[1048576]; memset(a,1,sizeof a); memset(a+124519,0,800000); A(strlen(a)==124519);"),
]:
    with tempfile.TemporaryDirectory() as work:
        src = Path(work)/"scan.c"
        src.write_text('#include <string.h>\n#define A(x) __CPROVER_assert(x,"scan")\nvoid check(size_t n){' + body + '}')
        samples = []
        for _ in range(9):
            with tempfile.TemporaryDirectory() as cwd:
                start = time.perf_counter()
                p = subprocess.run([tmc,"--engine","independent","--stats",src,"check"],
                                   cwd=cwd,capture_output=True,text=True,timeout=20)
                samples.append(time.perf_counter()-start)
                assert p.returncode == 0 and "PASS check" in p.stdout,p
                assert " scanSummaries=1 scanBytes=0 " in p.stderr,p
        print(f"scan {label} wall={statistics.median(samples):.5f}s")

# Choose the terminator among 1023 offsets; check both overlapping and disjoint scan/write cases.
for pos, expected in [(6024,0), (5000,10)]:
    samples = []
    for _ in range(9):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work)/"threadscan.c"
            src.write_text("""#include <pthread.h>
#include <string.h>
char a[8192]; size_t n;
void *worker(void *p){__CPROVER_assert(strlen(a)==n,"value");return p;}
void check(size_t x){pthread_t t;n=5001+x%1023; memset(a,1,sizeof a);a[n]=0;
pthread_create(&t,0,worker,0);""" + f"a[{pos}]=1;pthread_join(t,0);}}")
            start = time.perf_counter()
            p = subprocess.run([tmc,"--engine","independent","--stats",src,"check"],
                               cwd=work,capture_output=True,text=True,timeout=20)
            samples.append(time.perf_counter()-start)
            assert p.returncode == expected and ("data race" if expected else "PASS check") in p.stdout,p
            assert "scanBytes=0 " in p.stderr and "residues=0 " not in p.stderr,p
    print(f"threadscan offset={pos} wall={statistics.median(samples):.5f}s")

# Increase only the number of address pairs and confirm synchronization splits and explored paths do not grow.
reference_counts = None
for count in (2, 256, 65536):
    samples = []
    for _ in range(9):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work)/"publication.c"
            src.write_text("""#include <pthread.h>
#include <stdatomic.h>
atomic_uint flag[COUNT];
unsigned payload=7,i,j;
void *worker(void *p){if(atomic_load(&flag[j])) __CPROVER_assert(payload==7,"value");return p;}
void check(unsigned x){pthread_t t;i=x%COUNT;j=(x>>16)%COUNT;
pthread_create(&t,0,worker,0);payload=7;atomic_store(&flag[i],1);pthread_join(t,0);}
""".replace("COUNT",str(count)))
            start = time.perf_counter()
            p = subprocess.run([tmc,"--engine","independent","--stats",src,"check"],
                               cwd=work,capture_output=True,text=True,timeout=20)
            samples.append(time.perf_counter()-start)
            assert p.returncode == 0 and "PASS check" in p.stdout,p
            counts = tuple(int(p.stderr.split(" "+key+"=")[1].split()[0])
                           for key in ("paths","acquireSplits","alternatives"))
            if reference_counts is None:
                reference_counts = counts
            assert counts == reference_counts and counts[1] > 0,p
    print(f"publication count={count} wall={statistics.median(samples):.5f}s "
          f"paths={counts[0]} acquireSplits={counts[1]} alternatives={counts[2]}")

# Even when signal and timeout race, do not enumerate all combinations of wait outcomes.
for count in (1,4,8):
    samples = []
    for _ in range(5):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work)/"wait.c"
            src.write_text("""#include <pthread.h>
#include <time.h>
#include <errno.h>
pthread_cond_t c=PTHREAD_COND_INITIALIZER;
pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
void *run(void *p){pthread_mutex_lock(&m);pthread_cond_signal(&c);pthread_mutex_unlock(&m);return p;}
void check(void){struct timespec d={2147483647,0};pthread_t t;pthread_mutex_lock(&m);pthread_create(&t,0,run,0);
""" + '{int r=pthread_cond_timedwait(&c,&m,&d);__CPROVER_assert(r==0||r==ETIMEDOUT,"allowed");}'*count +
                           'pthread_mutex_unlock(&m);pthread_join(t,0);}')
            start = time.perf_counter()
            p = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","15000",src,"check"],
                               cwd=work,capture_output=True,text=True,timeout=20)
            samples.append(time.perf_counter()-start)
            assert p.returncode == 0 and "PASS check" in p.stdout,p
            steps = int(p.stderr.split(" steps=")[1].split()[0])
            paths = int(p.stderr.split(" paths=")[1].split()[0])
    print(f"timedwait count={count} wall={statistics.median(samples):.5f}s steps={steps} paths={paths}")

# Increasing updates to non-escaping TLS variables must not increase candidate execution orders.
tls_paths = None
for variant,count in (("scalar",1),("scalar",4),("scalar",12),("member",1),("member",6)):
    samples = []
    for _ in range(5):
        with tempfile.TemporaryDirectory() as work:
            src = Path(work)/"tls.c"
            declaration = "unsigned n;" if variant=="scalar" else "struct { unsigned tag, data[4]; } state;"
            ref = "n" if variant=="scalar" else "state.data[i]"
            src.write_text("#include <pthread.h>\n_Thread_local "+declaration+
                           "void update(unsigned i){" + f"++{ref};"*count+
                           f'__CPROVER_assert({ref}=={count},"value");'+"""}
void *worker(void *p){update(2);return p;}
void check(unsigned x){pthread_t t;pthread_create(&t,0,worker,0);update(x%4);pthread_join(t,0);}""")
            start = time.perf_counter()
            p = subprocess.run([tmc,"--engine","independent","--stats",src,"check"],
                               cwd=work,capture_output=True,text=True,timeout=20)
            samples.append(time.perf_counter()-start)
            assert p.returncode == 0 and "PASS check" in p.stdout,p
            paths = int(p.stderr.split(" paths=")[1].split()[0])
            if tls_paths is None:
                tls_paths = paths
            assert paths == tls_paths,p
    print(f"tls {variant} count={count} wall={statistics.median(samples):.5f}s paths={paths}")
