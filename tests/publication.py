"""Select sequentially consistent atomic targets via symbolic input and check publication timestamp propagation."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()


def check(writer, reader, race=False, setup="", after="", count=2, error=None):
    source = f"""#include <pthread.h>
#include <stdatomic.h>
#include <string.h>
#define A(c) __CPROVER_assert(c,"value")
atomic_uint flag[{count}];
unsigned payload=7, i, j;
void *worker(void *p){{ {reader} return p; }}
void check(unsigned x){{ pthread_t t; {setup}
    pthread_create(&t,0,worker,0);
    {writer}
    pthread_join(t,0);
    {after}
}}"""
    with tempfile.TemporaryDirectory() as work:
        src = Path(work)/"pub.c"
        src.write_text(source)
        p = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","15000",src,"check"],
                           cwd=work,env=dict(os.environ,PATH="/usr/bin:/bin"),
                           capture_output=True,text=True,timeout=20)
        out = p.stderr+p.stdout
        assert p.returncode == (10 if race or error else 0), (source,out)
        assert (error or ("data race" if race else "PASS check")) in out, (source,out)
        return out


for row in (root/"build/publication.tsv").read_text().splitlines()[1:]:
    publish, observe, address, match = row.split()
    w = "0" if address=="fixedWriter" else "i"
    r = "0" if address=="fixedReader" else "j"
    setup = "i=x&1; j=(x>>1)&1;"
    if match != "either":
        setup += f'__CPROVER_assume({w}{"==" if match=="same" else "!="}{r});'
    writer = "payload=7;" + {
        "store":f"atomic_store(&flag[{w}],1);",
        "exchange":f"A(atomic_exchange(&flag[{w}],1)==0);",
        "fetch":f"A(atomic_fetch_add(&flag[{w}],1)==0);",
        "cas":f"unsigned e=0; A(atomic_compare_exchange_strong(&flag[{w}],&e,1));",
    }[publish]
    reader = {
        "load":f"unsigned v=atomic_load(&flag[{r}]);",
        "fetch":f"unsigned v=atomic_fetch_add(&flag[{r}],0);",
        "fail":f"unsigned v=2; A(!atomic_compare_exchange_strong(&flag[{r}],&v,3));",
    }[observe]
    # On mismatch, intentionally read without synchronization; even equal values cause a data race.
    reader += f"if(v || {w}!={r}) A(payload==7);"
    check(writer,reader,match!="same",setup)

setup = "i=x&1;"
check("payload=7; atomic_store(&flag[i],1);",
      "if(atomic_load(&flag[0])) A(payload==7);",setup=setup)
check("payload=7; atomic_store(&flag[0],1);",
      "if(atomic_load(&flag[i])) A(payload==7);",setup=setup)
check("atomic_store(&flag[i],1);","atomic_fetch_add(&flag[i],1);",setup=setup,
      after="unsigned v=atomic_load(&flag[i]); A(v==1 || v==2);")
check("atomic_store(&flag[i],1);","atomic_fetch_add(&flag[i],1);",setup=setup,
      after="A(atomic_load(&flag[i])==1);",error="assertion")
check("payload=7; atomic_store(&flag[0],1);",
      "atomic_store(&flag[i],1); if(atomic_load(&flag[0])) A(payload==7);",True,setup)
check("atomic_store(&flag[0],1); memset(&flag[i],0,sizeof(flag[0]));","",setup=setup,
      after="A(atomic_load(&flag[0])==i);")
check("atomic_store(&flag[i],1); memset(&flag[0],0,sizeof(flag[0]));","",setup=setup,
      after="A(atomic_load(&flag[i])==i);")
check("atomic_store(&flag[i],1);","memset(&flag[0],0,sizeof(flag[0]));",True,setup)
check("atomic_store(&flag[i],1);","memset(&flag[0],0,sizeof(flag[0]));",setup=setup+"__CPROVER_assume(i);")
# Changing the number of addresses does not change execution orders or synchronization target kinds.
paths = []
for count in (2, 65536):
    out = check("payload=7; atomic_store(&flag[i],1);",
                "if(atomic_load(&flag[j])) A(payload==7);",
                setup=f"i=x%{count}; j=(x>>16)%{count};",count=count)
    paths.append(int(re.search(r" paths=(\d+)",out)[1]))
assert paths[0]==paths[1], paths

# When two publications target the same address, acquire the timestamp of the last publication.
check("atomic_store(&flag[i],1); payload=7; atomic_store(&flag[j],2);",
      "if(atomic_load(&flag[i])==2) A(payload==7);",setup="i=x&1; j=(x>>1)&1;")
check("payload=7; atomic_store(&flag[i],1); atomic_store(&flag[0],2);",
      "if(atomic_load(&flag[1])) A(payload==7);",setup=setup)
check("payload=7; atomic_store(&flag[0],1); atomic_store(&flag[i],2);",
      "if(atomic_load(&flag[0])) A(payload==7);",setup=setup)
check("atomic_store(&flag[i],1); payload=7; atomic_store(&flag[1-i],2);",
      "if(atomic_load(&flag[i])==1) A(payload==7);",True,setup)
# Reading the second publication requires resuming the instruction on the path that mismatched the first.
out = check("atomic_store(&flag[0],1); atomic_store(&flag[1],2);",
            "unsigned v=atomic_load(&flag[i]); A(v!=2);",setup=setup,error="assertion")
assert int(re.search(r" acquireSplits=(\d+)",out)[1]) > 0, out
check("payload=7; atomic_store(&flag[0],1);",
      "atomic_store(&flag[i],2); if(atomic_load(&flag[0])==1) A(payload==7);",setup=setup)
print("Symbolic publication and acquisition passed",paths)
