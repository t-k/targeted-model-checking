"""Cross-check stop-position reads, synchronization, and symbolic half-open ranges in both execution orders."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(reader, writer, race, setup="", order="race", size=16, reverse=False):
    if order == "mutex":
        def lock(body):
            return "pthread_mutex_lock(&m);" + body + "pthread_mutex_unlock(&m);"
        reader, writer = lock(reader), lock(writer)
    if reverse:
        reader, writer = writer, reader
    join = "pthread_join(t,0);"
    main = join + writer if order == "join" else writer + join
    source = f"""#include <pthread.h>
#include <string.h>
#include <stdlib.h>
extern void *reallocarray(void *,size_t,size_t);
char *heap;
#define A(x) __CPROVER_assert(x,"value")
char a[{size}], b[{size}];
size_t n;
pthread_mutex_t m=PTHREAD_MUTEX_INITIALIZER;
void *worker(void *p){{ {reader} return p; }}
void check(size_t x){{ pthread_t t; {setup}
    pthread_create(&t,0,worker,0); {main}
}}"""
    with tempfile.TemporaryDirectory() as work:
        src = Path(work)/"scan.c"
        src.write_text(source)
        p = subprocess.run([tmc,"--engine","independent","--stats","--timeout-ms","15000",src,"check"],
                           cwd=work,env=dict(os.environ,PATH="/usr/bin:/bin"),
                           capture_output=True,text=True,timeout=20)
        out = p.stderr+p.stdout
        assert p.returncode == (10 if race else 0), (source,out)
        assert ("data race" if race else "PASS check") in out, (source,out)
        return out


for row in (root/"build/threadscan.tsv").read_text().splitlines()[1:]:
    op, write, order, size = row.split()
    k = 5 if size=="small" else 6000
    pos = {"inside":1, "last":k, "after":k+1}[write]
    setup = f"memset(a,1,sizeof a); memset(b,1,sizeof b); a[{k}]=b[{k}]=0;"
    reader = {
        "strlen":f"A(strlen(a)=={k});",
        "strnlen":f"A(strnlen(a,sizeof a)=={k});",
        "strcmp":"A(strcmp(a,b)==0);",
        "strncmp":"A(strncmp(a,b,sizeof a)==0);",
        "strchr":f"A(strchr(a,0)==a+{k});",
        "memchr":f"A(memchr(a,0,sizeof a)==a+{k});",
        "memcmp":f"A(memcmp(a,b,{k+1})==0);",
    }[op]
    dest = "b" if op in ("memcmp","strcmp","strncmp") else "a"
    check(reader,f"{dest}[{pos}]={int(pos!=k)};",order=="race" and pos<=k,setup,order,k+4)

for reverse in (False, True):
    # Does not read the second byte when n is 0 or 1; reads it when n is 2.
    for bound in (1,3):
        check("A(strnlen(a,n)==n);","a[1]=1;",bound==3,
              f"n=x%{bound+1}; memset(a,1,sizeof a);",reverse=reverse)
    check("A(!memchr(a,1,n));","a[3]=0;",False,"n=x%4;",reverse=reverse)
    check("A(!memcmp(a,a,n));","a[3]=0;",True,"n=x%5;",reverse=reverse)
    check("A(strlen(a)<=5);","a[5]=0;",True,
          "memset(a,1,5); a[2]=x&1;",reverse=reverse)
    check("A(strlen(a)<=5);","a[6]=0;",False,
          "memset(a,1,5); a[2]=x&1;",reverse=reverse)
    check("A(a[n]==0);","a[3]=0;",True,"n=x%4;",reverse=reverse)
    check("A(a[n]==0);","a[4]=0;",False,"n=x%4;",reverse=reverse)
    check("A(strlen(a+n)==0);","a[2]=0;",True,"n=x%4;",reverse=reverse)
    check("A(strlen(a+n)==0);","a[4]=0;",False,"n=x%4;",reverse=reverse)
    check("memcpy(b,a,n);","a[2]=0;",True,"n=x%4;",reverse=reverse)
    check("memcpy(b,a,n);","b[3]=0;",False,"n=x%4;",reverse=reverse)
    check("A(!memchr(a,1,n));","memset(a+n,0,16-n);",False,"n=x%16;",reverse=reverse)
    check("A(!memchr(a,1,n));","memset(a+n-1,0,1);",True,"n=x%15+1;",reverse=reverse)
    check("A(!memchr(a,1,n));","A(!memchr(a,1,n));",False,"n=x%16;",reverse=reverse)
    check("A(!memchr(a,1,n));","memset(a,0,n);",False,"n=x%16;",order="join",reverse=reverse)
    check("A(!memchr(a,1,n));","memset(a,0,n);",False,"n=x%16;",order="mutex",reverse=reverse)

for pos in (5000, 6024):
    out = check("A(strlen(a)==n);",f"a[{pos}]=1;",pos==5000,
                "n=5001+x%1023; memset(a,1,sizeof a); a[n]=0;",size=8192)
    assert int(out.split("scanSummaries=")[1].split()[0]) > 0 and "scanBytes=0 " in out, out

check("A(__builtin_object_size(a+4,0)==12);","b[1]=1;",False)
check("A(__builtin_dynamic_object_size(a+n,0)==16-n);","b[2]=1;",False,"n=x%16;")
alloc = "heap=malloc(1+(x&7)); __CPROVER_assume(heap!=0); heap[0]=1;"
check("A(heap[0]==1);","A(reallocarray(heap,x,2)==0);",False,
      alloc+"__CPROVER_assume(x>((size_t)-1)/2);")
check("free(heap);","A(heap[0]==1);",True,alloc)
check("free(heap);","A(heap[0]==1);",False,alloc,order="join",reverse=True)
check("A(heap[0]==1);","A(reallocarray(heap,x,2)==0);",False,
      "heap=malloc(8); __CPROVER_assume(heap!=0); heap[0]=1; __CPROVER_assume(x>((size_t)-1)/2);")

# Ignoring non-modulo occurrences of the dividend misses races triggered by inputs >= 1023.
check("A(a[n]==0);","a[0]=0;",True,"__CPROVER_assume(x==1023); n=x%1023;",size=1024)
check("A(a[n]==0);","a[x%5]=0;",True,"__CPROVER_assume(x==35); n=x%7;")
check("A(a[n]==0);","a[0]=0;",False,"__CPROVER_assume(x==1024); n=x%1023;",size=1024)
out = check("A(a[n]==0);","a[1019]=0;",True,"n=x%1023;",size=1024)
assert "x.0 = #x00000000000003fb" in out and "residues=0 " not in out and "residues=" in out, out
# When the same input is used with two divisors, counterexamples can lie outside the representative range.
check("A(a[n]==0);","a[x%5]=0;",True,"n=x%7; __CPROVER_assume(x>7 && x<40);")
check("A(a[n]==0);","a[0]=0;",True,"n=x%7; __CPROVER_assume(x>=7 && x<10);")
check("A(a[n]==0);","a[0]=0;",False,"n=x%7; __CPROVER_assume(x>=8 && x<10);")
print("Concurrent scans and symbolic access ranges passed")
