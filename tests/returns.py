"""Verify that merged multiple returns from a function preserve return values and caller-side updates."""
import operator
import os
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(source, expected=0, reference=True, witness=None):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"returns.c"
        path.write_text(source)
        p = subprocess.run([tmc, "--engine", "llvm", "--stats", "--timeout-ms", "10000",
                            path, "check"], cwd=work, text=True, capture_output=True,
                           env=dict(os.environ, PATH="/usr/bin:/bin"))
        assert p.returncode == expected, (source, p)
        if expected == 10:
            assert "Trace for check" in p.stdout, p
            if witness:
                assert witness in p.stdout,p
        if reference:
            other = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "8",
                                    "--unwinding-assertions", "--slice-formula"], cwd=work,
                                   text=True, capture_output=True, timeout=20)
            assert other.returncode == expected, (source, other.stdout[-600:])
        return p.stderr


rows = (root/"build/returns.tsv").read_text().splitlines()[1:]
for row in rows:
    flow, effect, expect = row.split()
    start = {"early": "if(x){", "switch": "switch(x){case 1:",
             "loop": "for(unsigned i=0;i<x;i++){"}[flow]
    left, right, read = {
        "value": ("return 5;", "return 9;", "r"),
        "store": ("*a=5;return 0;", "*a=9;return 0;", "a+r"),
        "pointer": ("*p=a;return 0;", "*p=b;return 0;", "*p+r"),
    }[effect]
    code = f"""unsigned f(unsigned x,unsigned *a,unsigned *b,unsigned **p){{
    {start}{left}}}{right}}}
    void check(unsigned n){{unsigned a=5,b=9,*p=&b;unsigned x=n&1u;
    unsigned r=f(x,&a,&b,&p);
    __CPROVER_assert(({read})==(x?{6 if expect=='leftBad' else 5}:{8 if expect=='rightBad' else 9}),"result");}}"""
    stats = check(code, 0 if expect == "right" else 10)
    if flow in ("switch", "loop"):
        assert re.search(r"returns=[1-9]", stats), stats
print("Return differential cases passed", len(rows))

helper = "unsigned f(unsigned x){switch(x){case 1:return 7;default:return 4;}}"
check(helper + 'void check(unsigned x){unsigned y=f(x&1u);unsigned z=f((x&1u)^1u);'
      '__CPROVER_assert(y+z==11,"separate");}')
check('void f(unsigned x,unsigned *p){switch(x){case 1:*p=7;return;default:*p=2;}}'
      'void check(unsigned x){unsigned y=0;f(x,&y);__CPROVER_assert(y==(x==1?7:2),"void");}')
check('unsigned f(unsigned x){switch(x){case 1:__CPROVER_assume(0);return 1;default:return 2;}}'
      'void check(unsigned x){unsigned y=f(x);__CPROVER_assert(y==2 && x!=1,"pruned");}')
check('unsigned f(unsigned x){switch(x){case 1:__CPROVER_assert(0,"inside");return 1;default:return 2;}}'
      'void check(unsigned x){f(x);}',10)
check('unsigned f(unsigned x){switch(x){case 1:return 1;default:__CPROVER_assume(0);return 2;}}'
      'void check(unsigned x){unsigned y=f(x);__CPROVER_assert(y==2,"parked");}',10)
calls = "".join(f"s+=f((x>>{i})&1u);" for i in range(20))
stats = check(helper + 'void check(unsigned x){unsigned s=0;' + calls +
              '__CPROVER_assert(s>=80 && s<=140,"range");}', reference=False)
assert "ranges=2 " in stats and "returns=20" in stats and int(re.search(r"steps=(\d+)", stats)[1]) < 1000, stats
print("Repeated calls and parked returns passed")

check(helper+'unsigned g(unsigned n){switch(n){case 2:return 42;default:return f(n);}}'
      'void check(unsigned n){unsigned r=g(n);__CPROVER_assert(r==(n==2?42:n==1?7:4),"nested");}')
stats = check('unsigned f(unsigned x){switch(x){case 1:return 1;case 2:return 2;case 3:return 3;default:return 0;}}'
              'void check(unsigned x){unsigned r=f(x);__CPROVER_assert(r==(x<=3?x:0),"multi");}')
assert "returns=3 " in stats, stats
stats = check('unsigned f(unsigned x){switch(x){case 1:__CPROVER_atomic_begin();__CPROVER_atomic_end();'
              'return 1;default:return 2;}}void check(unsigned x){unsigned r=f(x);'
              '__CPROVER_assert(r==(x==1?1:2),"sync");}')
assert "returns=0 " in stats, stats
stats = check('void check(unsigned x){__CPROVER_assume(x<5);for(unsigned j=0;j<6;j++){x++;}'
              '__CPROVER_assert(x<11,"constant");}')
assert "queries=1 " in stats, stats
check('void check(unsigned x){__CPROVER_assume(x<5);for(unsigned j=0;j<10;j++){x++;}}',10)
check('void check(unsigned x){__CPROVER_assume(x<5);for(unsigned j=0;j<6;j++){x++;}'
      '__CPROVER_assert(x<10,"constant bad");}',10)
stats = check('#include <stdlib.h>\nunsigned f(unsigned x,void *p){switch(x){case 1:free(p);return 1;'
              'default:return 2;}}void check(unsigned x){void *p=malloc(4);__CPROVER_assume(p!=0);'
              'unsigned r=f(x,p);if(r==2){free(p);}__CPROVER_assert(r==(x==1?1:2),"lifetime");}')
assert "returns=0 " in stats, stats

if os.uname().sysname == "Darwin":
    for kind in ("mutex", "cond"):
        stats = check(f"""#include <pthread.h>
#include <string.h>
pthread_{kind}_t m=PTHREAD_{kind.upper()}_INITIALIZER;
void f(unsigned x){{switch(x){{case 1:return;default:memset(&m,0,sizeof m);}}}}
void check(unsigned x){{f(x);__CPROVER_assume(x==1);pthread_{kind}_init(&m,0);}}""", 10, False)
        assert "returns=0 " in stats, stats
stats = check("""#include <pthread.h>
pthread_mutex_t a=PTHREAD_MUTEX_INITIALIZER,b=PTHREAD_MUTEX_INITIALIZER;
pthread_mutex_t *f(unsigned x){switch(x){case 1:return &a;default:return &b;}}
void check(unsigned x){pthread_mutex_unlock(f(x));}""", 10, False)
assert "returns=0 " in stats, stats
print("Constant branches, lifetime and synchronization checks passed")

for row in (root/"build/range.tsv").read_text().splitlines()[1:]:
    op, comparison, bound = row.split()
    symbol = {"le": "<=", "lt": "<", "ge": ">=", "gt": ">"}[comparison]
    sign = {"add": "+", "sub": "-", "mul": "*"}[op]
    values = [getattr(operator, op)(a,b) for a in (8,12) for b in (1,3)]
    threshold = {"low": min(values), "high": max(values), "past": max(values)+1}[bound]
    good = all(getattr(operator, comparison)(value,threshold) for value in values)
    stats = check(f'void check(unsigned x,unsigned y){{unsigned a=x?8:12,b=y?1:3;'
                  f'__CPROVER_assert(a{sign}b {symbol} {threshold}u,"bound");}}', 0 if good else 10)
    if good:
        assert "ranges=1 " in stats, stats
check('void check(unsigned x){unsigned y=x?4294967295u:1u;__CPROVER_assert(y+1u>0,"wrap");}',10)
check('void check(unsigned x){unsigned y=x?0u:2u;__CPROVER_assert(y-1u<3u,"underflow");}',10)
check('void check(unsigned x){int y=x?-1:1;__CPROVER_assert(y>=0,"signed");}',10)
print("Range comparison cases passed")
check('void check(unsigned x){unsigned y=x?1u:3u;__CPROVER_assert(y+1u!=2u,"equal");}',10)
check('void check(unsigned x){unsigned y=x?1u:3u;__CPROVER_assert(y+1u!=4u,"equal");}',10)

rows = (root/"build/exits.tsv").read_text().splitlines()[1:]
for row in rows:
    update,direction,verdict=row.split()
    head = "unsigned i=0;i<n;++i" if direction=="up" else "unsigned i=5;i>5-n;--i"
    index = "i" if direction=="up" else "5-i"
    init,body,result = {
        "scalar":("unsigned v=0;", "v+=3;", "v==3*n"),
        "array":("unsigned a[5]={0};",f"a[{index}]=1;",
                 " && ".join(f"a[{i}]==(n>{i})" for i in range(5))),
        "pointer":("unsigned a[6]={0,1,2,3,4,5},*p=a;","++p;","*p==n"),
    }[update]
    wrong = {"pass":6,"zero":0,"middle":2,"last":5}[verdict]
    stats = check(f'void check(unsigned n){{__CPROVER_assume(n<=5);{init}for({head}){{{body}}}'
                  f'__CPROVER_assert(({result}) && n!={wrong},"exit");}}',0 if verdict=="pass" else 10)
    assert "exits=5 " in stats and "paths=1 " in stats,stats
print("Loop exit differential cases passed",len(rows))

stats = check('void check(unsigned n){__CPROVER_assume(n<5);unsigned x=0;'
              'while(x<n){__CPROVER_atomic_begin();x++;__CPROVER_atomic_end();}'
              '__CPROVER_assert(x==n,"atomic");}')
assert "exits=0 " in stats,stats
check('void check(unsigned n){__CPROVER_assume(n<=2);unsigned i=0;'
      'while(i<n){__CPROVER_assume(i<1);i++;}__CPROVER_assert(i!=0,"kept");}',10)
check('void check(unsigned n){__CPROVER_assume(n<=5);unsigned i=0;'
      'while(i<n){__CPROVER_assert(i!=3,"inside");++i;}}',10)
check('void check(unsigned n){__CPROVER_assume(n<=9);unsigned i=0;while(i<n)++i;}',10)
check('void check(unsigned n){__CPROVER_assume(n<=4);unsigned i=0;'
      'while(i<n){if(i==2)break;++i;}__CPROVER_assert(i==(n<2?n:2),"break");}')
sequence = 'void check(unsigned n){unsigned sum=0;'+''.join(
    f'for(unsigned j=0;j<((n>>{2*i})&3);++j)sum++;' for i in range(10))
stats = check(sequence+'__CPROVER_assert(sum<=30,"many");}',reference=False)
assert "paths=1 " in stats and "exits=30 " in stats,stats
assert int(re.search(r"ranges=(\d+)",stats)[1]) >= 1 and int(re.search(r"queries=(\d+)",stats)[1]) <= 60,stats
assert int(re.search(r"forwarded=(\d+)",stats)[1])>=141,stats
stats = check(sequence+'__CPROVER_assert(sum<30,"last");}',10,False,"n.0 = #x000fffff")
assert "queries=60 " in stats, stats
# Catch interior violations without reporting candidates excluded by assumptions.
check(sequence+'__CPROVER_assert(n!=42,"interior");}',10,False,"n.0 = #x0000002a")
check(sequence+'__CPROVER_assume(n!=0);__CPROVER_assert(n!=0,"excluded");}',reference=False)
stats = check('#include <stdlib.h>\nvoid check(unsigned n){__CPROVER_assume(n<=1);'
              'unsigned *p=malloc(sizeof(unsigned));__CPROVER_assume(p!=0);'
              'for(unsigned i=0;i<n;i++){free(p);}if(n==0)free(p);}')
assert "exits=0 " in stats,stats
print("Loop exit scheduling and sequential loops passed")

# Cross-check interval-decided cases against CBMC, testing both equalities and inequalities inside the interval.
sources = {
    "mask": ("(x & 31u)", 0, 31),
    "shift": ("(x >> 27)", 0, 31),
    "byte": ("(unsigned char)x", 0, 255),
    "remainder": ("(x % 31u)", 0, 30),
    "negative": ("(x ? -30 : -2)", -30, -2),
    "crossing": ("(x ? -1 : 1)", -1, 1),
}
for row in (root/"build/interval.tsv").read_text().splitlines()[1:]:
    kind, comparison, boundary = row.split()
    term, lo, hi = sources[kind]
    value = {"below":lo-1,"low":lo,"middle":(lo+hi)//2,"high":hi,"above":hi+1}[boundary]
    symbol = {"lt":"<","le":"<=","gt":">","ge":">=","eq":"==","ne":"!="}[comparison]
    values = (lo, hi) if lo < 0 else range(lo, hi+1)
    good = all(getattr(operator, comparison)(x, value) for x in values)
    stats = check(f'void check(unsigned x){{int y={term};__CPROVER_assert(y {symbol} {value},"limit");}}',
                  0 if good else 10)
    if good and kind != "crossing":
        assert "ranges=1 " in stats, (row, stats)
check('void check(unsigned long long x){__CPROVER_assert((x>>63)<=1,"top");}')
check('void check(unsigned long long x){__CPROVER_assert((x>>63)==0,"top");}', 10)
check('void check(unsigned x){unsigned y=(x&7)+4294967294u;__CPROVER_assert(y>0,"wrap");}',10)
check('void check(unsigned x){unsigned y=(x&7)+4294967294u;__CPROVER_assert((y&3)<=3,"mask");}')
print("Signed, unsigned and equality interval cases passed")

# Split all 32 bits into independent 2-bit loop counts and check against the unique maximum.
full = sequence + "".join(f'for(unsigned j=0;j<((n>>{2*i})&3);++j)sum++;' for i in range(10,16))
for limit, status in [(48,0),(47,10)]:
    stats = check(full+f'__CPROVER_assert(sum<={limit},"many");}}', status, witness="n.0 = #xffffffff")
    assert "paths=1 " in stats and "exits=48 " in stats and "queries=96 " in stats, stats
print("All 32 input bits covered by 16 loop exits")
