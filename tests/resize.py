"""Check preserved values and region lifetimes across realloc success and failure."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(body, code=0, reference=True, reason=None):
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)/"resize.c"
        source.write_text('#include <stdlib.h>\nvoid check(unsigned n){' + body + '}')
        args = [tmc, "--engine", "independent", "--timeout-ms", "15000", source, "check"]
        p = subprocess.run(args, cwd=tmp, env=dict(os.environ, PATH="/bin:/usr/bin"),
                           capture_output=True, text=True, timeout=20)
        assert p.returncode == code, (body,p)
        assert {0:"PASS check", 10:"Trace for check", 124:"UNKNOWN"}[code] in p.stdout+p.stderr, (body,p)
        if reason:
            assert reason in p.stdout+p.stderr, (body,p)
        if reference:
            r = subprocess.run(["cbmc", source, "--function", "check", "--unwind", "8",
                                "--unwinding-assertions", "--slice-formula"], cwd=tmp,
                               capture_output=True, text=True, timeout=20)
            assert r.returncode == code, (body,r.stdout[-800:],r.stderr)


rows = (root/"build/resize.tsv").read_text().splitlines()[1:]
for row in rows:
    initial, size, outcome, prop = row.split()
    kind = "unsigned **" if initial == "pointer" else "unsigned *"
    alloc = "calloc(4,4)" if initial == "zero" else "malloc(16)"
    count = {"smaller":"8", "equal":"16", "larger":"32", "symbolic":"8+(n&15u)"}[size]
    body = f'{kind}p={alloc};__CPROVER_assume(p!=0);'
    body += {"scalar":"p[1]=n;", "pointer":"p[0]=&n;", "zero":""}[initial]
    body += f'{kind}q=realloc(p,{count});'
    if outcome == "success":
        body += "__CPROVER_assume(q!=0);"
        active = "q"
    else:
        body += "__CPROVER_assume(q==0);"
        active = "p"
    value = f'*{active}[0]' if initial == "pointer" else f'{active}[1]'
    want = "0" if initial == "zero" else "n"
    test = "==" if prop == "preserved" else "!="
    check(body+f'__CPROVER_assert({value}{test}{want},"prefix");free({active});',
          0 if prop == "preserved" else 10)
print("Resize differential cases passed",len(rows),flush=True)

check('unsigned *q=realloc(0,4);if(q){*q=n;__CPROVER_assert(*q==n,"new");free(q);}')
base = 'unsigned *p=malloc(16);__CPROVER_assume(p!=0);p[3]=n;'
check(base+'unsigned *q=realloc(p,4);if(q)free(p);',10,False,"invalid free")
check(base+'unsigned *q=realloc(p,4);if(!q)__CPROVER_assert(p[3]==n,"failure");')
check(base+'unsigned *q=realloc(p,4);if(q)__CPROVER_assert(q[1]==0,"end");',10,False)
check(base+'unsigned *q=realloc(p,32);if(q){q[7]=3;__CPROVER_assert(q[7]==3,"new");free(q);}')
check(base+'free(p);realloc(p,8);',10,False,"invalid realloc")
check(base+'realloc(p+1,8);',10,False,"invalid realloc")
check('realloc(&n,8);',10,False,"invalid realloc")
check(base+'unsigned *q=realloc(p,0);if(q)free(q);',reference=False)
check(base+'unsigned *q=realloc(p,0);if(!q)free(p);',10,False,"invalid free")
check(base+'unsigned *q=realloc(p,0);if(q)*q=1;',10,False)
# Do not resurrect values lost on shrink after growing again; treat newly grown bytes as unspecified.
check(base+'unsigned *q=realloc(p,4);__CPROVER_assume(q!=0);'
      'unsigned *r=realloc(q,16);if(r)__CPROVER_assert(r[3]==n,"tail");',10,False,"assertion")
check(base+'unsigned *q=malloc(16);__CPROVER_assume(q!=0);q[3]=5;'
      'unsigned *r=realloc(n?p:q,24);if(r){__CPROVER_assert(r[3]==(n?n:5),"selected");'
      '__CPROVER_assert((n?q:p)[3]==(n?5:n),"other");free(n?q:p);free(r);}',reference=False)
print("Resize lifetime, zero length, symbolic aliases and regrowth passed")

# Distinguish variants that free on failure from variants that preserve the original region on product overflow.
def variant(body, code=0, reason=None):
    check('extern void *reallocarray(void *,size_t,size_t);'
          'extern void *reallocf(void *,size_t);'+base+body, code, False, reason)


variant('unsigned *q=reallocf(p,24);if(q){__CPROVER_assert(q[3]==n,"copy");free(q);}')
variant('unsigned *q=reallocf(p,24);if(!q)free(p);',10,"invalid free")
variant('unsigned *q=reallocarray(p,6,4);if(q){q[5]=1;__CPROVER_assert(q[3]==n,"copy");free(q);}'
        'else{__CPROVER_assert(p[3]==n,"old");free(p);}')
variant('unsigned *q=reallocarray(p,(size_t)1<<63,2);'
        '__CPROVER_assert(q==0 && p[3]==n,"overflow");free(p);')
variant('size_t count=n?4:((size_t)1<<63);unsigned *q=reallocarray(p,count,4);'
        'if(!n)__CPROVER_assert(!q && p[3]==0,"overflow");'
        'if(q){__CPROVER_assert(n && q[3]==n,"copied");free(q);}else free(p);')
variant('unsigned *q=reallocarray(p,2,4);if(q)q[2]=n;',10)
print("Resize variants passed")
check('unsigned a=3,b=4;unsigned *p=n?&a:&b;'
      'if(n)*p=5;else *p=6;__CPROVER_assert(a==(n?5:3)&&b==(n?4:6),"merge");')
check('unsigned a=3,b=4;unsigned *p=n?&a:&b;'
      'if(n)*p=5;else *p=6;__CPROVER_assert(*p==5,"both");',10)
check(base+'unsigned *q=realloc(p,4);__CPROVER_assume(q!=0);free(q);*q=n;',10,False)
check(base+'unsigned *q=realloc(p,4);if(q){*q=n;free(q);}else{p[0]=4;free(p);}')

for size in (16,24):
    check('unsigned **p=malloc(24);__CPROVER_assume(p!=0);p[1]=&n;p[0]=0;'
          f'unsigned **q=realloc(p,{size});'
          'if(q){__CPROVER_assert(q[0]==0 && *q[1]==n,"tag");free(q);}else free(p);')
check('unsigned len=(n&15)+1;unsigned char *p=malloc(len);__CPROVER_assume(p!=0);'
      'p[len-1]=7;unsigned char *q=realloc(p,len+4);if(q){'
      '__CPROVER_assert(q[len-1]==7,"end");q[len+3]=9;free(q);}else free(p);')
check(base+'realloc(p,((size_t)1<<32));',124,False,"allocation exceeds object model")
print("Resize pointer tags, symbolic source and object budget passed")
