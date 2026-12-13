"""Verify custom array summaries, loop-carried dependencies, and counterexamples."""
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

root=Path(__file__).resolve().parents[1]
tmc=Path(os.environ.get("TMC_NATIVE_TEST",root/"build/tmc")).resolve()

def check(body,code=0,reference=True,induct=True):
    with tempfile.TemporaryDirectory() as work:
        path=Path(work)/"case.c"
        path.write_text("void f(unsigned x,unsigned y){"+body+"}")
        args=[tmc,"--engine","native","--stats","--timeout-ms","10000","--unwind","10"]
        if induct:
            args.append("--induct")
        p=subprocess.run([*args,path,"f"],cwd=work,capture_output=True,text=True,
                         env=dict(os.environ,PATH="/usr/bin:/bin"))
        assert p.returncode==code and "timeout" not in p.stderr,(body,p)
        if code:
            assert not list((Path(work)/".tmc").glob("*.native"))
        if reference:
            r=subprocess.run(["cbmc",path,"--function","f","--unwind","10","--unwinding-assertions",
                              "--slice-formula"],cwd=work,capture_output=True,text=True,timeout=20)
            assert r.returncode==code,(body,r.stdout[-600:],r.stderr)
        return p.stdout+p.stderr

rows=(root/"build/arrays.tsv").read_text().splitlines()[1:]
for row in rows:
    pattern,kind,read,result=row.split()
    head="unsigned a[8]={0};unsigned b[8]={1,2,3,4,5,6,7,8};"
    loop={"reverse":"unsigned i=8;i>0;--i","even":"unsigned i=0;i<8;i+=2u"}.get(pattern,"unsigned i=0;i<8;++i")
    pos="i-1u" if pattern=="reverse" else "i"
    val={"index":f"x+({pos})","copy":f"b[{pos}]","add":"y"}[kind]
    op="+=" if kind=="add" else "="
    stmt=f"a[{pos}]{op}{val};"
    if pattern=="branch":
        stmt="if(i<4u){"+stmt+"}"
    body=head+f"for({loop}){{{stmt}}}"
    expect={"index":"x+j","copy":"j+1u","add":"y"}[kind]
    condition={"even":"(j&1u)==0u","branch":"j<4u"}.get(pattern,"1u")
    test=f'__CPROVER_assert(a[j]{"==" if result=="valid" else "!="}({expect})*({condition}),"value");'
    body+=("unsigned j=x%8u;"+test if read=="selected" else "for(unsigned j=0;j<8;j++){"+test+"}")
    out=check(body,0 if result=="valid" else 10)
    if result=="valid":
        assert "arrays=1" in out,out
print("Array differential cases passed",len(rows),flush=True)

check('unsigned a[4]={1,2};a[2]=x; if(y){a[1]++;}else{++a[0];}'
      '__CPROVER_assert(a[2]==x && a[3]==0 && a[1]==2u+(y!=0u),"branch");')
check('unsigned a[4];a[x%4u]=y;__CPROVER_assert(a[x%4u]==y,"index");')
assert "@array.a" in check('unsigned a[4];__CPROVER_assert(a[0]==0,"unconstrained");',10)
check('unsigned a[2]={0};__CPROVER_assert(x>=2u || a[x]==0,"guard");')
for case in ['a[x]=1u;','__CPROVER_assert(a[x]==a[x],"access");','a[4]++;',
             'for(unsigned i=0;i<=4;i++){a[i]=i;}']:
    assert "bounds" in check("unsigned a[4]={0};"+case,10)
check('unsigned a[4]={0};for(unsigned i=0;i<4;++i){a[i]=x;a[i]+=i;'
      '__CPROVER_assert(a[i]==x+i,"same");}__CPROVER_assert(a[3]==x+3u,"last");')
check('unsigned a[4]={0};for(unsigned i=1;i<4;++i){a[i]=a[i-1u]+1u;}'
      '__CPROVER_assert(a[3]==1u,"dependency");',10)
check('unsigned a[4]={0};for(unsigned i=1;i<4;++i){a[i]=a[i-1u]+1u;'
      '__CPROVER_assert(a[i]==i,"dependency");}')
check('unsigned a[4]={0};for(unsigned i=0;i<4;++i){a[i%2u]=i;}',124,False)
check('unsigned a[4]={0};for(unsigned i=0;i<3;++i){a[i]=i;a[i+1u]=i;}',124,False)
check('unsigned a[4]={0};for(unsigned i=0;i<0;++i){a[i]=1;}__CPROVER_assert(a[0]==0,"empty");')
check('unsigned a[4]={0};unsigned s=x;for(unsigned i=0;i<4;++i){a[i]=s;s+=i;}'
      '__CPROVER_assert(a[3]==x+3u && s==x+6u,"scalar");')
check('unsigned a[1000000]={0};for(unsigned i=0;i<1000000u;++i){a[i]=i;}'
      '__CPROVER_assert(a[x%1000000u]==x%1000000u,"all");',reference=False)
check('unsigned a[1000000];for(unsigned i=0;i<1000000u;++i){a[i]=i;}',10,False,False)
check('unsigned a[8]={0};__CPROVER_assume(x<=8u);for(unsigned i=0;i<x;i++){a[i]=i+1u;}'
      'for(unsigned j=0;j<8;j++){__CPROVER_assert(a[j]==(j+1u)*(j<x),"prefix");}')
check('unsigned a[8]={0};for(unsigned i=0;i<4;i++){a[i*2u+1u]=i+2u;}'
      '__CPROVER_assert(a[7]==5 && a[6]==0,"stride");')
check('unsigned a[4]={0};for(unsigned i=0;i<4;i++){a[i]=x;'
      '__CPROVER_assert(i!=3u || a[i]!=x,"late");}',10)
check('unsigned a[4]={0};while(x<4u){a[x]=x;++x;}__CPROVER_assert(x>=4u,"end");')
print("Array bounds, in-place updates, dependences and large ranges passed")
# Run forward and reverse CBMC cross-checks in independent working directories.
with ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(check,[
        'unsigned a[8]={0};a[0]=x;for(unsigned i=1;i<8;++i){a[i]=a[i-1u]+y;}'
      '__CPROVER_assert(a[7]==x+7u*y,"dependent");',
        'unsigned a[8]={0};a[7]=x;for(unsigned i=7;i>0;--i){a[i-1u]=a[i]-y;}'
      '__CPROVER_assert(a[0]==x-7u*y,"reverse");',
    ]))
check('unsigned a[1000000]={0};a[0]=x;for(unsigned i=1;i<1000000;++i){a[i]=a[i-1u]+1u;}'
      '__CPROVER_assert(a[999999u]==x+999999u,"prefix");',reference=False)
check('unsigned a[8]={0};for(unsigned i=1;i<8;i++){a[i]=a[i-1u]+1u;'
      '__CPROVER_assert(a[i]<7u,"late");}',10)
check('unsigned a[8]={0};for(unsigned i=1;i<8;i++){a[i]=a[i-1u]+1u+(i==5u);}'
      '__CPROVER_assert(a[7]==7u,"unstable");',124,False)
check('unsigned a[8]={0};for(unsigned i=1;i<8;i++){if(a[i-1u]==0){a[i]=1;}}'
      '__CPROVER_assert(a[2]==1,"guard changes");',124,False)
check('unsigned a[8]={0};unsigned s=0;for(unsigned i=1;i<8;i++){s+=a[i-1u];a[i]=i;}'
      '__CPROVER_assert(s==0,"scalar affected");',124,False)
print("Dependent array prefixes passed")
check('unsigned a[5]={0};for(unsigned i=1;i<4;++i){a[i+a[i-1u]]=1u;}'
      '__CPROVER_assert(a[2]==1u,"index changed");',124,False)
check('unsigned a[10]={0};for(unsigned i=0;i<4;++i){a[i*i]=i;}',124,False)
with tempfile.TemporaryDirectory() as work:
    path=Path(work)/"cache.c"
    args=[tmc,"--engine","native","--induct",path,"f"]
    for n,code,status in [(4,0,"PASS"),(4,0,"HIT"),(3,10,"FAIL")]:
        path.write_text('void f(void){unsigned a[4]={0};for(unsigned i=0;i<'+str(n)+
                        'u;++i){a[i]=i;}__CPROVER_assert(a[3]==3,"after edit");}')
        p=subprocess.run(args,cwd=work,capture_output=True,text=True)
        assert p.returncode==code and status in p.stdout,p
check('unsigned a[4]={1};for(unsigned i=0;i<5;i++){a[0]+=i;}'
      '__CPROVER_assert(a[0]==11u && a[1]==0,"sum");')
check('unsigned a[8]={0};for(unsigned i=0;i<1000000;++i){a[x%8u]+=y;}'
      '__CPROVER_assert(a[x%8u]==1000000u*y,"accumulate");',reference=False)
check('unsigned a[2]={1,3};for(unsigned i=0;i<5;i++){if(x){a[1]+=1u;}}'
      '__CPROVER_assert(a[1]==3u+5u*(x!=0u),"update");')
check('unsigned a[2]={1,3};for(unsigned i=0;i<5;i++){a[1]+=1u;'
      '__CPROVER_assert(a[1]<8u,"late");}',10)
check('unsigned a[2]={1,3};for(unsigned i=0;i<5;i++){a[i==3u]=i;}'
      '__CPROVER_assert(a[1]==0,"index changes");',124,False)
check('unsigned a[2]={1,3};for(unsigned i=0;i<x;i++){a[1]=i;}'
      '__CPROVER_assert(x!=0u || a[1]==3u,"empty");',reference=False)
print("Constant location and guarded accumulation passed")
check('unsigned a[1]={0};for(unsigned i=0;i<5;++i){if(i!=3u){++a[0];}}'
      '__CPROVER_assert(a[0]==5u,"skipped");',124,False)
