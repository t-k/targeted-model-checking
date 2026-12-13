"""Check each label and post-join values under direct unsigned integer checking."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_NATIVE_TEST",root/"build/tmc")).resolve()


def check(source, expected=0, compare=True):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"switch.c"
        path.write_text("void check(unsigned n){"+source+"}")
        for engine in (["native","llvm","cbmc"] if compare else ["native"]):
            if engine=="cbmc":
                args = ["cbmc",path,"--function","check","--unwind","8","--unwinding-assertions","--slice-formula"]
            else:
                args = [tmc,"--engine",engine,"--stats","--timeout-ms","10000",path,"check"]
            p = subprocess.run(args,cwd=work,text=True,capture_output=True,timeout=15)
            assert p.returncode==expected,(source,args,p.stdout[-500:],p.stderr[-500:])
            if engine=="native":
                assert {0:"PASS check",10:"Trace for check",124:"UNKNOWN native"}[expected] in p.stdout+p.stderr,p
                output = p.stdout+p.stderr
        return output


rows = (root/"build/direct_switch.tsv").read_text().splitlines()[1:]
for row in rows:
    shape,effect,expect = row.split()
    decl,target = {"scalar":("unsigned y=x;","y"),"selector":("","x"),
                   "array":("unsigned a[2]={0,0};a[n&1]=x;","a[n&1]")}[effect]
    first = "case 1:"+("case 3:" if shape=="shared" else "")+target+"+=1;"
    if shape!="fall":
        first += "break;"
    second = "case 2:"+target+"+=2;break;"
    default = "" if shape=="implicit" else "default:"+target+"+=4;"
    body = first+(default+second if shape=="middle" else second+default)
    values = [0 if shape=="implicit" else 6 if shape=="middle" else 4,3 if shape=="fall" else 1,2,
              1 if shape=="shared" else 0 if shape=="implicit" else 6 if shape=="middle" else 4]
    if expect!="correct":
        values[1 if expect=="caseBad" else 0]+=1
    source = ("unsigned x=n&3;"+decl+"switch(x){"+body+"}unsigned expected[4]={"+
              ",".join(map(str,values))+"};"+f'__CPROVER_assert({target}==(n&3)+expected[n&3],"value");')
    out = check(source,0 if expect=="correct" else 10)
    assert "joins=0 " not in out,out
print("Direct switch differential cases passed",len(rows),flush=True)

check('switch(n){case 0:break;default:n=8u/n;}__CPROVER_assert(n<=8,"guard");')
check('switch(n){case 0:n=8u/n;break;default:break;}',10)
check('switch(n){case 0:break;case 1:default:__CPROVER_assert(n!=0,"shared");}')
check('switch(n){case 0:{unsigned y=n+2; n=y;}break;default:n=2;}__CPROVER_assert(n==2,"block");')
check('switch(n){case 1:switch(n+1){case 2:n=8;break;default:n=1;}break;'
      'default:n=8;}__CPROVER_assert(n==8,"nested");')
check('unsigned s=0;for(unsigned i=0;i<3;i++){switch(n){case 1:s+=2;break;default:s+=2;}}'
      '__CPROVER_assert(s==6,"loop");')
check('unsigned a[2]={0,0};switch(n){case 1:a[n]=2;break;case 2:a[n]=3;break;}',10)
check('switch(n){case 4294967295u:n++;break;}__CPROVER_assert(n<4294967295u,"wrap");')
check('switch(n){case 1:n=2;case 2:n+=3;default:n+=4;}__CPROVER_assert(n!=9,"fall");',10)
check('switch(n){case 1:__CPROVER_assert(n==1,"case");break;default:__CPROVER_assert(n!=1,"other");}')
for invalid in ("case 1:break;case 1u:break;", "default:break;default:break;",
                "case n:break;", "case 1:if(n){break;}","case 1:goto end;"):
    check("switch(n){"+invalid+"}",124,False)
print("Nested selection, guard, fallthrough and rejection passed",flush=True)

with tempfile.TemporaryDirectory() as work:
    path = Path(work)/"cache.c"
    for delta,result,marker in [(1,0,"PASS"),(1,0,"HIT"),(2,10,"FAIL")]:
        path.write_text("void check(unsigned n){unsigned y=0;switch(n){case 1:y+="+str(delta)+
                        ';break;}__CPROVER_assert(y<=1,"cache");}')
        p = subprocess.run([tmc,"--engine","independent","--stats",path,"check"],cwd=work,
                           text=True,capture_output=True,timeout=10)
        assert p.returncode==result and marker+" check" in p.stdout and "native check" in p.stderr,p
print("Direct switch cache invalidation passed")

body = "unsigned s=0;" + "".join(
    f"switch((n>>{2*i})&3u){{case 0:break;case 1:s+=1;break;case 2:s+=2;break;default:s+=3;}}"
    for i in range(16))
proof = check(body+'__CPROVER_assert(s<=48,"sum");')
assert "joins=48 " in proof and "queries=0 " in proof,proof
bad = check(body+'__CPROVER_assert(s<=47,"sum");',10)
assert "n = #xffffffff" in bad and "queries=0 " in bad,bad
short = "unsigned s=0;"+"switch(n){case 0:break;case 1:s+=1;break;default:s+=2;}"*4
middle = check(short+'__CPROVER_assert(s!=4,"middle");',10)
assert "n = #x00000001" in middle and "queries=1 " in middle,middle
check('__CPROVER_assume(n==1);'+short+'__CPROVER_assert(s==4,"assume");')
check('__CPROVER_assume(n==1);'+short+'__CPROVER_assert(s!=4,"assume");',10)
print("Direct switch endpoints, SMT fallback and assumptions passed")

# Test all break placements across 4 labels, computing sequential execution results including unmatched inputs.
for default in (None,0,1,2,3):
    blocks = []
    for mask in range(16):
        expected = []
        for key in range(8):
            start = key if key<4 else default
            result = 0
            if start is not None:
                for i in range(start,4):
                    result += 1<<i
                    if mask & (1<<i):
                        break
            expected.append(result)
        cases = []
        for i in range(4):
            label = "default" if i==default else f"case {i}"
            stop = "break;" if mask & (1<<i) else ""
            cases.append(f"{label}:v{mask}+={1<<i};{stop}")
        blocks.append(f"unsigned v{mask}=0;switch(n&7){{"+"".join(cases)+"}"+
                      f"unsigned e{mask}[8]={{"+",".join(map(str,expected))+"};"+
                      f'__CPROVER_assert(v{mask}==e{mask}[n&7],"break{mask}");')
    check("".join(blocks))
print("All 80 break and default placements passed")
