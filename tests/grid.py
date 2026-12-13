"""Check multidimensional subscripts independently and cross-check nested writes against CBMC."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_NATIVE_TEST", root/"build/tmc")).resolve()


def check(body, code=0, reference=True, induct=True):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"matrix.c"
        path.write_text("void f(unsigned x,unsigned y){"+body+"}")
        args = [tmc, "--engine", "native", "--stats", "--timeout-ms", "10000", "--unwind", "8"]
        if induct:
            args.append("--induct")
        p = subprocess.run([*args, path, "f"], cwd=work, capture_output=True, text=True,
                           env=dict(os.environ, PATH="/usr/bin:/bin"))
        assert p.returncode == code and "timeout" not in p.stderr, (body,p)
        if code:
            assert not list((Path(work)/".tmc").glob("*.native"))
        if reference:
            r = subprocess.run(["cbmc", path, "--function", "f", "--unwind", "8",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=work, capture_output=True, text=True, timeout=20)
            assert r.returncode == code, (body,r.stdout[-600:],r.stderr)
        return p.stdout+p.stderr


rows = (root/"build/grid.tsv").read_text().splitlines()[1:]
for line in rows:
    order, shape, op, result = line.split()
    m = 3 if shape=="square" else 5
    head = f"unsigned a[3][{m}]={{0}};unsigned b[{m}][3]={{0}};"
    row = "unsigned i=0;i<3;++i"
    col = f"unsigned j=0;j<{m};++j"
    cond = "1u"
    if order=="reverse":
        row = "unsigned i=3;i>0;--i"
    if order=="stride":
        col = f"unsigned j=0;j<{m};j+=2u"
        cond = "((q&1u)==0u)"
    if order=="triangle":
        col = "unsigned j=0;j<=i;++j"
        cond = "(q<=p)"
    r = "i-1u" if order=="reverse" else "i"
    update = "+=" if op=="increment" else "="
    source = f"for({row}){{for({col}){{a[{r}][j]{update}x+({r})*9u+j;}}}}"
    read = "a[p][q]"
    if op=="transpose":
        source += f"for(unsigned u=0;u<3;u++){{for(unsigned v=0;v<{m};v++){{b[v][u]=a[u][v];}}}}"
        read = "b[q][p]"
    cmp = "==" if result=="right" else "!="
    test = f"""for(unsigned p=0;p<3;++p){{for(unsigned q=0;q<{m};++q){{
    __CPROVER_assert({read}{cmp}(x+p*9u+q)*{cond},"value");}}}}"""
    out = check(head+source+test,0 if result=="right" else 10)
    if result=="right":
        assert "grids=" in out and "grids=0" not in out,out
print("Matrix differential cases passed",len(rows),flush=True)

check('unsigned a[2][3]={{1},{2,3}};__CPROVER_assert(a[0][2]==0 && a[1][0]==2 && a[1][2]==0,"rows");')
check('unsigned a[2][3]={1,2,3,4};__CPROVER_assert(a[1][0]==4 && a[1][1]==0,"flat");')
check('unsigned a[2][2][2]={{{1,2}},{{3},{4}}};__CPROVER_assert(a[1][1][0]==4 && a[0][1][0]==0,"cube");')
check('unsigned a[2][3];a[x%2u][y%3u]=x;__CPROVER_assert(a[x%2u][y%3u]==x,"same");')
for at in ["0][3","2][0","0][x","x][1"]:
    assert "bounds" in check("unsigned a[2][3]={0};a["+at+"]=1;",10)
check('unsigned a[2][3]={0};__CPROVER_assert(x>=2u || y>=3u || a[x][y]==0,"guard");')
check('unsigned a[2][3]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'if(i==1u && j==2u){a[i][j+1u]=1;}}}',10)
check('unsigned a[3][4]={0};for(unsigned i=0;i<3;i++){a[i][2]=i;}'
      '__CPROVER_assert(a[2][2]==2 && a[2][1]==0,"column");')
check('unsigned a[2][3]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'if(j!=1u){a[i][j]=x;}else{a[i][j]=y;}}}__CPROVER_assert(a[0][1]==y && a[1][2]==x,"branch");')
check('unsigned a[2][3]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'a[i][j]=x;a[i][j]+=y;__CPROVER_assert(a[i][j]==x+y,"order");}}')
check('unsigned a[2][2]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<0;j++){'
      'a[i][j]=1;}}__CPROVER_assert(a[1][0]==0,"empty");')
check('unsigned a[2][3][4]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'for(unsigned k=0;k<4;k++){a[k%2u][j][i]=x;}}}',124,False)
check('unsigned a[2][3][4]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'for(unsigned k=0;k<4;k++){a[i][j][k]=x+i+j+k;}}}'
      '__CPROVER_assert(a[1][2][3]==x+6u,"cube");')
check('unsigned a[3][4]={0};for(unsigned i=0;i<3;i++){for(unsigned j=1;j<4;j++){'
      'a[i][j]=a[i][j-1u]+1u;}}__CPROVER_assert(a[2][3]==1u,"dependency");',124,False)
check('unsigned a[2][2]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<2;j++){a[i][j]=1;}'
      'for(unsigned k=0;k<2;k++){__CPROVER_assert(a[i][k]==0,"other loop");}}',124,False)
check('unsigned a[3][4]={0};for(unsigned i=0;i<3;i++){for(unsigned j=0;j<4;j++){a[i][0]=j;}}',124,False)
check('unsigned a[2][3]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<3;j++){'
      'a[i][j]=i+j;__CPROVER_assert(i!=1u || j!=2u || a[i][j]!=3,"late");}}',10)
check('unsigned a[2][3]={0};for(unsigned i=0;i<2;i++){for(unsigned j=0;j<9;j++){'
      'a[i][j]=1;}}',10,False,False)
check('unsigned a[1000][1000]={0};for(unsigned i=0;i<1000;i++){for(unsigned j=0;j<1000;j++){'
      'a[i][j]=x+i*1000u+j;}}__CPROVER_assert(a[999][999]==x+999999u,"large");',reference=False)
print("Aggregate initialization, bounds, 3D grids and rejected dependencies passed")

for address in ["i*5u+j","j*3u+i","i*6u+j+1u"]:
    check(f"""unsigned a[18]={{0}};
for(unsigned i=0;i<3;++i){{for(unsigned j=0;j<5;++j){{a[{address}]=x+i+j;}}}}
for(unsigned i=0;i<3;++i){{for(unsigned j=0;j<5;++j){{
__CPROVER_assert(a[{address}]==x+i+j,"packed");}}}}""")
check('unsigned a[24]={0};for(unsigned i=0;i<2;++i){for(unsigned j=0;j<3;++j){'
      'for(unsigned k=0;k<4;++k){a[12u*i+4u*j+k]=x+i+j+k;}}}'
      '__CPROVER_assert(a[23]==x+6u,"linear cube");')
check('unsigned a[12]={0};for(unsigned i=0;i<3;++i){for(unsigned j=0;j<4;++j){'
      'a[3u*i+j]=i;}}__CPROVER_assert(a[3]==0,"overlap");',124,False)
check('unsigned a[12]={0};for(unsigned i=0;i<3;++i){for(unsigned j=0;j<4;++j){'
      'a[4u*i+j-(i==2u)]=i;}}__CPROVER_assert(a[7]==1u,"changed");',124,False)
check('unsigned a[1048576]={0};for(unsigned i=0;i<1024;++i){for(unsigned j=0;j<1024;++j){'
      'a[1024u*i+j]=x+i+j;}}__CPROVER_assert(a[1048575]==x+2046u,"linear large");',reference=False)
print("Flattened rows, columns, padding and alias checks passed")
check('unsigned a[2]={0};for(unsigned i=0;i<4;++i){__CPROVER_assert(i!=0u,"first");a[i%2u]=i;}',10)
check('unsigned a[2][2]={0};for(unsigned i=0;i<2;++i){for(unsigned j=0;j<2;++j){a[i][j]=1;}'
      '__CPROVER_assert(a[i][1]==1,"after inner");}',124,False)

check('unsigned a[3][4]={0};for(unsigned i=0;i<3;++i){unsigned row=i;for(unsigned j=0;j<4;++j){'
      'unsigned value=x+i+j;if(j){unsigned t=value;a[row][j]=t;}else{unsigned t=value+1u;a[row][j]=t;}}}'
      'unsigned value=a[2][3];__CPROVER_assert(value==x+5u && a[1][0]==x+2u,"scope");')
check('unsigned a[1][4]={0};for(unsigned i=0;i<1;i++){for(unsigned j=0;j<4;j++){a[0][j]=j;}}'
      '__CPROVER_assert(a[0][3]==3,"unit axis");')
check('unsigned a[3][4]={0};for(unsigned i=0;i<3;i++){for(unsigned j=0;j<4;j++){'
      'unsigned col=j+1u;a[i][col]=1u;}}',10)
check('unsigned a[4294967295u][4294967295u];a[0][0]=1;',124,False)
check('unsigned a[3][4]={0};for(unsigned i=0;i<3;i++){for(unsigned j=0;j<4;j++){'
      'a[i][j]=i+j;}}__CPROVER_assert(a[2][3]==0,"wrong");',10)

for body in ['__CPROVER_assert(a[0]!=0u,"first");}', '}__CPROVER_assert(a[0]!=0u,"after");']:
    check('unsigned a[1]={0};unsigned s=1;for(unsigned i=0;i<4;++i){for(unsigned j=0;j<1;++j){'
          + body + 's+=s;}',10)
