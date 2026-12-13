"""Check variable-length array lifetimes across single, nested, recursive, and call scopes."""
import os
from pathlib import Path
import subprocess
import tempfile

root=Path(__file__).resolve().parents[1]
tmc=Path(os.environ.get("TMC_IR_TEST",root/"build/tmc")).resolve()
decl='#define A(x) __CPROVER_assert((x),"stack")\n'
def check(source,code=0,reason="",reference=True,external=False):
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"scope.c"
        path.write_text(decl+source)
        env=dict(os.environ,PATH="/bin:/usr/bin")
        if external:
            env["TMC_CLANG"]="external"
        p=subprocess.run([tmc,"--engine","independent","--stats",path,"check"],cwd=tmp,
                         text=True,capture_output=True,env=env,timeout=25)
        output=p.stdout+p.stderr
        assert p.returncode==code and reason in output,(source,output)
        assert {0:"PASS check",10:"Trace for check",124:"UNKNOWN"}[code] in output,output
        if reference:
            r=subprocess.run(["cbmc",path,"--function","check","--unwind","8",
                              "--unwinding-assertions","--slice-formula"],cwd=tmp,
                             text=True,capture_output=True,timeout=30)
            assert r.returncode==code,(source,r.stdout[-800:],r.stderr)
        return output

rows=(root/"build/stack.tsv").read_text().splitlines()[1:]
for row in rows:
    scope,kind,outcome=row.split()
    t={"byte":"unsigned char","word":"unsigned","wide":"unsigned long long"}[kind]
    head=f"typedef {t} T;"
    init="void check(unsigned n){__CPROVER_assume(n>0 && n<=8); T *p=0; T outer[n];outer[n-1]=42;"
    work="T a[n]; a[n-1]=7; A(a[n-1]==7);"
    if outcome=="bounds":
        work+="a[n]=9;"
    if scope=="call":
        head+="void f(unsigned n,T **p){"+work+"*p=a;}"
        body="f(n,&p);"
    elif scope=="loop":
        body="for(unsigned i=0;i<2;++i){"+work+"if(!i)p=a;}"
    elif scope=="nested":
        body="{T b[n];b[0]=11;{"+work+"p=a;}A(b[0]==11);}"
    else:
        body="{"+work+"p=a;}"
    tail="A(outer[n-1]==42);"+("A(*p==7);" if outcome=="expired" else "")+"}"
    check(head+init+body+tail,0 if outcome=="valid" else 10,
          "invalid read" if outcome=="expired" else "")
print("Stack scopes passed",len(rows))

check("void check(int n){__CPROVER_assume(n<=0); int a[n];}",10,"UBSan",False)
check("void check(unsigned n){__CPROVER_assume(n==0); int a[n];}",10,"UBSan",False)
check("void check(unsigned n){__CPROVER_assume(n>0); long long a[n];}",124,"stack allocation too large",False)
check("void check(unsigned n){__CPROVER_assume(n>0 && n<10); int a[n][3]; a[n-1][2]=7; A(a[n-1][2]==7);}",external=True)
check("void check(unsigned n){__CPROVER_assume(n>0 && n<10);int a[n]; a[0]=1; {int b[n]; b[0]=2;} A(a[0]==1);}")
check("void check(unsigned n){__CPROVER_assume(n>0 && n<10);unsigned *p;{unsigned a[n];p=a;a[0]=9;} {unsigned b[n]; b[0]=7;A(*p==9);}}",10,"invalid read",False)
check("""#include <stdlib.h>
void check(unsigned n){__CPROVER_assume(n>0 && n<8);unsigned *p;
{unsigned a[n];a[0]=1;p=malloc(sizeof(*p));__CPROVER_assume(p!=0);*p=a[0];}
A(*p==1);free(p);}""")
check("""#include <pthread.h>
void *worker(void *p){unsigned n=*(unsigned*)p; {unsigned local[n];local[0]=9;A(local[0]==9);}return 0;}
void check(unsigned n){__CPROVER_assume(n>0 && n<8);unsigned outer[n];outer[0]=n;
pthread_t t;pthread_create(&t,0,worker,&n);pthread_join(t,0);A(outer[0]==n);}""",reference=False)
print("Stack bounds, outer storage, lifetimes and threads passed")
check("void check(unsigned n){__CPROVER_assume(n>0&&n<5);unsigned *p;{unsigned a[n];p=a;}A(p[0]==0);}",10,"pointer outside object",False)
check("void check(unsigned n){__CPROVER_assume(n>0&&n<5);unsigned a[n][n];a[n-1][n-1]=9;A(a[n-1][n-1]==9);}")
check("void check(unsigned n){__CPROVER_assume(n>0&&n<5);unsigned a[n][n];a[0][n]=9;}",10)
check("""unsigned f(unsigned n){unsigned a[n];a[0]=n;
if(n>1){unsigned value=f(n-1);A(value+1==n);}return a[0];}
void check(unsigned n){__CPROVER_assume(n>0&&n<4);A(f(n)==n);}""")
check("""void check(unsigned n){__CPROVER_assume(n>0&&n<4);unsigned a[n];a[0]=n;
for(unsigned i=0;i<3;i++){unsigned b[n];b[0]=i;if(i==0)continue;if(i==2)break;A(b[0]==i);}
A(a[0]==n);}""")
print("Multidimensional arrays, recursion and loop exits passed")

def raw(body,code,reason):
    llvm=Path(os.environ.get("LLVM_ROOT","/opt/homebrew/opt/llvm@22"))
    with tempfile.TemporaryDirectory() as tmp:
        bc=Path(tmp)/"test.bc"
        source="""declare ptr @llvm.stacksave.p0()
declare void @llvm.stackrestore.p0(ptr)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define void @check() {
entry: br label %body
body:
%empty = call ptr @llvm.stacksave.p0()
%x = alloca i32
"""+body+"\nret void\n}"
        subprocess.run([llvm/"bin/llvm-as","-o",bc],input=source,text=True,check=True)
        p=subprocess.run([tmc.with_name("tmc-ir"),"8","0","check",bc],cwd=tmp,
                         text=True,capture_output=True,timeout=15)
        assert p.returncode==code and reason in p.stdout,(body,p.stdout,p.stderr)

raw("""call void @llvm.lifetime.end.p0(ptr %x)
call void @llvm.lifetime.start.p0(ptr %x)
call void @llvm.stackrestore.p0(ptr %empty)
%v = load i32, ptr %x""",10,"invalid read")
raw("""%inner = call ptr @llvm.stacksave.p0()
call void @llvm.stackrestore.p0(ptr %empty)
%y = alloca i64
call void @llvm.stackrestore.p0(ptr %inner)""",124,"invalid stack depth")
raw("%v = ptrtoint ptr %empty to i64",124,"observable stack save")
print("Stack token identity and lifetime restart passed")

rows=(root/"build/row.tsv").read_text().splitlines()[1:]
for row in rows:
    origin,kind,index=row.split()
    t={"byte":"unsigned char","word":"unsigned","wide":"unsigned long long"}[kind]
    p="*(a+1)" if origin=="deref" else "a[1]"
    at={"first":"0","last":"n-1","before":"-1","after":"n"}.get(index)
    body=f"T *p={p};"
    if index=="end":
        body+="T *end=p+n; A(end-p==n);"
    else:
        body+=f"p[{at}]=7; A(p[{at}]==7);"
    head=f"typedef {t} T;"
    if origin=="parameter":
        head+="void f(unsigned n,T a[][n]){"+body+"}"
        body="f(n,a);"
    source=head+"void check(unsigned n){__CPROVER_assume(n>0&&n<5);T a[3][n];"+body+"}"
    invalid=index in ("before","after")
    check(source,10 if invalid else 0,reference=False)
print("Variable row bounds passed",len(rows))
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[n][n];unsigned *p=a[0];p[n]=1;}",10,"invalid write",False)
check("void check(unsigned n){__CPROVER_assume(n==3);unsigned a[3][n];unsigned (*p)[n]=&a[0];p[2][1]=42;A(a[2][1]==42);}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==3);unsigned a[n*n];unsigned *p=a+n;p[n]=5;A(a[2*n]==5);}")
check("void check(unsigned n){__CPROVER_assume(n==2);int a[3][n++];unsigned i=1;int *p=a[i++];p[1]=42;A(n==3&&i==2&&a[1][1]==42);}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==2);int a[2][n][n];int *p=a[0][0];A(p[n]==0);}",10,"invalid read",False)
check("#define ROW(a,i) ((a)[i])\nvoid check(unsigned n){__CPROVER_assume(n==2);int a[2][n];int *p=ROW(a,0);n=1;p[1]=1;A(p[1]==1);}",reference=False)
# Qualifiers, initializer lists, conditional operators, reassignment, expired lifetimes, inline functions, 3D middle constants, and accesses inside size expressions.
check("void check(unsigned n){__CPROVER_assume(n==2);const unsigned a[3][n];const unsigned *p=a[1];(void)p[n];}",10,"invalid read",False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *ps[2]={a[0],a[1]};ps[0][n]=1;}",10,"invalid write",False)
check("void check(unsigned n,unsigned c){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=c?a[0]:a[1];p[n]=1;}",10,"invalid write",False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=a[0];p=a[1];p[n]=1;}",10,"invalid write",False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned *p;{unsigned a[3][n];p=a[1];}p[0]=1;}",10,"pointer outside object",False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned *p;{unsigned a[3][n];p=a[1];}*p=1;}",10,"invalid write",False)
check("static inline unsigned *pick(unsigned n,unsigned a[][n]){return a[1];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=pick(n,a);p[n]=1;}",10,"invalid write",False)
check("void check(unsigned n){__CPROVER_assume(n==2);int a[2][3][n];int (*p)[n]=a[1];p[2][n-1]=5;A(a[1][2][n-1]==5);}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==2);int a[2][3][n];int (*p)[n]=a[1];int (*end)[n]=p+3;A(end==&p[3]);}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==2);int a[2][3][n];int (*p)[n]=a[1];p[3][0]=5;}",10,"subobject outside parent",False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned b[read_out(a[1],n)+1];b[0]=1;}",10,"invalid read",False)
# Evaluated sizeof(VLA type/expr), unevaluated sizeof, parameter bounds, explicit casts, typeof, and __builtin_dynamic_object_size.
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];(void)sizeof(unsigned[read_out(a[0],n)+1]);}",10,"invalid read",False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];(void)sizeof(*(read_out(a[0],n),&a[0]));}",10,"invalid read",False)
check("static unsigned read_ok(unsigned *p,unsigned *c){++*c;return p[0];}void check(unsigned n){__CPROVER_assume(n==2);unsigned c=0;unsigned a[3][n];a[0][0]=3;unsigned long s=sizeof(unsigned[read_ok(a[0],&c)+1]);A(c==1&&s==4*sizeof(unsigned));}",reference=False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned long s=sizeof(read_out(a[0],n)+0);A(s==sizeof(unsigned));}",reference=False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void h(unsigned n,unsigned a[3][n],unsigned b[read_out(a[0],n)+1]){(void)b;}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned b[4];h(n,a,b);}",10,"invalid read",False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];(void)(unsigned(*)[read_out(a[0],n)+1])0;}",10,"invalid read",False)
check("static unsigned read_out(unsigned *p,unsigned n){return p[n];}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];__typeof__(*(read_out(a[0],n),&a[0])) *q=0;(void)q;}",10,"invalid read",False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];A(__builtin_dynamic_object_size(a[1],0)==2*n*sizeof(unsigned));}",reference=False)
check("void check(unsigned n,unsigned c){__CPROVER_assume(n==2);unsigned a[3][n];A(__builtin_dynamic_object_size((void*)a[1],0)==2*n*sizeof(unsigned));A(__builtin_dynamic_object_size(a[1]+1,0)==(2*n-1)*sizeof(unsigned));A(__builtin_dynamic_object_size(1+a[1],0)==(2*n-1)*sizeof(unsigned));A(__builtin_dynamic_object_size(1[a],0)==2*n*sizeof(unsigned));A(__builtin_dynamic_object_size(c?a[0]:a[1],0)==(c?3:2)*n*sizeof(unsigned));A(__builtin_dynamic_object_size(_Generic(n,unsigned:a[1]+1),0)==(2*n-1)*sizeof(unsigned));A(__builtin_dynamic_object_size(__extension__(a[1]+1),0)==(2*n-1)*sizeof(unsigned));A(__builtin_dynamic_object_size(a[1]?:a[0],0)==2*n*sizeof(unsigned));}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n][n];A(__builtin_dynamic_object_size(a[1][1],0)==(2*n*n-n)*sizeof(unsigned));}",reference=False)
check("void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];A(__builtin_dynamic_object_size(a[1],0)==2*n*sizeof(unsigned));unsigned *p=a[1];p[n]=1;}",10,"invalid write",False)
# No collision with a user-defined C identifier of the same name.
check("void *__tmc_row(void *p,unsigned long n){(void)n;return p;}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=a[1];A(__tmc_row(p,0)==p);p[n]=1;}",10,"invalid write",False)
# Reject replacements that declare (including unused file/block scope) or define the reserved symbol via asm labels.
for snippet in (
    'void *hijack(void *p,unsigned long n) __asm__("__tmc.row");void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];(void)hijack(a[1],4);}',
    'void *hijack(void *p,unsigned long n) __asm__("__tmc.row");void check(void){}',
    'void check(void){void *hijack(void *p,unsigned long n) __asm__("__tmc.row");(void)0;}',
    'void *hijack(void *p,unsigned long n) __asm__("__tmc.row");void *hijack(void *p,unsigned long n){(void)n;return p;}void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=a[1];p[n]=1;}',
):
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/"hijack.c"
        path.write_text(decl+snippet)
        env=dict(os.environ,PATH="/bin:/usr/bin",TMC_CLANG="batch")
        p=subprocess.run([tmc,"--engine","independent",path,"check"],cwd=tmp,text=True,capture_output=True,env=env,timeout=25)
        assert p.returncode==2,(snippet,p.returncode,p.stdout,p.stderr)
# Separate caches between external and built-in Clang paths so built-in does not wrongly reuse an external PASS.
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/"row_cache.c"
    path.write_text(decl+"void check(unsigned n){__CPROVER_assume(n==2);unsigned a[3][n];unsigned *p=a[1];p[n]=7;}")
    env_ext=dict(os.environ,PATH="/bin:/usr/bin",TMC_CLANG="external")
    env_int=dict(os.environ,PATH="/bin:/usr/bin")
    env_int.pop("TMC_CLANG",None)
    p1=subprocess.run([tmc,"--engine","independent",path,"check"],cwd=tmp,text=True,capture_output=True,env=env_ext,timeout=25)
    assert p1.returncode==0,p1.stdout+p1.stderr
    p2=subprocess.run([tmc,"--engine","independent",path,"check"],cwd=tmp,text=True,capture_output=True,env=env_int,timeout=25)
    assert p2.returncode==10 and "invalid write" in (p2.stdout+p2.stderr),(p2.returncode,p2.stdout,p2.stderr)
# Check calling-convention violations, out-of-bounds, and oversized calls to the reserved function in raw LLVM IR.
def raw_row(decl_line,body,code,reason):
    llvm=Path(os.environ.get("LLVM_ROOT","/opt/homebrew/opt/llvm@22"))
    with tempfile.TemporaryDirectory() as tmp:
        bc=Path(tmp)/"row.bc"
        source=decl_line+"\ndefine void @check() {\nentry:\n"+body+"\nret void\n}\n"
        subprocess.run([llvm/"bin/llvm-as","-o",bc],input=source,text=True,check=True)
        p=subprocess.run([tmc.with_name("tmc-ir"),"8","0","check",bc],cwd=tmp,text=True,capture_output=True,timeout=15)
        assert p.returncode==code and reason in (p.stdout+p.stderr),(body,p.returncode,p.stdout,p.stderr)
raw_row('declare i64 @"__tmc.row"(ptr, i64)','%x = alloca i32\n%r = call i64 @"__tmc.row"(ptr %x, i64 4)',124,"row bounds signature")
raw_row('declare ptr @"__tmc.row"(ptr, ptr)','%x = alloca i32\n%r = call ptr @"__tmc.row"(ptr %x, ptr %x)',124,"row bounds signature")
raw_row('declare ptr @"__tmc.row"(ptr, i1)','%x = alloca i32\n%r = call ptr @"__tmc.row"(ptr %x, i1 true)',124,"row bounds signature")
raw_row('declare ptr @"__tmc.row"(ptr, i64, ...)','%x = alloca i32\n%r = call ptr (ptr, i64, ...) @"__tmc.row"(ptr %x, i64 4)',124,"row bounds signature")
raw_row('declare ptr @"__tmc.row"(ptr, i64)','%x = alloca i32\n%r = call fastcc ptr @"__tmc.row"(ptr %x, i64 4)',124,"row bounds signature")
raw_row('declare fastcc ptr @"__tmc.row"(ptr, i64)','%x = alloca i32\n%r = call fastcc ptr @"__tmc.row"(ptr %x, i64 4)',124,"row bounds signature")
raw_row('declare ptr @"__tmc.row"(ptr, i64)','%x = alloca i32\n%r = call ptr @"__tmc.row"(ptr %x, i64 8)',10,"subobject outside parent")
raw_row('declare ptr @"__tmc.row"(ptr, i64)','%x = alloca i32\n%r = call ptr @"__tmc.row"(ptr %x, i64 4294967296)',10,"subobject size")
print("Row addresses, side effects, nested rows and flat arrays passed")
