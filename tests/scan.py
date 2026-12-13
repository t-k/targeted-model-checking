"""標準関数の停止位置と実際に読む範囲を検査する。"""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root/"build/tmc")).resolve()


def check(body, expected=0):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"scan.c"
        path.write_text("""#include <string.h>
extern unsigned char nondet_byte(void);
extern size_t nondet_size(void);
#define A(x) __CPROVER_assert((x),"result")
void check(void) {
""" + body + "\n}\n")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=work, env=dict(os.environ, PATH="/bin:/usr/bin"),
                           text=True, capture_output=True, timeout=20)
        assert p.returncode == expected, (body,p)
        assert {0:"PASS check",10:"Trace for check",124:"UNKNOWN"}[expected] in p.stdout+p.stderr, p
        return p.stderr+p.stdout


for row in (root/"build/scan.tsv").read_text().splitlines()[1:]:
    op, index, mode = row.split()
    i = int(index)
    value = "nondet_byte()" if mode == "symbolic" else "255"
    code = f"unsigned char x={value}; __CPROVER_assume(x>127); char a[]={{1,1,1,0}};"
    if op in ("strlen","strnlen"):
        code += f"a[{i}]=x-255; A({op}(a{',4' if op=='strnlen' else ''})==(x==255?{i}:3));"
    elif op in ("memchr","strchr"):
        code += f"a[{i}]=x; a[2]=x; A({op}(a,x+256{',4' if op=='memchr' else ''})==a+{i});"
    else:
        args = "" if op == "strcmp" else ",4"
        code += f'a[{i}]=x; char b[]={{1,1,1,0}}; A({op}(a,b{args})>0); A({op}(b,a{args})<0);'
    check(code)

check('char a[]={1,0,2}; A(strchr(a,0)==a+1); A(!strchr(a,2)); A(memchr(a,2,3)==a+2);')
check('char a[]={0,1},b[]={0,2}; A(!strcmp(a,b)); A(!strncmp(a,b,9)); A(memcmp(a,b,2)<0);')
check('char a[]={1,2}; size_t n=nondet_size(); __CPROVER_assume(n<=2); A(strnlen(a,n)==n); A(memchr(a,2,n)==(n==2?a+1:0));')
check('char a[]={1,2},b[]={1,3}; size_t n=nondet_size(); __CPROVER_assume(n<=2); A((memcmp(a,b,n)==0)==(n<2)); A(!strncmp(a,b,1));')
check('char a[]={1}; A(!memcmp(a,a,0)); A(!memchr(a,1,0)); A(!strnlen(a,0));')
check('char a[]={1}; A(strlen(a)==1);',10)
check('char a[]={1}; A(!memcmp(a,a,2));',10)
check('char a[]={1,2,0}; A(memchr(a,2,3)==a);',10)
check('char a[]={1,2,0}; A(strcmp(a,"")==1);',10)
check('char a[]={nondet_byte()}; A(!strlen(a));',10)
code = 'char a[]={' + 'nondet_byte(),'*64 + '0};'
stats = check(code + 'A(strlen(a)<=64); A(strchr(a,0)==a+strlen(a));')
assert ' paths=1 ' in stats, stats
check('char a[4097]; memset(a,1,sizeof a); a[4096]=0; A(strnlen(a,sizeof a)==4096);',124)
check('char a[4097]; memset(a,1,sizeof a); A(strnlen(a,4096)==4096);')
check('char a[8192]; size_t n=nondet_size(); __CPROVER_assume(n<=8192); A(!memcmp(a,a,n));')
check('char a[]={nondet_byte()}; __CPROVER_assume(a[0]==0); A(!strlen(a));')
check('char a[]={nondet_byte(),3,0}; A(strchr(a,3)==(a[0]?a+1:0));',10)
stats = check('char a[4096]; memset(a,1,sizeof a); size_t n=nondet_size(); __CPROVER_assume(n<4); A(strnlen(a,n)==n);')
assert " scanBytes=16 " in stats, stats
check('char a[18]; memset(a,1,18); a[16]=0; size_t n=nondet_size(); __CPROVER_assume(n<=18); A(strnlen(a,n)==(n<16?n:16));')
check('char a[18]; memset(a,1,18); a[17]=0; size_t n=nondet_size(); __CPROVER_assume(n<=18); A(strnlen(a,n)==n);',10)
stats = check('char a[8192],b[8192]; memset(a,1,sizeof a); memset(b,1,sizeof b); A(strnlen(a,8192)==8192); A(!memchr(a,0,8192)); A(!memcmp(a,b,8192));')
assert " scanBytes=0 " in stats, stats
check('char a[64]; memset(a,1,64); unsigned i=nondet_byte()%64; a[i]=0; A(strnlen(a,64)==i); A(memchr(a,0,64)==a+i);')
check('char a[64],b[64]; memset(a,1,64); memset(b,1,64); b[63]=2; A(!memcmp(a,b,64));',10)
check('char a[64]; memset(a,1,64); A(strnlen(a,65)==65);',10)
check('char a[64]; memset(a,1,64); a[1]=0; A(strnlen(a,65)==1);')
check('void *a[8]; memset(a,1,sizeof a); a[0]=a; A(strnlen((char*)a,64)<=64);',124)
check('char a[64],b[64]; memset(a,1,64); memset(b,1,64); a[31]=b[31]=0; b[32]=2; A(!strncmp(a,b,64));')
check('void *a[8]; memset(a,1,sizeof a); a[0]=a; A(!memchr(a,255,64));',124)
