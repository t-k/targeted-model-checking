"""Cross-check C stdlib functions (strcpy/strncpy/strcat/strncat/stpcpy/strrchr/strdup/strndup/aligned_alloc/posix_memalign/abs/abort/exit) against CBMC."""
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()
decl = '#include <stdlib.h>\n#include <string.h>\n#include <stdint.h>\n#define A(x) __CPROVER_assert((x), "stdlib")\n'

def check(source, code=0, reason="", reference=True):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "std.c"
        path.write_text(decl + source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", "--stats", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode == code and reason in output, (source, p.returncode, output)
        assert {0: "PASS check", 10: "Trace for check", 124: "UNKNOWN"}[code] in output, output
        if reference:
            r = subprocess.run(["cbmc", path, "--function", "check", "--unwind", "12",
                                "--unwinding-assertions", "--slice-formula"],
                               cwd=tmp, text=True, capture_output=True, timeout=30)
            assert r.returncode == code, (source, r.returncode, r.stdout[-800:], r.stderr)
        return output

rows = (root / "build/stdlib.tsv").read_text().splitlines()[1:]
for row in rows:
    func, case, outcome = row.split()
    fail = outcome == "fail"
    if func == "strcpy":
        if case == "overflow":
            src = 'void check(void){char d[3]; strcpy(d,"abcd");}'
            check(src, 10 if fail else 0, "strcpy destination bounds" if fail else "", reference=False) if fail else check('void check(void){char d[5]; strcpy(d,"abcd"); A(strcmp(d,"abcd")==0);}')
        elif case == "edge":
            src = 'void check(void){char b[8]="hello"; strcpy(b+1,b);}' if fail else 'void check(void){char d[4]; strcpy(d,""); A(d[0]==0);}'
            check(src, 10 if fail else 0, "overlapping" if fail else "", reference=not fail)
        else:
            src = f'void check(void){{char d[8]; char *r=strcpy(d,"abc"); A(r==d && strcmp(d,"{"abd" if fail else "abc"}")==0);}}'
            check(src, 10 if fail else 0)
    elif func == "strncpy":
        if case == "overflow":
            src = 'void check(void){char d[3]; strncpy(d,"ab",4);}' if fail else 'void check(void){char d[4]; strncpy(d,"ab",4); A(d[2]==0 && d[3]==0);}'
            check(src, 10 if fail else 0, reference=not fail)
        elif case == "edge":
            src = f'void check(void){{char d[4]={{9,9,9,9}}; strncpy(d,"ab",4); A(d[0]==\'a\' && d[1]==\'b\' && d[2]==0 && d[3]=={1 if fail else 0});}}'
            check(src, 10 if fail else 0)
        else:
            src = f'void check(void){{char d[4]={{9,9,9,9}}; strncpy(d,"abcd",2); A(d[0]==\'a\' && d[1]==\'b\' && d[2]=={0 if fail else 9});}}'
            check(src, 10 if fail else 0)
    elif func == "strcat":
        if case == "overflow":
            src = 'void check(void){char d[4]="ab"; strcat(d,"cd");}' if fail else 'void check(void){char d[5]="ab"; strcat(d,"cd"); A(strcmp(d,"abcd")==0);}'
            check(src, 10 if fail else 0, reference=not fail)
        else:
            src = f'void check(void){{char d[8]="hi"; strcat(d,"!"); A(strcmp(d,"{"hi?" if fail else "hi!"}")==0);}}'
            check(src, 10 if fail else 0)
    elif func == "strncat":
        if case == "overflow":
            src = 'void check(void){char d[4]="ab"; strncat(d,"cdef",2);}' if fail else 'void check(void){char d[5]="ab"; strncat(d,"cdef",2); A(strcmp(d,"abcd")==0);}'
            check(src, 10 if fail else 0, reference=not fail)
        else:
            src = f'void check(void){{char d[8]="ab"; strncat(d,"cdef",2); A(strcmp(d,"{"abc" if fail else "abcd"}")==0);}}'
            check(src, 10 if fail else 0)
    elif func == "stpcpy":
        src = f'void check(void){{char d[8]; char *e=stpcpy(d,"xyz"); A(e==d+{2 if fail else 3} && *e==0 && d[0]==\'x\');}}'
        check(src, 10 if fail else 0, reference=False)
    elif func == "strrchr":
        if case == "edge":
            src = f'void check(void){{const char *s="abca"; const char *p=strrchr(s,0); A(p==s+{3 if fail else 4});}}'
        else:
            src = f'void check(void){{const char *s="abca"; const char *p=strrchr(s,\'a\'); A(p==s+{0 if fail else 3});}}'
        check(src, 10 if fail else 0, reference=False)
    elif func == "strdup":
        if case == "edge":
            src = f'void check(void){{char *p=strndup("abcdef",3); if(p){{A(strcmp(p,"{"abcd" if fail else "abc"}")==0); free(p);}}}}'
        else:
            src = f'void check(void){{char *p=strdup("ok"); if(p){{A(strcmp(p,"{"no" if fail else "ok"}")==0); free(p);}}}}'
        check(src, 10 if fail else 0, reference=False)
    elif func == "aligned":
        if case == "overflow":
            src = 'void check(void){volatile unsigned al=3; void *p=aligned_alloc(al,16); A(p!=0);}' if fail else 'void check(void){void *p=aligned_alloc(16,32); if(p){A(__CPROVER_OBJECT_SIZE(p)==32); free(p);}}'
            check(src, 10 if fail else 0, reference=False)
        elif case == "edge":
            src = f'void check(void){{void *p; int r=posix_memalign(&p,16,32); if(r==0){{A(p!=0 && __CPROVER_OBJECT_SIZE(p)=={16 if fail else 32}); free(p);}} else {{A(r==12);}}}}'
            check(src, 10 if fail else 0, reference=False)
        else:
            src = f'void check(void){{void *p=0; int r=posix_memalign(&p,3,16); A(r=={0 if fail else 22} && p==0);}}'
            check(src, 10 if fail else 0, reference=False)
print("Stdlib PICT cases passed", len(rows))

# Verify abs/labs/llabs, abort, and exit/_Exit.
check("void check(int x){__CPROVER_assume(x>-100 && x<100); A(abs(x)>=0);}")
check("void check(void){(void)abs(-2147483647-1);}", 10, "signed abs overflow", reference=False)
check("void check(void){abort();}", 10, "abort", reference=False)
check("void check(unsigned x){if(x==0) exit(0); A(x!=0);}")
check("void check(unsigned x){if(x==0) _Exit(0); A(x!=0);}", reference=False)
# strncat into an adjacent array, strncat(buf,buf,0), posix_memalign with uninitialized out-pointer, and exit from a worker thread.
check('void check(void){struct {char src[1]; char dst[2];} s={{\'x\'}, ""}; strncat(s.dst, s.src, 1); A(s.dst[0]==\'x\' && s.dst[1]==0);}', reference=False)
check('void check(void){char b[4]="ab"; strncat(b, b, 0); A(strcmp(b,"ab")==0);}', reference=False)
check('#include <pthread.h>\nvoid *w(void *p){(void)p; exit(0); return 0;} void check(void){pthread_t t; pthread_create(&t,0,w,0); pthread_join(t,0);}', reference=False)
check('void check(void){volatile unsigned al=64; void *p=aligned_alloc(al,64); if(p){A(__CPROVER_OBJECT_SIZE(p)==64); free(p);}}', reference=False)
check('void check(void){char b[32]; void *p=__builtin_assume_aligned(b+1,16); A(p!=0);}', 10, "violated LLVM assumption", reference=False)
# Case where strncat's source terminating NUL overlaps the destination append range.
check('void check(void){char b[4]="ab"; strncat(b, b+2, 1);}', 10, "overlapping string copy", reference=False)
# Verify that a first-failed, second-succeeded posix_memalign is not lost when merging return values.
check("""
int try_twice(void) {
    void *p = 0;
    if (posix_memalign(&p, 16, 16) == 0) { free(p); return 0; }
    if (posix_memalign(&p, 16, 16) == 0) { free(p); return 1; }
    return 0;
}
void check(void) { A(try_twice() == 0); }
""", 10, "assertion", reference=False)
# Verify valid/invalid NULL and offset cases with llvm.assume align operand bundles.
llvm_root = Path(os.environ.get("LLVM_ROOT", "/opt/homebrew/opt/llvm@22"))
for off_val, expected_rc in ((16, 0), (1, 10)):
    ir = f"""
declare void @llvm.assume(i1)
define void @check() {{
  call void @llvm.assume(i1 true) [ "align"(ptr null, i64 16, i64 {off_val}) ]
  ret void
}}
"""
    with tempfile.TemporaryDirectory() as tmp:
        bc = Path(tmp) / "align.bc"
        subprocess.run([llvm_root / "bin/llvm-as", "-o", bc], input=ir, text=True, check=True)
        ir_run = subprocess.run([tmc.with_name("tmc-ir"), "8", "0", "check", bc],
                                cwd=tmp, text=True, capture_output=True, timeout=15)
    if ir_run.returncode != expected_rc:
        raise SystemExit(f"assume align null off={off_val}: expected {expected_rc}, got {ir_run.returncode}\n{ir_run.stdout}{ir_run.stderr}")
print("Stdlib abs, abort and exit checks passed")
