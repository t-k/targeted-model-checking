"""PICT regression tests for weak-atomic modification-order invalidation and fail-closed aliasing."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
tmc = Path(os.environ.get("TMC_IR_TEST", root / "build/tmc")).resolve()


def run_case(source, expected_codes):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "mo.c"
        path.write_text(source)
        env = dict(os.environ, PATH="/bin:/usr/bin")
        p = subprocess.run([tmc, "--engine", "independent", path, "check"],
                           cwd=tmp, text=True, capture_output=True, env=env, timeout=25)
        output = p.stdout + p.stderr
        assert p.returncode in expected_codes, (source, expected_codes, p.returncode, output)
        return p.returncode, output


def make_program(write_kind, load_order, thread_mode, assertion):
    ord_name = f"memory_order_{load_order}"
    if write_kind in ("atomic_init", "memset", "plain_store"):
        new_val = 0 if write_kind == "memset" else 5
        if write_kind == "atomic_init":
            overwrite = "atomic_init(&x, 5);"
        elif write_kind == "memset":
            overwrite = "memset((void *)&x, 0, sizeof(x));"
        else:
            overwrite = "*(int *)&x = 5;"
        target = new_val if assertion == "expect_new" else 1
        if thread_mode == "same_after_join":
            body = f"""
    pthread_t t1;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {overwrite}
    int r = atomic_load_explicit(&x, {ord_name});
    __CPROVER_assert(r == {target}, "mo");
"""
        else:
            body = f"""
    pthread_t t1, t2;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {overwrite}
    pthread_create(&t2, 0, reader, 0);
    pthread_join(t2, 0);
    __CPROVER_assert(observed == {target}, "mo");
"""
        src = f"""
#include <pthread.h>
#include <stdatomic.h>
#include <string.h>
atomic_int x = 0;
int observed = -1;
void *writer(void *p) {{ (void)p; atomic_store_explicit(&x, 1, memory_order_relaxed); return 0; }}
void *reader(void *p) {{ (void)p; observed = atomic_load_explicit(&x, {ord_name}); return 0; }}
void check(void) {{{body}}}
"""
        expected = {0} if assertion == "expect_new" else {10}
        return src, expected

    if write_kind in ("sym_atomic_store", "sym_atomic_rmw"):
        if write_kind == "sym_atomic_store":
            sym_op = "atomic_store_explicit(&a[idx & 1u], 5, memory_order_relaxed);"
        else:
            sym_op = "atomic_fetch_add_explicit(&a[idx & 1u], 4, memory_order_relaxed);"
        target = "((idx & 1u) == 0u ? 5 : 1)" if assertion == "expect_new" else "1"
        if thread_mode == "same_after_join":
            body = f"""
    pthread_t t1;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {sym_op}
    int r = atomic_load_explicit(&a[0], {ord_name});
    __CPROVER_assert(r == {target}, "sym_mo");
"""
        else:
            body = f"""
    pthread_t t1, t2;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {sym_op}
    pthread_create(&t2, 0, reader, 0);
    pthread_join(t2, 0);
    __CPROVER_assert(observed == {target}, "sym_mo");
"""
        src = f"""
#include <pthread.h>
#include <stdatomic.h>
atomic_int a[2] = {{0, 0}};
int observed = -1;
void *writer(void *p) {{ (void)p; atomic_store_explicit(&a[0], 1, memory_order_relaxed); return 0; }}
void *reader(void *p) {{ (void)p; observed = atomic_load_explicit(&a[0], {ord_name}); return 0; }}
void check(unsigned idx) {{{body}}}
"""
        if load_order == "seq_cst":
            expected = {0} if assertion == "expect_new" else {10}
        else:
            expected = {124}
        return src, expected

    # narrow_atomic / wide_atomic: overlapping mixed-width atomic writes on a union.
    if write_kind == "narrow_atomic":
        # 4-byte atomic write in writer, then 1-byte atomic write overlapping byte 0.
        overwrite = "atomic_store_explicit(&u.b[0], 5, memory_order_relaxed);"
        read_expr = f"atomic_load_explicit(&u.w, {ord_name})"
        target = "5" if assertion == "expect_new" else "1"
    else:
        # 1-byte atomic write in writer, then 4-byte atomic write overlapping byte 0.
        overwrite = "atomic_store_explicit(&u.w, 5, memory_order_relaxed);"
        read_expr = f"atomic_load_explicit(&u.b[0], {ord_name})"
        target = "5" if assertion == "expect_new" else "1"
    writer_op = ("atomic_store_explicit(&u.w, 1, memory_order_relaxed);"
                 if write_kind == "narrow_atomic"
                 else "atomic_store_explicit(&u.b[0], 1, memory_order_relaxed);")
    if thread_mode == "same_after_join":
        body = f"""
    pthread_t t1;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {overwrite}
    int r = (int){read_expr};
    __CPROVER_assert(r == {target}, "mixed_mo");
"""
    else:
        body = f"""
    pthread_t t1, t2;
    pthread_create(&t1, 0, writer, 0);
    pthread_join(t1, 0);
    {overwrite}
    pthread_create(&t2, 0, reader, 0);
    pthread_join(t2, 0);
    __CPROVER_assert(observed == {target}, "mixed_mo");
"""
    src = f"""
#include <pthread.h>
#include <stdatomic.h>
union U {{ atomic_int w; atomic_uchar b[4]; }} u;
int observed = -1;
void *writer(void *p) {{ (void)p; {writer_op} return 0; }}
void *reader(void *p) {{ (void)p; observed = (int){read_expr}; return 0; }}
void check(void) {{{body}}}
"""
    if load_order == "seq_cst":
        expected = {0} if assertion == "expect_new" else {10}
    else:
        expected = {124}
    return src, expected


pict_file = root / "tests" / "weak_mo.pict"
seed_file = root / "tests" / "weak_mo.seed.tsv"
if shutil.which("pict"):
    tsv = subprocess.check_output(["pict", str(pict_file), f"/e:{seed_file}"], text=True)
    if shutil.which("pict-check"):
        with tempfile.NamedTemporaryFile("w", suffix=".tsv", delete=False) as tf:
            tf.write(tsv)
            tf_path = tf.name
        try:
            subprocess.check_call(["pict-check", str(pict_file), str(seed_file), tf_path])
        finally:
            Path(tf_path).unlink(missing_ok=True)
    rows = [line.split("\t") for line in tsv.strip().splitlines()[1:]]
else:
    rows = [line.split("\t") for line in seed_file.read_text().strip().splitlines()[1:]]

for row in rows:
    src, expected = make_program(*row)
    run_case(src, expected)

# M1 regression: partial-overlap taint check (4-byte write, 1-byte write at byte 0, weak load at byte 1).
run_case("""
#include <pthread.h>
#include <stdatomic.h>
union U { atomic_int w; atomic_uchar b[4]; } u;
atomic_int flag = 0;
void *writer(void *p) {
    (void)p;
    atomic_store_explicit(&u.w, 0x0101, memory_order_relaxed);
    atomic_store_explicit(&u.b[0], 5, memory_order_relaxed);
    atomic_store_explicit(&flag, 1, memory_order_relaxed);
    return 0;
}
void *reader(void *p) {
    (void)p;
    if (atomic_load_explicit(&flag, memory_order_relaxed) == 1) {
        int v = (int)atomic_load_explicit(&u.b[1], memory_order_relaxed);
        __CPROVER_assert(v == 1, "m1");
    }
    return 0;
}
void check(void) {
    pthread_t t1, t2;
    pthread_create(&t1, 0, writer, 0);
    pthread_create(&t2, 0, reader, 0);
    pthread_join(t1, 0);
    pthread_join(t2, 0);
}""", {124})

print("Weak atomic modification-order invalidation cases passed", len(rows) + 1)
