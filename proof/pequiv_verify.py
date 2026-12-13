"""Verify shipped LLVM IR equivalence for NEON SIMD comparison and F*-extracted C using PulseEquiv."""
import os
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
pequiv = Path(os.environ.get("PULSE_EQUIV", Path.home() / "work/pulse-equiv")) / "tools/pequiv-compare.py"
clang = os.environ.get("CC", "/usr/bin/clang")
cxx = os.environ.get("CXX", "/usr/bin/clang++")

if not pequiv.exists():
    raise SystemExit(f"pulse-equiv not found: {pequiv}")

with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    # 1. src/simd.hpp (equal_bytes, NEON/SSE2) vs src/reuse.c (same_clause, scalar)
    for n in (0, 1, 15, 16, 17, 32, 33):
        opt = work / f"opt_{n}.cpp"
        ref = work / f"ref_{n}.c"
        opt_ll = work / f"opt_{n}.ll"
        ref_ll = work / f"ref_{n}.ll"
        opt.write_text(
            'extern "C" {\n#include "reuse.c"\n}\n'
            '#include "simd.hpp"\n'
            f'extern "C" uint32_t eq_opt(const uint8_t *buf) {{ return equal_bytes(buf, buf + {n}, {n}) ? 1u : 0u; }}\n'
        )
        ref.write_text(
            '#include "reuse.c"\n'
            f'uint32_t eq_ref(const uint8_t *buf) {{ return same_clause(buf, buf + {n}, {n}) ? 1u : 0u; }}\n'
        )
        subprocess.run(
            [cxx, "-std=c++17", "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", f"-I{root/'src'}", opt, "-o", opt_ll],
            check=True,
        )
        subprocess.run(
            [clang, "-std=c11", "-O2", "-fno-strict-aliasing", "-S", "-emit-llvm", f"-I{root/'src'}", ref, "-o", ref_ll],
            check=True,
        )
        r = subprocess.run(
            ["python3", pequiv, "--mode", "checked", "--fuel", "256",
             "--a", ref_ll, "eq_ref", "--b", opt_ll, "eq_opt", "--bytes", str(2 * n)],
            capture_output=True, text=True,
        )
        assert r.returncode == 0 and "Equal (checked)" in r.stdout, (n, r.returncode, r.stdout, r.stderr)
    print("PulseEquiv SIMD equal_bytes == same_clause (checked, n=0,1,15,16,17,32,33) passed")

    # 2. Shipped LLVM IR equivalence: KaRaMeL-extracted C (src/generated/TmcCore.h) vs reference C
    krml_c = work / "krml.c"
    ref_c = work / "core_ref.c"
    krml_c.write_text("""
#include <stdbool.h>
#include <stdint.h>
#include "generated/TmcCore.h"
bool check_separate(uint64_t a, uint64_t n, uint64_t b, uint64_t m) { return TmcCore_separate(a, n, b, m); }
uint64_t check_stackDepth(uint64_t mark, uint64_t current) { return TmcCore_stackDepth(mark, current); }
bool check_stackMatches(uint64_t mark, uint64_t stamp, uint64_t top) { return TmcCore_stackMatches(mark, stamp, top); }
uint32_t check_tail(uint32_t available, uint32_t stride) { return TmcCore_tail(available, stride); }
bool check_prefix(uint64_t old_size, uint64_t new_size) { return TmcCore_prefix(old_size, new_size); }
bool check_offsetFits(uint64_t base, uint64_t distance, uint64_t limit, bool down) { return TmcCore_offsetFits(base, distance, limit, down); }
uint64_t check_negMagnitude(uint64_t x, uint64_t mask) { return TmcCore_negMagnitude(x, mask); }
bool check_quotientStep(bool left, bool strict) { return TmcCore_quotientStep(left, strict); }
uint32_t check_interval(uint64_t a, uint64_t b, uint64_t c, uint64_t d, bool strict) { return TmcCore_interval(a, b, c, d, strict); }
bool check_fitsArray(uint64_t elements, uint32_t extent) { return TmcCore_fitsArray(elements, extent); }
uint32_t check_argLayout(bool byval, bool sret, bool has_call, bool call_byval, bool call_sret, uint64_t size, uint64_t call_size) {
    return TmcCore_argLayout(byval, sret, has_call, call_byval, call_sret, size, call_size);
}
uint32_t check_oddInverse(uint32_t odd) { return (odd & 1u) ? (uint32_t)(odd * TmcCore_oddInverse(odd)) : 1u; }
bool check_aggregateBounds(uint32_t offset, uint32_t width, uint32_t limit) {
    return TmcCore_aggregateBounds(offset, width, limit);
}
uint32_t check_rwlockAction(uint32_t op, bool hw, bool sw, uint32_t rd, uint32_t srd) {
    return TmcCore_rwlockAction(op, hw, sw, rd, srd);
}
""")
    ref_c.write_text("""
#include <stdbool.h>
#include <stdint.h>
bool check_separate(uint64_t a, uint64_t n, uint64_t b, uint64_t m) {
    return (unsigned __int128)a + n <= b || (unsigned __int128)b + m <= a;
}
uint64_t check_stackDepth(uint64_t mark, uint64_t current) {
    return (mark != 0 && mark - 1 <= current) ? (mark - 1) : UINT64_MAX;
}
bool check_stackMatches(uint64_t mark, uint64_t stamp, uint64_t top) {
    return mark == 0 ? stamp == 0 : (top != UINT64_MAX && stamp == top + 1);
}
uint32_t check_tail(uint32_t available, uint32_t stride) {
    return stride == 0 ? 0 : available - available % stride;
}
bool check_prefix(uint64_t old_size, uint64_t new_size) {
    return new_size <= old_size;
}
bool check_offsetFits(uint64_t base, uint64_t distance, uint64_t limit, bool down) {
    return base <= limit && (down ? distance <= base : distance <= limit - base);
}
uint64_t check_negMagnitude(uint64_t x, uint64_t mask) {
    return (x <= mask && x > mask / 2) ? (mask - x + 1) : 0;
}
bool check_quotientStep(bool left, bool strict) {
    return left != strict;
}
uint32_t check_interval(uint64_t a, uint64_t b, uint64_t c, uint64_t d, bool strict) {
    if (strict) return b < c ? 1u : (d <= a ? 2u : 0u);
    return b <= c ? 1u : (d < a ? 2u : 0u);
}
bool check_fitsArray(uint64_t elements, uint32_t extent) {
    return extent != 0 && elements <= (uint64_t)INT64_MAX / 4 / extent;
}
uint32_t check_argLayout(bool byval, bool sret, bool has_call, bool call_byval, bool call_sret, uint64_t size, uint64_t call_size) {
    bool ok_size = size > 0 && size <= UINT32_MAX && (!has_call || size == call_size);
    bool match = !has_call || (byval == call_byval && sret == call_sret);
    return (byval && sret) || !match ? 3u : (!byval && !sret) ? 0u : !ok_size ? 3u : (byval ? 1u : 2u);
}
uint32_t check_oddInverse(uint32_t odd) { (void)odd; return 1u; }
bool check_aggregateBounds(uint32_t offset, uint32_t width, uint32_t limit) {
    return width > 0 && (uint64_t)offset + width <= limit;
}
uint32_t check_rwlockAction(uint32_t op, bool hw, bool sw, uint32_t rd, uint32_t srd) {
    if (op == 0) return sw ? 3u : hw ? 1u : 0u;
    if (op == 1) return hw ? 2u : 0u;
    if (op == 2) return (sw || srd > 0) ? 3u : (hw || rd > 0) ? 1u : 0u;
    if (op == 3) return (hw || rd > 0) ? 2u : 0u;
    if (op == 4) return (sw || srd > 0) ? 0u : 3u;
    if (op == 5) return (hw || rd > 0) ? 3u : 0u;
    return 3u;
}
""")
    for fn in (
        "check_separate", "check_stackDepth", "check_stackMatches", "check_tail",
        "check_prefix", "check_offsetFits", "check_negMagnitude", "check_quotientStep",
        "check_interval", "check_fitsArray", "check_argLayout", "check_oddInverse",
        "check_aggregateBounds", "check_rwlockAction",
    ):
        r = subprocess.run(
            ["python3", pequiv, "--mode", "checked",
             "--a", krml_c, fn, "--b", ref_c, fn,
             "-I", str(root / "src"), "--bytes", "0"],
            capture_output=True, text=True,
        )
        assert r.returncode == 0 and "Equal (checked)" in r.stdout, (fn, r.returncode, r.stdout, r.stderr)
    print("PulseEquiv TmcCore extracted C == reference C (checked, 14 functions) passed")
