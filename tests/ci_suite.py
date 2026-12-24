"""Parallel CI Python test runner for CBMC-independent suites and differential fuzzing."""
import concurrent.futures
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]

TESTS = [
    "tests/verdict_soundness.py",
    "tests/ci_verdicts.py",
    "tests/weak_mo.py",
    "tests/weak_ptrint.py",
    "tests/cprover_contracts.py",
    "tests/advanced_c.py",
    "tests/diff_fuzz.py",
    "tests/varargs.py",
    "tests/vprintf.py",
    "tests/static_entry.py",
    "tests/partial_results.py",
    "tests/diagnostics.py",
    "tests/state_dedup.py",
    "tests/heap_sync.py",
    "tests/const_table.py",
    "tests/short_circuit.py",
    "tests/parallel_entries.py",
    "tests/ctype.py",
    "tests/loop_break.py",
]


def run_test(rel):
    t0 = time.monotonic()
    p = subprocess.run([sys.executable, str(ROOT / rel)], cwd=ROOT, text=True, capture_output=True)
    dt = time.monotonic() - t0
    return rel, p.returncode, dt, p.stdout, p.stderr


def main():
    workers = min(len(TESTS), os.cpu_count() or 4)
    failed = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for rel, rc, dt, out, err in ex.map(run_test, TESTS):
            status = "PASS" if rc == 0 else f"FAIL({rc})"
            print(f"[{status}] {rel} ({dt:.2f}s)", flush=True)
            if rc != 0:
                failed.append((rel, rc, out, err))
    if failed:
        for rel, rc, out, err in failed:
            print(f"\n=== FAILURE: {rel} (rc={rc}) ===", file=sys.stderr)
            if out:
                print(out, file=sys.stderr)
            if err:
                print(err, file=sys.stderr)
        sys.exit(1)
    print(f"CI suite passed ({len(TESTS)} scripts)")


if __name__ == "__main__":
    main()
