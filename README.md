# Targeted Model Checking (TMC)

**Targeted Model Checking (`tmc`)** is a fast, incremental C model checker built around an independent **LLVM IR + Z3 + F\*** verification engine (`--engine independent`) with an optional CBMC fallback (`--engine auto`).

TMC is designed for tight edit-verify loops on C systems code, data structures, concurrency primitives, and CBMC-style verification harnesses. It avoids state-space explosion via path merging, interval arithmetic, inductive loop/array/grid summarization, and persistent proof caching — while keeping critical decision kernels formally verified in **F\***, **Lean 4**, and **TLA+**.

## Highlights

- **Independent C Model Checker (`--engine independent`)**: Verifies C translation units directly through Clang/LLVM 22 and Z3 without calling CBMC.
- **Unbounded Inductive Verification (`--induct`)**: Proves arithmetic loops, 1D arrays, and 2D grid kernels for arbitrary 32-bit iteration counts instead of unwinding to a fixed bound.
- **Symbolic-Length VLAs & Row Bounds**: Verifies variable-length arrays without case-splitting on every length, and narrows multidimensional VLA row pointers to catch out-of-row accesses.
- **Rich C & CBMC Harness Support**: 128-bit integers, IEEE 754 `float`/`double`, `byval`/`sret` structs, LLVM aggregates with byte-level pointer provenance, bit/saturating/FP-rounding intrinsics, non-atomic `volatile`, variadic functions (`va_start`/`va_arg`/`va_end`/`va_copy`), standard C string/memory/allocation functions, and `__CPROVER_*` predicates.
- **POSIX Concurrency Verification**: `pthread_create`/`join`/`exit`, `pthread_mutex_*`, `pthread_cond_*` (including `timedwait`), `pthread_rwlock_*`, `pthread_once`, `_Thread_local`, sequentially consistent atomics, data-race detection, and deadlock detection.
- **Formally Verified Core**: Core bounds, alignment, layout, arithmetic, and `rwlock` transition logic are proved in [proof/TmcCore.fst](proof/TmcCore.fst) (extracted via KaRaMeL to [src/generated/TmcCore.h](src/generated/TmcCore.h)), with memory and concurrency protocols checked in Lean 4 and TLA+.
- **Incremental Caching**: Caches verified results across runs (token-level for native, whole-unit and pruned-entry bitcode hashing for LLVM, and SIMD NEON/SSE2 CNF clause reuse for CBMC).

## Installation

### Prebuilt Release Binaries (Linux x86_64 & macOS arm64)

Download the tarball for your platform (`linux-x86_64` or `macos-arm64`) and `SHA256SUMS` from [GitHub Releases](https://github.com/t-k/targeted-model-checking/releases), verify the checksum, and extract:

**Linux (Ubuntu 24.04 x86_64)**:

```sh
# Install runtime libraries (LLVM 22 from apt.llvm.org, Z3, OpenSSL)
curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key | sudo gpg --dearmor -o /usr/share/keyrings/llvm-archive-keyring.gpg
echo "deb [signed-by=/usr/share/keyrings/llvm-archive-keyring.gpg] https://apt.llvm.org/noble/ llvm-toolchain-noble-22 main" | sudo tee /etc/apt/sources.list.d/llvm-22.list
sudo apt-get update && sudo apt-get install -y clang-22 libllvm22 libclang-cpp22 libz3-4 libssl3

curl -LO https://github.com/t-k/targeted-model-checking/releases/download/v0.12.0/targeted-model-checking-v0.12.0-linux-x86_64.tar.gz
curl -LO https://github.com/t-k/targeted-model-checking/releases/download/v0.12.0/SHA256SUMS
sha256sum --ignore-missing -c SHA256SUMS
tar -xzf targeted-model-checking-v0.12.0-linux-x86_64.tar.gz
cd targeted-model-checking-v0.12.0-linux-x86_64
./tmc --version
```

**macOS (Apple Silicon arm64)**:

```sh
brew install llvm@22 z3 openssl@3
curl -LO https://github.com/t-k/targeted-model-checking/releases/download/v0.12.0/targeted-model-checking-v0.12.0-macos-arm64.tar.gz
curl -LO https://github.com/t-k/targeted-model-checking/releases/download/v0.12.0/SHA256SUMS
shasum -a 256 --ignore-missing -c SHA256SUMS
tar -xzf targeted-model-checking-v0.12.0-macos-arm64.tar.gz
cd targeted-model-checking-v0.12.0-macos-arm64
./tmc --version
```

### Build from Source

Prerequisites:

- **Linux x86_64** or **macOS arm64**
- C++17 and C11 compilers, OpenSSL (`libcrypto`), Z3, LLVM 22 + Clang 22 development libraries
- Optional: CBMC 6.11+ & CaDiCaL (only needed for `--engine auto`/`cbmc`/`smt` or differential tests), F*/KaRaMeL, Lean 4, TLA+ (`tla2tools`)

On Linux (Ubuntu 24.04 with LLVM 22 from `apt.llvm.org`):

```sh
sudo apt-get install -y clang-22 llvm-22-dev libclang-22-dev libclang-cpp22-dev libz3-dev libssl-dev
make -j4 CC=/usr/lib/llvm-22/bin/clang CXX=/usr/lib/llvm-22/bin/clang++
./tmc --version
```

On macOS with Homebrew (`LLVM_ROOT=/opt/homebrew/opt/llvm@22`, `PREFIX=/opt/homebrew`):

```sh
brew install llvm@22 z3 openssl@3
PATH="/usr/bin:/opt/homebrew/bin:$PATH" make -j4
./tmc --version
```

By default on macOS, `make` links an in-process Clang driver (`CLANG_LINK=local`). On Linux (or to link against shared `libclang-cpp` on macOS), `make` uses `CLANG_LINK=shared`.

## Quick Start

### Run Examples

```sh
# Memory safety & struct array updates (independent engine, no CBMC)
./tmc --engine independent --stats --timeout-ms 30000 examples/memory.c valid
./tmc --engine independent --stats examples/memory.c invalid

# Unbounded inductive verification for loops, arrays, and 2D grids
./tmc --engine native --stats --induct examples/induction.c count
./tmc --engine native --stats --induct examples/series.c series
./tmc --engine independent --stats --induct examples/arrays.c copy series
./tmc --engine independent --stats --induct examples/grid.c transpose
./tmc --engine independent --stats --induct examples/ir_loop.c check

# Detect a bug that only triggers after 1,000,000 iterations
./tmc --engine native --stats --induct examples/induction.c late
```

From a source checkout (requires `src/` and `tests/`, not bundled in prebuilt release tarballs):

```sh
# Verify TMC's own C clause-reuse kernel
./tmc --engine independent --stats --unit src/reuse.c --unwind 9 tests/kernel.c
```

## CLI Reference

```text
./tmc [options] FILE.c [FUNCTION ...]
./tmc [--timeout-ms N] --cbmc [CBMC options and files ...]
```

Options must precede the first input file. If no entry function is given, `main` is verified.

| Option | Description |
| --- | --- |
| `--engine auto` | Default. Tries `native`, then `llvm` (with a default `10000` ms per-entry budget unless overridden), falling back to `cbmc` for any entry where `llvm` returns `UNKNOWN`. When `cbmc` (or `cadical`) is not in `PATH`, the fallback is skipped with a one-line note on stderr and the independent `UNKNOWN` results stand; an explicit `--engine cbmc`/`smt` or `--cbmc` still exits `2`. |
| `--engine independent` | Tries `native`, then `llvm`. Never invokes CBMC (including for PAL equivalence checks). |
| `--engine llvm` | Runs only the Clang/LLVM IR + Z3 symbolic execution engine. |
| `--engine native` | Runs only the direct unsigned-integer / inductive verifier. |
| `--engine cbmc` | Runs CBMC with TMC's CNF clause-reuse CaDiCaL backend. |
| `--engine smt` | Runs CBMC's incremental SMT (Z3) backend without SAT clause reuse. |
| `--function NAME` | Adds an entry function to verify (repeatable; positional names also accepted). |
| `--unwind N` | Loop/recursion unwind bound (default `8`). Insufficient unwinding is reported as `FAIL`. |
| `--max-steps N` | Maximum IR instruction steps per entry (default `250000`, env `TMC_MAX_STEPS`). |
| `--max-paths N` | Maximum pending symbolic paths per entry (default `2048`, env `TMC_MAX_PATHS`). |
| `--max-objects N` | Maximum memory objects per entry (default `65536`, env `TMC_MAX_OBJECTS`). |
| `--max-spurious-wakeups N` | Explores at most `N` spurious `pthread_cond_wait`/`pthread_cond_timedwait` wakeups per thread (default unlimited, env `TMC_MAX_SPURIOUS_WAKEUPS`, LLVM engine only; rejected for `cbmc`/`smt`/`native`). Use it to verify `while (!pred) pthread_cond_wait(...)`, which otherwise exceeds any unwind bound. Proofs that relied on the limit say so (`spurious-wakeups<=N`). `1` still finds a missing retry loop (`if (!pred) pthread_cond_wait(...)`); `0` assumes that spurious wakeups never happen and therefore hides that bug. Timeouts and signals are never limited. The CBMC fallback of `--engine auto` ignores this option. |
| `--induct` | Enables inductive summarization for loops, arrays, and grids (native and LLVM). The LLVM engine unrolls the remaining loops of an entry once summaries have used up their budget (`TMC_INDUCT_RLIMIT`, a quarter of `--max-steps`, or a quarter of `--indep-timeout-ms`). |
| `--unit FILE.c` | Adds an extra C translation unit to link (repeatable). A `FUNCTION` that `FILE.c` defines, even as `static`, always means that one; if only units define it, more than one of them and any as `static`, the run stops with exit code `2`. |
| `-Ipath`, `-Dname=value` | Preprocessor include/define flags forwarded to all translation units (no space after `-I`/`-D`). |
| `--pal MODULE.c` | Adds a PAL-verified C module for function substitution (repeatable). |
| `--stats` | Prints verification path, query counts, merges, cache hits, induction summaries and fallbacks, the size of the state table (`states`, `statesFull`), and the slowest solver query (`maxQueryMs`, `maxQueryAt`). |
| `--json` | Prints a machine-readable JSON verdict report (`version: 1`) on stdout with per-entry `verdict`, `engine`, `cached`, `proof_method` (`inductive`/`bounded`/`none`), `reachability` (`reachable`/`vacuous`/`unchecked`/`unknown`), `reason`, `unwind_bound`, and optional `detail`. The top level repeats the bounds in effect, including `max_spurious_wakeups` (`null` = unlimited). |
| `--fail-on-vacuous` | Fails (`FAIL`, exit code `10`) when any entry is proved vacuously (contradictory assumptions), including cached `vacuous` hits. |
| `--unwind-as-unknown` | Reports unwinding/recursion bound exhaustion (`unwinding_assertion` / `recursion_bound`) as `UNKNOWN` (exit code `124`) instead of `FAIL` (`10`) without falling back to CBMC under `--engine auto`. Within a single entry, real counterexamples take precedence in `native` and `cbmc` (the LLVM engine stops at the first violation encountered in exploration order). |
| `--timeout-ms N` | Wall-clock time budget in milliseconds across all entries (process-group isolated). Entries that finished before the deadline keep their verdicts and cache records; the rest are reported as `UNKNOWN <entry> (global timeout exceeded)`, and the usual exit code precedence applies. Verification runs always isolate workers in a dedicated process group with a lifetime-pipe guardian and helper watchdogs (`tmc-clang` / `tmc-ir`) so descendants terminate on parent exit, `SIGTERM`/`SIGINT`/`SIGHUP`, or `SIGKILL`. Helper wall-clock timeout defaults to `600000` ms (10 minutes; `N + 5000` ms when `--timeout-ms N` is set), configurable via `TMC_HELPER_TIMEOUT_MS` (`0` = unlimited). |
| `--indep-timeout-ms N` | Per-entry time budget in milliseconds for the independent engine (`0` = unlimited, env `TMC_INDEP_TIMEOUT_MS`; CLI takes precedence). Defaults to `10000` ms under `--engine auto` so timed-out entries fall back to CBMC automatically, and unlimited (`0`) under `--engine independent` / `--engine llvm`. |
| `--object-bits N` | Forwards `--object-bits N` (`1..63`) to CBMC when the CBMC backend runs (including `--engine auto` fallbacks) and includes it in the CBMC cache key. |
| `--unsigned-overflow-check` | Reports unsigned integer wraparound (addition, subtraction, multiplication) as `FAIL`. |
| `--strict-subobject-bounds` | Also narrows subobject bounds on offset-0 initial struct members (env `TMC_STRICT_SUBOBJECT_BOUNDS=1`, LLVM engine only; rejected for `cbmc`/`smt`/`native`/`--full`/`--interval`/`--loop-contracts`, and disables native/CBMC fallback under `--engine auto`). By default, initial struct members preserve their parent's bounds to support C11 6.7.2.1p15 pointer-to-parent conversion, while array-member decay and non-initial members remain narrowed. Note that constant-folded static initializers (e.g. `&global.first`) elide member GEPs in Clang IR and cannot be narrowed even in strict mode. |
| `--interval` | Runs `goto-instrument` interval analysis before CBMC (CBMC backend only). |
| `--loop-contracts` | Enables explicit CBMC loop contracts via `goto-instrument` (CBMC backend only). |
| `--full` | Disables caching and substitution; runs CBMC's built-in solver directly. |
| `--cbmc ...` | Passes all remaining arguments directly to `cbmc`. |
| `--version` | Prints the `tmc` version and exits. |
| `--help` | Prints all options and exit codes on stdout and exits. |

### Resource Budgets

These environment variables tune the LLVM engine. Reaching a budget yields `UNKNOWN` (or more unrolling), never `PASS`. Resource units are Z3's deterministic work counter, about 13 million per second on an Apple M-series core. Malformed values fall back to the default.

| Variable | Default | Meaning |
| --- | --- | --- |
| `TMC_QUERY_RLIMIT` | `400000000` | Z3 resource units for one solver query (`0` = unlimited). |
| `TMC_INDUCT_RLIMIT` | `4000000` | Z3 resource units for all inductive summary attempts of one entry (`0` = unlimited). |
| `TMC_MAX_STATE_WORDS` | `64000000` | Size of the table of visited concurrent states in 8-byte words (about 512 MB). The limit applies to each worker process: with the default of up to 4 entry workers, a batch can use about 2 GB, so lower it or `TMC_ENTRY_WORKERS` where memory is tight. Once it is full, states already in the table are still recognized, new ones are explored without being recorded, and `--stats` and budget-related `UNKNOWN` results say so. |
| `TMC_ENTRY_WORKERS` | up to `4` | Processes that verify the entries of one batch in parallel (`1` = serial). |

### Exit Codes & Verdict Output

| Code | Meaning |
| --- | --- |
| `0` | `PASS <entry> (<qualifier>)` or `HIT <entry> (<qualifier>)` (cached pass) for all entry functions. |
| `10` | `FAIL` — assertion failure, UB/memory/race violation, or insufficient unwind bound. |
| `124` | `UNKNOWN` — unsupported construct, resource budget reached, or `--timeout-ms` exceeded. |
| `2` | Invalid arguments, compilation error, or tool failure. |

Passing and cached-hit lines always include one of three qualifiers:
- `(inductive)` — proved by inductive summarization (`--induct`) without bounded-unwind fallback.
- `(bounded, unwind=N)` — no counterexample found within unwind bound `N`; followed by `, spurious-wakeups<=K` inside the parentheses when `--max-spurious-wakeups K` left out executions.
- `(vacuous)` — contradictory assumptions left zero feasible execution paths and zero feasibly reached assertions.

For CI automation, pass `--json` to inspect `proof_method`, `reachability`, and `reason` independently (entries are emitted in command-line order, global timeouts or argument errors also emit valid JSON with an `error` field; on a global timeout `entries` still lists every entry, the unfinished ones with `reason: "timeout"`). Across multiple entry functions, exit code precedence is `2` (error) > `10` (any `FAIL`) > `124` (any `UNKNOWN`) > `0` (all `PASS`/`HIT`). In particular, the CBMC/SMT backend does not separately check assumption satisfiability on passing runs and therefore reports `reachability: "unchecked"` (whereas the native and LLVM engines report `"reachable"` or `"vacuous"`). Combine with `--fail-on-vacuous` and `--unwind-as-unknown` to fail on vacuous harnesses and distinguish unwinding exhaustion (`124`) from counterexamples (`10`).

## Verification Scope (`--engine independent`)

### Supported C & Harness Features

- **Types & ABI**: Up to 128-bit integers, IEEE 754 `float`/`double`, structs, unions, arrays, flexible array members, symbolic-length VLAs (with row-pointer narrowing in `tmc-clang`), `byval`/`sret` struct arguments/returns, LLVM aggregate values with pointer provenance, entry struct value arguments (pointer-free), and function pointer dispatch over reachable definitions.
- **Intrinsics & Assumptions**: Bit manipulation (`ctlz`/`cttz`/`ctpop`/`bswap`/`bitreverse`/`fshl`/`fshr`), overflow/saturating arithmetic, integer/FP `min`/`max`, FP rounding, non-atomic `volatile` memory operations, and `llvm.assume` (including `"align"` operand bundles).
- **CBMC Contracts & Predicates**: `__CPROVER_assert`, `__CPROVER_assume`, `__CPROVER_precondition`, `__CPROVER_r_ok`, `__CPROVER_w_ok`, `__CPROVER_is_fresh`, `__CPROVER_OBJECT_SIZE`, `__CPROVER_POINTER_OFFSET`, `__CPROVER_same_object` / `__CPROVER_SAME_OBJECT`, `__CPROVER_live_object` / `__CPROVER_LIVE_OBJECT`, `__CPROVER_havoc_object`, `__CPROVER_havoc_slice`, `__CPROVER_forall` / `__CPROVER_exists`, explicit inductive loop contracts (`__CPROVER_loop_invariant`, `__CPROVER_assigns` with runtime write-footprint enforcement, `__CPROVER_decreases`), `__CPROVER_nondet_*`, `__VERIFIER_nondet_*`.
- **Standard Library & Control Flow**: `malloc`, `calloc`, `realloc`, `free`, `aligned_alloc` (C17 DR 460), `posix_memalign` (Darwin non-NULL size-0 semantics), `memcpy`, `memmove`, `memset`, `bzero`, `bcmp`, `strlen`, `strnlen`, `strchr`, `strrchr`, `memchr`, `memcmp`, `strcmp`, `strncmp`, `strcpy`, `stpcpy`, `strncpy`, `strcat`, `strncat` (including macOS `__*_chk`), `strdup`, `strndup`, `snprintf`/`sprintf`/`vsnprintf`/`vsprintf` (including their `__*_chk` variants, flags `-`/`+`/` `/`#`/`0`, width/precision including `*`, and `hh`/`h`/`l`/`ll`/`z`/`t`/`j` length modifiers), `ctype.h` (`isalnum`, `isalpha`, `isblank`, `iscntrl`, `isdigit`, `isgraph`, `islower`, `isprint`, `ispunct`, `isspace`, `isupper`, `isxdigit`, `tolower`, `toupper`, plus Linux glibc `<ctype.h>` lookup tables), `qsort`, `bsearch`, `abs`/`labs`/`llabs`/`imaxabs`, `abort`, `exit`, `_Exit`, `setjmp`/`longjmp` (`_setjmp`/`_longjmp`, `sigsetjmp`/`siglongjmp`).
- **Pointers & Variadic Functions**: Sound `uintptr_t` pointer-to-integer / tagged-pointer casts (`ptrtoint`/`inttoptr`), `va_start`, `va_arg` (scalars, pointers, and structs), `va_end`, `va_copy`, and `va_list` forwarding (Darwin pointer, AAPCS64 struct, and x86-64 SysV struct `va_list` ABIs) with bounds, lifetime, LLVM type-category/width mismatch, and data-race checks.
- **Concurrency**: `pthread_create`/`join`/`exit`/`self`/`equal`, `pthread_mutex_*`, `pthread_cond_*` (including `timedwait`), `pthread_rwlock_*`, `pthread_once` (static and `_Thread_local` control objects, `pthread_exit` rollback and waiter retry), `_Thread_local`, C11 atomics (`relaxed`, `acquire`, `release`, `acq_rel`, `seq_cst`) with modification-order weak-memory exploration and `atomic_thread_fence`, data races, and deadlocks.

### Known Limitations

- `snprintf`/`sprintf`/`vsnprintf`/`vsprintf` currently require concrete format strings (up to 4096 bytes) and concrete integer/width/precision format arguments (symbolic integers and floating-point specifiers return `UNKNOWN`).
- `__builtin_constant_p` (`llvm.is.constant`) evaluates to `0` (the non-constant branch, matching `-O0`), so bugs that exist only in a constant-folded branch are not explored.
- `va_list` checks compare LLVM type category and size/width (distinct C struct tags with identical LLVM ABI layout are not distinguished). On the Linux struct ABIs, scalar variadic arguments wider than 64 bits (such as `long double`) return `UNKNOWN`, and reusing a list after `vsnprintf` consumed it is detected only on x86-64 (other ABIs pass a copy); `long double` assumes ARM64 64-bit IEEE 754 `double`.
- Weak-memory exploration models C11 release-acquire synchronization and TSO-style modification-order store-buffering (up to 64 atomic writes per location) with fail-closed tainting on overlapping mixed-width or symbolic-address atomic writes; out-of-thin-air relaxed load-buffering cycles and `seq_cst`/RMW reads observing stale non-`seq_cst` writes are not modeled.
- `__CPROVER_is_fresh(p, n)` checks that `p` is a valid writable object of at least `n` bytes disjoint from previously claimed `is_fresh` regions in the same path (unlike CBMC contract assumptions, it does not allocate a fresh heap object or exclude stack locals).
- Function contracts (`__CPROVER_requires`, `__CPROVER_ensures`, and function-level `__CPROVER_assigns`) are not supported by the independent engine and stop with a one-line diagnostic (exit `2`).
- Loop contracts (`__CPROVER_loop_invariant`) require `__CPROVER_assigns` and reject top-level `break`/`continue`/`goto`/`return` inside the loop body.
- External OS syscalls, file I/O, signals, and `volatile atomic` hardware MMIO remain out of scope and return `UNKNOWN`.

## Development & Verification Targets

```sh
make -j4 test          # Full unit, PICT combinatorial, and CBMC differential test suites
make proof             # F* proofs + KaRaMeL check, Lean 4 proofs, TLA+ models, CBMC core checks
make sanitize-ir       # Full LLVM IR test suite under ASan + UBSan
make pequiv            # PulseEquiv F*-verified LRAT equivalence checks (SIMD + TmcCore)
make sanitize-pgs      # Proof-Guided Sanitizer checks on src/reuse.c
make fuzz FUZZ_TIME=5  # Targeted-Fuzzing harnesses (PAL parser & batch protocol)
make mutation          # Mutation testing (C + F*/tmfstar)
make mutation-ir       # Mutation testing across IR helper modules & TmcCore.h
```

For detailed architecture notes, proof inventory, and microbenchmarks (in Japanese), see [docs/DESIGN.ja.md](docs/DESIGN.ja.md).

## License

MIT — see [LICENSE](LICENSE).
