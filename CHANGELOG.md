# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.12.0] - 2026-12-24

### Added

- Standard C `<ctype.h>` support (`isalnum`, `isalpha`, `isblank`, `iscntrl`, `isdigit`, `isgraph`, `islower`, `isprint`, `ispunct`, `isspace`, `isupper`, `isxdigit`, `tolower`, `toupper`) and Linux glibc `<ctype.h>` lookup table models (`__ctype_b_loc`, `__ctype_tolower_loc`, `__ctype_toupper_loc`), plus `llvm.is.constant` handling so glibc's `int` `tolower`/`toupper` macros verify without `-D__NO_CTYPE`.
- Extended `snprintf`/`sprintf`/`vsnprintf`/`vsprintf` format specifier support: flags (`-`, `+`, ` `, `#`, `0`), explicit and `*` width/precision (including `%.Ns` bounded reads without requiring a trailing NUL byte), and integer length modifiers (`hh`, `h`, `l`, `ll`, `z`, `t`, `j`) with concrete arguments.
- Independent component query splitting (`src/ir_split.hpp`) and unit test suite `build/split`, plus regression suites `tests/loop_break.py`, `tests/ctype.py`, and `build/retire` wired into CI and Release workflows.

### Changed

- **Multi-stage constant-table lookup optimization & independent query splitting**: Chained constant-table lookups (such as multi-round S-box / AES-style tables) now materialize via solver definitions and split independent assertion components per query instead of exponential case-splitting, while tracking connected lookup depth rather than total lookup count across independent lanes.
- **Loop-arm conditional `break` merging**: Simple conditional `break` exits inside loop arms are merged back into loop-exit paths rather than forking per iteration, reducing step explosion in scanning loops.
- **Compact concurrent state keys**: State-deduplication keys in `src/ir_state.hpp` and `src/ir_threads.hpp` are compressed (~5x–11x smaller), substantially lowering memory usage for multi-threaded harnesses.
- **Fast post-verification process teardown**: Completed worker processes (`tmc-ir`, `tmc-clang`) retire cleanly without tearing down large Z3/LLVM arenas in the critical exit path, eliminating multi-second post-verdict exit delays.

### Fixed

- **Worker crash partial-result preservation**: When a parallel entry worker terminates abnormally (e.g., `SIGKILL` or Linux OOM killer), verdicts and cache records of entries that already finished are preserved in both text and `--json` output, unfinished entries report `UNKNOWN`, and exit code precedence (`2` > `10` > `124` > `0`) is respected (verified with `proof/EntryPool.tla` and `proof/EntryPoolAbortBug.cfg`).
- **JSON `deadlock` reason classification**: `--json` now classifies deadlock counterexamples with `"reason": "deadlock"` instead of `"assertion"`.

## [0.11.0] - 2026-12-23

### Added

- `vsnprintf`/`vsprintf` (and `__vsnprintf_chk`/`__vsprintf_chk`) share the `snprintf` model, so `va_list` formatting wrappers with concrete formats and arguments can be verified.
- Linux `va_list` support: `va_start`/`va_arg`/`va_end`/`va_copy` now model the AAPCS64 and x86-64 SysV struct layouts in addition to the Darwin pointer layout.
- `--max-spurious-wakeups N` (env `TMC_MAX_SPURIOUS_WAKEUPS`) limits the spurious condition-variable wakeups explored per thread, so `while (!pred) pthread_cond_wait(...)` can be verified. The default stays unlimited. Proofs that depend on the limit carry the qualifier `spurious-wakeups<=N`, also next to `vacuous`, and JSON reports contain `max_spurious_wakeups`.
- `TMC_QUERY_RLIMIT`, `TMC_INDUCT_RLIMIT`, and `TMC_MAX_STATE_WORDS` bound single solver queries, inductive summaries, and the table of visited states. `--stats` reports `maxQueryMs`, `maxQueryAt`, `states`, `statesFull`, `inductionFallbacks`, `inductionUnits`, and `linearUnits`.
- Regression suites `tests/state_dedup.py`, `tests/heap_sync.py`, `tests/const_table.py`, `tests/short_circuit.py`, and `tests/parallel_entries.py` in `tests/ci_suite.py`, plus TLA+ models `proof/SpuriousWake.tla`, `proof/StateTable.tla`, `proof/EntryPool.tla`, `proof/ForkGuard.tla`, and `proof/Settle.tla` with deliberately broken configurations.
- `--help` prints a complete reference (all options and exit codes) on stdout.
- Regression suites `tests/static_entry.py`, `tests/partial_results.py`, `tests/vprintf.py`, and `tests/diagnostics.py`, wired into `tests/ci_suite.py` together with `tests/varargs.py`.

### Changed

- **`--timeout-ms` keeps finished results**: verdicts and cache records of completed entries survive the global timeout in text and JSON output. Unfinished entries are listed as `UNKNOWN` with reason `timeout`, and exit codes follow the normal precedence, so a found `FAIL` now exits `10` instead of `124`. The JSON report still carries the top-level `error` for global timeouts, now alongside populated `entries`.
- **`--engine auto` without CBMC**: a missing `cbmc` or `cadical`, or a `cbmc` older than 6.11, no longer aborts the run with exit `2`; the independent `UNKNOWN` results stand and one note is printed on stderr. Explicit `--engine cbmc`/`smt` and `--cbmc` still exit `2`.
- A solver query that exceeds its budget, including the first incremental attempt, now ends the entry with `UNKNOWN (query budget; raise TMC_QUERY_RLIMIT)` instead of running without limit.
- Entries of one batch are verified in separate processes instead of threads, which contended for locks inside Z3 and the allocator.
- `--induct` stops summarizing after a fixed budget of solver work or steps and unrolls the remaining loops, so entries with many assertions no longer become much slower than without `--induct`.
- Short-circuit `||`/`&&` conditions inside loops are merged into one path per branch target, so scanning loops grow linearly instead of exponentially with the input length.
- Constant tables of up to 4096 bytes are read through a decision tree instead of a chain of array stores, and up to eight recent non-overlapping writes per object are forwarded to later reads instead of one.
- UBSan traps are reported by name with a real source line (for example `undefined behavior: signed integer overflow in addition (UBSan 0)`); `--unsigned-overflow-check` findings read `unsigned integer overflow in ...` and are no longer labelled undefined behavior.
- `unresolved global`, `external`, and `unsupported pthread operation` results name the symbol, suggest `--unit` where it helps, and use the JSON reason `unsupported`.
- Command-line errors name the offending argument, options placed after the input file are explained, and unreadable files are reported by path.

### Fixed

- State deduplication no longer switches off when its table is full, which made slightly larger lock/unlock harnesses fall off a performance cliff; the table is also much larger.
- `pthread_mutex_t`, `pthread_cond_t`, and `pthread_rwlock_t` objects from `malloc`, `calloc`, or `aligned_alloc` no longer return `UNKNOWN (symbolic size)`; a missing NULL check is reported as `FAIL`.
- Verifying a `static` function directly no longer crashes with a use-after-free when global DCE drops the entry, and unreferenced `static` functions can be verified with the built-in Clang.
- `va_arg` compares the requested type with the argument that was passed even when the ABI splits or copies aggregates: reading several scalars as one struct, a struct of another size, or part of a struct is a `va_arg type mismatch` on Darwin and both Linux ABIs. If the call does not reveal the size of an aggregate, the result is `UNKNOWN`. Structs of one size with different members are told apart as well; if the destination of a `va_arg` hides its type, the result is `UNKNOWN`.
- `va_arg` of structs with tail padding or unnamed bit-fields no longer reports a false `va_arg type mismatch`, nor does a scalar argument in LLVM IR that carries neither `noundef` nor `!tbaa`.
- Address casts on a branch that no input takes no longer turn later casts of the whole object into `UNKNOWN (ambiguous subobject address cast)` when the branch is merged with others.
- With `TMC_CLANG=external`, an unreferenced `static` entry is no longer replaced by the summary of a PAL function of the same name.
- The integer relaxation tried before a solver query now counts towards `TMC_QUERY_RLIMIT` and respects the time limit of inductive summaries.
- An entry that `FILE.c` defines as `static` is no longer replaced by a function of the same name from a `--unit` file. If only other units define the entry, several of them and at least one as `static`, the run stops with `ambiguous entry` and exit code `2`.
- Schedules cut by state deduplication no longer count as completed paths, which hid vacuous results from `--fail-on-vacuous`.
- An unreachable right-hand side of `&&` or `||` that casts the address of a member to an integer no longer turns later casts of the whole object into `UNKNOWN`.
- A counterexample found before the global timeout survives a timeout while results are being printed and a cache that cannot be written.
- `TMC_MAX_SPURIOUS_WAKEUPS` is rejected with `--engine cbmc`/`smt`/`native` and prevents the CBMC fallback, like the option.
- Negative and overflowing values of the resource variables (such as `TMC_ENTRY_WORKERS=-1`) select the default instead of a huge limit.
- Worker processes are forked while the process has a single thread, and result pipes are not inherited by other programs.
- Clang diagnostics from units compiled in parallel are printed per unit instead of interleaved.
- Unsupported function contracts (`__CPROVER_requires`/`__CPROVER_ensures`/`__CPROVER_assigns`) produce one clear diagnostic instead of a cascade of syntax errors.

## [0.10.0] - 2026-12-22

### Added

- TLA+ specification (`proof/WeakMo.tla`, positive `proof/WeakMo.cfg`, and negative bug-reproduction `proof/WeakMoBug.cfg`) and PICT combinatorial regression suite (`tests/weak_mo.pict`, `tests/weak_mo.seed.tsv`, `tests/weak_mo.py`) covering weak-atomic modification-order invalidation and fail-closed aliasing.
- Deterministic differential fuzzer (`tests/diff_fuzz.py`) checking randomly generated C programs against exhaustive Python ground truth, plus parallel CI test runner (`tests/ci_suite.py`) wired into both `.github/workflows/ci.yml` and `.github/workflows/release.yml`.

### Changed

- **Multi-entry exit code precedence**: Across multiple entry points, real failures (`FAIL`, exit `10`) now take precedence over inconclusive entries (`UNKNOWN`, exit `124`): `2` (error) > `10` (`FAIL`) > `124` (`UNKNOWN`) > `0` (`PASS`/`HIT`). Previously `124` took precedence over `10`, which could mask counterexamples in CI pipelines that allow `124`.
- **CBMC version gate**: `Backend::prepare` (`src/backend.hpp`) and PAL CBMC equivalence checks (`src/contract.hpp`) now verify `cbmc --version` is `6.11` or newer and fail with exit `2` on older versions instead of running with weaker default checks.
- **CI and Release hardening**: Pinned Linux GitHub Actions runners in `.github/workflows/ci.yml` and `.github/workflows/release.yml` to `ubuntu-24.04` (matching `README.md`), expanded CI to run `tests/ci_suite.py`, and gated `.github/workflows/release.yml` packaging/publishing on unit tests and `tests/ci_suite.py`.

### Fixed

- **Soundness (Weak-atomic `moHistory` false PASS)**: Unified memory writes in the LLVM IR engine (`writeMem`/`transferMem`/`invalidateMo`) so non-atomic writes (`atomic_init`, `memset`, `memcpy`, plain stores, `havoc`, stdlib writes) invalidate overlapping concrete `moHistory` entries instead of leaving stale values in `relaxed`/`acquire` loads, while symbolic-address and mixed-width overlapping atomic writes fail closed (`UNKNOWN`) with byte-range overlap checks against `moTainted` and `moSymbolicAtomics`.
- **Soundness (`ptrtoint`/`inttoptr` address-order false PASS)**: Replaced fixed allocation-order upper bits (`(i + 1) << 36`) in `src/ir_memory.hpp` with symbolic 64-bit base addresses constrained only by non-nullity, alignment, no-wrap, and pairwise non-overlap (`ptrIntAxioms`), preventing false proofs of `(uintptr_t)&a < (uintptr_t)&b` or forced high-bit assumptions while preserving unresolved pointer identity on equality comparisons and unambiguous interior round-trips.
- **Query-count regression (`tests/overflow.py` & `tests/returns.py`)**: Deferred vacuous assertion-reachability checks (`deferredAssertGuards`, snapshotting `s.guard && ptrIntAxioms`) until `completedPaths == 0`, eliminating redundant Z3 queries on normal verifying runs.
- **Undefined behavior detection**:
  - `snprintf`/`sprintf` now check destination overlap with the format string and `%s` arguments, enforce argument count and type/width matching, and reject unsupported `%lc`/`%ls` length modifiers (`UNKNOWN`).
  - `tmc-clang` (`src/clang_row.hpp`) now marks `const` local variables/parameters with `__tmc.freeze` so writes through pointer casts report `FAIL` while permitting valid re-initialization on `lifetime.start`.
  - `setjmp`/`longjmp` now track modifications to non-`volatile` locals (with `__tmc.volatile` AST markers and an IR volatile-access fallback) and report `FAIL` on reads (including `memcpy`, `strlen`/`memcmp`, `byval`, `snprintf`, and atomic RMW) of clobbered locals unless overwritten after `longjmp`.
- **Contracts & docs**: Tightened `__CPROVER_is_fresh` to reject overlapping repeated claims on the same path, documented its scope in `README.md`, and updated outdated `ptrtoint` notes in `docs/DESIGN.ja.md`.

## [0.9.0] - 2026-12-17

### Added

- `--json` CLI option (`src/verdict_json.hpp`) emitting a single strict UTF-8 JSON verdict report (`version: 1`) on stdout with independent per-entry `verdict`, `engine`, `cached`, `proof_method` (`inductive`/`bounded`/`none`), `reachability` (`reachable`/`vacuous`/`unchecked`/`unknown`), `reason`, `unwind_bound`, and optional `detail` fields. Global `--timeout-ms` expiries, worker abnormal exits, and CLI argument errors also emit valid JSON with an `error` field, and `--engine auto` preserves command-line entry ordering across LLVM and CBMC fallbacks.
- `--fail-on-vacuous` CLI option to treat `vacuous` verdicts (both fresh and cached) as `FAIL` (exit `10`), rejecting legacy qualifier-less LLVM cache markers across batch and external Clang paths (`TMC_REQUIRE_QUALIFIER=1`) so reachability is re-verified.
- `--unwind-as-unknown` CLI option to report loop/recursion unwinding bound exhaustion (`unwinding_assertion` / `recursion_bound`) as `UNKNOWN` (exit `124`) instead of `FAIL` (`10`) without falling back to CBMC under `--engine auto`, while preserving `FAIL` (`10`) when a real counterexample is present in `native` or `cbmc`.
- PICT combinatorial and direct regression suite (`tests/ci_verdicts.py`, `tests/ci_verdicts.pict`, `tests/ci_verdicts.seed.tsv`) wired into `Makefile` and `.github/workflows/ci.yml`.

### Changed

- Clarified `README.md` Quick Start by separating prebuilt-tarball examples from the source-checkout-only clause-reuse kernel example (`src/reuse.c` + `tests/kernel.c`), and expanded `.github/workflows/release.yml` tarball smoke tests to exercise inductive Quick Start examples.
- Under `--json`, CBMC/SMT passing results explicitly report `reachability: "unchecked"` because the CBMC backend does not separately check assumption satisfiability, and `--pal` progress lines are routed to `stderr` so `stdout` remains a single valid JSON document.

### Fixed

- Updated `tests/reuse_bench.py` and `tests/bench.py` verdict line checks to match v0.8.0's parenthesized verdict qualifiers (`PASS <entry> (bounded, unwind=8)` / `HIT <entry> (bounded, unwind=8)`).
- Prevented `native` unwinding-bound violations in an earlier loop from hiding real counterexamples or producing false counterexamples in subsequent loops/assertions within the same entry.

## [0.8.0] - 2026-12-15

### Added

- Explicit verdict qualifiers on all passing and cached-hit output lines (`PASS <entry> (<qualifier>)` / `HIT <entry> (<qualifier>)`), distinguishing:
  - `(inductive)`: proved by inductive summarization (`--induct`) with at least one feasible loop proved inductively and no bounded-unwind fallback.
  - `(bounded, unwind=N)`: no counterexample found within unwind bound `N`.
  - `(vacuous)`: contradictory assumptions left zero feasible execution paths and zero feasibly reached assertions.
- Public-binary regression suite (`tests/verdict_soundness.py` with PICT matrix `tests/verdict_soundness.pict` / `tests/verdict_soundness.seed.tsv`) covering quantifier signed/unsigned conversions, operator precedence, `bcmp` return values, and all verdict qualifiers (cold and cached), wired into both Linux x86_64 and macOS arm64 CI jobs alongside `build/ir_cache`.

### Changed

- `PASS <entry>` and `HIT <entry>` output lines now append ` (inductive)`, ` (bounded, unwind=N)`, or ` (vacuous)` across all engines (`native`, `llvm`/`independent`, `cbmc`/`smt`, and `auto`). Scripts matching the exact line `PASS <entry>` should match the prefix `PASS <entry>` or parse the parenthesized qualifier.
- Cache markers (`.ir`, `.slice`, `.native`) now bind and validate the canonical verdict qualifier in their integrity digest so `HIT` preserves the exact qualifier and rejects malformed or mismatched records.
- Unsupported `__CPROVER_forall` / `__CPROVER_exists` forms (such as lower-precedence `||` operators, chained comparisons, floating-point or `>64`-bit bounds, macro-defined bounds, bounds referencing the quantified variable, or non-pure short-circuited bounds) now lower to `__tmc_unsupported_quantifier()` and report `UNKNOWN <entry> (unsupported quantifier)` (exit `124`, with automatic CBMC fallback under `--engine auto`) instead of misparsing or failing with a Clang syntax error.

### Fixed

- **P1 (Quantifier signed/unsigned conversion)**: `lowerBoundedQuantifier` (`src/cprover_contracts.hpp`) now evaluates lower and upper bounds using C's usual arithmetic conversions against the bound variable type (`__typeof__((bound) + ((T)0))`). For `unsigned i`, `(-1 <= i && i < 1) && i == 0` now converts `-1` to `UINT_MAX` and correctly fails instead of clamping the lower bound to `0` and falsely passing, while `unsigned char i` continues to promote to `int` per C11.
- **P1 (Quantifier operator precedence)**: `collectAnd` and relational bound extraction in `src/cprover_contracts.hpp` now respect C operator precedence (refusing to split across `||`, `?:`, assignment, `,`, `==`/`!=`, bitwise `&`/`^`/`|`, or chained comparisons) and track nested `()`/`{}`/`[]`/strings/comments when locating `==>` and lowering nested quantifiers.
- **P1 (`bcmp` return value)**: `bcmp` in `src/ir.cpp` now returns an unconstrained non-zero 32-bit integer (`cmp == 0 || nonZero != 0`) when buffers differ instead of forcing odd values (`| 1`), so assertions requiring odd return values (e.g. `(bcmp("c", "a", 1) & 1) != 0`) correctly fail.

## [0.7.0] - 2026-12-15

### Added

- Parent-death and wall-clock watchdog (`src/watchdog.hpp`) in `tmc-clang` and `tmc-ir`: monitors parent death via inherited lifetime-pipe EOF (`TMC_LIFETIME_FD`), `getppid()` / `TMC_PARENT_PID`, and OS-native events (macOS `kqueue` `EVFILT_PROC`/`EVFILT_READ`, Linux `PR_SET_PDEATHSIG` + `poll`) so orphaned helpers exit promptly (`143`) even when blocked on stdin or Z3.
- Helper self-imposed wall-clock timeout via `TMC_HELPER_TIMEOUT_MS` (`0` = unlimited, `1..999999999` ms; default `600000` ms / 10 minutes, automatically set to `timeout_ms + 5000` ms when `--timeout-ms` is specified), exiting with code `124` on overrun.
- Lifetime-pipe guardian process in `supervised()` (`src/budget.hpp`) that inherits `SIGTERM` ignore from birth and tears down the entire worker process group (`SIGTERM` -> 50 ms -> `SIGKILL`) if the supervisor itself is `SIGKILL`ed at any point (including mid-shutdown).

### Changed

- `tmc` now isolates verification workers in a dedicated process group even when `--timeout-ms` is omitted (except `--version`, `--help`, and passthrough `--cbmc`), ensuring external `SIGINT`/`SIGTERM`/`SIGHUP` stops `tmc-clang`, `tmc-ir`, `cbmc`, and all descendants.
- Normal worker exit (`CLD_EXITED`) now force-stops any stray lingering descendants in the worker's process group before reaping the leader PID while preserving the worker's exit code.

### Fixed

- Prevented orphaned `tmc-clang` processes from running indefinitely after parent termination or timeout fallback.
- Stopped diagnostic writes on worker signal death or watchdog exit from blocking on full/closed stderr pipes (`stop()` runs before diagnostics; `poll(POLLOUT)` + `SIGPIPE` ignore preserves expected exit codes).
- Updated `tests/ir_cache.cpp` expected stamp to match canonicalized `ir::engineStamp()`.

## [0.6.0] - 2026-12-14

### Added

- `--strict-subobject-bounds` CLI flag (and `TMC_STRICT_SUBOBJECT_BOUNDS=1` environment variable) to enforce subobject-bound narrowing on offset-0 initial struct members as well as non-initial members (LLVM engine only; rejected for non-LLVM engines and disables native/CBMC fallback under `--engine auto`, with isolated IR cache keys).

### Changed

- Initial struct member GEPs (field 0 at offset 0) now preserve their parent's bounds by default (while still validating that the member fits inside the parent), supporting C11 6.7.2.1p15 conversions from a pointer to a struct's first member back to the enclosing struct (including subsequent member access and whole-struct copies). Array-member decay (`ArrayType` GEPs) and non-initial struct members remain narrowed.

### Fixed

- Canonicalized numeric environment limits (`TMC_MAX_STEPS`, `TMC_MAX_PATHS`, `TMC_MAX_OBJECTS`) and strict-subobject-bounds mode inside `ir::engineStamp()` so malformed or delimiter-containing environment values cannot collide IR cache keys.

## [0.5.0] - 2026-12-14

### Added

- `--object-bits N` (`1..63`) CLI option to forward object-address bit width to CBMC (both `--engine cbmc`/`smt` and `--engine auto` fallbacks) while isolating CBMC cache keys per bit width.
- `--indep-timeout-ms N` (`0` = unlimited, `1..999999999` ms; env `TMC_INDEP_TIMEOUT_MS`) per-entry time budget for the independent engine (`native` and `llvm` steps and Z3 solver queries), reporting timed-out entries as `UNKNOWN <entry> (independent timeout)` (exit 124) without aborting other entries or internal `--pal` equivalence proofs.

### Changed

- `--engine auto` now applies a default `10000` ms per-entry independent-engine time budget (unless `--indep-timeout-ms` or a valid `TMC_INDEP_TIMEOUT_MS` is set) so deep recursive functions automatically fall back to cached CBMC instead of stalling.

### Fixed

- `main()`'s `--timeout-ms` pre-scan now skips argument values of value-taking flags (`--object-bits`, `--indep-timeout-ms`, `--max-steps`, `--max-paths`, `--max-objects`) so flag ordering before `--timeout-ms` is parsed reliably.

## [0.4.0] - 2026-12-14

### Added

- `--unsigned-overflow-check` CLI flag to report unsigned integer wraparound (addition, subtraction, multiplication) as `FAIL` via Clang UBSan (`-fsanitize=unsigned-integer-overflow`).
- Parallel multi-entry verification in `tmc-clang` (links and verifies bitcode once on the main thread, then dispatches uncached entries across independent worker `LLVMContext`s, tunable via `TMC_ENTRY_WORKERS`).
- Optional trusted read-only shared slice cache (`TMC_SHARED_CACHE`) with directory-independent IR slice fingerprinting for fast cross-worktree and mutation-testing reuse.
- Lean 4–verified symbolic-divisor unsigned remainder over-approximation (`Tmc.Memory.uremRelaxation`) and hybrid bounded-`rlimit` / non-incremental Z3 fallback for linear bitvector queries.

### Changed

- Self-hosted repository verification targets (`make core-check`, `make proof`, and `make mutation-ir`) on `tmc --engine independent` instead of CBMC.
- Enabled concrete pointer decode caching (`TmcCore_access`) for small stack objects (`<= 16` bytes) and switched state deduplication (`Seen`) from `std::set` to an exact-equality hash table.

### Fixed

- Included weak-memory modification-order history (`moHistory`), fence clocks (`releaseFence`, `pendingAcquire`), pointer-int provenance bounds, and frame undef/once state in `Seen::duplicate()` so distinct weak-memory states are never merged.
- Recorded atomic read accesses, race checks, and clock updates on alternative modification-order load branches as well as the primary branch.

## [0.3.0] - 2026-12-14

### Added

- First-class Linux x86_64 support: OS-aware `Makefile` defaults (`PREFIX=/usr`, `LLVM_ROOT=/usr/lib/llvm-22`, overridable `LLVM_LIB`/`CLANG_LIB`), Linux x86_64 CI job, and prebuilt `linux-x86_64` release binaries alongside `macos-arm64`.
- Prebuilt release binary installation instructions for both Linux x86_64 and macOS arm64 in `README.md`.

## [0.2.0] - 2026-12-14

### Added

- CBMC havoc and contract support in `--engine independent`: `__CPROVER_havoc_object`, `__CPROVER_havoc_slice`, `__CPROVER_is_fresh`, `__CPROVER_precondition`, `__CPROVER_forall` / `__CPROVER_exists`, and sound inductive `__CPROVER_loop_invariant` / `__CPROVER_assigns` (with runtime write-footprint checks) / `__CPROVER_decreases`.
- C11 weak memory orders (`memory_order_relaxed`, `acquire`, `release`, `acq_rel`) with modification-order weak-memory exploration (detecting store-buffering and relaxed message-passing races) and `atomic_thread_fence`.
- Sound `uintptr_t` pointer-to-integer and integer-to-pointer casts (`ptrtoint`/`inttoptr`) supporting tagged pointers, offset arithmetic, alignment soundness, and forged-pointer rejection.
- `setjmp`/`longjmp` (`_setjmp`/`_longjmp`, `sigsetjmp`/`siglongjmp`) with frame-liveness and VLA unwinding checks.
- Bounded formatters (`snprintf`, `sprintf`, `__snprintf_chk`, `__sprintf_chk`), `qsort`, `bsearch`, struct-typed `va_arg` (aggregate and `byval`), and `long double` support.
- Configurable exploration budgets via `--max-steps`, `--max-paths`, and `--max-objects` (and `TMC_MAX_STEPS` / `TMC_MAX_PATHS` / `TMC_MAX_OBJECTS`).

## [0.1.0] - 2026-12-14

### Added

- Independent C model checker (`--engine independent`) combining a native unsigned-integer/inductive-loop verifier with an LLVM IR + Z3 symbolic execution engine.
- Inductive loop, 1D array, and 2D grid summarization (`--induct`) for unbounded iteration counts.
- Incremental verification caching with function-level token matching (native), whole-unit and pruned-entry bitcode hashing (LLVM), and CNF clause-reuse with SIMD NEON/SSE2 matching (CBMC backend).
- Symbolic-length VLAs (`llvm.stacksave`/`llvm.stackrestore`), multidimensional VLA row-pointer bounds narrowing (`tmc-clang`), flexible array members, and `realloc` modeling.
- Full C data-layout and ABI support: 128-bit integers, IEEE 754 `float`/`double`, `byval`/`sret` struct passing and returning, LLVM Aggregate values with byte-level pointer provenance tracking, entry struct value arguments, bit/saturating/minmax/FP-rounding intrinsics, non-atomic `volatile` accesses, and `llvm.assume` `align` operand bundles.
- CBMC harness predicates (`__CPROVER_assert`, `__CPROVER_assume`, `__CPROVER_r_ok`, `__CPROVER_w_ok`, `__CPROVER_OBJECT_SIZE`, `__CPROVER_POINTER_OFFSET`, `__CPROVER_same_object`, `__CPROVER_live_object`, `__CPROVER_nondet_*`, `__VERIFIER_nondet_*`).
- C standard library models: `malloc`, `calloc`, `realloc`, `free`, `aligned_alloc` (C17 DR 460), `posix_memalign`, `memcpy`, `memmove`, `memset`, `bzero`, `bcmp`, `strlen`, `strnlen`, `strchr`, `strrchr`, `memchr`, `memcmp`, `strcmp`, `strncmp`, `strcpy`, `stpcpy`, `strncpy`, `strcat`, `strncat` (including macOS fortified `__*_chk` variants), `strdup`, `strndup`, `abs`, `labs`, `llabs`, `imaxabs`, `abort`, `exit`, `_Exit`.
- Variadic function support (`va_start`, `va_arg`, `va_end`, `va_copy`, `va_list` forwarding) with symbolic type-mismatch, bounds, and data-race detection.
- Multi-threaded POSIX verification: `pthread_create`, `pthread_join`, `pthread_exit`, `pthread_self`, `pthread_equal`, `pthread_mutex_*`, `pthread_cond_*` (including `pthread_cond_timedwait`), `pthread_rwlock_*`, `pthread_once` (static and TLS control objects, `pthread_exit` rollback and waiter retry), `_Thread_local`, sequentially consistent atomics, data-race and deadlock detection.
- Formally verified decision kernels in F* (`proof/TmcCore.fst`, extracted via KaRaMeL to `src/generated/TmcCore.h`), Lean 4 (`proof/Memory.lean`), and TLA+ (`proof/RwLock.tla`, etc.).
- Verification toolchain integration: `PulseEquiv` (`make pequiv`), `proof-guided-sanitizer` (`make sanitize-pgs`), `targeted-fuzzing` (`make fuzz`), and `tmfstar`/`tmtc` mutation testing (`make mutation`, `make mutation-ir`).
- `--version` CLI flag.
