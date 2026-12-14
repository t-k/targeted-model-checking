# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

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
