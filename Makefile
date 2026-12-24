ifeq ($(shell uname -s),Darwin)
PREFIX ?= /opt/homebrew
LLVM_ROOT ?= $(PREFIX)/opt/llvm@22
else
PREFIX ?= /usr
LLVM_ROOT ?= /usr/lib/llvm-22
endif
LLVM_LIB ?= -lLLVM-22
CLANG_LIB ?= -lclang-cpp
ifneq ($(PREFIX),/usr)
PREFIX_INC = -I$(PREFIX)/include
PREFIX_SYSINC = -isystem $(PREFIX)/include
PREFIX_LIB = -L$(PREFIX)/lib
endif
CPPFLAGS += $(PREFIX_INC)
CXXFLAGS += -std=c++17 -O2 -Wall -Wextra
CFLAGS += -std=c11 -O2 -Wall -Wextra
LDLIBS += $(PREFIX_LIB) -lcrypto
.PHONY: all test proof bench kernel
all: build/tmc build/tmc-ir build/tmc-clang build/tmc-sat build/tmc-prove

build:
	mkdir -p $@

build/tmc-prove: proof/contract.sh | build
	cp $< $@

build/tmc: src/tmc.cpp src/ir_driver.hpp src/progress.hpp src/verdict_json.hpp src/cprover_contracts.hpp src/ir_batch.hpp src/env.hpp src/ir_identity.hpp src/ir_cache.hpp src/common.hpp src/contract.hpp src/pal_parser.hpp src/pulse_cache.hpp src/native.hpp src/ir_witness.hpp src/native_switch.inc src/native_array.inc src/native_grid.inc src/array.hpp src/grid.hpp src/trip.hpp src/budget.hpp src/watchdog.hpp src/backend.hpp | build build/tmc-prove
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -DLLVM_ROOT='"$(LLVM_ROOT)"' $< $(LDLIBS) -lz3 -o $@

build/reuse.o: src/reuse.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

build/tmc-sat: src/sat.cpp src/simd.hpp src/common.hpp build/reuse.o | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< build/reuse.o $(LDLIBS) -o $@

kernel: | build
	$(CC) $(CFLAGS) tests/kernel.c src/reuse.c -o build/kernel
	build/kernel

build/simd: tests/simd.cpp src/simd.hpp build/reuse.o
	$(CXX) $(CXXFLAGS) -Isrc $< build/reuse.o -o $@

build/group: tests/group.cpp src/budget.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/grid: tests/grid.cpp src/grid.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/array: tests/array.cpp src/array.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/trip: tests/trip.cpp src/trip.hpp | build
	$(CXX) $(CXXFLAGS) $(CPPFLAGS) -Isrc $< -L$(PREFIX)/lib -lz3 -o $@

build/budget: tests/budget.cpp src/budget.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

test: all kernel build/pulse_cache build/pal_parser build/budget build/simd test-ir build/group build/trip build/array build/grid
	build/pulse_cache
	build/pal_parser
	build/trip
	build/array
	build/grid
	pict tests/grid.pict /e:tests/grid.seed.tsv >build/grid.tsv
	pict-check tests/grid.pict tests/grid.seed.tsv build/grid.tsv
	pict tests/arrays.pict /e:tests/arrays.seed.tsv >build/arrays.tsv
	pict-check tests/arrays.pict tests/arrays.seed.tsv build/arrays.tsv
	pict tests/loops.pict /e:tests/loops.seed.tsv >build/loops.tsv
	pict-check tests/loops.pict tests/loops.seed.tsv build/loops.tsv
	python3 tests/loops.py
	python3 tests/grid.py
	python3 tests/arrays.py
	build/group
	pict tests/simd.pict /e:tests/simd.seed.tsv > build/simd.tsv
	pict-check tests/simd.pict tests/simd.seed.tsv build/simd.tsv
	build/simd build/simd.tsv
	pict tests/native.pict /e:tests/native.seed.tsv > build/native.tsv
	pict-check tests/native.pict tests/native.seed.tsv build/native.tsv
	pict tests/direct_switch.pict /e:tests/direct_switch.seed.tsv >build/direct_switch.tsv
	pict-check tests/direct_switch.pict tests/direct_switch.seed.tsv build/direct_switch.tsv
	python3 tests/direct_switch.py
	python3 tests/native.py
	python3 tests/differential.py
	build/budget
	python3 tests/budget.py
	pict tests/watchdog.pict /e:tests/watchdog.seed.tsv > build/watchdog.tsv
	pict-check tests/watchdog.pict tests/watchdog.seed.tsv build/watchdog.tsv
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/watchdog.py
	pict tests/backend.pict /e:tests/backend.seed.tsv > build/backend.tsv
	pict-check tests/backend.pict tests/backend.seed.tsv build/backend.tsv
	python3 tests/backend.py
	pict tests/cli_options.pict /e:tests/cli_options.seed.tsv > build/cli_options.tsv
	pict-check tests/cli_options.pict tests/cli_options.seed.tsv build/cli_options.tsv
	python3 tests/cli_options.py
	pict tests/cache.pict /e:tests/cache.seed.tsv > build/cases.tsv
	pict-check tests/cache.pict tests/cache.seed.tsv build/cases.tsv
	python3 tests/check.py

LEAN ?= $(HOME)/.elan/bin/lean +leanprover/lean4:v4.36.0
.PHONY: core-generate core-check
core-generate: | build
	sh proof/extract.sh generate

core-check: all | build
	sh proof/extract.sh check
	build/tmc --engine independent --unsigned-overflow-check -Isrc tests/core.c check_stack
	# Give each function called in main its own entry point so independent assertions do not multiply branches.
	build/tmc --engine independent -Isrc tests/core.c check_private_use check_deadline check_acquire check_order check_midpoint check_stop check_widen check_arm check_arm_call check_coefficient check_quotient check_calls check_disjoint check_receipt check_pal_publish check_access check_interval check_offset check_product check_product_equivalence check_offset_equivalence check_prefix check_tail check_fits_array check_arg_layout check_odd_inverse check_aggregate_bounds check_rwlock_action

.PHONY: pal-cache
build/tmc-prepare-pal: tools/prepare_pal.py | build
	cp $< $@

pal-cache: build/tmc-prepare-pal
	python3 build/tmc-prepare-pal build

proof: all core-check pal-cache | build
	$(LEAN) proof/Simd.lean
	$(LEAN) proof/Induction.lean
	$(LEAN) proof/Overflow.lean
	$(LEAN) proof/Quotient.lean
	$(LEAN) proof/Linear.lean
	tla2tools -metadir build/linear-states proof/Linear.tla
	tla2tools -metadir build/stack-states proof/Stack.tla
	$(LEAN) proof/IrLoop.lean
	tla2tools -metadir build/ir-loop-states proof/IrLoop.tla
	$(LEAN) proof/Grid.lean
	$(LEAN) proof/Returns.lean
	tla2tools -metadir build/returns-states proof/Returns.tla
	tla2tools -metadir build/scan-states proof/Scan.tla
	tla2tools -metadir build/switch-states proof/Switch.tla
	tla2tools -metadir build/armcall-states proof/ArmCall.tla
	tla2tools -metadir build/direct-switch-states proof/DirectSwitch.tla
	tla2tools -metadir build/batch-states proof/Batch.tla
	tla2tools -metadir build/grid-states proof/Grid.tla
	$(LEAN) proof/Array.lean
	tla2tools -metadir build/array-states proof/Array.tla
	$(LEAN) proof/Memory.lean
	$(LEAN) proof/Scan.lean
	$(LEAN) proof/Floating.lean
	$(LEAN) proof/Threads.lean
	tla2tools -metadir build/loop-states proof/Loop.tla
	tla2tools -metadir build/threads-states proof/Threads.tla
	tla2tools -metadir build/weakmo-states -config proof/WeakMo.cfg proof/WeakMo.tla
	sh -c 'out=$$(tla2tools -metadir build/weakmo-bug-states -config proof/WeakMoBug.cfg proof/WeakMo.tla 2>&1); rc=$$?; test $$rc -ne 0 && printf "%s\n" "$$out" | grep -q "Invariant Soundness is violated."'
	tla2tools -metadir build/threadscan-states proof/ThreadScan.tla
	tla2tools -metadir build/publication-states proof/Publication.tla
	tla2tools -metadir build/forward-states proof/Forward.tla
	sh proof/negative.sh Forward ForwardOverlapBug "Invariant Safe is violated"
	sh proof/negative.sh Forward ForwardUnknownBug "Invariant Safe is violated"
	sh proof/negative.sh Forward ForwardJoinBug "Invariant Safe is violated"
	tla2tools -metadir build/spuriouswake-states proof/SpuriousWake.tla
	tla2tools -metadir build/spuriouswake-zero-states -config proof/SpuriousWakeZero.cfg proof/SpuriousWake.tla
	sh proof/negative.sh SpuriousWake SpuriousWakeIfBug "Invariant Safe is violated"
	sh proof/negative.sh SpuriousWake SpuriousWakePruneBug "Deadlock reached"
	tla2tools -metadir build/statetable-states proof/StateTable.tla
	tla2tools -metadir build/statetable-feasible-states -config proof/StateTableFeasible.cfg proof/StateTable.tla
	sh proof/negative.sh StateTable StateTableBug "Invariant Safe is violated"
	sh proof/negative.sh StateTable StateTableVacuousBug "Invariant Safe is violated"
	tla2tools -metadir build/entrypool-states proof/EntryPool.tla
	sh proof/negative.sh EntryPool EntryPoolBug "Invariant Safe is violated"
	sh proof/negative.sh EntryPool EntryPoolAbortBug "Invariant Safe is violated"
	tla2tools -metadir build/forkguard-states proof/ForkGuard.tla
	sh proof/negative.sh ForkGuard ForkGuardThreadBug "Invariant Safe is violated"
	sh proof/negative.sh ForkGuard ForkGuardDeadlineBug "Invariant Safe is violated"
	tla2tools -metadir build/settle-states proof/Settle.tla
	sh proof/negative.sh Settle SettleLifetimeBug "Invariant Safe is violated"
	sh proof/negative.sh Settle SettleCacheBug "Invariant Safe is violated"
	tla2tools -metadir build/condition-states proof/Condition.tla
	tla2tools -metadir build/rwlock-states proof/RwLock.tla
	tla2tools -metadir build/timedwait-states proof/TimedWait.tla
	tla2tools -metadir build/tls-states proof/Tls.tla
	tla2tools -metadir build/palguard-states proof/PalGuard.tla
	tla2tools -metadir build/pulsecache-states proof/PulseCache.tla
	tla2tools -metadir build/memory-states proof/Memory.tla
	tla2tools -metadir build/resize-states proof/Resize.tla
	tla2tools -metadir build/compile-states proof/Compile.tla
	tla2tools -metadir build/toolchain-states proof/Toolchain.tla
	tla2tools -metadir build/budget-states proof/Budget.tla
	tla2tools -deadlock -metadir build/watchdog-states proof/Watchdog.tla
	tla2tools -metadir build/states proof/Cache.tla
	tla2tools -metadir build/impact-states proof/Impact.tla
	build/tmc --engine independent --unit src/reuse.c --unwind 9 tests/kernel.c
	sh proof/verify.sh
	python3 tests/contracts.py
	pict tests/palguard.pict /e:tests/palguard.seed.tsv >build/palguard.tsv
	pict-check tests/palguard.pict tests/palguard.seed.tsv build/palguard.tsv
	python3 tests/palguard.py
	pict tests/pulse_cache.pict /e:tests/pulse_cache.seed.tsv >build/pulse_cache.tsv
	pict-check tests/pulse_cache.pict tests/pulse_cache.seed.tsv build/pulse_cache.tsv
	python3 tests/pulse_cache.py
	python3 tests/pulse_prep.py

bench: all build/simd
	build/simd --bench
	python3 tests/bench.py
	python3 tests/ir_bench.py
	python3 tests/reuse_bench.py

TMFSTAR ?= tmfstar
.PHONY: mutation sanitize
mutation: | build
	tmtc analyze --build-cmd 'mkdir -p build && "$$CC" -O1 tests/kernel.c src/reuse.c -o build/kernel-mut' --test-cmd 'build/kernel-mut' --format text -j 3 src/reuse.c
	$(TMFSTAR) analyze --proof-only -j 2 --format text proof/Reuse.fst
	$(TMFSTAR) analyze --proof-only -j 2 --format text proof/TmcCore.fst

sanitize: | build
	$(CC) -std=c11 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all tests/kernel.c src/reuse.c -o build/kernel-san
	build/kernel-san

.PHONY: bench-stress
bench-stress: all
	python3 tests/stress.py

.PHONY: sanitize-simd
sanitize: sanitize-simd
sanitize-simd: | build
	$(CC) -O1 -g -fsanitize=address,undefined -c src/reuse.c -o build/reuse-san.o
	$(CXX) -std=c++17 -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc tests/simd.cpp build/reuse-san.o -o build/simd-san
	build/simd-san

PGS_DIR ?= $(HOME)/work/proof-guided-sanitizer
TF_DIR ?= $(HOME)/work/targeted-fuzzing
PULSE_EQUIV ?= $(HOME)/work/pulse-equiv
FUZZ_TIME ?= 10
.PHONY: pequiv sanitize-pgs fuzz
pequiv:
	PULSE_EQUIV="$(PULSE_EQUIV)" python3 proof/pequiv_verify.py

sanitize-pgs: | build
	$(PGS_DIR)/bin/pgs-verify -std=c11 -O2 src/reuse.c -o build/reuse.cert.json
	$(PGS_DIR)/bin/pgs-cc --pgs-cert=build/reuse.cert.json --pgs-stats=build/reuse.pgs.stats.json -std=c11 -O2 -c src/reuse.c -o build/reuse-pgs.o
	$(PGS_DIR)/bin/pgs-cc --pgs-cert=build/reuse.cert.json -std=c11 -O2 tests/kernel.c build/reuse-pgs.o -o build/kernel-pgs
	$(PGS_DIR)/bin/pgs-cxx --pgs-cert=build/reuse.cert.json -std=c++17 -O2 -Isrc tests/simd.cpp build/reuse-pgs.o -o build/simd-pgs
	build/kernel-pgs
	build/simd-pgs

fuzz: | build
	$(TF_DIR)/bin/tf-cxx -std=c++17 -O1 -g -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -Isrc -I$(PREFIX)/include tests/fuzz_pal_parser.cpp -L$(PREFIX)/lib -lcrypto -o build/fuzz_pal_parser
	$(TF_DIR)/bin/tf-cxx -std=c++17 -O1 -g -fsanitize=fuzzer,address,undefined -fno-sanitize-recover=all -Isrc -I$(PREFIX)/include tests/fuzz_batch.cpp -L$(PREFIX)/lib -lcrypto -o build/fuzz_batch
	build/fuzz_pal_parser -max_total_time=$(FUZZ_TIME) -max_len=1024
	build/fuzz_batch -max_total_time=$(FUZZ_TIME) -max_len=1024

IR_FLAGS = -Isrc $(PREFIX_SYSINC) -isystem $(LLVM_ROOT)/include
IR_LIBS = $(PREFIX_LIB) -L$(LLVM_ROOT)/lib -Wl,-rpath,$(LLVM_ROOT)/lib -lz3 $(LLVM_LIB) -lcrypto -pthread

build/tmc build/ir.o: src/quotient.hpp

build/tmc build/ir_cache build/ir.o build/forward build/atomic build/ir_float build/returns build/ir_loop build/array build/grid: src/generated/TmcCore.h

build/ir.o: src/ir.cpp src/ir_bits.hpp src/ir_diag.hpp src/ir_stack.hpp src/linear.hpp src/ir_access.inc src/ir_scan.inc src/ir_stdlib.inc src/ir_varargs.hpp src/ir_ctype.hpp src/ir_format.hpp src/ir_witness.hpp src/env.hpp src/ir_identity.hpp src/ir_loop.inc src/ir_region.inc src/ir_loop.hpp src/ir_entry.hpp src/ir_define.hpp src/ir_split.hpp src/ir_intervals.hpp src/ir_range.hpp src/ir_return.hpp src/ir_threads.hpp src/ir_cond.hpp src/ir_race.hpp src/ir_state.hpp src/ir_pthread.inc src/ir_atomic.hpp src/common.hpp src/ir_cache.hpp src/ir_memory.hpp src/ir_forward.hpp src/ir_math.hpp src/ir_float.hpp | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) -c $< -o $@

build/tmc-ir: src/ir_main.cpp src/process_exit.hpp src/watchdog.hpp build/ir.o
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) src/ir_main.cpp build/ir.o $(IR_LIBS) -o $@

# Shrink the library loaded at startup on macOS when the corresponding static archives exist.
ifeq ($(shell uname -s),Darwin)
ifneq ($(and $(wildcard $(LLVM_ROOT)/lib/libclangFrontend.a),$(wildcard $(LLVM_ROOT)/lib/libLLVMCore.a),$(wildcard $(LLVM_ROOT)/bin/llvm-config)),)
CLANG_LINK ?= local
endif
endif
CLANG_LINK ?= shared

build/clang.o: src/clang.cpp src/entry_pool.hpp src/process_exit.hpp src/clang_row.hpp src/cprover_contracts.hpp src/verdict_json.hpp src/env.hpp src/ir_identity.hpp src/ir_entry.hpp src/ir_batch.hpp src/common.hpp src/watchdog.hpp | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) -c $< -o $@

# Do not reuse an existing output solely by timestamp if the link mode changed within the same second.
.PHONY: relink-clang
ifneq ($(shell cat build/clang-link.mode 2>/dev/null),$(CLANG_LINK))
build/tmc-clang: relink-clang
else ifeq ($(CLANG_LINK),local)
ifeq ($(wildcard $(addprefix build/,$(shell cat build/clang-library.path 2>/dev/null))),)
build/tmc-clang: relink-clang
endif
endif

build/tmc-clang: build/clang.o build/ir.o tools/link_clang.sh
ifeq ($(CLANG_LINK),local)
	CXX="$(CXX)" PREFIX="$(PREFIX)" LLVM_ROOT="$(LLVM_ROOT)" sh tools/link_clang.sh $@ build/clang.o build/ir.o
else ifeq ($(CLANG_LINK),shared)
	$(CXX) $(CXXFLAGS) build/clang.o build/ir.o $(IR_LIBS) $(CLANG_LIB) -o $@
else
	$(error CLANG_LINK must be local or shared)
endif
	@echo "$(CLANG_LINK)" >build/clang-link.mode

build/forward: tests/forward.cpp src/ir_forward.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/pulse_cache: tests/pulse_cache.cpp src/pulse_cache.hpp src/common.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -o $@

build/pal_parser: tests/pal_parser.cpp src/pal_parser.hpp src/common.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -o $@

build/cond: tests/cond.cpp src/ir_cond.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/race: tests/race.cpp src/ir_race.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/atomic: tests/atomic.cpp src/ir_atomic.hpp src/env.hpp src/ir_memory.hpp src/ir_forward.hpp | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< $(IR_LIBS) -o $@

build/ir_math: tests/ir_math.cpp src/ir_math.hpp src/ir_intervals.hpp src/ir_range.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< $(IR_LIBS) -o $@

build/ir_float: tests/ir_float.cpp src/ir_float.hpp src/env.hpp src/ir_memory.hpp src/ir_forward.hpp | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< $(IR_LIBS) -o $@

build/ir_cache: tests/ir_cache.cpp src/ir_cache.hpp src/env.hpp src/ir_identity.hpp src/common.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -lz3 -o $@

.PHONY: test-ir
build/returns: tests/returns.cpp src/ir_return.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/range: tests/range.cpp src/ir_range.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/batch: tests/batch.cpp src/env.hpp src/ir_batch.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/ir_loop: tests/ir_loop.cpp src/ir_loop.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/witness: tests/witness.cpp src/ir_witness.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -lz3 -o $@

build/entry_pool: tests/entry_pool.cpp src/entry_pool.hpp src/process_exit.hpp src/watchdog.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $< -o $@

build/retire: tests/retire.cpp src/ir_entry.hpp src/common.hpp build/ir.o
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< build/ir.o $(IR_LIBS) -o $@

build/valid: tests/valid.cpp src/env.hpp src/ir_memory.hpp src/ir_forward.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< $(IR_LIBS) -o $@

build/stack: tests/stack.cpp src/ir_stack.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) $(IR_FLAGS) $< $(IR_LIBS) -o $@

build/split: tests/split.cpp src/ir_split.hpp | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -lz3 -o $@

build/linear: tests/linear.cpp src/linear.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -lz3 -o $@

build/quotient: tests/quotient.cpp src/quotient.hpp src/generated/TmcCore.h | build
	$(CXX) $(CXXFLAGS) -Isrc $(CPPFLAGS) $< $(LDLIBS) -lz3 -o $@

test-ir: all build/stack build/split build/linear build/quotient build/witness build/valid build/ir_loop build/batch build/range build/returns build/forward build/cond build/race build/atomic build/ir_math build/ir_cache build/ir_float build/entry_pool build/retire
	build/stack
	build/split
	build/linear
	build/quotient
	build/ir_loop
	build/batch
	build/range
	build/returns
	build/forward
	build/cond
	build/race
	build/atomic
	build/ir_float
	cd build && ./ir_cache
	@set -e; for name in ir driver math transfer impact float threads cond forward returns exits range interval clang ir_loop stride valid witness resize flex switch armcall overflow quotient linear stack row byval aggregate subobject intrinsics cprover stdlib varargs rwlock scan firstbyte threadscan publication timedwait tls; do \
	  pict tests/$$name.pict /e:tests/$$name.seed.tsv >build/$$name.tsv; \
	  pict-check tests/$$name.pict tests/$$name.seed.tsv build/$$name.tsv; \
	done
	build/valid build/valid.tsv
	build/witness build/witness.tsv
	build/ir_math build/math.tsv
	python3 tests/toolchain.py build $(CLANG_LINK)
	LLVM_ROOT="$(LLVM_ROOT)" PREFIX="$(PREFIX)" python3 tests/ir_driver.py build/driver.tsv
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/clang.py
	python3 tests/ir_loop.py
	python3 tests/returns.py
	python3 tests/scan.py
	python3 tests/switch.py
	python3 tests/armcall.py
	python3 tests/overflow.py
	python3 tests/quotient.py
	python3 tests/linear.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/stack.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/byval.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/aggregate.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/subobject.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/intrinsics.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/cprover.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/cprover_contracts.py
	python3 tests/verdict_soundness.py
	python3 tests/ci_verdicts.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/weak_mo.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/weak_ptrint.py
	python3 tests/diff_fuzz.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/advanced_c.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/stdlib.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/varargs.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/vprintf.py
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/static_entry.py
	python3 tests/partial_results.py
	python3 tests/diagnostics.py
	python3 tests/state_dedup.py
	python3 tests/heap_sync.py
	python3 tests/const_table.py
	python3 tests/short_circuit.py
	python3 tests/parallel_entries.py
	build/entry_pool
	build/retire
	LLVM_ROOT="$(LLVM_ROOT)" python3 tests/rwlock.py
	python3 tests/flex.py
	python3 tests/resize.py
	python3 tests/ir.py
	python3 tests/impact.py
	python3 tests/float.py
	python3 tests/timedwait.py
	python3 tests/tls.py
	python3 tests/publication.py
	python3 tests/threadscan.py
	python3 tests/threads.py

.PHONY: sanitize-ir
sanitize: sanitize-ir
sanitize-ir: build/tmc
	mkdir -p build/san-ir
	pict tests/ir.pict /e:tests/ir.seed.tsv >build/ir.tsv
	pict-check tests/ir.pict tests/ir.seed.tsv build/ir.tsv
	pict tests/transfer.pict /e:tests/transfer.seed.tsv >build/transfer.tsv
	pict-check tests/transfer.pict tests/transfer.seed.tsv build/transfer.tsv
	pict tests/impact.pict /e:tests/impact.seed.tsv >build/impact.tsv
	pict-check tests/impact.pict tests/impact.seed.tsv build/impact.tsv
	pict tests/float.pict /e:tests/float.seed.tsv >build/float.tsv
	pict-check tests/float.pict tests/float.seed.tsv build/float.tsv
	pict tests/threads.pict /e:tests/threads.seed.tsv >build/threads.tsv
	pict-check tests/threads.pict tests/threads.seed.tsv build/threads.tsv
	pict tests/cond.pict /e:tests/cond.seed.tsv >build/cond.tsv
	pict-check tests/cond.pict tests/cond.seed.tsv build/cond.tsv
	pict tests/forward.pict /e:tests/forward.seed.tsv >build/forward.tsv
	pict-check tests/forward.pict tests/forward.seed.tsv build/forward.tsv
	pict tests/timedwait.pict /e:tests/timedwait.seed.tsv >build/timedwait.tsv
	pict tests/tls.pict /e:tests/tls.seed.tsv >build/tls.tsv
	pict-check tests/timedwait.pict tests/timedwait.seed.tsv build/timedwait.tsv
	pict-check tests/tls.pict tests/tls.seed.tsv build/tls.tsv
	pict tests/publication.pict /e:tests/publication.seed.tsv >build/publication.tsv
	pict-check tests/publication.pict tests/publication.seed.tsv build/publication.tsv
	pict tests/threadscan.pict /e:tests/threadscan.seed.tsv >build/threadscan.tsv
	pict-check tests/threadscan.pict tests/threadscan.seed.tsv build/threadscan.tsv
	pict tests/firstbyte.pict /e:tests/firstbyte.seed.tsv >build/firstbyte.tsv
	pict-check tests/firstbyte.pict tests/firstbyte.seed.tsv build/firstbyte.tsv
	pict tests/scan.pict /e:tests/scan.seed.tsv >build/scan.tsv
	pict-check tests/scan.pict tests/scan.seed.tsv build/scan.tsv
	pict tests/stack.pict /e:tests/stack.seed.tsv >build/stack.tsv
	pict-check tests/stack.pict tests/stack.seed.tsv build/stack.tsv
	pict tests/row.pict /e:tests/row.seed.tsv >build/row.tsv
	pict-check tests/row.pict tests/row.seed.tsv build/row.tsv
	pict tests/byval.pict /e:tests/byval.seed.tsv >build/byval.tsv
	pict-check tests/byval.pict tests/byval.seed.tsv build/byval.tsv
	pict tests/aggregate.pict /e:tests/aggregate.seed.tsv >build/aggregate.tsv
	pict-check tests/aggregate.pict tests/aggregate.seed.tsv build/aggregate.tsv
	pict tests/intrinsics.pict /e:tests/intrinsics.seed.tsv >build/intrinsics.tsv
	pict-check tests/intrinsics.pict tests/intrinsics.seed.tsv build/intrinsics.tsv
	pict tests/cprover.pict /e:tests/cprover.seed.tsv >build/cprover.tsv
	pict-check tests/cprover.pict tests/cprover.seed.tsv build/cprover.tsv
	pict tests/stdlib.pict /e:tests/stdlib.seed.tsv >build/stdlib.tsv
	pict-check tests/stdlib.pict tests/stdlib.seed.tsv build/stdlib.tsv
	pict tests/varargs.pict /e:tests/varargs.seed.tsv >build/varargs.tsv
	pict-check tests/varargs.pict tests/varargs.seed.tsv build/varargs.tsv
	pict tests/rwlock.pict /e:tests/rwlock.seed.tsv >build/rwlock.tsv
	pict-check tests/rwlock.pict tests/rwlock.seed.tsv build/rwlock.tsv
	pict tests/linear.pict /e:tests/linear.seed.tsv >build/linear.tsv
	pict-check tests/linear.pict tests/linear.seed.tsv build/linear.tsv
	pict tests/quotient.pict /e:tests/quotient.seed.tsv >build/quotient.tsv
	pict-check tests/quotient.pict tests/quotient.seed.tsv build/quotient.tsv
	pict tests/overflow.pict /e:tests/overflow.seed.tsv >build/overflow.tsv
	pict-check tests/overflow.pict tests/overflow.seed.tsv build/overflow.tsv
	pict tests/armcall.pict /e:tests/armcall.seed.tsv >build/armcall.tsv
	pict-check tests/armcall.pict tests/armcall.seed.tsv build/armcall.tsv
	pict tests/switch.pict /e:tests/switch.seed.tsv >build/switch.tsv
	pict-check tests/switch.pict tests/switch.seed.tsv build/switch.tsv
	pict tests/returns.pict /e:tests/returns.seed.tsv >build/returns.tsv
	pict-check tests/returns.pict tests/returns.seed.tsv build/returns.tsv
	pict tests/exits.pict /e:tests/exits.seed.tsv >build/exits.tsv
	pict-check tests/exits.pict tests/exits.seed.tsv build/exits.tsv
	pict tests/range.pict /e:tests/range.seed.tsv >build/range.tsv
	pict-check tests/range.pict tests/range.seed.tsv build/range.tsv
	pict tests/clang.pict /e:tests/clang.seed.tsv >build/clang.tsv
	pict-check tests/clang.pict tests/clang.seed.tsv build/clang.tsv
	pict tests/ir_loop.pict /e:tests/ir_loop.seed.tsv >build/ir_loop.tsv
	pict-check tests/ir_loop.pict tests/ir_loop.seed.tsv build/ir_loop.tsv
	pict tests/stride.pict /e:tests/stride.seed.tsv >build/stride.tsv
	pict-check tests/stride.pict tests/stride.seed.tsv build/stride.tsv
	pict tests/interval.pict /e:tests/interval.seed.tsv >build/interval.tsv
	pict-check tests/interval.pict tests/interval.seed.tsv build/interval.tsv
	pict tests/witness.pict /e:tests/witness.seed.tsv >build/witness.tsv
	pict-check tests/witness.pict tests/witness.seed.tsv build/witness.tsv
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(IR_FLAGS) tests/witness.cpp $(IR_LIBS) -o build/san-ir/witness
	build/san-ir/witness build/witness.tsv
	pict tests/flex.pict /e:tests/flex.seed.tsv >build/flex.tsv
	pict-check tests/flex.pict tests/flex.seed.tsv build/flex.tsv
	pict tests/resize.pict /e:tests/resize.seed.tsv >build/resize.tsv
	pict-check tests/resize.pict tests/resize.seed.tsv build/resize.tsv
	pict tests/valid.pict /e:tests/valid.seed.tsv >build/valid.tsv
	pict-check tests/valid.pict tests/valid.seed.tsv build/valid.tsv
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(IR_FLAGS) tests/valid.cpp $(IR_LIBS) -o build/san-ir/valid
	build/san-ir/valid build/valid.tsv
	cp build/tmc build/san-ir/
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(IR_FLAGS) -c src/ir.cpp -o build/san-ir/ir.o
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(IR_FLAGS) src/ir_main.cpp build/san-ir/ir.o $(IR_LIBS) -o build/san-ir/tmc-ir
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $(IR_FLAGS) src/clang.cpp build/san-ir/ir.o $(IR_LIBS) -lclang-cpp -o build/san-ir/tmc-clang
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/clang.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/ir_loop.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/returns.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/scan.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/switch.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/armcall.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/overflow.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/quotient.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/linear.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/stack.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/byval.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/aggregate.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/intrinsics.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/cprover.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/cprover_contracts.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/weak_ptrint.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/advanced_c.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/stdlib.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/varargs.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/vprintf.py
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/static_entry.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/diagnostics.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/state_dedup.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/heap_sync.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/const_table.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/short_circuit.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/parallel_entries.py
	$(CXX) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Isrc tests/entry_pool.cpp -o build/san-ir/entry_pool
	build/san-ir/entry_pool
	LLVM_ROOT="$(LLVM_ROOT)" TMC_IR_TEST=build/san-ir/tmc python3 tests/rwlock.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/flex.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/resize.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/ir.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/impact.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/float.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/timedwait.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/tls.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/publication.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/threadscan.py
	TMC_IR_TEST=build/san-ir/tmc python3 tests/threads.py

.PHONY: mutation-ir
mutation-ir: all | build
	PREFIX="$(PREFIX)" LLVM_ROOT="$(LLVM_ROOT)" sh tests/mutation_ir.sh

.PHONY: sanitize-loops
sanitize: sanitize-loops
sanitize-loops: build/tmc-clang build/tmc-ir | build
	pict tests/direct_switch.pict /e:tests/direct_switch.seed.tsv >build/direct_switch.tsv
	pict-check tests/direct_switch.pict tests/direct_switch.seed.tsv build/direct_switch.tsv
	pict tests/grid.pict /e:tests/grid.seed.tsv >build/grid.tsv
	pict-check tests/grid.pict tests/grid.seed.tsv build/grid.tsv
	pict tests/arrays.pict /e:tests/arrays.seed.tsv >build/arrays.tsv
	pict-check tests/arrays.pict tests/arrays.seed.tsv build/arrays.tsv
	pict tests/loops.pict /e:tests/loops.seed.tsv >build/loops.tsv
	pict-check tests/loops.pict tests/loops.seed.tsv build/loops.tsv
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -DLLVM_ROOT='"$(LLVM_ROOT)"' src/tmc.cpp $(LDLIBS) -lz3 -o build/tmc-san
	TMC_NATIVE_TEST=build/tmc-san python3 tests/direct_switch.py
	TMC_NATIVE_TEST=build/tmc-san python3 tests/loops.py
	TMC_NATIVE_TEST=build/tmc-san python3 tests/grid.py
	TMC_NATIVE_TEST=build/tmc-san python3 tests/arrays.py
