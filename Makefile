PREFIX ?= /opt/homebrew
CPPFLAGS += -I$(PREFIX)/include
CXXFLAGS += -std=c++17 -O2 -Wall -Wextra
CFLAGS += -std=c11 -O2 -Wall -Wextra
LDLIBS += -L$(PREFIX)/lib -lcrypto
.PHONY: all test proof bench kernel
all: build/tmc build/tmc-sat build/tmc-prove

build:
	mkdir -p $@

build/tmc-prove: proof/contract.sh | build
	cp $< $@

build/tmc: src/tmc.cpp src/common.hpp src/contract.hpp src/native.hpp src/budget.hpp src/backend.hpp | build build/tmc-prove
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< $(LDLIBS) -lz3 -o $@

build/reuse.o: src/reuse.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

build/tmc-sat: src/sat.cpp src/simd.hpp src/common.hpp build/reuse.o | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< build/reuse.o $(LDLIBS) -o $@

kernel: | build
	$(CC) $(CFLAGS) tests/kernel.c src/reuse.c -o build/kernel
	build/kernel

build/simd: tests/simd.cpp src/simd.hpp build/reuse.o
	$(CXX) $(CXXFLAGS) -Isrc $< build/reuse.o -o $@

test: all kernel build/simd
	pict tests/simd.pict /e:tests/simd.seed.tsv > build/simd.tsv
	pict-check tests/simd.pict tests/simd.seed.tsv build/simd.tsv
	build/simd build/simd.tsv
	pict tests/native.pict /e:tests/native.seed.tsv > build/native.tsv
	pict-check tests/native.pict tests/native.seed.tsv build/native.tsv
	python3 tests/native.py
	python3 tests/differential.py
	python3 tests/budget.py
	pict tests/backend.pict /e:tests/backend.seed.tsv > build/backend.tsv
	pict-check tests/backend.pict tests/backend.seed.tsv build/backend.tsv
	python3 tests/backend.py
	pict tests/cache.pict /e:tests/cache.seed.tsv > build/cases.tsv
	pict-check tests/cache.pict tests/cache.seed.tsv build/cases.tsv
	python3 tests/check.py

LEAN ?= $(HOME)/.elan/bin/lean +leanprover/lean4:v4.36.0
proof: all | build
	$(LEAN) proof/Simd.lean
	$(LEAN) proof/Induction.lean
	tla2tools -metadir build/budget-states proof/Budget.tla
	tla2tools -metadir build/states proof/Cache.tla
	cbmc src/reuse.c tests/kernel.c --unwind 9 --unwinding-assertions
	sh proof/verify.sh
	python3 tests/contracts.py

bench: all build/simd
	build/simd --bench
	python3 tests/bench.py

TMFSTAR ?= tmfstar
.PHONY: mutation sanitize
mutation: | build
	tmtc analyze --build-cmd 'mkdir -p build && "$$CC" -O1 tests/kernel.c src/reuse.c -o build/kernel-mut' --test-cmd 'build/kernel-mut' --format text -j 3 src/reuse.c
	$(TMFSTAR) analyze --proof-only -j 2 --format text proof/Reuse.fst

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
