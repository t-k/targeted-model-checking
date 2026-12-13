PREFIX ?= /opt/homebrew
CPPFLAGS += -I$(PREFIX)/include
CXXFLAGS += -std=c++17 -O2 -Wall -Wextra
CFLAGS += -std=c11 -O2 -Wall -Wextra
LDLIBS += -L$(PREFIX)/lib -lcrypto
.PHONY: all test proof bench kernel
all: build/tmc build/tmc-sat

build:
	mkdir -p $@

build/tmc: src/tmc.cpp src/common.hpp | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< $(LDLIBS) -o $@

build/reuse.o: src/reuse.c | build
	$(CC) $(CPPFLAGS) $(CFLAGS) -c $< -o $@

build/tmc-sat: src/sat.cpp src/common.hpp build/reuse.o | build
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) $< build/reuse.o $(LDLIBS) -o $@

kernel: | build
	$(CC) $(CFLAGS) tests/kernel.c src/reuse.c -o build/kernel
	build/kernel

test: all kernel
	pict tests/cache.pict /e:tests/cache.seed.tsv > build/cases.tsv
	pict-check tests/cache.pict tests/cache.seed.tsv build/cases.tsv
	python3 tests/check.py

proof: | build
	tla2tools -metadir build/states proof/Cache.tla
	cbmc src/reuse.c tests/kernel.c --unwind 9 --unwinding-assertions
	sh proof/verify.sh

bench: all
	python3 tests/bench.py
