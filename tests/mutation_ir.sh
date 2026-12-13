#!/bin/sh
set -eu

# Specify macOS libc++, Clang, and SDK search order explicitly when checking headers directly with tmtc.
sdk=$(xcrun --show-sdk-path)
resource=$(/usr/bin/clang++ -print-resource-dir)
export LLVM_ROOT PREFIX
for name in ir_cache ir_float ir_math quotient linear stack atomic race cond trip array grid range batch ir_loop witness pal_parser pulse_cache; do
    export name
    case "$name" in
        stack|atomic|race|cond|range|batch|witness) header=ir_$name ;;
        *) header=$name ;;
    esac
    test_cmd='cd build && "./${name}_mut"'
    if [ "$name" = witness ]; then
        pict tests/witness.pict /e:tests/witness.seed.tsv >build/witness.tsv
        pict-check tests/witness.pict tests/witness.seed.tsv build/witness.tsv
        test_cmd='cd build && "./${name}_mut" witness.tsv'
    fi
    # For mutants that remove null checks, fail the test as soon as undefined behavior is reached.
    export null_flags=""
    if [ "$name" = stack ]; then null_flags="-fsanitize=null -fsanitize-trap=null"; fi
    profile=targeted
    # Also mutate inverse update arithmetic and PAL fixed-width type selection.
    if [ "$name" = stack ] || [ "$name" = ir_loop ] || [ "$name" = pal_parser ] || [ "$name" = pulse_cache ] || [ "$name" = quotient ]; then profile=full; fi
    tmtc analyze --mutators "$profile" --format text -j 3 \
        --build-cmd 'mkdir -p build && "$CXX" -std=c++17 -O1 $null_flags -Isrc -isystem "$PREFIX/include" -isystem "$LLVM_ROOT/include" -L"$PREFIX/lib" -L"$LLVM_ROOT/lib" -Wl,-rpath,"$LLVM_ROOT/lib" "tests/$name.cpp" -lz3 -lcrypto -lLLVM-22 -o "build/${name}_mut"' \
        --test-cmd "$test_cmd" \
        --parse-arg -xc++ --parse-arg -std=c++17 \
        --parse-arg "-I$LLVM_ROOT/include" --parse-arg "-I$PREFIX/include" \
        --parse-arg -isysroot --parse-arg "$sdk" --parse-arg -nostdinc \
        --parse-arg -isystem --parse-arg "$sdk/usr/include/c++/v1" \
        --parse-arg -isystem --parse-arg "$resource/include" \
        --parse-arg -isystem --parse-arg "$sdk/usr/include" "src/$header.hpp"
done

# Run expensive arithmetic checks first, requiring full 64-bit equivalence against the same reference formula for each mutant.
cbmc -Isrc tests/core.c --function check_product
cbmc -Isrc tests/core.c --function check_offset
cbmc -Isrc tests/core.c --function check_product_equivalence --z3
cbmc -Isrc tests/core.c --function check_offset_equivalence --z3

# Mutate the F*-extracted predicate itself and detect mutants via full-input comparison against the old spec.
tmtc analyze --mutators full --format text -j 3 \
    --build-cmd '"$CC" -std=c11 -Isrc -fsyntax-only tests/core.c' \
    --test-cmd 'cbmc -Isrc tests/core.c --function main && cbmc -Isrc tests/core.c --function check_stack --unsigned-overflow-check && cbmc -Isrc tests/core.c --function check_receipt && cbmc -Isrc tests/core.c --function check_pal_publish && cbmc -Isrc tests/core.c --function check_access && cbmc -Isrc tests/core.c --function check_interval && cbmc -Isrc tests/core.c --function check_offset_equivalence --z3 && cbmc -Isrc tests/core.c --function check_product_equivalence --z3 && cbmc -Isrc tests/core.c --function check_prefix && cbmc -Isrc tests/core.c --function check_tail --z3 && cbmc -Isrc tests/core.c --function check_fits_array --z3 && cbmc -Isrc tests/core.c --function check_arg_layout && cbmc -Isrc tests/core.c --function check_odd_inverse --z3 && cbmc -Isrc tests/core.c --function check_aggregate_bounds && cbmc -Isrc tests/core.c --function check_rwlock_action' \
    --parse-arg -xc --parse-arg -std=c11 --parse-arg -isysroot --parse-arg "$sdk" src/generated/TmcCore.h
