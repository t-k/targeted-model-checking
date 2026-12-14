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
TMC="$(pwd)/build/tmc"
export TMC
"$TMC" --engine independent -Isrc tests/core.c check_product check_offset check_product_equivalence check_offset_equivalence

# Pre-populate a read-only baseline slice cache so each mutant only re-verifies entries whose IR slice changed.
shared_cache=$(mktemp -d "${TMPDIR:-/tmp}/tmc-mut-cache.XXXXXX")
trap 'rm -rf "$shared_cache"' EXIT
"$TMC" --engine independent --unsigned-overflow-check -Isrc tests/core.c check_stack >/dev/null
"$TMC" --engine independent -Isrc tests/core.c check_private_use check_deadline check_acquire check_order check_midpoint check_stop check_widen check_arm check_arm_call check_coefficient check_quotient check_calls check_disjoint check_receipt check_pal_publish check_access check_interval check_offset_equivalence check_product_equivalence check_prefix check_tail check_fits_array check_arg_layout check_odd_inverse check_aggregate_bounds check_rwlock_action >/dev/null
cp -R .tmc/. "$shared_cache/"
TMC_SHARED_CACHE="$shared_cache"
TMC_ENTRY_WORKERS=1
export TMC_SHARED_CACHE TMC_ENTRY_WORKERS

# Mutate the F*-extracted predicate itself and detect mutants via full-input comparison against the old spec.
tmtc analyze --mutators full --format text -j 6 --timeout 60 \
    --build-cmd '"$CC" -std=c11 -Isrc -fsyntax-only tests/core.c' \
    --test-cmd '"$TMC" --engine independent --unsigned-overflow-check -Isrc tests/core.c check_stack && "$TMC" --engine independent -Isrc tests/core.c check_private_use check_deadline check_acquire check_order check_midpoint check_stop check_widen check_arm check_arm_call check_coefficient check_quotient check_calls check_disjoint check_receipt check_pal_publish check_access check_interval check_offset_equivalence check_product_equivalence check_prefix check_tail check_fits_array check_arg_layout check_odd_inverse check_aggregate_bounds check_rwlock_action' \
    --parse-arg -xc --parse-arg -std=c11 --parse-arg -isysroot --parse-arg "$sdk" src/generated/TmcCore.h
