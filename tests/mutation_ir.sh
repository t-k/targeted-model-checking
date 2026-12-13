#!/bin/sh
set -eu

# tmtcでヘッダを直接検査する際、macOSのlibc++、Clang、SDKの探索順を明示する。
sdk=$(xcrun --show-sdk-path)
resource=$(/usr/bin/clang++ -print-resource-dir)
export LLVM_ROOT PREFIX
for name in ir_cache ir_float ir_math atomic race cond forward trip array grid returns range batch ir_loop; do
    export name
    case "$name" in
        atomic|race|cond|forward|range|batch) header=ir_$name ;;
        returns) header=ir_return ;;
        *) header=$name ;;
    esac
    profile=targeted
    # 加算と拡張を含む区間の境界比較も変異させる。
    if [ "$name" = ir_loop ]; then profile=full; fi
    tmtc analyze --mutators "$profile" --format text -j 3 \
        --build-cmd 'mkdir -p build && "$CXX" -std=c++17 -O1 -Isrc -isystem "$PREFIX/include" -isystem "$LLVM_ROOT/include" -L"$PREFIX/lib" -L"$LLVM_ROOT/lib" -Wl,-rpath,"$LLVM_ROOT/lib" "tests/$name.cpp" -lz3 -lcrypto -lLLVM-22 -o "build/${name}_mut"' \
        --test-cmd 'cd build && "./${name}_mut"' \
        --parse-arg -xc++ --parse-arg -std=c++17 \
        --parse-arg "-I$LLVM_ROOT/include" --parse-arg "-I$PREFIX/include" \
        --parse-arg -isysroot --parse-arg "$sdk" --parse-arg -nostdinc \
        --parse-arg -isystem --parse-arg "$sdk/usr/include/c++/v1" \
        --parse-arg -isystem --parse-arg "$resource/include" \
        --parse-arg -isystem --parse-arg "$sdk/usr/include" "src/$header.hpp"
done
