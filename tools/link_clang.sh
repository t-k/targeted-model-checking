#!/bin/sh
# Bundle only the Clang and LLVM implementations referenced by the verifier on macOS into a dedicated library.
set -eu
output=$1
shift
dir=$(dirname "$output")
scratch=$(mktemp -d "$dir/clang-link.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
trap 'exit 1' INT TERM HUP
export LC_ALL=C
nm -uj "$@" >"$scratch/imports"
grep -E '^_.*(llvm|clang|LLVM)' "$scratch/imports" | sort -u >"$scratch/exports"
test -s "$scratch/exports"
# Keep referenced symbols and strip all other implementations at link time.
sed 's/^/-Wl,-u,/' "$scratch/exports" >"$scratch/roots"
libs=$("$LLVM_ROOT/bin/llvm-config" --link-static --libs --system-libs all)
name=libtmc-llvm.dylib
$CXX -dynamiclib -Wl,-dead_strip -Wl,-install_name,@rpath/$name \
    -Wl,-exported_symbols_list,"$scratch/exports" @"$scratch/roots" \
    -L"$PREFIX/lib" -L"$LLVM_ROOT/lib" \
    -lclangCodeGen -lclangFrontend -lclangDriver -lclangSerialization -lclangParse \
    -lclangSema -lclangASTMatchers -lclangAST -lclangLex -lclangAnalysis -lclangSupport \
    -lclangBasic -lclangEdit -lclangAPINotes -lclangOptions -lclangIndex -lclangExtractAPI \
    -lclangRewrite -lclangAnalysisLifetimeSafety $libs -o "$scratch/$name"

# When the library contents change, the executable verified by parent and child also changes.
sum=$(/usr/bin/shasum -a 256 "$scratch/$name")
folder=llvm-${sum%% *}
$CXX "$@" -L"$PREFIX/lib" -lz3 -lcrypto "$scratch/$name" \
    -Wl,-rpath,@loader_path/"$folder" -o "$scratch/tmc-clang"
# Do not overwrite dependencies that an older helper may still be using.
mkdir -p "$dir/$folder"
if ! cmp -s "$scratch/$name" "$dir/$folder/$name"; then
    mv -f "$scratch/$name" "$dir/$folder/$name"
fi
echo "$folder/$name" >"$scratch/path"
mv -f "$scratch/path" "$dir/clang-library.path"
mv -f "$scratch/tmc-clang" "$output"
