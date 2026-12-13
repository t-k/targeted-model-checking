#!/bin/sh
set -eu
palroot=${PAL_ROOT:-$HOME/.local/share/toolchains/pal}
dir=$(mktemp -d build/pal.XXXXXX)
trap 'rm -rf "$dir"' EXIT
mkdir -p build/checked
pal -q --portable -I"$palroot/test/include" -DC2PULSE --only-function same_clause src/reuse.c -o "$dir"
for file in proof/Reuse.fst "$dir/FuncImpl_same_clause.fst"; do
    test -s "$file"
    fstar.exe --report_assumes error --z3rlimit 40 --warn_error -241-247-271-288 --include "$palroot/pulse" --include "$dir" --cache_checked_modules --cache_dir build/checked "$file"
done
