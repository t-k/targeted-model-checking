#!/bin/sh
set -eu
root=${PAL_ROOT:-$HOME/.local/share/toolchains/pal}
dir=$(mktemp -d "${TMC_TEMP:-.tmc}/proof.XXXXXX")
trap 'rm -rf "$dir"' EXIT
mkdir "$dir/cache"
pal -q --portable -I"$root/test/include" -DC2PULSE --only-function "$2" "$1" -o "$dir"
file="$dir/Func_$2.fst"
test -s "$file"
grep -Eq "^[[:space:]]*ensures[[:space:]]+(rewrites_to|pure)[[:space:]]+.*ret_${2}([^[:alnum:]_]|$)" "$file"
fstar.exe --report_assumes error --z3rlimit 40 --warn_error -241-247-271-288 --include "$root/pulse" --include "$dir" --cache_checked_modules --cache_dir "$dir/cache" "$file"
