#!/bin/sh
set -eu
root=${PAL_ROOT:-$HOME/.local/share/toolchains/pal}
dir=$(mktemp -d "${TMC_TEMP:-.tmc}/proof.XXXXXX")
trap 'rm -rf "$dir"' EXIT
file="$dir/Func_$3.fst"
case "$1" in
translate)
    pal -q --portable -I"$root/test/include" -DC2PULSE --only-function "$3" "$2" -o "$dir"
    test -s "$file"
    # Do not publish a proof receipt if conditions disappeared due to header substitution or similar changes.
    count=$(grep -Ec '^[[:space:]]*requires[[:space:]]+pure[[:space:]]+' "$file" || :)
    test "$count" -eq "$4"
    grep -Eq "^[[:space:]]*ensures[[:space:]]+(rewrites_to|pure)[[:space:]]+.*ret_${3}([^[:alnum:]_]|$)" "$file"
    cp "$file" "$5"
    ;;
verify)
    cp "$2" "$file"
    mkdir "$dir/cache"
    if [ "$#" -eq 4 ]; then
        set -- --include "$4"
    else
        set --
    fi
    fstar.exe --report_assumes error --z3rlimit 40 --warn_error -241-247-271-288 --include "$root/pulse" --include "$dir" "$@" --cache_checked_modules --cache_dir "$dir/cache" "$file"
    ;;
*) exit 2 ;;
esac
