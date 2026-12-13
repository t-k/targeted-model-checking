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
    # ヘッダのすり替えなどで条件が消えた場合は証明記録を公開しない。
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
