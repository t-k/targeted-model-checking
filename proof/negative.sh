#!/bin/sh
# negative.sh MODULE CONFIG MESSAGE: succeed only when TLC rejects the deliberately broken configuration for the given reason.
out=$(tla2tools -metadir "build/$2-states" -config "proof/$2.cfg" "proof/$1.tla" 2>&1)
rc=$?
if [ "$rc" -eq 0 ] || ! printf '%s\n' "$out" | grep -q "$3"; then
    printf '%s\nExpected %s to fail with: %s\n' "$out" "$2" "$3" >&2
    exit 1
fi
