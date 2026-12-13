#!/bin/sh
set -eu
out=$(mktemp -d build/core.XXXXXX)
trap 'rm -rf "$out"' EXIT
fstar.exe --report_assumes error --cache_checked_modules --cache_dir "$out" proof/TmcCore.fst
fstar.exe --include proof --cache_dir "$out" --codegen KrmlC --custard_entry_module TmcCore \
  -o "$out/TmcCore.krml" proof/TmcCore.fst
echo '/* Generated from proof/TmcCore.fst by KaRaMeL. */' >"$out/banner"
krml -minimal -header "$out/banner" -bundle 'Custard=*[rename=TmcCore,rename-prefix]' -static-header TmcCore -skip-compilation -skip-makefiles \
  -add-early-include '<stdint.h>' -add-early-include '<stdbool.h>' \
  -tmpdir "$out" "$out/TmcCore.krml"
test -s "$out/TmcCore.h"
if grep -Eq 'init_globals|krml_checked_int_t' "$out/TmcCore.h"; then exit 1; fi
case "${1:-check}" in
  generate) mkdir -p src/generated; cp "$out/TmcCore.h" src/generated/ ;;
  check) diff -u src/generated/TmcCore.h "$out/TmcCore.h" ;;
  *) exit 2 ;;
esac
