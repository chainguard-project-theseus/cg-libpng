#!/bin/sh
# ci/header-check.sh — verify vendored headers match upstream.
#
# Compares each header in include/ with the one Wolfi's libpng-dev
# installs in /usr/include, and requires include/ to hold every header
# libpng-dev installs in /usr/include/libpng16. Prints SKIP when there is
# nothing to compare: no include/, no headers in it, or no libpng-dev
# (/usr/include/png.h).
set -eu

. "$(dirname "$0")/lib.sh"

compared=0

sys_include="/usr/include"
our_include="$REPO_ROOT/include"

echo "=== Header comparison ==="

if [ ! -d "$our_include" ]; then
  skip header-check "no include/ directory"
  exit 0
fi
if [ ! -f "$sys_include/png.h" ]; then
  skip header-check "$sys_include/png.h not installed (libpng-dev)"
  exit 0
fi

for ours in "$our_include"/*.h; do
  [ -f "$ours" ] || continue
  name=$(basename "$ours")
  theirs="$sys_include/$name"
  compared=$((compared + 1))

  if [ ! -f "$theirs" ]; then
    fail "$name is not a libpng-dev header ($theirs missing)"
  elif diff -q "$ours" "$theirs" >/dev/null 2>&1; then
    pass "$name matches"
  else
    fail "$name differs from $theirs"
    diff -u "$theirs" "$ours" | head -20
  fi
done

for theirs in "$sys_include"/libpng16/*.h; do
  [ -f "$theirs" ] || continue
  name=$(basename "$theirs")
  [ -f "$our_include/$name" ] || fail "$name is a libpng-dev header missing from include/"
done

if [ "$compared" -eq 0 ]; then
  skip header-check "include/ has no headers"
elif finish; then
  pass "All $compared headers match"
fi

finish
