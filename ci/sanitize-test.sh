#!/bin/sh
# ci/sanitize-test.sh: fixture tests for ci/sanitize.sh.
#
# A run of ci/sanitize.sh on cg-libpng that reports nothing does not show
# that the sanitizers report at all. This script copies it into a planted
# tree whose ci/lib.sh names a fixture FFI crate and SONAME, with a
# fixture library that hands back a malloc'd 4-byte string, and with
# SANITIZE_PROGRAMS empty but in the last case, and holds:
#   - a smoke test that reads the string and frees it passes;
#   - one that reads a byte past the string fails with ASan's
#     heap-buffer-overflow report;
#   - one that reads the string after freeing it fails with
#     heap-use-after-free;
#   - one with a signed integer overflow fails with UBSan's report;
#   - one that never frees the string fails with LeakSanitizer's report;
#   - one that exits 77 prints SKIP and passes;
#   - one that exits 3 with no report fails;
#   - under an absolute and a relative CARGO_TARGET_DIR, the clean one
#     passes and runs from $CARGO_TARGET_DIR/sanitize, beside cargo's
#     output, the overread still fails, and the tree's target/ gets no
#     sanitize/ (the other cases unset a CARGO_TARGET_DIR the caller
#     exports, so it does not move the planted tree's);
#   - a SANITIZE_PROGRAMS program that reads past the string fails beside
#     a clean smoke test.
# The sanitize check (.chainguard/ci/sanitize.yaml) and `make sanitize`
# run it. Needs what ci/sanitize.sh needs, and cc for the fixture library.
set -eu

. "$(dirname "$0")/lib.sh"

plant=$(mktemp -d)
elsewhere=$(mktemp -d)
trap 'rm -rf "$plant" "$elsewhere"' EXIT
mkdir -p "$plant/ci" "$plant/include" "$plant/tests/abi" "$plant/tests/extra" \
  "$plant/src" "$plant/target/release"
# plant_sanitize PROGRAMS: the planted ci/sanitize.sh, with
# SANITIZE_PROGRAMS="PROGRAMS".
plant_sanitize() {
  sed "s|^SANITIZE_PROGRAMS=.*|SANITIZE_PROGRAMS=\"$1\"|" \
    "$REPO_ROOT/ci/sanitize.sh" > "$plant/ci/sanitize.sh"
  if ! grep -qx "SANITIZE_PROGRAMS=\"$1\"" "$plant/ci/sanitize.sh"; then
    fail "ci/sanitize.sh has no SANITIZE_PROGRAMS= line to plant \"$1\" in"
    exit 1
  fi
}
plant_sanitize ""
# A fixture FFI crate and SONAME, in place of cg-libpng's.
sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
  -e 's/^SONAME=.*/SONAME=libfixture.so.1/' "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"
cat > "$plant/include/fixture.h" <<'EOF'
char *fixture_name(void);
void fixture_free(char *p);
EOF
cat > "$plant/src/fixture.c" <<'EOF'
#include <stdlib.h>
#include <string.h>
char *fixture_name(void) {
    char *p = malloc(4);
    if (p) memcpy(p, "abc", 4);
    return p;
}
void fixture_free(char *p) { free(p); }
EOF
# lib DIR: build the fixture library as DIR/release/libfixture.so.1, where
# ci/sanitize.sh looks for it when the target directory is DIR.
lib() {
  mkdir -p "$1/release"
  cc -shared -fPIC -Wl,-soname,libfixture.so.1 \
    -o "$1/release/libfixture.so.1" "$plant/src/fixture.c"
}
lib "$plant/target"

# smoke BODY: a smoke test whose main runs BODY with p, the fixture's
# string, and n, an int the compiler cannot fold.
smoke() {
  cat <<EOF
#include <limits.h>
#include <stdio.h>
#include "fixture.h"
int main(int argc, char **argv) {
    (void)argv;
    char *p = fixture_name();
    int n = INT_MAX - 1 + argc;
    if (!p) return 2;
    $1
}
EOF
}

# check NAME STATUS TEXT BODY: with a smoke test running BODY, ci/sanitize.sh
# exits STATUS and its output holds TEXT. It runs with CARGO_TARGET_DIR set
# to ctd, or unset while ctd is empty, so that a value the caller exports
# does not move the planted tree's target directory.
ctd=
check() {
  _name=$1 _want=$2 _text=$3
  smoke "$4" > "$plant/tests/abi/smoke.c"
  _rc=0
  if [ -n "$ctd" ]; then
    _out=$(cd "$plant" && CARGO_TARGET_DIR=$ctd sh ci/sanitize.sh 2>&1) || _rc=$?
  else
    _out=$(cd "$plant" && unset CARGO_TARGET_DIR && sh ci/sanitize.sh 2>&1) || _rc=$?
  fi
  if [ "$_rc" -eq "$_want" ] && printf '%s\n' "$_out" | grep -qF -- "$_text"; then
    pass "sanitize: $_name: exit $_want, \"$_text\""
  else
    fail "sanitize: $_name: got = exit $_rc, want = exit $_want with \"$_text\""
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

echo "=== ci/sanitize.sh on planted smoke tests ==="
check "clean" 0 "PASS tests/abi/smoke.c under ASan and UBSan" \
  'printf("%s %d\n", p, n); fixture_free(p); return 0;'
check "read past the block" 1 "heap-buffer-overflow" \
  'printf("%d\n", p[4]); fixture_free(p); return 0;'
check "read after free" 1 "heap-use-after-free" \
  'fixture_free(p); printf("%d\n", p[0]); return 0;'
check "signed overflow" 1 "signed integer overflow" \
  'n = n + 1; printf("%d\n", n); fixture_free(p); return 0;'
check "leak" 1 "detected memory leaks" \
  'printf("%s\n", p); p = 0; return 0;'
check "no checks yet" 0 "SKIP abi-smoke" \
  'fixture_free(p); return 77;'
check "failure with no report" 1 "exits 3 under ASan and UBSan, with no report" \
  'fixture_free(p); return 3;'

echo "=== ci/sanitize.sh under a relocated CARGO_TARGET_DIR ==="
# relocated NAME CARGO_TARGET_DIR DIR: with the library under DIR (the
# directory that value names), a clean smoke test passes and runs from
# DIR/sanitize, an overread still fails, and target/ gets no sanitize/.
relocated() {
  ctd=$2
  rm -rf "$plant/target/sanitize"
  lib "$3"
  check "$1: clean" 0 "PASS tests/abi/smoke.c under ASan and UBSan" \
    'printf("%s\n", p); fixture_free(p); return 0;'
  if [ -x "$3/sanitize/abi-smoke" ]; then
    pass "sanitize: $1: the smoke test runs from $3/sanitize"
  else
    fail "sanitize: $1: no $3/sanitize/abi-smoke"
  fi
  check "$1: read past the block" 1 "heap-buffer-overflow" \
    'printf("%d\n", p[4]); fixture_free(p); return 0;'
  if [ -e "$plant/target/sanitize" ]; then
    fail "sanitize: $1: wrote target/sanitize in the tree"
  else
    pass "sanitize: $1: nothing under target/sanitize"
  fi
  ctd=
}
relocated "absolute CARGO_TARGET_DIR" "$elsewhere/abs" "$elsewhere/abs"
relocated "relative CARGO_TARGET_DIR" out/rel "$plant/out/rel"

echo "=== SANITIZE_PROGRAMS ==="
smoke 'printf("%d\n", p[4]); fixture_free(p); return 0;' > "$plant/tests/extra/overread.c"
plant_sanitize tests/extra/overread.c
check "a listed program that reads past the block" 1 "FAIL tests/extra/overread.c: sanitizer report" \
  'printf("%s\n", p); fixture_free(p); return 0;'

finish
