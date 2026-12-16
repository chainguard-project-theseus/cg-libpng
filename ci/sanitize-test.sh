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
#     heap-buffer-overflow report, which names the function;
#   - one that reads the string after freeing it fails with
#     heap-use-after-free;
#   - one with a signed integer overflow fails with UBSan's report;
#   - one that never frees the string fails with LeakSanitizer's report,
#     also when the caller's environment turns leak detection off;
#   - one whose child process reads past the string fails on the child's
#     report, though the program itself exits 0;
#   - one that exits 77 prints SKIP and passes;
#   - one that exits 3 with no report fails;
#   - a block that the library frees twice fails with ASan's double-free
#     report, also when the caller's LD_PRELOAD names a build of the
#     library that frees it once, and when the target directory's
#     sanitize/ is a link to that of another target directory, which has
#     such a build and which the run leaves as it was;
#   - under an absolute CARGO_TARGET_DIR, under ones whose names have a
#     space, a comma and a colon, an equals sign, and a percent sign, and
#     under a relative one, the clean one passes and runs from
#     $CARGO_TARGET_DIR/sanitize, beside cargo's output, the overread
#     still fails with its report, and the tree's target/ gets no
#     sanitize/ (the other cases unset a CARGO_TARGET_DIR the caller
#     exports, so it does not move the planted tree's); under the one
#     with the percent sign, a child process's report still fails;
#   - under a TMPDIR of plain characters, the directory of the reports is
#     made there, and is gone when the script ends, with a report and
#     without one;
#   - under a TMPDIR that the script does not use (one with a space in
#     its name, one with a percent sign, and a relative one whose name
#     starts with a dash), the overread fails with its report and nothing
#     is made in that directory, and with no TMPDIR it fails with its
#     report too;
#   - a SANITIZE_PROGRAMS program that reads past the string fails beside
#     a clean smoke test, also one whose file name has a percent sign, a
#     space, a comma and a colon.
# The test makes its planted tree under TMPDIR by the script's rule, so
# it runs under any TMPDIR too: it starts itself once more with a relative
# one, and that run has to pass every case and leave nothing in the
# directory it was started in.
# The sanitize check (.chainguard/ci/sanitize.yaml) and `make sanitize`
# run it. Needs what ci/sanitize.sh needs, and cc for the fixture library.
set -eu

. "$(dirname "$0")/lib.sh"

# TMPDIR, for this test and for what it starts, as ci/sanitize.sh has it:
# the caller's only when that is an absolute path of letters, digits, "/",
# ".", "_" and "-", and /tmp otherwise. The planted tree is made under it,
# and the script runs from that tree, where a relative path names another
# place.
TMPDIR=${TMPDIR:-/tmp}
case $TMPDIR in
  [!/]* | *[!A-Za-z0-9/._-]*) TMPDIR=/tmp ;;
esac
export TMPDIR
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
void fixture_free_twice(char *p);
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
/* The library's own fault. The decoy, another build of the library, does
 * not have it: it frees the block once. */
void fixture_free_twice(char *p) {
    free(p);
#ifndef DECOY
    free(p);
#endif
}
EOF
# lib DIR: build the fixture library as DIR/release/libfixture.so.1, where
# ci/sanitize.sh looks for it when the target directory is DIR.
lib() {
  mkdir -p "$1/release"
  cc -shared -fPIC -Wl,-soname,libfixture.so.1 \
    -o "$1/release/libfixture.so.1" "$plant/src/fixture.c"
}
lib "$plant/target"
# The decoy: a build of the same library without its fault, under the same
# name, in another target directory, whose sanitize/ holds one file. A
# program that runs on it frees the string once where the fixture frees it
# twice.
mkdir -p "$elsewhere/decoy/release" "$elsewhere/decoy/sanitize"
echo "the decoy's" > "$elsewhere/decoy/sanitize/keep"
cc -shared -fPIC -DDECOY -Wl,-soname,libfixture.so.1 \
  -o "$elsewhere/decoy/release/libfixture.so.1" "$plant/src/fixture.c"

# smoke BODY: a smoke test whose main runs BODY with p, the fixture's
# string, and n, an int the compiler cannot fold.
smoke() {
  cat <<EOF
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>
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

# check NAME STATUS TEXT BODY [ARGUMENT...]: with a smoke test running
# BODY, ci/sanitize.sh exits STATUS and its output holds TEXT. It runs with
# CARGO_TARGET_DIR set to ctd, or unset while ctd is empty, so that a value
# the caller exports does not move the planted tree's target directory.
# Each ARGUMENT is one of env's, which starts the script: VARIABLE=VALUE
# puts a variable into the caller's environment, and -u VARIABLE takes one
# out.
ctd=
check() {
  _name=$1 _want=$2 _text=$3
  smoke "$4" > "$plant/tests/abi/smoke.c"
  shift 4
  _rc=0
  if [ -n "$ctd" ]; then
    _out=$(cd "$plant" && env "$@" CARGO_TARGET_DIR="$ctd" sh ci/sanitize.sh 2>&1) || _rc=$?
  else
    _out=$(cd "$plant" && unset CARGO_TARGET_DIR && env "$@" sh ci/sanitize.sh 2>&1) || _rc=$?
  fi
  if [ "$_rc" -eq "$_want" ] && printf '%s\n' "$_out" | grep -qF -- "$_text"; then
    pass "sanitize: $_name: exit $_want, \"$_text\""
  else
    fail "sanitize: $_name: got = exit $_rc, want = exit $_want with \"$_text\""
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}
# holds NAME DIR FILES: DIR, an absolute path, is a directory that holds
# FILES, names on one line, and nothing else: nothing at all when FILES is
# empty.
holds() {
  if [ -d "$2" ]; then
    _got=$(ls -A "$2" | paste -sd ' ' -)
  else
    _got="no such directory"
  fi
  if [ "$_got" = "$3" ]; then
    pass "sanitize: $1: $2 holds ${3:-nothing}"
  else
    fail "sanitize: $1: got = ${_got:-nothing} in $2, want = ${3:-nothing}"
  fi
}

echo "=== ci/sanitize.sh on planted smoke tests ==="
check "clean" 0 "PASS tests/abi/smoke.c under ASan and UBSan" \
  'printf("%s %d\n", p, n); fixture_free(p); return 0;'
check "read past the block" 1 "heap-buffer-overflow" \
  'printf("%d\n", p[4]); fixture_free(p); return 0;'
check "read past the block: the report names the function" 1 " in main " \
  'printf("%d\n", p[4]); fixture_free(p); return 0;'
check "read after free" 1 "heap-use-after-free" \
  'fixture_free(p); printf("%d\n", p[0]); return 0;'
check "signed overflow" 1 "signed integer overflow" \
  'n = n + 1; printf("%d\n", n); fixture_free(p); return 0;'
check "leak" 1 "detected memory leaks" \
  'printf("%s\n", p); p = 0; return 0;'
check "a child process reads past the block, and the program exits 0" 1 \
  "FAIL tests/abi/smoke.c: sanitizer report (exit 0)" \
  'pid_t child = fork(); if (child == 0) { printf("%d\n", p[4]); _exit(0); } if (child < 0) return 4; waitpid(child, NULL, 0); fixture_free(p); return 0;'
check "no checks yet" 0 "SKIP abi-smoke" \
  'fixture_free(p); return 77;'
check "failure with no report" 1 "exits 3 under ASan and UBSan, with no report" \
  'fixture_free(p); return 3;'

echo "=== ci/sanitize.sh and the caller's environment ==="
# The program runs with the script's options and on the library in the
# target directory, whatever the caller's environment says.
check "leak, with leak detection turned off in the caller's environment" 1 "detected memory leaks" \
  'printf("%s\n", p); p = 0; return 0;' \
  ASAN_OPTIONS=detect_leaks=0 LSAN_OPTIONS=detect_leaks=0
check "the library frees a block twice" 1 "attempting double-free" \
  'printf("%s\n", p); fixture_free_twice(p); return 0;'
check "the library frees a block twice, with a build that does not in the caller's LD_PRELOAD" 1 "attempting double-free" \
  'printf("%s\n", p); fixture_free_twice(p); return 0;' \
  "LD_PRELOAD=$elsewhere/decoy/release/libfixture.so.1"
# The loader takes the program's own directory for the place it really is
# in. With the target directory's sanitize/ a link to the decoy's, that
# would be the decoy's, beside the decoy's library.
rm -rf "$plant/target/sanitize"
ln -s "$elsewhere/decoy/sanitize" "$plant/target/sanitize"
check "the library frees a block twice, with target/sanitize a link to the sanitize/ of a build that does not" 1 "attempting double-free" \
  'printf("%s\n", p); fixture_free_twice(p); return 0;'
holds "target/sanitize a link to another target directory's: that directory, as it was" "$elsewhere/decoy/sanitize" keep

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
# Names that an option of the linker, of the loader, of env or of the
# sanitizers would not carry as they are written.
relocated "absolute CARGO_TARGET_DIR, with a space, a comma and a colon in its name" \
  "$elsewhere/a b,c:d" "$elsewhere/a b,c:d"
relocated "absolute CARGO_TARGET_DIR, with an equals sign in its name" \
  "$elsewhere/a=b" "$elsewhere/a=b"
relocated "absolute CARGO_TARGET_DIR, with a percent sign in its name" \
  "$elsewhere/100%pure" "$elsewhere/100%pure"
# A child's report is the one that only its file shows: the program exits 0.
ctd="$elsewhere/100%pure"
check "absolute CARGO_TARGET_DIR, with a percent sign in its name: a child process reads past the block" 1 \
  "FAIL tests/abi/smoke.c: sanitizer report (exit 0)" \
  'pid_t child = fork(); if (child == 0) { printf("%d\n", p[4]); _exit(0); } if (child < 0) return 4; waitpid(child, NULL, 0); fixture_free(p); return 0;'
ctd=
relocated "relative CARGO_TARGET_DIR" out/rel "$plant/out/rel"

echo "=== ci/sanitize.sh and TMPDIR ==="
# Under a TMPDIR of plain characters the directory of the reports is made
# there (the program prints the options it runs with), and is gone when the
# script ends, with a report and without one.
mkdir "$elsewhere/tmp"
check "TMPDIR of plain characters: the reports go under it" 0 "log_path=$elsewhere/tmp/" \
  'printf("%s\n", getenv("ASAN_OPTIONS")); fixture_free(p); return 0;' \
  "TMPDIR=$elsewhere/tmp"
holds "TMPDIR of plain characters: after a run without a report" "$elsewhere/tmp" ""
check "TMPDIR of plain characters: read past the block" 1 "heap-buffer-overflow" \
  'printf("%d\n", p[4]); fixture_free(p); return 0;' \
  "TMPDIR=$elsewhere/tmp"
holds "TMPDIR of plain characters: after a run with a report" "$elsewhere/tmp" ""
# other_tmpdir NAME TMPDIR DIR: with TMPDIR in the caller's environment,
# which names DIR from the planted tree, the overread fails with its
# report and nothing is made in DIR: the script and the compiler it starts
# use /tmp.
other_tmpdir() {
  mkdir -p "$3"
  check "$1: read past the block" 1 "heap-buffer-overflow" \
    'printf("%d\n", p[4]); fixture_free(p); return 0;' \
    "TMPDIR=$2"
  holds "$1" "$3" ""
}
# A space ends a value of the sanitizers' options, and a % starts a pattern
# there. A relative TMPDIR is read from the planted tree, where the script
# runs, and one whose name starts with a dash reads as an option.
other_tmpdir "TMPDIR with a space in its name" "$elsewhere/t m p" "$elsewhere/t m p"
other_tmpdir "TMPDIR with a percent sign in its name" "$elsewhere/100%tmp" "$elsewhere/100%tmp"
other_tmpdir "relative TMPDIR whose name starts with a dash" "-rel" "$plant/-rel"
# No TMPDIR at all: /tmp takes its place.
check "no TMPDIR: read past the block" 1 "heap-buffer-overflow" \
  'printf("%d\n", p[4]); fixture_free(p); return 0;' \
  -u TMPDIR

echo "=== SANITIZE_PROGRAMS ==="
# listed NAME FILE: with FILE, a program that reads past the block, as the
# one that SANITIZE_PROGRAMS names, the script fails on FILE's report
# beside a clean smoke test. SANITIZE_PROGRAMS is a list of words and
# PROGRAM:MORE pairs, so FILE has no space or colon.
listed() {
  smoke 'printf("%d\n", p[4]); fixture_free(p); return 0;' > "$plant/$2"
  plant_sanitize "$2"
  check "$1" 1 "FAIL $2: sanitizer report" \
    'printf("%s\n", p); fixture_free(p); return 0;'
}
listed "a listed program that reads past the block" tests/extra/overread.c
listed "a listed program with a percent sign and a comma in its name" \
  "tests/extra/100%pure,a.c"

# This test's own rule for TMPDIR, at its start. Without it, under a
# relative TMPDIR the planted tree and the directory of the relocated cases
# are made under relative paths, which name nothing from the planted tree,
# where the script runs, and cases fail. So the test starts itself once,
# from a directory of its own and with TMPDIR=., and that run has to pass
# every case, the last one among them, and leave nothing in that directory.
# The run it starts has SANITIZE_TEST_NESTED set and starts none.
if [ -z "${SANITIZE_TEST_NESTED:-}" ]; then
  echo "=== ci/sanitize-test.sh under a relative TMPDIR ==="
  mkdir "$elsewhere/start"
  nested_rc=0
  nested_out=$(cd "$elsewhere/start" && TMPDIR=. SANITIZE_TEST_NESTED=1 sh "$REPO_ROOT/ci/sanitize-test.sh" 2>&1) || nested_rc=$?
  nested_fails=$(printf '%s\n' "$nested_out" | grep -c '^FAIL' || true)
  nested_left=$(ls -A "$elsewhere/start" | paste -sd ' ' -)
  nested_last='PASS sanitize: a listed program with a percent sign and a comma in its name: exit 1, "FAIL tests/extra/100%pure,a.c: sanitizer report"'
  if [ "$nested_rc" -eq 0 ] && [ "$nested_fails" -eq 0 ] && [ -z "$nested_left" ] \
      && printf '%s\n' "$nested_out" | grep -qxF -- "$nested_last"; then
    pass "sanitize: this test, started with TMPDIR=.: it passes every case and leaves nothing in the directory it was started in"
  else
    fail "sanitize: this test, started with TMPDIR=.: got = exit $nested_rc, $nested_fails FAIL lines and '$nested_left' left in the directory it was started in; want = exit 0, the last case's PASS line, no FAIL line and nothing left"
    printf '%s\n' "$nested_out" | sed 's/^/  /'
  fi
fi

finish
