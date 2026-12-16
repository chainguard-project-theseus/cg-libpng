#!/bin/sh
# ci/abi-test.sh: fixture tests for where ci/abi.sh builds and runs.
#
# A run of ci/abi.sh in the tree, with the tree's own target/, shows
# nothing about a relocated target directory, where a literal target/ path
# would build the smoke test in a directory the tree may lack. This
# script copies ci/abi.sh, ci/lib.sh, ci/expected-exports.txt, include/
# and tests/abi/ into a planted tree with no target/, with the corpus by a
# link, and puts a copy of Wolfi's libpng16.so.16 where scripts/build.sh
# would put cg-libpng's, under the target directory. The copy is not
# cg-libpng, so the checks that tell the two apart (the C runtime it needs,
# ABI-018's aborts) fail; what this holds, for an absolute and a relative
# CARGO_TARGET_DIR, is where the run builds and runs:
#   - the smoke test links against the copy and passes, and runs from
#     $CARGO_TARGET_DIR/release/abi-smoke, beside cargo's output;
#   - the run adds no file to the tree but the target directory itself: no
#     target/, nothing else.
# Then, in a second planted tree whose library and smoke test are fixtures
# (the real smoke test needs the real library), for target directories
# whose names have a space, a comma and a colon, or a =, and a relative one,
# the smoke test runs from $CARGO_TARGET_DIR/release/abi-smoke and passes.
# Where abi-smoke is already a link into another target directory, whose
# library fails the smoke test, to a file that is missing or empty there, or
# to a directory: ci/abi.sh passes all the same, on its own target
# directory's library, the program is a file of that directory and no link,
# and the other directory is left as it was. Where abi-smoke is a directory,
# ci/abi.sh fails at the link step and the directory keeps what it holds.
# Where the caller's environment names another build of the library, in
# LD_PRELOAD, or in LD_LIBRARY_PATH with the program's search path written
# as RUNPATH: the verdict is that of the target directory's own library.
# An LD_PRELOAD entry that is no build of the library, and MALLOC_CONF, still
# reach the smoke test, as ci/challoc.sh and ci/challoc-matrix.sh need.
# A relative TMPDIR of the caller's is read from the directory the test is
# started in, so the test starts itself once more with TMPDIR=., and that
# run has to pass every case and leave nothing behind.
# The lint check abi-tests and `make lint` run it. Needs what ci/abi.sh
# needs: Wolfi's libpng and libpng-dev, cc and c++, readelf and nm.
set -eu

. "$(dirname "$0")/lib.sh"

# A relative TMPDIR is made absolute, for this test and for what it starts:
# the directory the test is started in goes before it. The planted trees and
# the cases' target directories are made under TMPDIR, and ci/abi.sh runs
# from a tree, where a relative path names another place: a target
# directory the test made is not found there.
case ${TMPDIR:-/} in
  /*) ;;
  *)
    TMPDIR=$PWD/$TMPDIR
    export TMPDIR
    ;;
esac
plant=$(mktemp -d)
elsewhere=$(mktemp -d)
trap 'rm -rf "$plant" "$elsewhere"' EXIT
mkdir -p "$plant/ci" "$plant/tests/upstream/src"
cp "$REPO_ROOT/ci/abi.sh" "$REPO_ROOT/ci/lib.sh" "$REPO_ROOT/ci/expected-exports.txt" "$plant/ci/"
cp -R "$REPO_ROOT/include" "$plant/"
cp -R "$REPO_ROOT/tests/abi" "$plant/tests/"
ln -s "$REPO_ROOT/tests/upstream/src/contrib" "$plant/tests/upstream/src/contrib"
lib=$(readlink -f "/usr/lib/$SONAME")
before=$(cd "$plant" && find . | sort)

# check NAME CARGO_TARGET_DIR DIR: ci/abi.sh, run in the planted tree with
# CARGO_TARGET_DIR and the copy under DIR/release (DIR is the directory
# that value names), runs the smoke test from DIR/release/abi-smoke and
# adds no file to the tree outside DIR.
check() {
  _name=$1 _ctd=$2 _dir=$3
  mkdir -p "$_dir/release"
  cp "$lib" "$_dir/release/$SONAME"
  _rc=0
  _out=$(cd "$plant" && CARGO_TARGET_DIR=$_ctd sh ci/abi.sh 2>&1) || _rc=$?
  if printf '%s\n' "$_out" | grep -qF "PASS C ABI smoke tests" && [ -x "$_dir/release/abi-smoke" ]; then
    pass "abi: $_name: the smoke test runs from $_dir/release/abi-smoke"
  else
    fail "abi: $_name: no PASS for the smoke test from $_dir/release/abi-smoke (exit $_rc)"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
  # The target directory itself, when it is in the tree, is not an addition.
  _after=$(cd "$plant" && find . | sort | grep -v "^\./${_dir#"$plant"/}\(/\|\$\)" | grep -vx '\./out' || true)
  _added=$(only_in "$_after" "$before")
  if [ -n "$_added" ]; then
    fail "abi: $_name: the run added to the tree: $(printf '%s\n' "$_added" | head -n 5 | tr '\n' ' ')"
    (cd "$plant" && printf '%s\n' "$_added" | xargs rm -rf)
  else
    pass "abi: $_name: no file added to the tree outside the target directory"
  fi
}

echo "=== ci/abi.sh under a relocated CARGO_TARGET_DIR ==="
check "absolute CARGO_TARGET_DIR" "$elsewhere/abs" "$elsewhere/abs"
check "relative CARGO_TARGET_DIR" out/rel "$plant/out/rel"

# The cases below plant a second tree whose smoke test and library are
# fixtures: the real smoke test needs the real library's functions, and what
# these cases hold is which library the program runs on. The rest of
# ci/abi.sh fails on the fixture library, and the cases read the smoke
# test's lines only.
fx=$(mktemp -d)
trap 'rm -rf "$plant" "$elsewhere" "$fx"' EXIT
mkdir -p "$fx/ci" "$fx/tests/abi" "$fx/tests/upstream/src" "$fx/src"
cp "$REPO_ROOT/ci/abi.sh" "$REPO_ROOT/ci/lib.sh" "$fx/ci/"
cp -R "$REPO_ROOT/include" "$fx/"
ln -s "$REPO_ROOT/tests/upstream/src/contrib" "$fx/tests/upstream/src/contrib"
echo fixture_ping > "$fx/ci/expected-exports.txt"
# The smoke test calls into the library and says where it ran from.
cat > "$fx/tests/abi/smoke.c" <<'EOF'
#include <stdio.h>
#include <stdlib.h>
int fixture_ping(void);
int main(int argc, char **argv) {
    const char *conf = getenv("MALLOC_CONF");
    (void)argc;
    printf("smoke ran from %s\n", argv[0]);
    printf("smoke MALLOC_CONF=%s\n", conf ? conf : "unset");
    return fixture_ping();
}
EOF
echo 'int fixture_ping(void) { return 0; }' > "$fx/src/fixture.c"
echo 'int fixture_ping(void) { return 3; }' > "$fx/src/decoy.c"
fx_root=$(cd "$fx" && pwd)

# mklib DIR SRC: a build of the library from SRC under DIR/release.
mklib() {
  mkdir -p "$1/release"
  cc -shared -fPIC -Wl,-soname,"$SONAME" -o "$1/release/$SONAME" "$2"
}

# fx_run DIR [ASSIGNMENT...]: ci/abi.sh in the fixture tree on the target
# directory DIR with each ASSIGNMENT in its environment; sets fx_rc and
# fx_out.
fx_run() {
  _fdir=$1
  shift
  fx_rc=0
  fx_out=$(cd "$fx" && env "$@" CARGO_TARGET_DIR="$_fdir" sh ci/abi.sh 2>&1) || fx_rc=$?
}

# fx_check NAME CARGO_TARGET_DIR DIR: the smoke test runs from
# DIR/release/abi-smoke, which is where the run passed it.
fx_check() {
  _name=$1 _ctd=$2 _dir=$3
  mklib "$_dir" "$fx/src/fixture.c"
  fx_run "$_ctd"
  if printf '%s\n' "$fx_out" | grep -qF "smoke ran from $_dir/release/abi-smoke" \
      && printf '%s\n' "$fx_out" | grep -qxF "PASS C ABI smoke tests"; then
    pass "abi: $_name: the smoke test runs from $_dir/release/abi-smoke"
  else
    fail "abi: $_name: no PASS for the smoke test from $_dir/release/abi-smoke (exit $fx_rc)"
    printf '%s\n' "$fx_out" | sed 's/^/  /'
  fi
}

echo "=== ci/abi.sh under target directories with names the linker and the loader read ==="
# A name that an option of the linker or the loader's search path would not
# carry as it is written.
fx_check "absolute CARGO_TARGET_DIR, with a space, a comma and a colon in its name" \
  "$elsewhere/a b,c:d" "$elsewhere/a b,c:d"
# A name that env, which starts the smoke test, would take for a variable
# and its value, were the program's path its argument.
fx_check "absolute CARGO_TARGET_DIR, with a = in its name" "$elsewhere/e=f" "$elsewhere/e=f"
fx_check "relative CARGO_TARGET_DIR" out/rel "$fx_root/out/rel"
rm -rf "$fx/out"

echo "=== ci/abi.sh with abi-smoke a link into another target directory ==="
# The decoy: a build of the library that fails the smoke test, in another
# target directory. The loader takes the program's own directory for the
# place the program really is in, and the linker writes through a link to
# a missing or an empty file: a program written there would run on the
# decoy.
mklib "$elsewhere/decoy" "$fx/src/decoy.c"
mkdir -p "$elsewhere/linked/release"
# decoy_state: what is under the decoy's target directory, and the size of
# its abi-smoke where that is a file, on one line.
decoy_state() {
  _names=$(cd "$elsewhere/decoy" && find . -mindepth 1 | LC_ALL=C sort | paste -sd ' ' -)
  if [ -f "$elsewhere/decoy/release/abi-smoke" ]; then
    echo "$_names, abi-smoke of $(wc -c < "$elsewhere/decoy/release/abi-smoke") bytes"
  else
    echo "$_names"
  fi
}
# linked NAME: with abi-smoke in the target directory $elsewhere/linked a
# link to the decoy's abi-smoke, as that is now, ci/abi.sh passes there,
# the program is a file and no link, and the decoy's directory is as it
# was.
linked() {
  rm -rf "$elsewhere/linked/release/abi-smoke"
  ln -s "$elsewhere/decoy/release/abi-smoke" "$elsewhere/linked/release/abi-smoke"
  _before=$(decoy_state)
  fx_check "$1" "$elsewhere/linked" "$elsewhere/linked"
  _after=$(decoy_state)
  if [ -f "$elsewhere/linked/release/abi-smoke" ] && [ ! -L "$elsewhere/linked/release/abi-smoke" ] \
      && [ "$_after" = "$_before" ]; then
    pass "abi: $1: the program is the target directory's own file, and the other directory is as it was"
  else
    fail "abi: $1: got = $(ls -ld "$elsewhere/linked/release/abi-smoke" | cut -c1-10) for the program and '$_after' in the other directory; want = a file and no link, and '$_before'"
  fi
}
linked "abi-smoke a link to a missing file in another target directory"
: > "$elsewhere/decoy/release/abi-smoke"
linked "abi-smoke a link to an empty file in another target directory"
rm -f "$elsewhere/decoy/release/abi-smoke"
mkdir "$elsewhere/decoy/release/abi-smoke"
echo "the decoy's" > "$elsewhere/decoy/release/abi-smoke/keep"
linked "abi-smoke a link to a directory in another target directory"

# The programs of the comparisons are linked the same way: order-ours, here,
# stands for the nine of them. Its source is a fixture that does nothing, and
# the comparisons run only where Wolfi's libpng is installed.
echo 'int main(void) { return 0; }' > "$fx/tests/abi/order.c"
rm -rf "$elsewhere/decoy/release/abi-smoke"
rm -rf "$elsewhere/linked/release/abi-smoke"
if [ -f "/usr/lib/$SONAME" ]; then
  rm -f "$elsewhere/linked/release/order-ours" "$elsewhere/decoy/release/order-ours"
  ln -s "$elsewhere/decoy/release/order-ours" "$elsewhere/linked/release/order-ours"
  fx_run "$elsewhere/linked"
  if [ -f "$elsewhere/linked/release/order-ours" ] && [ ! -L "$elsewhere/linked/release/order-ours" ] \
      && [ ! -e "$elsewhere/decoy/release/order-ours" ]; then
    pass "abi: order-ours a link to a missing file in another target directory: the program is the target directory's own file, and the other directory is as it was"
  else
    fail "abi: order-ours a link to a missing file in another target directory: got = $(ls -ld "$elsewhere/linked/release/order-ours" | cut -c1-10); want = a file and no link, and nothing written in the other directory"
  fi
else
  skip abi-order-ours-link "/usr/lib/$SONAME not installed (libpng)"
fi

echo "=== ci/abi.sh with a directory at abi-smoke ==="
# A directory at the program's place is not the script's to remove: the
# link step fails on it, and it keeps what it holds.
mklib "$elsewhere/dir" "$fx/src/fixture.c"
mkdir "$elsewhere/dir/release/abi-smoke"
echo "the caller's" > "$elsewhere/dir/release/abi-smoke/keep"
fx_run "$elsewhere/dir"
dir_holds=$(ls -A "$elsewhere/dir/release/abi-smoke" | paste -sd ' ' -)
if [ "$dir_holds" = keep ] \
    && printf '%s\n' "$fx_out" | grep -qxF "FAIL tests/abi/smoke.c does not compile and link against $SONAME"; then
  pass "abi: a directory at abi-smoke: the link step fails, and the directory holds what it held"
else
  fail "abi: a directory at abi-smoke: got = '$dir_holds' in the directory; want = \"does not compile and link\" and 'keep'"
  printf '%s\n' "$fx_out" | sed 's/^/  /'
fi

echo "=== ci/abi.sh with another build of the library named in the caller's environment ==="
# Two target directories: one whose library passes the smoke test, and one
# with the decoy's build, which fails it. Each is tested with the other's
# build named in the caller's environment, where the loader would take it
# first: the verdict is that of the target directory's own library.
mklib "$elsewhere/sound" "$fx/src/fixture.c"
mklib "$elsewhere/faulty" "$fx/src/decoy.c"
mklib "$elsewhere/runpath" "$fx/src/decoy.c"
# The other builds, and the cc of the RUNPATH case, are named in the
# environment by paths relative to the planted tree, where ci/abi.sh and
# the program run: the loader splits LD_PRELOAD at a space or a colon and
# LD_LIBRARY_PATH and PATH at a colon, and a name under the caller's
# TMPDIR may hold either.
mkdir -p "$fx/alt/sound" "$fx/alt/faulty" "$fx/runpath"
cp "$elsewhere/sound/release/$SONAME" "$fx/alt/sound/"
cp "$elsewhere/faulty/release/$SONAME" "$fx/alt/faulty/"
# under KIND NAME DIR LINE OTHER ASSIGNMENT...: ci/abi.sh, run on
# the target directory DIR with each ASSIGNMENT (NAME=VALUE) in its
# environment, prints LINE, and runs the smoke test from
# DIR/release/abi-smoke; and that program, started with the same
# environment, exits with OTHER, the other build's verdict, so the
# environment reaches the loader. Where it does not, and KIND is runpath,
# the program carries no RUNPATH: a SKIP, since the linker wrote none when
# asked.
under() {
  _kind=$1 _name=$2 _dir=$3 _line=$4 _other=$5
  shift 5
  fx_run "$_dir" "$@"
  if ! printf '%s\n' "$fx_out" | grep -qF "smoke ran from $_dir/release/abi-smoke" \
      || ! printf '%s\n' "$fx_out" | grep -qxF "$_line"; then
    fail "abi: $_name: want = \"$_line\", running $_dir/release/abi-smoke"
    printf '%s\n' "$fx_out" | sed 's/^/  /'
    return 0
  fi
  # The program as the caller's environment would start it; through a
  # shell, since env takes a path with a = for one more variable.
  _got=0
  (cd "$fx" && env "$@" /bin/sh -c 'exec "$0"' "$_dir/release/abi-smoke") > /dev/null 2>&1 || _got=$?
  if [ "$_got" -eq "$_other" ]; then
    pass "abi: $_name: \"$_line\"; the program, started with that environment, exits $_other"
  elif [ "$_kind" = runpath ] && ! readelf -d "$_dir/release/abi-smoke" 2>/dev/null | grep -qF '(RUNPATH)'; then
    skip abi-runpath "the linker wrote no RUNPATH when asked: the caller's LD_LIBRARY_PATH was not put to the test"
  else
    fail "abi: $_name: the program, started with that environment, got = exit $_got, want = exit $_other: the environment does not reach the loader, and the case checks nothing"
  fi
}
under preload "a library that passes, with a build that fails in the caller's LD_PRELOAD" \
  "$elsewhere/sound" "PASS C ABI smoke tests" 3 \
  LD_PRELOAD=alt/faulty/"$SONAME"
under preload "a library that fails, with a build that passes in the caller's LD_PRELOAD" \
  "$elsewhere/faulty" "FAIL C ABI smoke tests (exit 3)" 0 \
  LD_PRELOAD=alt/sound/"$SONAME"
# What ci/challoc.sh and ci/challoc-matrix.sh rely on: an allocator in
# LD_PRELOAD, and MALLOC_CONF, reach the smoke test, and a build of the
# library beside it does not. The probe, a library that is not a build of
# the library, prints a line from a constructor, in the smoke test only: an
# allocator in LD_PRELOAD loads into every process ci/abi.sh starts.
cat > "$fx/src/probe.c" <<'EOF'
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <string.h>
__attribute__((constructor)) static void probe(void) {
  if (strcmp(program_invocation_short_name, "abi-smoke") == 0)
    puts("probe preloaded");
}
EOF
cc -shared -fPIC -o "$fx/alt/libprobe.so" "$fx/src/probe.c"
# kept NAME DIR LINE ASSIGNMENT...: ci/abi.sh on DIR, a library that passes,
# with each ASSIGNMENT in the caller's environment, prints PASS and LINE.
kept() {
  _name=$1 _dir=$2 _line=$3
  shift 3
  fx_run "$_dir" "$@"
  if printf '%s\n' "$fx_out" | grep -qxF "$_line" \
      && printf '%s\n' "$fx_out" | grep -qxF "PASS C ABI smoke tests"; then
    pass "abi: $_name: \"$_line\" and PASS C ABI smoke tests"
  else
    fail "abi: $_name: want = \"$_line\" and PASS C ABI smoke tests (exit $fx_rc)"
    printf '%s\n' "$fx_out" | sed 's/^/  /'
  fi
}
kept "an LD_PRELOAD that is not a build of the library reaches the smoke test" \
  "$elsewhere/sound" "probe preloaded" LD_PRELOAD=alt/libprobe.so
kept "a build of the library in LD_PRELOAD, with another entry: the build does not reach the smoke test, the entry does" \
  "$elsewhere/sound" "probe preloaded" LD_PRELOAD=alt/faulty/"$SONAME":alt/libprobe.so
kept "MALLOC_CONF reaches the smoke test" \
  "$elsewhere/sound" "smoke MALLOC_CONF=double_free_scan:true" MALLOC_CONF=double_free_scan:true
# The loader reads LD_LIBRARY_PATH before a search path that the program
# carries as RUNPATH, and after one it carries as RPATH. A cc that comes
# first in PATH asks the linker for RUNPATH, whichever of the two it writes
# when it is not asked: it takes off PATH every entry that leads to itself,
# the one the case puts first and any of the caller's, and starts the cc
# that PATH then names, as the case would start without it. The case names
# the wrapper's directory twice, as runpath and ./runpath: a wrapper that
# took off only the first would start itself.
cat > "$fx/runpath/cc" <<'EOF'
#!/bin/sh
rest=$PATH: kept=
while [ -n "$rest" ]; do
  entry=${rest%%:*} rest=${rest#*:}
  [ "${entry:-.}/cc" -ef "$0" ] || kept=$kept:$entry
done
PATH=${kept#:}
exec cc "$@" -Wl,--enable-new-dtags
EOF
chmod +x "$fx/runpath/cc"
under runpath "a library that fails, with a build that passes in the caller's LD_LIBRARY_PATH and RUNPATH in the program" \
  "$elsewhere/runpath" "FAIL C ABI smoke tests (exit 3)" 0 \
  "PATH=runpath:./runpath:$PATH" LD_LIBRARY_PATH=alt/sound

# The rule for a relative TMPDIR, at this test's start. Without it, the
# planted trees and the cases' target directories are made under relative
# paths, which name other places from the planted tree, where ci/abi.sh
# runs, and cases above fail. So the test starts itself once, from a
# directory of its own and with TMPDIR=., and that run has to pass every
# case, the last one above among them, and leave nothing behind. Under
# TMPDIR=. the planted tree's path has a "." in it, which the path
# ci/abi.sh has for the tree has not: the case with a relative
# CARGO_TARGET_DIR passes there only where it looks for the latter. The
# run the test starts has ABI_TEST_NESTED set and starts none.
# Whether that run passed is its exit status, which is finish's
# (ci/lib.sh). Its output holds paths under the caller's TMPDIR, where a
# name can hold a line of any text, so its lines are not counted. The one
# line looked for is the last case's PASS line, or the SKIP it prints in
# its place, whole: a name can add that line and cannot take it away.
if [ -z "${ABI_TEST_NESTED:-}" ]; then
  echo "=== ci/abi-test.sh under a relative TMPDIR ==="
  mkdir "$elsewhere/nested"
  nested_rc=0
  nested_out=$(cd "$elsewhere/nested" && TMPDIR=. ABI_TEST_NESTED=1 sh "$REPO_ROOT/ci/abi-test.sh" 2>&1) || nested_rc=$?
  nested_left=$(ls -A "$elsewhere/nested" | paste -sd ' ' -)
  # The last case prints a SKIP in place of its PASS where the linker
  # writes no RUNPATH when asked.
  nested_skip="SKIP abi-runpath the linker wrote no RUNPATH when asked: the caller's LD_LIBRARY_PATH was not put to the test"
  nested_last='PASS abi: a library that fails, with a build that passes in the caller'"'"'s LD_LIBRARY_PATH and RUNPATH in the program: "FAIL C ABI smoke tests (exit 3)"; the program, started with that environment, exits 0'
  if [ "$nested_rc" -eq 0 ] && [ -z "$nested_left" ] \
      && printf '%s\n' "$nested_out" | grep -qxF -e "$nested_last" -e "$nested_skip"; then
    pass "abi: this test, started with TMPDIR=.: it passes every case, the RUNPATH case or its SKIP, and leaves nothing behind"
  else
    fail "abi: this test, started with TMPDIR=.: got = exit $nested_rc and '$nested_left' left in that run's directory; want = exit 0, the last case's PASS line or its SKIP abi-runpath, and nothing left"
    printf '%s\n' "$nested_out" | sed 's/^/  /'
  fi
else
  skip abi-relative-tmpdir "ABI_TEST_NESTED is set: a run that this test starts of itself starts none"
fi

finish
