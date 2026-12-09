#!/bin/sh
# ci/abi-test.sh: fixture tests for where ci/abi.sh builds and runs.
#
# A run of ci/abi.sh in the tree, with the tree's own target/, shows
# nothing about a relocated target directory, where a literal target/ path
# would build the smoke test in a directory the tree may lack (#5). This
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
# The lint check abi-tests and `make lint` run it. Needs what ci/abi.sh
# needs: Wolfi's libpng and libpng-dev, cc and c++, readelf and nm.
set -eu

. "$(dirname "$0")/lib.sh"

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

finish
