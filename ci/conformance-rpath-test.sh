#!/bin/sh
# ci/conformance-rpath-test.sh: the test programs of ci/conformance.sh find
# their library through $ORIGIN/lib, whatever the directory holding the
# library is called.
#
# A directory name with a comma ends a -Wl,-rpath,DIR option early, and one
# with a colon ends the entry in a search path, so a program built with
# DIR written into either does not start (or does not build) from such a
# directory. This script holds both halves:
#   - the script's own cc lines name the library only as the
#     `-Xlinker -rpath -Xlinker '$ORIGIN/lib'` pair, never as -Wl,-rpath;
#   - a program built that way, with the library in a directory whose name
#     holds a comma and a colon and a link named lib beside the program,
#     runs with no LD_LIBRARY_PATH; the same program built with
#     -Wl,-rpath,DIR does not build or does not run.
# `sh ci/conformance-rpath-test.sh [PATH-TO-conformance.sh]` checks another
# copy of the script, such as the base revision's, which must fail.
#
# The conformance-rpath check (.chainguard/ci/conformance.yaml) runs it.
# Needs cc.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

script=${1:-$REPO_ROOT/ci/conformance.sh}

echo "=== $script ==="
if grep -q -e '-Wl,-rpath' "$script"; then
  fail "$script writes a directory into -Wl,-rpath"
else
  pass "$script has no -Wl,-rpath"
fi
_n=$(grep -c -e "-Xlinker -rpath -Xlinker '\$ORIGIN/lib'" "$script" || true)
if [ "$_n" -ge 3 ]; then
  pass "$script links $_n times with the \$ORIGIN/lib search path"
else
  fail "$script has $_n links with the \$ORIGIN/lib search path, want at least 3"
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
libdir="$tmp/a,b:c/lib"
mkdir -p "$libdir" "$tmp/run"
printf 'int answer(void) { return 42; }\n' > "$tmp/t.c"
printf 'int answer(void);\nint main(void) { return answer() == 42 ? 0 : 1; }\n' > "$tmp/m.c"
cc -shared -fPIC -Wl,-soname,libt.so.1 -o "$libdir/libt.so.1" "$tmp/t.c"
ln -s libt.so.1 "$libdir/libt.so"
ln -s "$libdir" "$tmp/run/lib"

if cc -o "$tmp/run/new" "$tmp/m.c" -L"$libdir" -l:libt.so.1 \
   -Xlinker -rpath -Xlinker '$ORIGIN/lib' 2>"$tmp/new.log" \
   && env -u LD_LIBRARY_PATH "$tmp/run/new"; then
  pass "a program built with \$ORIGIN/lib runs from a directory named with a comma and a colon"
else
  fail "a program built with \$ORIGIN/lib does not run from a directory named with a comma and a colon"
fi

if cc -o "$tmp/run/old" "$tmp/m.c" -L"$libdir" -l:libt.so.1 \
   -Wl,-rpath,"$libdir" 2>/dev/null \
   && env -u LD_LIBRARY_PATH "$tmp/run/old" 2>/dev/null; then
  fail "the -Wl,-rpath form works from this directory: the test proves nothing"
else
  pass "the -Wl,-rpath form does not build or run from a directory named with a comma and a colon"
fi

finish
