#!/bin/sh
# ci/conformance.sh [--update|--reference]: run upstream's conformance tests against
# cg-libpng and validate the results against the deviations ratchet.
#
# The ratchet (tests/upstream/deviations.txt) is strict both ways:
#   - A failing test not listed is a regression (exit 1).
#   - A listed test that passes is stale (exit 1).
#   - --update drops stale entries but never adds new ones.
# It only shrinks: a test listed now that the list at the base revision does
# not have fails, unless its reason cites an ABI-nnn entry,
# docs/abi/ABI-nnn.md, that the same change adds (the deliberate
# difference, recorded), or the base revision has no deviations.txt (the
# first list). The base is CHAINGUARD_BASE_REVISION, which the CI sets on
# every run: on a pull request its base, and on main the start of the
# push the run covers (the CI settles a burst of pushes into one run,
# and HEAD^ would compare only the last merge). A run with
# RATCHET_BASE_REQUIRED=1, which the check definition sets, and no base
# fails. With neither (a local run) the comparison prints SKIP.
# An ABI ID the base has must keep its file, docs/abi/ABI-nnn.md, here: a
# removed entry keeps its file, so a missing one is a renamed or deleted
# entry, whose ID would read as new (and scripts/abi-ledger.sh --next would
# hand a deleted highest ID out again). A base path git cannot list or read
# (a partial clone, a damaged object store) fails the check: only a path
# the base's listing does not show reads as absent.
# --reference runs the same tests against Wolfi's libpng (/usr/lib, with its
# headers in /usr/include) instead of cg-libpng and requires every test to
# pass: it checks the runner itself, and ci/conformance-latest.sh runs it
# against the newest libpng Wolfi ships.
# Every entry's reason, and the shrink, are checked before anything is built.
set -eu

. "$(dirname "$0")/lib.sh"

update=no
reference=no
case ${1:-} in
  --update) update=yes ;;
  --reference) reference=yes ;;
  "") ;;
  *) echo "usage: $0 [--update|--reference]" >&2; exit 2 ;;
esac

deviations="$REPO_ROOT/tests/upstream/deviations.txt"
# The ABI ledger: one file per entry, docs/abi/ABI-<nnn>.md.
abi="$REPO_ROOT/docs/abi"
shrink_work=$(mktemp -d)
trap 'rm -rf "$shrink_work"' EXIT

# rgit ARGS: git in the checkout, whoever owns it.
rgit() { git -c safe.directory="$REPO_ROOT" -C "$REPO_ROOT" "$@"; }

# entries FILE: the ratchet's entries, without comments (first non-blank
# character #) and blank or whitespace-only lines. The one rule used both
# for the expected set and for the reason check.
entries() { awk 'NF && $1 !~ /^#/' "$1"; }

# ------------------------------------------------------- reason check
echo "=== Checking deviation reasons ==="
[ -f "$deviations" ] || { fail "$deviations not found"; exit 1; }
deviation_reasons "$deviations" "$abi"
finish && pass "deviation reasons are valid ($(entries "$deviations" | grep -c . || true) entries)"

# ----------------------------------------------------------- shrink check
echo "=== Checking that the ratchet only shrinks ==="
# shrink_check: fail each test the list has gained since the base revision,
# but for the two cases the header names.
shrink_check() {
  required=${RATCHET_BASE_REQUIRED:-0}
  if ! command -v git >/dev/null 2>&1; then
    if [ "$required" = 1 ]; then
      fail "git is not installed, so deviations.txt cannot be compared with the base revision"
    else
      skip ratchet-shrink "git is not installed"
    fi
    return 0
  fi
  base=${CHAINGUARD_BASE_REVISION:-}
  from=CHAINGUARD_BASE_REVISION
  if [ -z "$base" ]; then
    if [ "$required" = 1 ]; then
      fail "no base revision (CHAINGUARD_BASE_REVISION is unset), so deviations.txt cannot be checked for added lines"
    else
      skip ratchet-shrink "no base revision (CHAINGUARD_BASE_REVISION is unset)"
    fi
    return 0
  fi
  if ! rgit cat-file -e "$base^{commit}" 2>/dev/null; then
    fail "the base revision $base is not in the checkout, so deviations.txt cannot be checked for added lines"
    return 0
  fi
  # The base's paths this check reads, listed once. A listing git cannot
  # make fails the check; a path it does not show is absent at the base,
  # and only a path it shows is read, so a read error fails too.
  if ! base_files=$(rgit ls-tree -r --name-only "$base" -- \
      tests/upstream/deviations.txt docs/abi/ docs/abi-changes.md); then
    fail "git cannot list the base revision $base's tree (a partial clone, or a damaged object store), so deviations.txt cannot be checked for added lines"
    return 0
  fi
  # base_show PATH OUT: PATH's copy at the base in OUT, empty when the
  # base has no PATH; status 1, after a FAIL, when git cannot read it.
  base_show() {
    : > "$2"
    printf '%s\n' "$base_files" | grep -qxF "$1" || return 0
    if ! rgit show "$base:$1" > "$2"; then
      fail "git cannot read $1 at the base revision $base (a partial clone, or a damaged object store), so deviations.txt cannot be checked for added lines"
      return 1
    fi
  }
  base_show docs/abi-changes.md "$shrink_work/base-abi-changes" || return 0
  base_show tests/upstream/deviations.txt "$shrink_work/base-deviations" || return 0
  # The base's ABI IDs: its docs/abi/ABI-nnn.md files, and the headings
  # of a base from before the ledger was split (docs/abi-changes.md).
  { printf '%s\n' "$base_files" \
      | sed -n 's|^docs/abi/\(ABI-[0-9][0-9]*\)\.md$|\1|p'
    awk '$1 == "###" && $2 ~ /^ABI-[0-9]+:$/ { print substr($2, 1, length($2) - 1) }' \
      "$shrink_work/base-abi-changes"
  } | sort -u > "$shrink_work/base-abi"
  # Every base ID keeps its file here: one without is a renamed or deleted
  # entry, and a test citing its new name would read as recorded here.
  lost=$(while IFS= read -r id; do
    [ -f "$abi/$id.md" ] || printf '%s\n' "$id"
  done < "$shrink_work/base-abi")
  if [ -n "$lost" ]; then
    fail "ABI entries at the base revision $base ($from) have no docs/abi/ABI-nnn.md here:"
    printf '%s\n' "$lost" | sed 's/^/  /'
    info "An entry keeps its file and its ID for good: a removed entry stays, with"
    info "Status removed. A renamed entry is a new ID, and the old file stays too."
  fi
  if ! printf '%s\n' "$base_files" | grep -qxF tests/upstream/deviations.txt; then
    skip ratchet-shrink "the base revision $base has no tests/upstream/deviations.txt: the list starts here"
    return 0
  fi
  awk 'NF && $1 !~ /^#/ { print $1 }' "$shrink_work/base-deviations" > "$shrink_work/base-tests"
  # A test that is new to the list, unless its reason cites an ABI entry
  # that is new to the ledger.
  grown=$(entries "$deviations" | awk -v tests="$shrink_work/base-tests" -v abi="$shrink_work/base-abi" '
    BEGIN {
      while ((getline line < tests) > 0) listed[line] = 1
      while ((getline line < abi) > 0) known[line] = 1
    }
    !($1 in listed) {
      cited = $2; sub(/:.*/, "", cited)
      if (cited ~ /^ABI-[0-9]+$/ && !(cited in known)) next
      print $1
    }')
  if [ -n "$grown" ]; then
    fail "tests added to deviations.txt since the base revision $base ($from):"
    printf '%s\n' "$grown" | sed 's/^/  /'
    info "The ratchet only shrinks: a new failure is a regression to fix. A deliberate"
    info "difference is recorded as an ABI-nnn entry, docs/abi/ABI-nnn.md, in the same"
    info "change, and cited as the test's reason."
  else
    pass "no test was added to deviations.txt since the base revision $base ($from)"
  fi
}
if [ "$reference" = yes ]; then
  skip ratchet-shrink "--reference: the reference has no ratchet"
else
  shrink_check
fi

# ------------------------------------------------------------------ run
echo "=== Running conformance tests ==="
# The test ids are the names of upstream's scripts in tests/upstream/src/tests
# (the 36 `make check` runs; tests/pngstest is the helper the pngstest-*
# scripts call, not a test). Each script runs in a
# directory holding the programs built from tests/upstream/src, against
# libpng16.so.16 from scripts/build.sh, with srcdir at the vendored tree.
# A program that does not build leaves its scripts failing (command not
# found), so a library that lacks an export fails its tests at the link.
src=$REPO_ROOT/tests/upstream/src
work=$REPO_ROOT/target/upstream
libdir=$RELEASE_DIR
incdir=$REPO_ROOT/include
if [ "$reference" = yes ]; then
  # The reference with its own headers: pngtest fails when the header's
  # PNG_LIBPNG_VER_STRING differs from the library's version, so a newer
  # installed libpng (ci/conformance-latest.sh) needs its own png.h.
  libdir=/usr/lib
  incdir=/usr/include
  [ -e "$libdir/$SONAME" ] || { fail "reference mode: $libdir/$SONAME not found"; exit 1; }
  [ -f "$incdir/png.h" ] || { fail "reference mode: $incdir/png.h not found (libpng-dev)"; exit 1; }
else
  sh "$REPO_ROOT/scripts/build.sh"
fi
rm -rf "$work"
mkdir -p "$work/run" "$work/logs"
# The programs find the library through lib, a link beside them to $libdir,
# with the search path $ORIGIN/lib: the directory's name is written into no
# -Wl option (a comma ends it) and no search path (a colon ends the entry).
ln -s "$libdir" "$work/lib"
ln -s "$libdir" "$work/run/lib"

# The zlib the tests run on. pngtest-all runs pngtest --strict, which
# writes each input again and fails when the bytes differ
# (tests/upstream/src/pngtest.c), so its result depends on the deflate of
# the libz.so.1 the programs load (docs/design.md 5.4, 8). The tests use
# the one the image provides: a probe linked as the programs are asks the
# loader which file serves zlibVersion, and apk names the package that
# owns it. No libz.so.1 fails the run, and so does one no installed
# package owns where apk is installed; no version is pinned.
echo "=== Checking zlib ==="
cat >"$work/zlib.c" <<'EOF'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <zlib.h>
int main(void) {
  Dl_info info;
  void *f = dlsym(RTLD_DEFAULT, "zlibVersion");
  if (f == NULL || !dladdr(f, &info) || info.dli_fname == NULL) return 1;
  printf("%s %s %s\n", info.dli_fname, zlibVersion(), ZLIB_VERSION);
  return 0;
}
EOF
if ! cc -o "$work/zlib" "$work/zlib.c" -Xlinker -rpath -Xlinker '$ORIGIN/lib' -lz -ldl \
     >"$work/logs/zlib.log" 2>&1; then
  fail "no zlib to link the tests against (target/upstream/logs/zlib.log): the image provides none"
  exit 1
fi
if ! zlib_found=$("$work/zlib" 2>>"$work/logs/zlib.log"); then
  fail "the loader finds no libz.so.1 (target/upstream/logs/zlib.log): the image provides none"
  exit 1
fi
read -r zlib_path zlib_runtime zlib_headers <<EOF
$zlib_found
EOF
zlib_what="libz.so.1 is $zlib_path, zlib $zlib_runtime (headers $zlib_headers)"
if command -v apk >/dev/null 2>&1; then
  # The loader names the file through the lib link when the library is found
  # by $ORIGIN/lib (reference mode), so resolve it before asking apk.
  zlib_real=$(readlink -f "$zlib_path" 2>/dev/null || printf '%s' "$zlib_path")
  zlib_owner=$(apk info --who-owns "$zlib_real" 2>/dev/null | sed -n 's/.* is owned by //p')
  if [ -z "$zlib_owner" ]; then
    fail "$zlib_what, which no installed package owns: the tests run on the zlib the image provides"
    exit 1
  fi
  pass "$zlib_what, from $zlib_owner"
else
  pass "$zlib_what"
  info "apk is not installed, so the package that provides it is not named"
fi

# The programs are built against the headers of the library they load:
# png.h's PNG_LIBPNG_VER_STRING must equal png_get_libpng_ver(), which
# pngtest checks too (tests/upstream/src/pngtest.c), so a mismatch fails
# here, with both versions named, rather than as one failing test. The
# port's headers are the vendored include/, which ci/header-check.sh
# pins; the reference's are its own, in /usr/include.
cat >"$work/version.c" <<'EOF'
#define _GNU_SOURCE
#include <dlfcn.h>
#include <png.h>
#include <stdio.h>
#include <string.h>
int main(void) {
  Dl_info info;
  void *f = dlsym(RTLD_DEFAULT, "png_get_libpng_ver");
  if (f == NULL || !dladdr(f, &info) || info.dli_fname == NULL) return 2;
  printf("%s\n", info.dli_fname);
  printf("headers %s, library %s\n", PNG_LIBPNG_VER_STRING, png_get_libpng_ver(NULL));
  return strcmp(PNG_LIBPNG_VER_STRING, png_get_libpng_ver(NULL)) != 0;
}
EOF
if ! cc -I "$incdir" -o "$work/run/version" "$work/version.c" \
     -L"$libdir" -l:"$SONAME" -Xlinker -rpath -Xlinker '$ORIGIN/lib' -lz -lm -ldl >"$work/logs/version.log" 2>&1; then
  fail "could not build the header/library version probe (target/upstream/logs/version.log)"
  exit 1
fi
if probe=$("$work/run/version"); then
  versions=$(printf '%s\n' "$probe" | sed -n 2p)
  pass "$versions"
else
  fail "the headers in $incdir and the library in $libdir differ: $probe"
  exit 1
fi
# The library the programs load is the one under test: the probe sits in
# run/ and finds the library through run/lib, as the programs do, and the
# file that serves png_get_libpng_ver is $libdir/$SONAME, not a libpng the image installs in
# a system directory that the loader falls back to.
png_loaded=$(printf '%s\n' "$probe" | sed -n 1p)
if [ "$(readlink -f "$png_loaded")" = "$(readlink -f "$libdir/$SONAME")" ]; then
  pass "the programs load $SONAME from $libdir"
else
  fail "the programs load $SONAME from $png_loaded, not from $libdir"
  exit 1
fi

# build_program NAME SOURCE: compile one upstream program into run/.
build_program() {
  # PNG_FREESTANDING_TESTS: upstream's switch for building a test against
  # an installed libpng's headers (the programs include ../../png.h otherwise).
  # pngvalid takes cexcept.h from contrib/visupng.
  if cc -O2 -w -DPNG_FREESTANDING_TESTS -I "$incdir" \
       -I "$src/contrib/visupng" \
       -o "$work/run/$1" "$src/$2" \
       -L"$libdir" -l:"$SONAME" -Xlinker -rpath -Xlinker '$ORIGIN/lib' -lz -lm \
       >"$work/logs/build-$1.log" 2>&1; then
    pass "built $1"
  else
    info "build of $1 failed, $(grep -c 'undefined reference' "$work/logs/build-$1.log" || true) undefined references; first error: $(grep -m1 -E 'error|undefined' "$work/logs/build-$1.log" | cut -c1-110) (target/upstream/logs/build-$1.log)"
  fi
}
echo "=== Building upstream's test programs ==="
build_program pngtest pngtest.c
build_program pnggetset contrib/libtests/pnggetset.c
build_program pngvalid contrib/libtests/pngvalid.c
build_program pngstest contrib/libtests/pngstest.c
build_program pngunknown contrib/libtests/pngunknown.c
build_program pngimage contrib/libtests/pngimage.c
build_program pngcp contrib/tools/pngcp.c

echo "=== Running upstream's tests ==="
failures=$work/failures.txt
: >"$failures"
ran=0
for script in "$src"/tests/*; do
  [ -e "$script" ] || continue
  id=$(basename "$script")
  [ "$id" = pngstest ] && continue
  ran=$((ran + 1))
  # Exit 77 is upstream's "skipped": the test did not check, so it counts as
  # a failure here.
  rc=0
  (cd "$work/run" && srcdir=$src timeout 900 sh "$script") >"$work/logs/$id.log" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ]; then
    info "ok   $id"
  else
    echo "$id" >>"$failures"
    info "FAIL $id (exit $rc)"
  fi
done
[ "$ran" -gt 0 ] || { fail "no test scripts in $src/tests"; exit 1; }
nfail=$(grep -c . "$failures" || true)
echo "$ran tests, $nfail failing"
if [ "$reference" = yes ]; then
  [ "$nfail" -eq 0 ] && pass "reference library passes every test" || fail "reference library fails $nfail tests (target/upstream/logs)"
  finish
  exit
fi

# ------------------------------------------------------------ ratchet check
echo "=== Checking ratchet ==="
expected=$(entries "$deviations" | awk '{print $1}' | sort -u)
actual=$(grep -v '^[[:space:]]*$' "$failures" | sort -u || true)

ratchet_ok=yes
regressions=$(only_in "$actual" "$expected")
if [ -n "$regressions" ]; then
  ratchet_ok=
  fail "Regressions (failing but not in deviations.txt):"
  printf '%s\n' "$regressions" | sed 's/^/  /'
fi

stale=$(only_in "$expected" "$actual")
if [ -n "$stale" ]; then
  if [ "$update" = yes ]; then
    echo "Removing stale entries:"
    printf '%s\n' "$stale" | sed 's/^/  /'
    # Exact match on the id: no test id is ever read as a pattern.
    tmp=$(mktemp)
    printf '%s\n' "$stale" | awk 'NR == FNR { s[$0] = 1; next }
      !(NF && $1 !~ /^#/ && ($1 in s))' - "$deviations" > "$tmp"
    cat "$tmp" > "$deviations"
    rm -f "$tmp"
  else
    ratchet_ok=
    fail "Stale (listed but now passing — run with --update to remove):"
    printf '%s\n' "$stale" | sed 's/^/  /'
  fi
fi

[ -z "$ratchet_ok" ] || pass "Ratchet OK"
finish
