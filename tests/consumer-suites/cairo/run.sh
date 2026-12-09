#!/bin/sh
# tests/consumer-suites/cairo/run.sh: cairo's own PNG tests, the six tests
# of test/ in cairo 1.18.6 (the release Wolfi ships) that read or write
# PNG, built against Wolfi's libpng-dev and run on the image backend by
# common/workload.sh on both libraries (README.md). The oracle call
# fetches the release, pinned by SHA-256, and builds cairo-test-suite
# there with meson; the fenced call runs what it built.
#
# The build is cairo's own meson build with the tests and nothing it does
# not need for them (no X11, XCB, GLib or symbol lookup). -Dtests=auto
# builds test/ without poppler-glib and librsvg, which only the PDF and
# SVG backends' tests need; the PNG tests run on the image backend
# (CAIRO_TEST_TARGET=image). The test binary finds the libcairo it was
# built with through its DT_RPATH ($ORIGIN/../src), which the loader reads
# before LD_LIBRARY_PATH; the oracle runs put /usr/lib, where Wolfi's
# libcairo is, on LD_LIBRARY_PATH, so the oracle call checks that the
# built libcairo is still the one initialised there, and fails otherwise
# (a DT_RUNPATH would let Wolfi's win). test/ also holds png-flatten.c,
# pdf2png.c, ps2png.c and svg2png.c, which are helper programs and not
# tests. Each input is a copy of one test's source, in the work
# directory's png-tests/; work runs that test from test/, where its
# reference images are. cairo-test-suite's output names no path and no time, so the runs
# compare all of it; suiteq fails the command when it has no result line
# for the test (NAME: PASS, or another result): for a name it does not
# know, cairo-test-suite prints none and exits 77, skipped.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

version=1.18.6
sha256=1c767308174337a74694da0f3ec069c271452163a1ef4540964c50c301f157d4
url=https://cairographics.org/releases/cairo-$version.tar.xz
src=$CONSUMER_WORK/cairo-$version
suite=$src/build/test/cairo-test-suite
tests="create-from-broken-png-stream create-from-png create-from-png-16bit
create-from-png-stream png record-write-png"

if [ "$CONSUMER_RUN" = oracle ]; then
  tarball=$CONSUMER_WORK/cairo-$version.tar.xz
  pinned_download "$url" "$sha256" "$tarball"
  rm -rf "$src" "$CONSUMER_WORK/png-tests"
  tar -xJf "$tarball" -C "$CONSUMER_WORK"
  (
    cd "$src"
    meson setup build -Dtests=auto -Dxlib=disabled -Dxcb=disabled \
      -Dglib=disabled -Dgtk_doc=false -Dspectre=disabled \
      -Dsymbol-lookup=disabled > ../setup.log 2>&1 ||
      { tail -n 20 ../setup.log; exit 1; }
    samu -C build test/cairo-test-suite > ../build.log 2>&1 ||
      { tail -n 30 ../build.log; exit 1; }
  )
  # The libcairo the test binary initialises with /usr/lib first on the
  # library path, as in the oracle runs.
  _init=$(LD_LIBRARY_PATH=${ref_lib%/*} LD_DEBUG=libs "$suite" --help 2>&1 |
    sed -n 's|.*calling init: \(.*/libcairo\.so\.2\)$|\1|p' | head -n 1)
  _built=$src/build/src/libcairo.so.2
  [ "$(readlink -f "$_init")" = "$(readlink -f "$_built")" ] || {
    echo "cairo-test-suite loads ${_init:-no libcairo}, not $_built," \
      "with ${ref_lib%/*} on LD_LIBRARY_PATH"
    exit 1
  }
  mkdir -p "$CONSUMER_WORK/png-tests"
  for t in $tests; do
    cp "$src/test/$t.c" "$CONSUMER_WORK/png-tests/"
  done
fi

input_dir=$CONSUMER_WORK/png-tests
input_ext=c
# Every test runs and passes on Wolfi's libpng (common/workload.sh).
all_must_pass=yes

# The library itself: libcairo.so.2.11806.6.p beside it is meson's object
# directory.
elves() { echo "$src/build/src/libcairo.so.2.11806.6"; }
# suiteq ID TEST: cmd, running TEST on the image backend from test/, and
# failing when its output has no result line for TEST.
suiteq() {
  cmd "$1" sh -c '
    cd "$1"
    rc=0
    CAIRO_TEST_TARGET=image "$2" "$3" >.out 2>&1 || rc=$?
    cat .out
    grep -q -E "^$3: [A-Z]+" .out || { echo "no result line for $3"; rc=1; }
    rm -f .out
    exit "$rc"' sh "$src/test" "$suite" "$2"
}
work() {
  _test=${PWD##*/}
  suiteq test "${_test%.c}"
}

consumer_run
