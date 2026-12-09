#!/bin/sh
# tests/consumer-suites/libgd/run.sh: libgd's own PNG tests, tests/png/ of
# the release Wolfi ships (gd 2.3.3), built against Wolfi's libpng-dev and
# run by common/workload.sh on both libraries (README.md). The oracle call
# fetches the release, pinned by SHA-256, and builds it in the work
# directory; the fenced call runs what it built. Each input is a test's
# source file, and work runs the test built from it, from tests/ as
# `make check` does: the tests find their data files relative to it
# (GDTEST_TOP_DIR is the build's srcdir, ".").
#
# The build is libgd's own configure, with what tests/png/ needs: no other
# image library, and GD image support on (--enable-gd-formats, which
# Wolfi's gd leaves off), which bug00381_2 reads. gdtest puts its files in
# TMPDIR, or /tmp only if that passes its own check; the work directory's
# tmp/ is set, so every test runs here.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

version=2.3.3
sha256=dd3f1f0bb016edcc0b2d082e8229c822ad1d02223511997c80461481759b1ed2
releases=https://github.com/libgd/libgd/releases/download
url=$releases/gd-$version/libgd-$version.tar.gz
src=$CONSUMER_WORK/libgd-$version

if [ "$CONSUMER_RUN" = oracle ]; then
  tarball=$CONSUMER_WORK/libgd-$version.tar.gz
  pinned_download "$url" "$sha256" "$tarball"
  rm -rf "$src"
  tar -xzf "$tarball" -C "$CONSUMER_WORK"
  (
    cd "$src"
    ./configure --quiet --enable-gd-formats --without-freetype \
      --without-fontconfig --without-xpm --without-tiff --without-webp \
      --without-avif --without-heif --without-jpeg --without-raqm \
      --without-liq > ../configure.log 2>&1 ||
      { tail -n 20 ../configure.log; exit 1; }
    # TESTS= builds the tests and runs none.
    { make -j"$(nproc)" && make -C tests check TESTS=; } \
      > ../build.log 2>&1 ||
      { tail -n 30 ../build.log; exit 1; }
  )
fi

TMPDIR=$CONSUMER_WORK/tmp
export TMPDIR
mkdir -p "$TMPDIR"

input_dir=$src/tests/png
input_ext=c
# Every test runs and passes on Wolfi's libpng (common/workload.sh).
all_must_pass=yes

elves() { ls "$src"/src/.libs/libgd.so.3.*; }
work() {
  _test=${PWD##*/}
  cmd test sh -c 'cd "$1" && exec "./png/$2"' sh "$src/tests" "${_test%.c}"
}

consumer_run
