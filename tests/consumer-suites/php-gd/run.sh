#!/bin/sh
# tests/consumer-suites/php-gd/run.sh: the PNG-named tests of PHP's
# ext/gd/tests/ (10 in PHP 8.5.13, the release Wolfi ships), run with
# run-tests.php on a php built against Wolfi's libpng-dev, by
# common/workload.sh on both libraries (README.md). The oracle call
# fetches the release, pinned by SHA-256, and builds php there; the
# fenced call runs what it built.
#
# The build is the smallest php-cli with gd: --disable-all, then
# --enable-gd, which uses the libgd bundled in ext/gd as Wolfi's php does
# and links libpng16.so.16 into php itself, with jpeg and xpm, which
# jpeg2png and xpm2png need (.chainguard/ci/env/dev.yaml). Each input is
# a copy of one test, in the work directory's png-tests/; work runs that
# test from the source tree, where its data files are. A test's .phpt
# holds its expected output, which run-tests.php compares; runq keeps
# its result line (PASS, SKIP, FAIL ...) and drops the run's header and
# summary, whose paths and times change between runs, and keeps
# run-tests.php's status (through .status, which it removes).
# run-tests.php exits 0 for a skip, which all_must_pass would count as a
# pass, so runq fails a SKIP of a test that skips does not name: the set
# of tests that runs is pinned as the release is.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

version=8.5.13
sha256=3aeb20a7e667e197929747f76047409196f91f0172357439319cba344df8b3e1
url=https://www.php.net/distributions/php-$version.tar.gz
src=$CONSUMER_WORK/php-$version
php=$src/sapi/cli/php

if [ "$CONSUMER_RUN" = oracle ]; then
  tarball=$CONSUMER_WORK/php-$version.tar.gz
  pinned_download "$url" "$sha256" "$tarball"
  rm -rf "$src" "$CONSUMER_WORK/png-tests"
  tar -xzf "$tarball" -C "$CONSUMER_WORK"
  (
    cd "$src"
    ./configure --disable-all --disable-cgi --disable-phpdbg \
      --without-pear --enable-cli --enable-gd --with-jpeg --with-xpm \
      > ../configure.log 2>&1 ||
      { tail -n 20 ../configure.log; exit 1; }
    make -j"$(nproc)" > ../build.log 2>&1 ||
      { tail -n 30 ../build.log; exit 1; }
  )
  mkdir -p "$CONSUMER_WORK/png-tests"
  for t in "$src"/ext/gd/tests/*.phpt; do
    case ${t##*/} in
      *[Pp][Nn][Gg]*) cp "$t" "$CONSUMER_WORK/png-tests/" ;;
    esac
  done
fi

input_dir=$CONSUMER_WORK/png-tests
input_ext=phpt
# Every test runs and passes on Wolfi's libpng (common/workload.sh).
all_must_pass=yes
# The tests that may be skipped, by file name: none.
skips=

elves() { echo "$php"; }
# runq ID TEST: cmd, running TEST with run-tests.php from the source tree,
# with its result line only in the output.
runq() {
  cmd "$1" sh -c '
    cd "$1"
    { NO_INTERACTION=1 REPORT_EXIT_STATUS=1 "$2" run-tests.php -q \
        --no-color --no-progress -p "$2" "ext/gd/tests/$3" 2>&1
      echo $? >.status; } |
      grep -E "^(PASS|FAIL|SKIP|BORK|WARN|LEAK|XFAIL|XLEAK) " >.result
    rc=$(cat .status)
    rm -f .status
    cat .result
    if grep -q "^SKIP " .result; then
      case " $4 " in
        *" $3 "*) ;;
        *) echo "$3 was skipped, and skips does not name it"; rc=1 ;;
      esac
    fi
    rm -f .result
    exit "$rc"' sh "$src" "$php" "$2" "$skips"
}
work() {
  runq test "${PWD##*/}"
}

consumer_run
