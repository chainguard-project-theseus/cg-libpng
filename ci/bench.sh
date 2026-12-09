#!/bin/sh
# ci/bench.sh [--suite SUITE] [ARGS...] — the benchmarks of cg-libpng against
# libpng (bench/README.md).
#
# Without --suite it runs bench/run.sh, the port's own benchmark runner,
# with ARGS. With --suite it builds the port and runs bench/SUITE/run.sh
# ARGS, with, in its environment:
#
#   PORT_LIB      a directory holding only the port's libpng16.so.16 files
#   BENCH_SONAME  libpng16.so.16
#   REPO_ROOT     the repository
#   BENCH_OUT     the suite's results, target/remote-out/bench/SUITE
#
# `make bench [NAME=SUITE] [ARGS=...]` runs it; the on-request bench check
# runs it without a suite. While the runner a
# run needs does not exist, it prints SKIP. A suite's --selftest needs no
# library.
#
# bench/run.sh builds what it measures, times cg-libpng against Wolfi's
# libpng, prints its results, and fails where the two libraries' outputs
# differ; the workloads of the consumer suite are in bench/consumers/
# (bench/consumers/README.md).
set -eu

. "$(dirname "$0")/lib.sh"

suite=
if [ "${1:-}" = --suite ]; then
  suite=${2:-}
  case $suite in
    "" | -* | *[!a-z0-9-]*) echo "bench: bad suite name '$suite'" >&2; exit 1 ;;
  esac
  shift 2
fi

if [ -z "$suite" ]; then
  if [ "$TEMPLATE_MODE" -eq 1 ]; then
    skip bench "template mode, no benchmarks to run"
    exit 0
  fi
  if [ ! -f "$REPO_ROOT/bench/run.sh" ]; then
    skip bench "no benchmark runner yet (bench/run.sh, bench/README.md)"
    exit 0
  fi
  exec sh "$REPO_ROOT/bench/run.sh" "$@"
fi

runner=$REPO_ROOT/bench/$suite/run.sh
if [ ! -f "$runner" ]; then
  echo "bench: unknown suite '$suite' (bench/ has: $(cd "$REPO_ROOT/bench" && ls -d -- */ 2> /dev/null | tr -d / | tr '\n' ' '))" >&2
  exit 1
fi
case " $* " in
  *" --selftest "*) exec sh "$runner" "$@" ;;
esac
if [ "$TEMPLATE_MODE" -eq 1 ]; then
  skip bench "template mode, no library to measure"
  exit 0
fi

sh "$REPO_ROOT/scripts/build.sh"
PORT_LIB=$REPO_ROOT/target/bench/lib
rm -rf "$PORT_LIB"
mkdir -p "$PORT_LIB"
cp -P "$RELEASE_DIR/$SONAME_FULL" "$PORT_LIB/"
for n in $LINK_NAMES; do ln -sf "$SONAME_FULL" "$PORT_LIB/$n"; done
BENCH_SONAME=$SONAME
BENCH_OUT=${BENCH_OUT:-$REPO_ROOT/target/remote-out/bench}/$suite
export PORT_LIB BENCH_SONAME BENCH_OUT
exec sh "$runner" "$@"
