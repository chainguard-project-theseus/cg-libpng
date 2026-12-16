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
known_suite() {
  [ -f "$runner" ] && return 0
  echo "bench: unknown suite '$suite' (bench/ has: $(cd "$REPO_ROOT/bench" && ls -d -- */ 2> /dev/null | tr -d / | tr '\n' ' '))" >&2
  exit 1
}
case " $* " in
  *" --selftest "*) known_suite; exec sh "$runner" "$@" ;;
esac
if [ "$TEMPLATE_MODE" -eq 1 ]; then
  known_suite
  skip bench "template mode, no library to measure"
  exit 0
fi

PORT_LIB=$REPO_ROOT/target/bench/lib
# A suite runs the port through LD_LIBRARY_PATH=$PORT_LIB, where the loader
# ends an entry at a colon or a semicolon and reads a $ as the start of a
# word it replaces ($ORIGIN, $LIB, $PLATFORM). No entry can carry one of
# them, and the loader would then take another library, or Wolfi's, for
# the port's, so such a path is refused before the build, every $ with it,
# as ci/consumers.sh refuses its release directory. PORT_LIB lies under
# the checkout whatever CARGO_TARGET_DIR is, so only another checkout
# helps. A newline in the path is shown as \n, so the message stays one
# line. The refusal comes before the suite is looked up: REPO_ROOT, from
# ci/lib.sh's cd and pwd, has lost a newline that ends the checkout's
# name, so under such a checkout no suite would be found. The path named
# is the checkout's own, taken here with that newline kept, unless the
# caller gave LIB_REPO_ROOT.
case $PORT_LIB in
  *[:\;\$]*)
    _lib=$PORT_LIB
    if [ -z "${LIB_REPO_ROOT:-}" ] && _co=$(cd "$(dirname "$0")/.." && pwd && echo .); then
      _lib=${_co%?.}/target/bench/lib
    fi
    _rest=${_lib#"${_lib%%[:\;\$]*}"}
    _shown=$(printf '%s.' "$_lib" | awk '{ printf "%s%s", (NR > 1 ? "\\n" : ""), $0 }')
    # printf, not echo: dash's echo would read the \n as a newline.
    printf '%s\n' "bench: the port's directory ${_shown%.} has a '${_rest%"${_rest#?}"}' in its path, which LD_LIBRARY_PATH cannot carry: the suites would not run on cg-libpng's library; use a checkout whose path has no colon, semicolon or \$" >&2
    exit 1
    ;;
esac
known_suite
sh "$REPO_ROOT/scripts/build.sh"
rm -rf "$PORT_LIB"
mkdir -p "$PORT_LIB"
cp -P "$RELEASE_DIR/$SONAME_FULL" "$PORT_LIB/"
for n in $LINK_NAMES; do ln -sf "$SONAME_FULL" "$PORT_LIB/$n"; done
BENCH_SONAME=$SONAME
BENCH_OUT=${BENCH_OUT:-$REPO_ROOT/target/remote-out/bench}/$suite
export PORT_LIB BENCH_SONAME BENCH_OUT
exec sh "$runner" "$@"
