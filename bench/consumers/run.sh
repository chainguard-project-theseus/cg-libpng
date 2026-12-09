#!/bin/sh
# bench/consumers/run.sh [--only W[,W...]] [--reps N] [--perturb] [--null] | --selftest
# The consumer workloads (README.md): Wolfi programs that use libpng,
# each timed on Wolfi's libpng (the reference) and on cg-libpng (the
# port, through LD_LIBRARY_PATH). `make bench NAME=consumers ARGS=...` runs
# it through ci/bench.sh, which builds the port and sets PORT_LIB,
# BENCH_SONAME, REPO_ROOT and BENCH_OUT.
#
# A workload is a script bench/consumers/<name>.sh that sources lib.sh,
# with its data in bench/consumers/<name>/ and the Wolfi packages it needs
# in bench/consumers/<name>/packages (one per line). Each first checks that
# its output is identical on both libraries, and fails the run with
# MISMATCH otherwise.
#
#   --only W,...   the workloads to run (default: all)
#   --reps N       timed runs per library and case, median reported (5)
#   --perturb      change the port's output before each comparison: the run
#                  must fail with MISMATCH (the negative check)
#   --null         time Wolfi's library against a copy of itself: PORT_LIB
#                  becomes a directory holding a copy of the reference's
#                  $BENCH_SONAME files, so every ratio is the run's noise
#                  (noise.sh turns a null run into the scorecard's band)
#   --selftest     check the above, and that a workload without `prove`
#                  fails, on planted workloads; builds only peakrss.c
#                  (needs cc)
#
# Any other --name VALUE is exported to the workloads as CB_NAME (for
# example --duration 10s as CB_DURATION).
#
# Results: $BENCH_OUT/consumers-<arch>.tsv (one line per case: workload,
# case, unit, reference, port, speed-up, output, each library's samples,
# each library's median peak RSS in KiB), .txt (the printed report) and
# scorecard-<arch>.md (scorecard.sh on this run).
set -eu

die() { echo "consumers: $*" >&2; exit 1; }

here=$(cd "$(dirname "$0")" && pwd)
# The workloads' directory: here, or a planted one in the self-test.
wdir=${CB_WORKLOADS:-$here}

# ------------------------------------------------------------- selftest
selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  mkdir -p "$tmp/w/demo" "$tmp/lib"
  # The workload directory `run` hands to run.sh (the `stale` case uses
  # its own).
  planted=$tmp/w
  cp "$here/lib.sh" "$here/peakrss.c" "$tmp/w/"
  # The planted port: a copy of the system's libc.so.6 in PORT_LIB. Every
  # program loads libc, so `prove` can see the swap without building a
  # library. `prove` reads glibc's LD_DEBUG, so the copy is glibc's too.
  # `measure` builds peakrss.c, so cc is needed (bench-selftest has it).
  env -u LD_LIBRARY_PATH LD_DEBUG=libs LD_DEBUG_OUTPUT="$tmp/ld" seq 1 1 > /dev/null 2>&1 || :
  libc=$(cat "$tmp"/ld.* 2> /dev/null | sed -n 's/.*calling init: \(.*\/libc\.so\.6\)$/\1/p' | head -n 1)
  [ -n "$libc" ] || die "selftest: the loader initialized no libc.so.6 (prove needs glibc's LD_DEBUG)"
  cp "$libc" "$tmp/lib/libc.so.6"
  # A workload with two cases whose output does not depend on the library.
  cat > "$tmp/w/demo.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
measure demo count seq 1 1000
measure demo words sh -c 'echo a b c'
EOF
  # Workloads that never show the swap. `noprove` and `server` skip
  # `prove`, so `measure` and `report` must refuse them. `unset` proves a
  # program that drops LD_LIBRARY_PATH before it loads the library, as an
  # RPATH or a static copy would, so the port is never loaded and `prove`
  # must fail.
  cat > "$tmp/w/noprove.sh" << 'EOF'
. "$CB_DIR/lib.sh"
measure noprove count seq 1 10
EOF
  cat > "$tmp/w/server.sh" << 'EOF'
. "$CB_DIR/lib.sh"
report server get req/s 100 100 ok
EOF
  cat > "$tmp/w/unset.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove env -u LD_LIBRARY_PATH seq 1 1
measure unset count seq 1 10
EOF
  # Peak memory. `mem` times a command whose child, an awk holding 32 MiB,
  # has the peak, so `measure` must report the child's peak, not its own
  # or peakrss's. `served` reports its own medians without peak RSS files,
  # so its columns 10 and 11 must be "-".
  cat > "$tmp/w/mem.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
measure mem child sh -c 'awk "BEGIN { s = sprintf(\"%33554432s\", \"\"); print length(s) }"'
EOF
  cat > "$tmp/w/served.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
report served get req/s 100 100 ok
EOF
  # `twice` reports peak RSS of 1000 KiB on the reference and 2000 on the
  # port, so the printed report must say the port uses 2.00x (an
  # inverted ratio would say 0.50x).
  cat > "$tmp/w/twice.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
d=$CB_WORK/twice
mkdir -p "$d"
echo 1.0 > "$d/t"
echo 1000 > "$d/ref.rss"
echo 2000 > "$d/port.rss"
report twice case s 1.0 1.0 ok "$d/t" "$d/t" "$d/ref.rss" "$d/port.rss"
EOF
  # `norss` exits 2, and under peakrss puts a directory where peakrss
  # writes, so peakrss fails with that same status and writes nothing: the
  # outputs agree, and `measure` must refuse the run rather than keep a
  # peak RSS left by an earlier one.
  cat > "$tmp/w/norss.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
measure norss case sh -c '[ "$(cat /proc/$PPID/comm)" != peakrss ] || mkdir "$CB_WORK/out/norss/case.rss"; exit 2'
EOF
  # `stale` runs in its own workload directory, whose peakrss writes
  # nothing on the port's runs (LD_LIBRARY_PATH set) and exits with the
  # command's status. The reference runs first in repetition 1 and leaves
  # its value at the path, so `measure` must remove the file before each
  # timed run and refuse the port's, not take the reference's value.
  mkdir -p "$tmp/w2"
  cp "$here/lib.sh" "$tmp/w2/"
  sed -e 's|^#include <errno.h>$|#include <errno.h>\n#include <stdlib.h>|' \
    -e 's|^  FILE \*f = fopen|  if (getenv("LD_LIBRARY_PATH") != NULL)\n    return WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);\n  FILE *f = fopen|' \
    "$here/peakrss.c" > "$tmp/w2/peakrss.c"
  grep -q 'getenv("LD_LIBRARY_PATH")' "$tmp/w2/peakrss.c" || die "selftest: the stub peakrss.c was not made"
  cat > "$tmp/w2/stale.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
measure stale case seq 1 3
EOF
  # `tab` prints a tab in its one line of output, which the row's
  # description (column 7) must not carry: the row keeps 11 columns.
  cat > "$tmp/w/tab.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
measure tab case printf 'a\tb\n'
EOF
  # expect_fail TEXT ARG...: run.sh ARG... fails and prints TEXT.
  expect_fail() {
    text=$1
    shift
    if run "$@" > "$tmp/log" 2>&1; then
      cat "$tmp/log"
      die "selftest: 'run.sh $*' passed, want a failure"
    fi
    grep -q -- "$text" "$tmp/log" || {
      cat "$tmp/log"
      die "selftest: 'run.sh $*' failed without '$text'"
    }
    echo "ok: 'run.sh $*' fails with '$text'"
  }
  run() {
    CB_WORKLOADS=$planted PORT_LIB=$tmp/lib BENCH_SONAME=libc.so.6 \
      REPO_ROOT=$tmp BENCH_OUT=$tmp/out sh "$0" "$@"
  }
  expect_fail "unknown workload 'no-such'" --only demo,no-such
  expect_fail "--reps wants a positive number" --reps 0
  expect_fail "--bogus wants a value" --bogus
  expect_fail "MISMATCH demo count" --only demo --reps 1 --perturb
  expect_fail "measure noprove count: the workload did not call prove" --only noprove --reps 1
  expect_fail "report server get: the workload did not call prove" --only server --reps 1
  expect_fail "prove: env did not load libc.so.6 from $tmp/lib only" --only unset --reps 1
  expect_fail "measure norss case: timed run 1 on reference left no peak RSS" --only norss --reps 1
  # peakrss() reuses its build in CB_WORK, which both directories share:
  # drop it so that the stub is built, and again so that the real one is.
  rm -f "$tmp/target/bench/consumers/peakrss"
  planted=$tmp/w2
  expect_fail "measure stale case: timed run 1 on port left no peak RSS" --only stale --reps 1
  planted=$tmp/w
  rm -f "$tmp/target/bench/consumers/peakrss"
  run --only demo --reps 2 > "$tmp/log" 2>&1 || { cat "$tmp/log"; die "selftest: a clean run failed"; }
  grep -q "^loaded: seq: reference $libc, port $tmp/lib/libc.so.6\$" "$tmp/log" ||
    { cat "$tmp/log"; die "selftest: a clean run did not show the swap"; }
  echo "ok: a clean run's prove shows the port's library on the port and the system's on the reference"
  n=$(grep -c '^demo' "$tmp/out/consumers-$(uname -m).tsv")
  [ "$n" = 2 ] || die "selftest: a clean run reported $n cases, want 2"
  # Every case keeps both libraries' samples (columns 8 and 9), one per
  # rep, and their median peak RSS in KiB (columns 10 and 11).
  [ "$(awk -F '\t' 'NF == 11 && split($8, a, ",") == 2 && split($9, b, ",") == 2' \
    "$tmp/out/consumers-$(uname -m).tsv" | wc -l)" = 2 ] ||
    die "selftest: a clean run did not keep 2 samples per library and case"
  [ "$(awk -F '\t' '$10 ~ /^[1-9][0-9]*$/ && $11 ~ /^[1-9][0-9]*$/' \
    "$tmp/out/consumers-$(uname -m).tsv" | wc -l)" = 2 ] ||
    die "selftest: a clean run did not record each case's peak RSS"
  # lib.sh's peak RSS helpers. hwm: a shell whose child, an awk holding
  # 32 MiB, has the larger peak, so the answer must come from the child.
  lib() {
    CB_DIR=$tmp/w CB_WORK=$tmp/work CB_TSV=$tmp/h.tsv CB_REPS=1 PORT_LIB=$tmp/lib \
      BENCH_SONAME=libc.so.6 REPO_ROOT=$tmp sh -c '. "$CB_DIR/lib.sh"; "$@"' sh "$@"
  }
  sh -c 'awk '"'"'BEGIN { s = sprintf("%33554432s", ""); system("sleep 5") }'"'"' & wait' &
  sp=$!
  sleep 1
  k=$(lib hwm "$sp") || die "selftest: hwm failed on a live process"
  kill "$sp" 2> /dev/null || :
  [ "$k" -ge 32768 ] || die "selftest: hwm gave $k KiB, want the child's 32768 or more"
  ! lib hwm 999999999 > /dev/null 2>&1 || die "selftest: hwm of no process did not fail"
  echo "ok: hwm reads a child's peak RSS and fails on no process"
  for c in "5000 5001:5001" "2000000 2000001:2000001" "7 5 6:6"; do
    got=$(echo "${c%%:*}" | tr ' ' '\n' | lib kib_median)
    [ "$got" = "${c#*:}" ] || die "selftest: kib_median of ${c%%:*} gave $got, want ${c#*:}"
  done
  echo "ok: kib_median gives whole KiB for an even count and a large value"
  # The planted cases take milliseconds, so only the rows are checked here,
  # not their verdicts (scorecard.sh --selftest checks those).
  [ "$(grep -c '^| demo | [a-z]* | [0-9.]*x |' "$tmp/out/scorecard-$(uname -m).md")" = 2 ] ||
    die "selftest: a clean run's scorecard does not list both cases"
  [ "$(grep -c '^| demo | [a-z]* | [0-9.]* | [0-9.]* | [0-9.]*x |$' "$tmp/out/scorecard-$(uname -m).md")" = 2 ] ||
    die "selftest: a clean run's scorecard does not list both cases' peak memory"
  echo "ok: a clean run passes and its TSV and scorecard list 2 cases"
  run --only mem,served,twice,tab --reps 1 > "$tmp/log" 2>&1 || { cat "$tmp/log"; die "selftest: the peak memory run failed"; }
  mt=$tmp/out/consumers-$(uname -m).tsv
  [ "$(awk -F '\t' '$1 == "mem" && $10 >= 32768 && $11 >= 32768' "$mt" | wc -l)" = 1 ] || {
    cat "$mt"
    die "selftest: measure did not report the 32 MiB child's peak RSS on both libraries"
  }
  [ "$(awk -F '\t' '$1 == "served" && $10 == "-" && $11 == "-"' "$mt" | wc -l)" = 1 ] || {
    cat "$mt"
    die "selftest: a report without peak RSS files did not write - in columns 10 and 11"
  }
  # The printed report's peak RSS column (field 7): the port's over the
  # reference's, "-" without RSS files.
  mx=$tmp/out/consumers-$(uname -m).txt
  [ "$(awk '$1 == "twice" && $2 == "case" { print $7 }' "$mx")" = 2.00x ] || {
    cat "$mx"
    die "selftest: the report's peak RSS column for 1000 and 2000 KiB is not 2.00x"
  }
  [ "$(awk '$1 == "served" { print $7 }' "$mx")" = - ] || {
    cat "$mx"
    die "selftest: the report's peak RSS column for a report without RSS files is not -"
  }
  awk '$1 == "mem" && $2 == "child" { print $7 }' "$mx" | grep -qx '[0-9.]*x' ||
    { cat "$mx"; die "selftest: the report has no peak RSS ratio for mem child"; }
  [ "$(awk -F '\t' '$1 == "tab" && NF == 11 && $7 == "a b exit 0" && $10 > 0 && $11 > 0' "$mt" | wc -l)" = 1 ] || {
    cat "$mt"
    die "selftest: a tab in the output shifted the tab row's columns (want 11, column 7 'a b exit 0')"
  }
  echo "ok: measure reports a child's 32 MiB peak, and a report without RSS files writes -"
  # Last, as it rewrites the results files: a null run times the reference against a copy of itself: it must pass,
  # say so, and load the copy, not the planted port.
  run --only demo --reps 1 --null > "$tmp/null.log" 2>&1 || { cat "$tmp/null.log"; die "selftest: a null run failed"; }
  grep -q 'null: the port is a copy of the reference' "$tmp/null.log" || { cat "$tmp/null.log"; die "selftest: a null run did not say so"; }
  grep -q '^loaded: seq: .*, port .*/null-lib/libc.so.6$' "$tmp/null.log" || { cat "$tmp/null.log"; die "selftest: a null run did not load the copy"; }
  echo "ok: a null run loads a copy of the reference as the port"
  sh "$here/scorecard.sh" --selftest
  sh "$here/noise.sh" --selftest
  echo "consumers selftest: ok"
}

# The workloads: every <name>.sh here but the harness's own scripts.
workloads() {
  for f in "$wdir"/*.sh; do
    [ -f "$f" ] || continue
    w=$(basename "$f" .sh)
    case $w in lib | run | scorecard | noise) continue ;; esac
    echo "$w"
  done
}

# -------------------------------------------------------------- options
all=$(workloads | tr '\n' ' ')
all=${all% }
only=$all reps=5 perturb=0 null=0
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --only) only=$(printf '%s' "${2:?--only wants a list}" | tr ',' ' '); shift ;;
    --reps) reps=${2:-}; shift ;;
    --perturb) perturb=1 ;;
    --null) null=1 ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    --*[!a-z-]* | --) die "unknown option '$1' (--help lists them)" ;;
    --*)
      [ $# -ge 2 ] || die "$1 wants a value"
      v=CB_$(printf '%s' "${1#--}" | tr 'a-z-' 'A-Z_')
      export "$v=$2"
      shift ;;
    *) die "unknown option '$1' (--help lists them)" ;;
  esac
  shift
done
: "${PORT_LIB:?run through ci/bench.sh: make bench NAME=consumers}"
: "${REPO_ROOT:?run through ci/bench.sh}" "${BENCH_OUT:?run through ci/bench.sh}" "${BENCH_SONAME:?}"
case $reps in "" | *[!0-9]* | 0*) die "--reps wants a positive number, not '$reps'" ;; esac
[ -n "$only" ] || { echo "SKIP consumers: no workloads in bench/consumers/"; exit 0; }
for w in $only; do
  case " $all " in
    *" $w "*) ;;
    *) die "unknown workload '$w' (workloads: ${all:-none})" ;;
  esac
done

# ------------------------------------------------------------- packages
# coreutils: GNU date (+%N) for the timings. A workload that calls fetch
# lists curl in its packages.
packages="coreutils"
for w in $only; do
  [ ! -f "$wdir/$w/packages" ] || packages="$packages $(sed 's/#.*//' "$wdir/$w/packages" | tr '\n' ' ')"
done
missing=
for p in $packages; do
  command -v apk > /dev/null 2>&1 || break
  apk info -e "$p" > /dev/null 2>&1 || missing="$missing $p"
done
if [ -n "$missing" ]; then
  [ "$(id -u)" = 0 ] || die "missing packages:$missing (and not root to install them)"
  echo "apk add$missing"
  # A package index that does not answer is retried, not a failed run.
  i=0
  # shellcheck disable=SC2086 # one word per package
  until apk add --no-cache $missing > /dev/null; do
    i=$((i + 1))
    [ "$i" -lt 3 ] || die "apk add failed three times:$missing"
    sleep 15
  done
fi

# ------------------------------------------------------------------ run
# A null run: the "port" is a copy of the reference library, loaded from
# its own directory exactly as the port would be, so `prove` still shows
# the swap and every difference is the run's noise.
if [ "$null" = 1 ]; then
  nulllib=$REPO_ROOT/target/bench/null-lib
  rm -rf "$nulllib"
  mkdir -p "$nulllib"
  for f in /usr/lib/"$BENCH_SONAME"*; do
    [ -f "$f" ] || die "--null: no $BENCH_SONAME in /usr/lib to copy"
    cp -L "$f" "$nulllib/"
  done
  PORT_LIB=$nulllib
fi
arch=$(uname -m)
mkdir -p "$BENCH_OUT"
tsv=$BENCH_OUT/consumers-$arch.tsv
txt=$BENCH_OUT/consumers-$arch.txt
card=$BENCH_OUT/scorecard-$arch.md
work=$REPO_ROOT/target/bench/consumers
rm -rf "$work/out"
mkdir -p "$work"
: > "$tsv"
CB_DIR=$wdir CB_WORK=$work CB_TSV=$tsv CB_REPS=$reps CB_PERTURB=$perturb
export CB_DIR CB_WORK CB_TSV CB_REPS CB_PERTURB PORT_LIB BENCH_SONAME REPO_ROOT

header() {
  echo "consumer workloads: $(date -u +%Y-%m-%dT%H:%M:%SZ), $arch, nproc $(nproc)"
  pkg=$(apk info -W "/usr/lib/$BENCH_SONAME" 2> /dev/null | sed -n 's/.* is owned by //p' || true)
  echo "reference: Wolfi's $BENCH_SONAME (${pkg:-package unknown})"
  echo "port:      $PORT_LIB"
  echo "args:      workloads $only, reps $reps$( [ "$null" != 1 ] || echo ", null: the port is a copy of the reference")"
}
header
for w in $only; do
  echo "== workload $w"
  sh "$wdir/$w.sh" || die "workload $w failed"
done

{
  header
  printf '%-10s %-24s %-6s %10s %10s %8s %8s  %s\n' workload case unit reference port speed-up 'peak RSS' output
  awk -F '\t' '{ m = ($10 > 0 && $11 > 0) ? sprintf("%.2fx", $11 / $10) : "-"
    printf "%-10s %-24s %-6s %10s %10s %8s %8s  %s\n", $1, $2, $3, $4, $5, $6, m, $7 }' "$tsv"
  echo "speed-up: the port over the reference, >1 is faster"
  echo "peak RSS: the port's median peak resident memory over the reference's, >1 uses more (TSV columns 10 and 11 have the KiB)"
} > "$txt"
echo "== report"
cat "$txt"
# This architecture's verdicts; a release needs every architecture's.
sh "$here/scorecard.sh" --arches "$arch" "$tsv" > "$card" || true
echo "== scorecard ($arch only)"
cat "$card"
echo "results: $tsv, $txt, $card"
