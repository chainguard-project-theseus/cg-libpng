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

# No CDPATH of the caller's: with one, cd writes the directory it found to
# stdout, and the substitution below would hold that line too.
unset CDPATH
here=$(cd "$(dirname "$0")" && pwd)
# The workloads' directory: here, or a planted one in the self-test.
wdir=${CB_WORKLOADS:-$here}

# ------------------------------------------------------------- selftest
# selftest_dir: a new scratch directory for the self-test, its path on
# stdout. The planted PORT_LIB lies there and goes to LD_LIBRARY_PATH,
# where the loader ends an entry at a colon or a semicolon and replaces a
# word that starts with a $. A newline it would carry, but
# its trace then prints the path across two lines, and `inits` (lib.sh),
# which reads the trace one line at a time, finds no path in it. Under a
# TMPDIR whose path has one of the four, the directory lies under /tmp
# instead, as in ci/consumers-test.sh, and where /tmp has no room for it
# either, it fails with one line. The path is checked as LD_LIBRARY_PATH
# will carry it, absolute: under a relative TMPDIR it gets the working
# directory's path in front, which may have one of the four, and may
# begin with a hyphen, which the `rm` of lib.sh would read as options in
# the paths made from it. The kernel resolves the rest as mktemp's did, a
# `..` after a symbolic link included, which a shell's `cd` would not
# without -P. An absolute path is kept as mktemp gave it, also through a
# symbolic link whose target has one of the four. The `.` after `pwd`
# keeps a newline that ends the working directory's name, which a
# substitution would drop.
selftest_dir() {
  _d=$(mktemp -d) || return 1
  case $_d in
    /*) ;;
    *)
      _r=$(pwd && echo .) || {
        rmdir "./$_d"
        echo "consumers: selftest: cannot find the working directory for $_d" >&2
        return 1
      }
      _r=${_r%.}
      _d=${_r%?}/$_d
      ;;
  esac
  _n=$(printf '\n.') && _n=${_n%.}
  case $_d in
    *[:\;\$]* | *"$_n"*)
      rmdir "$_d" || {
        printf 'consumers: selftest: cannot remove %s, made under a TMPDIR whose path the planted PORT_LIB cannot have\n' "$_d" >&2
        return 1
      }
      _d=$(TMPDIR=/tmp mktemp -d 2> /dev/null) || {
        echo "consumers: selftest: TMPDIR has a ':', a ';', a \$ or a newline in its path, which the planted PORT_LIB cannot have (LD_LIBRARY_PATH or the loader's trace would split it), and no directory could be made under /tmp instead: give TMPDIR a path without them" >&2
        return 1
      }
      ;;
  esac
  printf '%s\n' "$_d"
}

selftest() {
  tmp=$(selftest_dir) || exit 1
  trap 'rm -rf "${tmp:?}"' EXIT
  # selftest_dir under a TMPDIR with a colon, a semicolon, a $LIB or a
  # newline, under a relative one that begins with a hyphen, and under the
  # relative `st` started from a directory whose path has a colon: a
  # directory under /tmp, with none of them in its path, and nothing left
  # in TMPDIR. Where /tmp takes no directory, there is no fallback to
  # check.
  lf=$(printf '\n.') && lf=${lf%.}
  if probe=$(TMPDIR=/tmp mktemp -d 2> /dev/null); then
    rmdir -- "$probe"
    for td in "$tmp/td/a:b" "$tmp/td/a;b" "$tmp/td/a\$LIB" "$tmp/td/a${lf}b" "-a:b" st; do
      case $td in st) wd=$tmp/td/c:d ;; *) wd=$tmp ;; esac
      case $td in /*) tdp=$td ;; *) tdp=$wd/$td ;; esac
      d=$(mkdir -p -- "$wd" && cd -P "$wd" && mkdir -p -- "$td" && TMPDIR=$td selftest_dir) ||
        die "selftest: selftest_dir made no directory with TMPDIR=$td in $wd"
      [ -d "$d" ] || die "selftest: with TMPDIR=$td, selftest_dir gave $d, which is no directory"
      rmdir -- "$d"
      case $d in
        /tmp/*[:\;\$]* | /tmp/*"$lf"*) die "selftest: with TMPDIR=$td, selftest_dir gave $d, which the planted PORT_LIB cannot have" ;;
        /tmp/*) ;;
        *) die "selftest: with TMPDIR=$td, selftest_dir gave $d, not a directory under /tmp" ;;
      esac
      [ -z "$(find "$tdp" -mindepth 1 | head -n 1)" ] ||
        die "selftest: with TMPDIR=$td, selftest_dir left $(find "$tdp" -mindepth 1 | head -n 1)"
      echo "ok: selftest_dir with TMPDIR=$td gives a directory under /tmp"
    done
    rm -rf "$tmp/td" "$tmp/-a:b"
  else
    echo "SKIP selftest_dir's fallback: /tmp takes no directory"
  fi
  # Where the directory made first cannot be removed, selftest_dir fails,
  # says so, and makes none under /tmp: mktemp runs once. It needs no
  # room in /tmp, so it runs either way. Its stderr, the subshell's cd
  # included, goes to sd.err, so a failure of anything else does not pass
  # for it. The message is matched at its two ends: the path between them
  # is the one `pwd` gives after `cd -P`, which may hold a newline.
  mkdir -p -- "$tmp/td/c:d/st" || die "selftest: cannot make $tmp/td/c:d/st"
  : > "$tmp/sd.mk"
  if d=$(
    exec 2> "$tmp/sd.err"
    cd -P "$tmp/td/c:d" || exit 1
    rmdir() { return 1; }
    mktemp() { echo >> "$tmp/sd.mk"; command mktemp "$@"; }
    TMPDIR=st selftest_dir
  ); then
    die "selftest: selftest_dir gave $d, although it could not remove the directory it made in $tmp/td/c:d/st"
  fi
  grep -q "^consumers: selftest: cannot remove /" "$tmp/sd.err" &&
    grep -q "/st/[^/]*, made under a TMPDIR whose path the planted PORT_LIB cannot have\$" "$tmp/sd.err" ||
    { cat "$tmp/sd.err"; die "selftest: selftest_dir failed in $tmp/td/c:d without saying that it could not remove the directory it made there"; }
  [ "$(wc -l < "$tmp/sd.mk")" -eq 1 ] ||
    die "selftest: selftest_dir ran mktemp $(wc -l < "$tmp/sd.mk") times where it could not remove the directory it made first, not once"
  rm -rf -- "$tmp/td" "$tmp/sd.err" "$tmp/sd.mk"
  echo "ok: selftest_dir fails, and says why, where it cannot remove the directory it made first"
  # The runs below take their scratch directories from TMPDIR: the
  # caller's may be the one selftest_dir left behind, or a relative path
  # that begins with a hyphen. They get one of their own, inside $tmp.
  TMPDIR=$tmp/scratch
  mkdir -- "$TMPDIR" || die "selftest: cannot make the scratch directory $TMPDIR"
  export TMPDIR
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
  # `die` inside a command substitution stops only the substitution. The
  # workload `swallow` drops the failure and ends with status 0: run.sh must
  # still fail it. `goon` goes on to `measure`, which must refuse.
  cat > "$tmp/w/swallow.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
echo "$(die swallowed)"
EOF
  cat > "$tmp/w/goon.sh" << 'EOF'
. "$CB_DIR/lib.sh"
prove seq 1 1
x=$(die swallowed) || :
measure goon case seq 1 1
EOF
  # `cdprove` proves a shell that changes its directory and then starts
  # a program, whose trace the loader writes from there. The shell leaves
  # a mark when that trace is not where LD_DEBUG_OUTPUT names it, as for
  # a relative name: `prove` would judge the shell's trace alone.
  cat > "$tmp/w/cdprove.sh" << 'EOF'
. "$CB_DIR/lib.sh"
rm -f "$CB_WORK/cdprove-lost"
prove sh -c 'cd / && { seq 1 1 & p=$!; wait "$p"; [ -e "$LD_DEBUG_OUTPUT.$p" ] || : > "$CB_WORK/cdprove-lost"; }'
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
  expect_fail "workload swallow ended with status 0 after lib.sh stopped: swallowed" --only swallow --reps 1
  expect_fail "measure goon case: lib.sh stopped earlier in this workload, and the workload went on: swallowed" --only goon --reps 1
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
    CB_DIR=$tmp/w CB_WORK=$tmp/work CB_FAILED=$tmp/lib-failed CB_TSV=$tmp/h.tsv CB_REPS=1 PORT_LIB=$tmp/lib \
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
  # A failing tool that lib.sh calls must stop the function with a message,
  # not leave a figure or a path: `sort` for the medians, `mv` for the
  # peakrss build, a hash mismatch for fetch.
  mkdir -p "$tmp/bad"
  printf '#!/bin/sh\nexit 1\n' > "$tmp/bad/sort"
  cp "$tmp/bad/sort" "$tmp/bad/mv"
  chmod +x "$tmp/bad/sort" "$tmp/bad/mv"
  printf 'x\n' > "$tmp/src"
  expect_lib() {
    text=$1
    shift
    if PATH=$tmp/bad:$PATH lib "$@" > "$tmp/log" 2>&1 < /dev/null; then
      cat "$tmp/log"
      die "selftest: 'lib $*' passed, want a failure"
    fi
    grep -q -- "$text" "$tmp/log" || { cat "$tmp/log"; die "selftest: 'lib $*' failed without '$text'"; }
    echo "ok: 'lib $*' fails with '$text'"
  }
  expect_lib "kib_median: sort failed" kib_median
  expect_lib "median: sort failed" median
  rm -rf "$tmp/work"
  expect_lib "peakrss: cannot move the build" peakrss
  rm -rf "$tmp/work"
  # The check's environment has no curl: a stand-in copies the file that a
  # file:// URL names into the -o file.
  mkdir -p "$tmp/curlbin"
  cat > "$tmp/curlbin/curl" << 'EOF2'
#!/bin/sh
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift 2 ;;
    file://*) url=${1#file://}; shift ;;
    *) shift ;;
  esac
done
exec cp "$url" "$out"
EOF2
  chmod +x "$tmp/curlbin/curl"
  if PATH=$tmp/curlbin:$PATH lib fetch "file://$tmp/src" 0000 src > "$tmp/log" 2>&1; then
    cat "$tmp/log"
    die "selftest: fetch of the wrong hash passed"
  fi
  grep -q "fetch file://$tmp/src: sha256 .*, want 0000" "$tmp/log" || { cat "$tmp/log"; die "selftest: fetch of the wrong hash failed without saying so"; }
  echo "ok: fetch refuses other bytes"
  # The planted cases take milliseconds, so only the rows are checked here,
  # not their verdicts (scorecard.sh --selftest checks those).
  [ "$(grep -c '^| demo | [a-z]* | [0-9.]*x |' "$tmp/out/scorecard-$(uname -m).md")" = 2 ] ||
    die "selftest: a clean run's scorecard does not list both cases"
  [ "$(grep -c '^| demo | [a-z]* | [0-9.]* | [0-9.]* | [0-9.]*x |$' "$tmp/out/scorecard-$(uname -m).md")" = 2 ] ||
    die "selftest: a clean run's scorecard does not list both cases' peak memory"
  echo "ok: a clean run passes and its TSV and scorecard list 2 cases"
  # Started by a relative path with CDPATH in the caller's environment, a
  # copy of the harness finds its own directory: the workload and
  # scorecard.sh beside it. $tmp is absolute, so every path the run is
  # given is.
  mkdir -p "$tmp/tree/consumers" "$tmp/tmp"
  cp "$0" "$tmp/tree/consumers/run.sh"
  cp "$here/scorecard.sh" "$tmp/w/lib.sh" "$tmp/w/demo.sh" "$tmp/tree/consumers/"
  (cd -P "$tmp/tree" && unset CB_WORKLOADS && CDPATH=. && export CDPATH &&
    TMPDIR=$tmp/tmp PORT_LIB=$tmp/lib BENCH_SONAME=libc.so.6 REPO_ROOT=$tmp BENCH_OUT=$tmp/out2 \
      sh consumers/run.sh --reps 1) > "$tmp/log" 2>&1 ||
    { cat "$tmp/log"; die "selftest: 'sh consumers/run.sh' with CDPATH=. failed"; }
  [ "$(grep -c '^| demo | [a-z]* | [0-9.]*x |' "$tmp/out2/scorecard-$(uname -m).md" 2> /dev/null)" = 2 ] ||
    { cat "$tmp/log"; die "selftest: 'sh consumers/run.sh' with CDPATH=. did not run the workload beside it, or not scorecard.sh"; }
  echo "ok: started by a relative path with CDPATH set, a run finds the workload and scorecard.sh beside it"
  abs=$tmp
  # Runs under a relative TMPDIR, where the scratch directory of `prove`
  # (lib.sh, `inits`) lies: `-cw`, which begins with a hyphen, so `cat`
  # and `rm` must not read its path as options; and `-lnk/..` from
  # $tmp/sub, where -lnk is a link to ../far/deep, so the directory lies
  # in $tmp/far, which a shell's `cd` of the path would miss. Each runs
  # `demo`, and `cdprove`, whose program changes its directory before it
  # loads the library, so the loader's trace must go to an absolute path.
  # Each passes and leaves nothing where its scratch directories lay.
  mkdir -p -- "$tmp/-cw" "$tmp/sub" "$tmp/far/deep" ||
    die "selftest: cannot make the TMPDIRs of the relative runs"
  ln -s ../far/deep "$tmp/sub/-lnk" || die "selftest: cannot make $tmp/sub/-lnk"
  # relrun DIR TMPDIR WHERE: the run from DIR, and what it left in WHERE.
  relrun() {
    (cd -P "$1" && TMPDIR=$2 CB_WORKLOADS=$abs/w PORT_LIB=$abs/lib \
      BENCH_SONAME=libc.so.6 REPO_ROOT=$abs BENCH_OUT=$abs/out3 \
      sh "$here/run.sh" --only demo,cdprove --reps 1) > "$tmp/log" 2>&1 ||
      { cat "$tmp/log"; die "selftest: a run under the relative TMPDIR $2 failed"; }
    left=$(cd -P "$3" && find . -mindepth 1 ! -path ./deep) || die "selftest: cannot list $3"
    [ -z "$left" ] || die "selftest: a run under the relative TMPDIR $2 left $left"
    [ ! -e "$tmp/target/bench/consumers/cdprove-lost" ] ||
      die "selftest: under the relative TMPDIR $2, the trace of a program started after a cd was not in the scratch directory"
    echo "ok: a run under the relative TMPDIR $2 passes and leaves nothing there"
  }
  relrun "$tmp" -cw "$tmp/-cw"
  relrun "$tmp/sub" -lnk/.. "$tmp/far"
  # A working directory whose name ends with a newline, which a command
  # substitution of `pwd` would drop: the run, and selftest_dir, under
  # TMPDIR=. there. selftest_dir sees the newline and takes a directory
  # under /tmp, since the planted PORT_LIB cannot have one; where /tmp
  # takes none, it fails and says so. Either way it leaves nothing in the
  # directory.
  nl=$(printf '%s/nl\n.' "$tmp") && nl=${nl%.} && mkdir -- "$nl" ||
    die "selftest: cannot make a directory whose name ends with a newline"
  relrun "$nl" . "$nl"
  if d=$(cd -P "$nl" && TMPDIR=. selftest_dir 2> "$tmp/sd.err"); then
    case $d in
      /tmp/*"$lf"*) die "selftest: with TMPDIR=. in $nl, selftest_dir gave $d, which the planted PORT_LIB cannot have" ;;
      /tmp/*) [ -d "$d" ] && rmdir -- "$d" || die "selftest: with TMPDIR=. in $nl, selftest_dir gave $d, which is no directory" ;;
      *) die "selftest: with TMPDIR=. in $nl, selftest_dir gave $d, not a directory under /tmp" ;;
    esac
    got="gives a directory under /tmp"
  else
    [ -z "${probe:-}" ] && grep -q "no directory could be made under /tmp" "$tmp/sd.err" ||
      { cat "$tmp/sd.err"; die "selftest: selftest_dir made no directory with TMPDIR=. in $nl"; }
    got="fails and says so, as /tmp takes no directory"
  fi
  rm -f -- "$tmp/sd.err"
  [ -z "$(ls -A -- "$nl")" ] ||
    die "selftest: with TMPDIR=. in $nl, selftest_dir left $(ls -A -- "$nl" | head -n 1) there"
  echo "ok: selftest_dir with TMPDIR=. in a directory whose name ends with a newline $got"
  # selftest_dir under the same `-lnk/..`: the directory mktemp made, in
  # $tmp/far. Where the path that `pwd` gives in $tmp/sub after `cd -P`
  # has one of the four that the planted PORT_LIB cannot have, which a
  # symbolic link above $tmp can bring in, it is a directory under /tmp
  # instead. Either way the directory is removed before it is judged.
  sub=$(cd -P "$tmp/sub" && pwd && echo .) || die "selftest: cannot enter $tmp/sub"
  sub=${sub%.} && sub=${sub%?}
  case $sub in
    *[:\;\$]* | *"$lf"*) want=tmp ;;
    *) want=far ;;
  esac
  if [ "$want" = tmp ] && [ -z "${probe:-}" ]; then
    echo "SKIP selftest_dir with TMPDIR=-lnk/..: the working directory's path has a character PORT_LIB cannot have, and /tmp takes no directory"
  else
    d=$(cd -P "$tmp/sub" && TMPDIR=-lnk/.. selftest_dir) ||
      die "selftest: selftest_dir made no directory with TMPDIR=-lnk/.. in $tmp/sub"
    [ -d "$d" ] || die "selftest: with TMPDIR=-lnk/.. in $tmp/sub, selftest_dir gave $d, which is no directory"
    dirp=$(cd -P "$d/.." && pwd -P && echo .) && farp=$(cd -P "$tmp/far" && pwd -P && echo .) ||
      { rmdir -- "$d"; die "selftest: cannot find the directories around $d"; }
    rmdir -- "$d"
    case $want in
      tmp)
        case $d in
          /tmp/*) ;;
          *) die "selftest: with TMPDIR=-lnk/.. in $tmp/sub, entered as $sub, selftest_dir gave $d, not a directory under /tmp" ;;
        esac
        echo "ok: selftest_dir with TMPDIR=-lnk/.. gives a directory under /tmp, as the working directory's path has a character PORT_LIB cannot have" ;;
      far)
        [ "$dirp" = "$farp" ] ||
          die "selftest: with TMPDIR=-lnk/.. in $tmp/sub, selftest_dir gave $d, not a directory in $tmp/far"
        echo "ok: selftest_dir with TMPDIR=-lnk/.. gives the directory mktemp made" ;;
    esac
  fi
  # An absolute TMPDIR through a link whose target has a colon: the path
  # through the link is what LD_LIBRARY_PATH carries, so it is kept.
  mkdir -- "$tmp/far/a:b" && ln -s "$tmp/far/a:b" "$tmp/alias" ||
    die "selftest: cannot make $tmp/alias"
  d=$(TMPDIR=$tmp/alias selftest_dir) ||
    die "selftest: selftest_dir made no directory with TMPDIR=$tmp/alias"
  case $d in
    "$tmp/alias/"*) [ -d "$d" ] && rmdir -- "$d" || die "selftest: with TMPDIR=$tmp/alias, selftest_dir gave $d, which is no directory" ;;
    *) die "selftest: with TMPDIR=$tmp/alias, selftest_dir gave $d, not a directory through the link" ;;
  esac
  echo "ok: selftest_dir with an absolute TMPDIR through a link keeps the link's path"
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
  # Under a relative TMPDIR that begins with a hyphen and has a colon, the
  # whole self-test passes and leaves nothing in that TMPDIR: its runs take
  # the scratch directory above, not the caller's TMPDIR, which lib.sh's
  # `rm` would read as options. Once, from the outer self-test, and only
  # where /tmp takes a directory for selftest_dir's fallback.
  if [ -z "${CB_SELFTEST_NESTED:-}" ] && [ -n "${probe:-}" ]; then
    mkdir -- "$tmp/-st:x" || die "selftest: cannot make $tmp/-st:x"
    (cd -P "$tmp" && unset CB_WORKLOADS PORT_LIB BENCH_SONAME REPO_ROOT BENCH_OUT &&
      CB_SELFTEST_NESTED=1 TMPDIR=-st:x sh "$here/run.sh" --selftest) > "$tmp/nested.log" 2>&1 ||
      { cat "$tmp/nested.log"; die "selftest: under TMPDIR=-st:x the self-test failed"; }
    [ -z "$(ls -A -- "$tmp/-st:x")" ] ||
      die "selftest: under TMPDIR=-st:x the self-test left $(ls -A -- "$tmp/-st:x" | head -n 1) there"
    echo "ok: under the relative TMPDIR -st:x the self-test passes and leaves nothing there"
  fi
  # Started in $tmp/sub under TMPDIR=-lnk/.., the whole self-test passes:
  # its scratch directory lies in $tmp/far, which a `cd` without -P,
  # reading `-lnk/..` by its text, would look for in $tmp/sub, so every
  # `cd` of the self-test into it, or under it, has -P. It leaves $tmp/far
  # as it found it. Once, from the outer self-test. Where the path that
  # `pwd` gives in $tmp/sub has a character PORT_LIB cannot have ($want
  # is tmp, from the -lnk/.. case above), selftest_dir there falls back
  # to /tmp, so the run needs a /tmp that takes a directory.
  if [ -z "${CB_SELFTEST_NESTED:-}" ] && [ "$want" = tmp ] && [ -z "${probe:-}" ]; then
    echo "SKIP the self-test under TMPDIR=-lnk/..: the working directory's path has a character PORT_LIB cannot have, and /tmp takes no directory"
  elif [ -z "${CB_SELFTEST_NESTED:-}" ]; then
    far=$(ls -A -- "$tmp/far")
    (cd -P "$tmp/sub" && unset CB_WORKLOADS PORT_LIB BENCH_SONAME REPO_ROOT BENCH_OUT &&
      CB_SELFTEST_NESTED=1 TMPDIR=-lnk/.. sh "$here/run.sh" --selftest) > "$tmp/nested.log" 2>&1 ||
      { cat "$tmp/nested.log"; die "selftest: under TMPDIR=-lnk/.. in $tmp/sub the self-test failed"; }
    [ "$(ls -A -- "$tmp/far")" = "$far" ] ||
      die "selftest: under TMPDIR=-lnk/.. in $tmp/sub the self-test left something in $tmp/far"
    echo "ok: under the relative TMPDIR -lnk/.. the self-test passes and leaves nothing there"
  fi
  # The same from $tmp/sub under TMPDIR=-odd/.., where -odd is a link to
  # a directory under one whose name has a colon and ends with a newline:
  # the self-test's path has neither, the path that `pwd` gives after its
  # `cd -P` has both. It passes and leaves that directory as it found it.
  # It needs no /tmp: its scratch directory's path has neither character,
  # so selftest_dir keeps it, and its own cases that need /tmp skip or
  # check the message when /tmp takes no directory. Once, from the outer
  # self-test.
  if [ -z "${CB_SELFTEST_NESTED:-}" ]; then
    odd=$(printf '%s/o:d\n.' "$tmp") && odd=${odd%.} &&
      mkdir -p -- "$odd/deep" && ln -s "../o:d$lf/deep" "$tmp/sub/-odd" ||
      die "selftest: cannot make $tmp/sub/-odd"
    (cd -P "$tmp/sub" && unset CB_WORKLOADS PORT_LIB BENCH_SONAME REPO_ROOT BENCH_OUT &&
      CB_SELFTEST_NESTED=1 TMPDIR=-odd/.. sh "$here/run.sh" --selftest) > "$tmp/nested.log" 2>&1 ||
      { cat "$tmp/nested.log"; die "selftest: under TMPDIR=-odd/.. in $tmp/sub the self-test failed"; }
    [ "$(QUOTING_STYLE=literal ls -A -- "$odd")" = deep ] ||
      die "selftest: under TMPDIR=-odd/.. in $tmp/sub the self-test left something beside $odd/deep"
    echo "ok: under the relative TMPDIR -odd/.., through a link to a path with a colon and a newline, the self-test passes and leaves nothing there"
  fi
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
CB_FAILED=$work/failed
export CB_DIR CB_WORK CB_TSV CB_REPS CB_PERTURB CB_FAILED PORT_LIB BENCH_SONAME REPO_ROOT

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
  # lib.sh's `die` writes its message here (lib.sh, `die`): a workload that
  # swallowed it and went on, even to status 0, still fails.
  : > "$CB_FAILED" || die "cannot empty $CB_FAILED"
  sh "$wdir/$w.sh" || die "workload $w failed"
  if [ -s "$CB_FAILED" ]; then
    die "workload $w ended with status 0 after lib.sh stopped: $(head -n 1 "$CB_FAILED")"
  fi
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
