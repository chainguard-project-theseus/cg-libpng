# shellcheck shell=sh
# bench/consumers/lib.sh: sourced by each workload script (<workload>.sh),
# which run.sh starts with `sh` (README.md). It reads what run.sh exports:
#
#   PORT_LIB     a directory holding only cg-libpng's libpng16.so.16
#   BENCH_SONAME the library's soname
#   REPO_ROOT    the repository
#   CB_DIR       bench/consumers (the workloads' data directories)
#   CB_WORK      scratch and download cache, kept across runs
#   CB_FAILED    the mark `die` leaves (below): a file in CB_WORK that
#                run.sh made for this run, empty until `die` writes to it
#   CB_TSV       the results file; every measurement appends one line
#   CB_REPS      timed runs per library and case (the median is reported)
#   CB_PERTURB   1: change the port's output before comparing (run.sh
#                --selftest's negative check)
#
# A workload first calls `prove CMD...` on its program, then times a case
# with `measure WORKLOAD CASE CMD...`, or, for a server measured in
# requests per second, with its own medians and `report` (README.md,
# "Writing a workload"). `measure` and `report` refuse to run before
# `prove` has passed, and after any function here has stopped with `die`
# (below). Each case also records its peak resident memory
# (RSS) on each library, from the same timed runs: `measure` through
# peakrss.c, a server workload with `hwm` before it stops the server
# (README.md, "Peak memory").
set -eu

# die MESSAGE: say why and stop. It also writes the message to
# $CB_FAILED, which run.sh empties before each workload: a function here
# that a workload calls inside a command substitution stops only the
# substitution, and where the substitution is a command's argument
# (`measure ... "$(fetch ...)"`) no shell looks at its status, so the
# workload would go on with an empty word. `measure` and `report` refuse
# to run while the file is not empty, and run.sh fails a workload that
# leaves something in it, even one that ended with status 0. So a
# workload cannot catch a failure here and go on. The mark is written
# before the message, and a message that cannot be written is let go,
# since `set -e` would stop `die` there. When the mark cannot be written,
# `die` kills the workload's own shell ($$, also inside a substitution)
# instead, with a signal no workload can ignore.
die() {
  if [ -n "${CB_FAILED:-}" ] && ! { echo "$*" >> "$CB_FAILED"; } 2> /dev/null; then
    echo "consumers: $*" >&2 || :
    echo "consumers: cannot write $CB_FAILED; stopping the workload" >&2 || :
    kill -s KILL $$
    exit 1
  fi
  echo "consumers: $*" >&2 || :
  exit 1
}

: "${PORT_LIB:?run bench/consumers/run.sh through ci/bench.sh}"
: "${CB_WORK:?run bench/consumers/run.sh through ci/bench.sh}"
: "${CB_FAILED:?}" "${CB_DIR:?}" "${CB_TSV:?}" "${CB_REPS:?}" "${REPO_ROOT:?}" "${BENCH_SONAME:?}"
CB_PERTURB=${CB_PERTURB:-0}
# 1 once `prove` has passed in this workload. Not read from the
# environment, so a parent cannot set it for the workload.
CB_PROVED=0
CB_CACHE=$CB_WORK/cache
mkdir -p "$CB_CACHE"

# on LIB CMD...: run CMD on Wolfi's libpng (LIB reference) or on
# cg-libpng (LIB port, through LD_LIBRARY_PATH, as a Wolfi binary meets it).
on() {
  case $1 in
    reference) shift; env -u LD_LIBRARY_PATH "$@" ;;
    port) shift; env LD_LIBRARY_PATH="$PORT_LIB" "$@" ;;
    *) die "on: unknown library '$1'" ;;
  esac
}

# sha256 FILE: FILE's sha256. sha256sum and cut run apart, each checked,
# since a pipeline's status is only its last command's; a here-document
# hands cut the line, so no third command can fail unseen.
sha256() {
  _s=$(sha256sum "$1") || return 1
  cut -d' ' -f1 << EOF
$_s
EOF
}

# fetch URL SHA256 [NAME]: download once into $CB_CACHE, refuse other
# bytes, and print the file's path. Take the path in an assignment of its
# own (`f=$(fetch ...)`), never inside another command's arguments: a
# shell stops at a failed substitution only in an assignment, and in
# `measure ... "$(fetch ...)"` the program would run on an empty argument
# (`measure` refuses it all the same, through the mark `die` leaves).
# Every command that can fail is checked by hand: dash stops a failed
# assignment inside the substitution before `die` leaves its mark, and
# busybox sh does not stop at a failed command there, so the path printed
# next would name no file, or the other bytes the cache held. The `rm` of
# a download that is not kept may fail and is let go. A failed hash of
# the cached file only fetches it again.
fetch() {
  f=${3:-}
  [ -n "$f" ] || f=$(basename "$1") || die "fetch $1: basename failed"
  f=$CB_CACHE/$f
  if ! { [ -f "$f" ] && got=$(sha256 "$f") && [ "$got" = "$2" ]; }; then
    curl -sSfL --retry 3 -o "$f.part" "$1" || die "fetch $1 failed"
    got=$(sha256 "$f.part") ||
      { rm -f "$f.part" || :; die "fetch $1: cannot hash the download"; }
    [ "$got" = "$2" ] || { rm -f "$f.part" || :; die "fetch $1: sha256 $got, want $2"; }
    mv "$f.part" "$f" || die "fetch $1: cannot move the download into $f"
  fi
  echo "$f" || die "fetch $1: cannot print the path"
}

# inits LIB CMD...: the paths the loader initialized $BENCH_SONAME from
# while CMD ran on LIB. dlopen counts too. A failed `mktemp -d` is checked
# by hand: `prove` calls this inside a command substitution, where busybox
# sh does not stop at a failed command, and with an empty $_d the loader
# would write its ld.<pid> files to /. The trace is read the same way:
# one command at a time, each checked, since a pipeline's status is only
# its last command's, and the directory is removed before a failure
# stops the function, since dash and bash would stop at the failure and
# leave it in TMPDIR. A failed `rm` stops it too: the directory, with
# the loader's trace, would stay in TMPDIR. A program that ran without
# leaving a trace reads as no path. The `.` keeps the newline that ends
# sort's output, which a substitution drops. Under a relative TMPDIR the
# path gets the working directory's in front: one that begins with a
# hyphen would reach `cat` and `rm` as options, and a relative
# LD_DEBUG_OUTPUT would follow a process of CMD's that changes its
# directory. The kernel resolves the rest of it as mktemp's did, a `..`
# after a symbolic link included, which a shell's `cd` would not. The `.`
# after `pwd` keeps a newline that ends the directory's name, as above.
inits() {
  _l=$1
  shift
  _d=$(mktemp -d) || die "inits: mktemp -d failed"
  case $_d in
    /*) ;;
    *)
      _a=$(pwd && echo .) || {
        rmdir "./$_d" || :
        die "inits: cannot find the working directory for its scratch directory $_d"
      }
      _a=${_a%.}
      _d=${_a%?}/$_d
      ;;
  esac
  on "$_l" env LD_DEBUG=libs LD_DEBUG_OUTPUT="$_d/ld" "$@" > /dev/null 2>&1 < /dev/null || true
  _rc=0
  _i=$(
    set -- "$_d"/ld.*
    [ -e "$1" ] || set -- /dev/null
    cat "$@" > "$_d/trace" &&
      sed -n "s/.*calling init: \(.*\/$BENCH_SONAME\)\$/\1/p" "$_d/trace" > "$_d/paths" &&
      sort -u "$_d/paths" && echo .
  ) || _rc=$?
  rm -rf "$_d" || die "inits: cannot remove its scratch directory $_d"
  [ "$_rc" = 0 ] || die "inits: reading the loader's trace failed"
  printf %s "${_i%.}"
}

# prove CMD...: the swap is shown, not assumed. On the port, CMD loads
# $BENCH_SONAME from $PORT_LIB only; on the reference, from anywhere else.
# Sets CB_PROVED, which `measure` and `report` need. A failed `inits` has
# said why; the `exit` stops the workload where `set -e` does not, as in
# a workload that calls `prove` in an if.
prove() {
  p=$(inits port "$@") || exit 1
  r=$(inits reference "$@") || exit 1
  [ -n "$p" ] && [ -z "$(echo "$p" | grep -v "^$PORT_LIB/")" ] ||
    die "prove: $1 did not load $BENCH_SONAME from $PORT_LIB only (got: ${p:-nothing})"
  case $r in
    "" | "$PORT_LIB"/*) die "prove: $1 did not load Wolfi's $BENCH_SONAME without LD_LIBRARY_PATH" ;;
  esac
  CB_PROVED=1
  echo "loaded: $1: reference $r, port $p"
}

# proved WHAT: stop unless `prove` has passed in this workload. Without
# it, a program that never loads the port (an RPATH, a static copy) would
# run the reference on both sides and read about 1.00x. Stop too when a
# function here has stopped with `die` before (above `die`): its output
# was what this case was given, and is not there.
proved() {
  [ "$CB_PROVED" = 1 ] || die "$1: the workload did not call prove, so nothing shows that the port was loaded"
  if [ -s "$CB_FAILED" ]; then
    die "$1: lib.sh stopped earlier in this workload, and the workload went on: $(head -n 1 "$CB_FAILED" 2> /dev/null || echo "(its message cannot be read)")"
  fi
}

# median: the median of the numbers on stdin, one per line. `sort` runs in
# a command of its own and a failed one is checked by hand: at the head of
# a pipeline its status would be lost, awk would print the median of the
# lines it got, and a caller takes the median in a command substitution,
# where busybox sh does not stop at a failed command. The `.` keeps the
# newline that ends sort's output, which a substitution drops, so awk
# reads what sort wrote.
median() {
  _m=$(sort -g && echo .) || die "median: sort failed"
  printf %s "${_m%.}" | awk '{ v[NR] = $1 }
    END { if (NR == 0) exit 1
      if (NR % 2) print v[(NR + 1) / 2]; else print (v[NR / 2] + v[NR / 2 + 1]) / 2 }'
}

# peakrss: the path of peakrss.c's program, built once into $CB_WORK.
peakrss() {
  _p=$CB_WORK/peakrss
  if [ ! -x "$_p" ] || [ "$CB_DIR/peakrss.c" -nt "$_p" ]; then
    cc -O2 -o "$_p.tmp" "$CB_DIR/peakrss.c" || die "peakrss: build failed"
    mv "$_p.tmp" "$_p" || die "peakrss: cannot move the build into $_p"
  fi
  echo "$_p"
}

# hwm PID: the largest peak RSS in KiB (VmHWM) among PID and the
# processes below it: a server's master and its workers. That is what
# peakrss reports for a command and its children, and it counts the
# library's shared pages once, where a sum would count them per process.
# Read it before the server stops. A server that is gone fails.
hwm() {
  _k=$(cat /proc/[0-9]*/stat 2> /dev/null | awk -v root="$1" '
    { s = $0; sub(/.*\) /, "", s); split(s, f, " "); up[$1] = f[2] }
    END {
      want[root] = 1
      do { more = 0; for (p in up) if (!(p in want) && (up[p] in want)) { want[p] = 1; more = 1 } } while (more)
      for (p in want) print p
    }' | while read -r _q; do
    sed -n 's/^VmHWM:[[:space:]]*\([0-9]*\) kB$/\1/p' "/proc/$_q/status" 2> /dev/null || :
  done | awk '$1 > m { m = $1 } END { if (m > 0) print m }')
  [ -n "$_k" ] || die "hwm: no process $1"
  echo "$_k"
}

# kib_median: the median of the whole numbers on stdin, rounded to a
# whole number (an even count's middle pair can end in .5), and never in
# awk's exponent form. `sort` runs in a command of its own and a failed
# one is checked, as in `median`.
kib_median() {
  _m=$(sort -n && echo .) || die "kib_median: sort failed"
  printf %s "${_m%.}" | awk '{ v[NR] = $1 }
    END { if (NR == 0) exit 1
      m = (NR % 2) ? v[(NR + 1) / 2] : (v[NR / 2] + v[NR / 2 + 1]) / 2
      printf "%d\n", m + 0.5 }'
}

# now: the time in nanoseconds (GNU date; busybox's has no %N).
now() { date +%s%N; }

# summary FILE: a short description of an output for the table: its one
# line, or its line count and SHA-256 prefix. Each tool runs by itself,
# checked by hand, and the message names it: at the head of a pipeline a
# failed one would leave an empty count or hash and a status of 0, and an
# empty count would fail the test below as an error, which `if` takes for
# false. paste joins the lines into a new file beside FILE, which mktemp
# makes, so no file of anyone's is overwritten; cut reads it, so the two
# see the bytes they saw in a pipeline and no shell variable holds a long
# line; rm removes it, also when paste or cut failed. The hash is ASCII,
# so printf takes its first 12 characters. A caller takes the description
# in an assignment of its own (`measure`), where the status is looked at.
summary() {
  _n=$(wc -l < "$1") || die "summary: wc failed on $1"
  _n=${_n##* }
  case $_n in "" | *[!0-9]*) die "summary: wc gave no line count for $1" ;; esac
  if [ "$_n" -le 2 ]; then
    _j=$(mktemp "$1.joined.XXXXXX") || die "summary: mktemp failed on $1"
    paste -sd ' ' "$1" > "$_j" || { rm -f "$_j" || :; die "summary: paste failed on $1"; }
    cut -c1-40 "$_j" || { rm -f "$_j" || :; die "summary: cut failed on $1"; }
    rm -f "$_j" || die "summary: rm failed on $1"
  else
    _h=$(sha256sum "$1") || die "summary: sha256sum failed on $1"
    printf '%s lines, sha256 %.12s\n' "$_n" "$_h"
  fi
}

# same WORKLOAD CASE REF_OUT PORT_OUT: the outputs are identical, or the
# run fails with MISMATCH. CB_PERTURB=1 changes the port's first.
same() {
  [ "$CB_PERTURB" != 1 ] || echo "perturbed by --perturb" >> "$4"
  if ! cmp -s "$3" "$4"; then
    echo "--- $1 $2: reference output (first lines)" >&2
    head -n 5 "$3" >&2
    echo "--- $1 $2: port output (first lines)" >&2
    head -n 5 "$4" >&2
    die "MISMATCH $1 $2: the outputs differ on the reference and the port ($3, $4)"
  fi
}

# report WORKLOAD CASE UNIT REFERENCE PORT OUTPUT [REF_SAMPLES PORT_SAMPLES
#     [REF_RSS PORT_RSS]]:
# one result line, appended to $CB_TSV and printed. REFERENCE and PORT are
# medians; the optional files hold every repetition's sample, one per line,
# which the TSV keeps for scorecard.sh's interval, and every repetition's
# peak RSS in KiB, whose medians go to columns 10 and 11 ("-" without).
# The speed-up is the port's over the reference, >1 when the port is
# faster (time units are inverted). A workload that times its own runs
# (requests per second, say) passes its sample files too.
report() {
  proved "report $1 $2"
  sp=$(awk -v u="$3" -v a="$4" -v b="$5" 'BEGIN {
    if (a <= 0 || b <= 0) { print "-"; exit }
    r = (u ~ /^(s|ms|us|ns)$/) ? a / b : b / a
    printf (r >= 100 ? "%.0fx" : "%.2fx"), r }')
  # Columns 8 and 9: every repetition's sample, for scorecard.sh's interval.
  s8=$( [ -z "${7:-}" ] || paste -sd , "$7")
  s9=$( [ -z "${8:-}" ] || paste -sd , "$8")
  # Columns 10 and 11: the median peak RSS in KiB on each library.
  m10=- m11=-
  [ -z "${9:-}" ] || m10=$(kib_median < "$9") || die "report $1 $2: no peak RSS on the reference"
  [ -z "${10:-}" ] || m11=$(kib_median < "${10}") || die "report $1 $2: no peak RSS on the port"
  # Column 7 is the output's description: a tab or newline in it would
  # shift every column after it, so each becomes a space.
  o7=$(printf '%s' "$6" | tr '\t\n\r' '   ')
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$1" "$2" "$3" "$4" "$5" "$sp" "$o7" "$s8" "$s9" "$m10" "$m11" >> "$CB_TSV"
  printf '%-10s %-24s %-6s %10s %10s %8s  %s\n' "$1" "$2" "$3" "$4" "$5" "$sp" "$6"
}

# measure WORKLOAD CASE CMD...: CMD's stdout and exit status on each
# library, compared (`same`); then CB_REPS timed runs per library,
# alternating which goes first, each of which must give that output again;
# then `report` with the median wall times in seconds and the timed runs'
# peak RSS (peakrss.c, whose fork and exec both libraries pay alike).
# CMD's stdout goes to a regular file (some programs treat /dev/null as
# "quiet").
measure() {
  proved "measure $1 $2"
  w=$1 c=$2
  shift 2
  d=$CB_WORK/out/$w
  mkdir -p "$d"
  for l in reference port; do
    rc=0
    on "$l" "$@" > "$d/$c.$l" 2> "$d/$c.$l.err" < /dev/null || rc=$?
    echo "exit $rc" >> "$d/$c.$l"
  done
  same "$w" "$c" "$d/$c.reference" "$d/$c.port"
  : > "$d/$c.times.reference"
  : > "$d/$c.times.port"
  : > "$d/$c.rss.reference"
  : > "$d/$c.rss.port"
  pk=$(peakrss) || die "measure $w $c: no peakrss program"
  i=0
  while [ "$i" -lt "$CB_REPS" ]; do
    i=$((i + 1))
    order="reference port"
    [ $((i % 2)) = 1 ] || order="port reference"
    for l in $order; do
      rc=0
      rm -f "$d/$c.rss"
      t0=$(now)
      on "$l" "$pk" "$d/$c.rss" "$@" > "$d/$c.timed" 2> /dev/null < /dev/null || rc=$?
      t1=$(now)
      # peakrss writes the file only after CMD ran and was waited for.
      [ -f "$d/$c.rss" ] && [ -s "$d/$c.rss" ] ||
        die "measure $w $c: timed run $i on $l left no peak RSS (peakrss failed)"
      cat "$d/$c.rss" >> "$d/$c.rss.$l"
      echo "exit $rc" >> "$d/$c.timed"
      cmp -s "$d/$c.timed" "$d/$c.reference" ||
        die "MISMATCH $w $c: timed run $i on $l gave another output"
      awk -v a="$t0" -v b="$t1" 'BEGIN { printf "%.4f\n", (b - a) / 1e9 }' >> "$d/$c.times.$l"
    done
  done
  # Each median, and the description of the output, in an assignment of
  # its own, checked by hand, so a failed `median` or `summary` stops the
  # workload here. In `report`'s arguments no shell looks at a
  # substitution's status, and no shell stops at a failed assignment where
  # the workload calls `measure` in a list or a condition, nor busybox sh
  # where it calls it in a command substitution: a result line would be
  # written without the figure or the description.
  mref=$(median < "$d/$c.times.reference") || die "measure $w $c: no median of the reference's times"
  mport=$(median < "$d/$c.times.port") || die "measure $w $c: no median of the port's times"
  desc=$(summary "$d/$c.reference") || die "measure $w $c: no summary of the output"
  report "$w" "$c" s "$mref" "$mport" "$desc" \
    "$d/$c.times.reference" "$d/$c.times.port" "$d/$c.rss.reference" "$d/$c.rss.port"
}
