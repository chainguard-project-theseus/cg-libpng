#!/bin/sh
# bench/rows/run.sh [--pairs N] [--reads R] | --selftest
# png_read_row and png_write_row against Wolfi's libpng, on #622's read cases
# (bench/rows/rr.c) and #775's write cases (bench/rows/rw.c, filter selection
# on every row): each program is built twice, against the port (PORT_LIB,
# through its rpath) and against Wolfi's libpng16.so.16, and each read case's
# image is written once by Wolfi's build, so both read the same bytes. N
# alternating pairs of runs (default 8), each the best of R reads or writes
# (default 20), give each library's median; where perf is installed, the
# cycles of 21 runs less 1, the median over the pairs, too. Any case whose
# decoded rows or written bytes hash differently on the two libraries fails
# the run with MISMATCH.
#
# `make bench NAME=rows` runs it through ci/bench.sh, which builds the port
# and sets PORT_LIB, BENCH_SONAME, REPO_ROOT and BENCH_OUT. Results:
# $BENCH_OUT/rows-<arch>.tsv (case, port us, reference us, ratio, cycles
# ratio or -, hash) and the printed table.
#
#   --selftest  checks the summary and the mismatch check on planted run
#               output; needs no build or library
set -eu

here=$(cd "$(dirname "$0")" && pwd)

# summarize FILE: one line per case of the `lib|case|us|hash|cycles`
# lines in FILE, each library's median; exits 1 after printing MISMATCH for
# a case whose hashes differ.
summarize() {
  awk -F'|' '
    function median(s,   n, a, i, j, t) {
      n = split(s, a, " ")
      for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }
      return n % 2 ? a[(n + 1) / 2] : (a[n / 2] + a[n / 2 + 1]) / 2
    }
    {
      c = $2; if (!(c in seen)) { seen[c] = 1; order[++n] = c }
      us[$1, c] = us[$1, c] " " $3
      if ($5 != "-") cy[$1, c] = cy[$1, c] " " $5
      if (h[c] == "") h[c] = $4; else if (h[c] != $4) bad[c] = 1
    }
    END {
      status = 0
      for (k = 1; k <= n; k++) {
        c = order[k]
        if (c in bad) { printf "MISMATCH\t%s\n", c; status = 1; continue }
        p = median(us["port", c]); r = median(us["ref", c])
        cr = (cy["port", c] != "" && cy["ref", c] != "") ? sprintf("%.3f", median(cy["port", c]) / median(cy["ref", c])) : "-"
        printf "%s\t%.1f\t%.1f\t%.3f\t%s\t%s\n", c, p, r, p / r, cr, h[c]
      }
      exit status
    }' "$1"
}

if [ "${1:-}" = --selftest ]; then
  t=$(mktemp -d)
  trap 'rm -rf "$t"' EXIT
  printf '%s\n' 'port|a case|10|h1|100' 'ref|a case|20|h1|200' 'port|a case|30|h1|300' 'ref|a case|20|h1|200' \
    'port|b|5|h2|-' 'ref|b|4|h2|-' > "$t/ok"
  got=$(summarize "$t/ok") || { echo "FAIL selftest: a run with equal hashes failed"; exit 1; }
  want=$(printf 'a case\t20.0\t20.0\t1.000\t1.000\th1\nb\t5.0\t4.0\t1.250\t-\th2')
  [ "$got" = "$want" ] || { echo "FAIL selftest: summary"; printf '%s\n' "$got"; exit 1; }
  printf '%s\n' 'port|a|10|h1|-' 'ref|a|10|h2|-' > "$t/bad"
  if out=$(summarize "$t/bad"); then echo "FAIL selftest: differing hashes passed"; exit 1; fi
  case $out in *MISMATCH*) ;; *) echo "FAIL selftest: no MISMATCH line"; exit 1 ;; esac
  echo "PASS bench/rows selftest: medians, the cycles ratio, and MISMATCH on differing hashes"
  exit 0
fi

pairs=8 reads=20
while [ $# -gt 0 ]; do
  case $1 in
    --pairs) pairs=$2; shift 2 ;;
    --reads) reads=$2; shift 2 ;;
    *) echo "bench/rows/run.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
: "${PORT_LIB:?run through ci/bench.sh}" "${BENCH_SONAME:?}" "${BENCH_OUT:?}"
ref_lib=/usr/lib/$BENCH_SONAME
[ -f "$ref_lib" ] || { echo "SKIP bench/rows: $ref_lib not installed (libpng)"; exit 0; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for prog in rr rw; do
  cc -O2 -o "$work/$prog-port" "$here/$prog.c" -I "$REPO_ROOT/include" -L "$PORT_LIB" -Wl,-rpath,"$PORT_LIB" \
    -Wl,--no-as-needed -l:"$BENCH_SONAME"
  cc -O2 -o "$work/$prog-ref" "$here/$prog.c" -I "$REPO_ROOT/include" "$ref_lib"
  # The port's build must load the port: a missed rpath falls back to Wolfi's.
  if ! LD_TRACE_LOADED_OBJECTS=1 "$work/$prog-port" | grep -q "=> $PORT_LIB/"; then
    echo "FAIL bench/rows: the port's build of $prog.c does not load $PORT_LIB/$BENCH_SONAME"; exit 1
  fi
done
have_perf=0
command -v perf > /dev/null 2>&1 && perf stat -x, -e cycles true 2> /dev/null && have_perf=1
# bench_case PROG CASE [IMAGE]: N alternating pairs of runs of one case, as
# `lib|case|us|hash|cycles` lines. IMAGE is the file rr.c reads (written by
# Wolfi's build on the first run); rw.c takes none.
bench_case() {
  bp=$1 c=$2 img=${3:-}
  p=0
  while [ "$p" -lt "$pairs" ]; do
    p=$((p + 1))
    for w in port ref; do
      line=$("$work/$bp-$w" "$c" "$reads" ${img:+"$img"})
      us=$(printf '%s\n' "$line" | sed 's/.* \([0-9.]*\) us .*/\1/')
      hash=$(printf '%s\n' "$line" | sed 's/.*hash //')
      cyc=-
      if [ "$have_perf" = 1 ]; then
        c1=$(perf stat -x, -e cycles "$work/$bp-$w" "$c" 1 ${img:+"$img"} 2>&1 >/dev/null | grep cycles | cut -d, -f1)
        c21=$(perf stat -x, -e cycles "$work/$bp-$w" "$c" 21 ${img:+"$img"} 2>&1 >/dev/null | grep cycles | cut -d, -f1)
        cyc=$(( (c21 - c1) / 20 ))
      fi
      echo "$w|$c|$us|$hash|$cyc"
    done
  done
}
{
  k=0
  sed -n 's/^      { "\([^"]*\)", PNG_COLOR.*/\1/p' "$here/rr.c" | while IFS= read -r c; do
    [ -n "$c" ] || continue
    k=$((k + 1))
    img="$work/case$k.png"
    "$work/rr-ref" "$c" 1 "$img" > /dev/null
    bench_case rr "$c" "$img"
  done
  sed -n 's/^      { "\([^"]*\)", PNG_COLOR.*/\1/p' "$here/rw.c" | while IFS= read -r c; do
    [ -n "$c" ] || continue
    bench_case rw "$c"
  done
} > "$work/runs"
mkdir -p "$BENCH_OUT"
out="$BENCH_OUT/rows-$(uname -m).tsv"
status=0
summarize "$work/runs" > "$out" || status=1
printf 'case\tport us\tWolfi us\tratio\tcycles ratio\thash\n'
cat "$out"
[ "$status" = 0 ] || echo "FAIL bench/rows: a case's rows differ between the libraries (MISMATCH above)"
exit "$status"
