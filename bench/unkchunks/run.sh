#!/bin/sh
# bench/unkchunks/run.sh [--pairs N] [--reps R] | --selftest
# png_read_info with unknown chunks kept and the chunk limit lifted, the port against Wolfi's libpng on the same bytes. gen.c writes them: 1x1 gray images with 64 chunks of 256 KiB (many_large), 2000 of 100 B (few_small) and one of 16 MiB (one_huge). N alternating pairs of runs (default 8), each the best of R rounds of 20 reads (default 15), give each library's median, the speed ratio (Wolfi's time over the port's, as docs/release-readiness.md section 4 defines it) and the range of the per-pair ratios. A case whose stored unknown chunks hash differently on the two libraries fails with MISMATCH.
# `make bench NAME=unkchunks` and `make bench-vm PROJECT=<gcp-project> NAME=unkchunks` run it through ci/bench.sh, which builds the port and sets PORT_LIB, BENCH_SONAME, REPO_ROOT and BENCH_OUT. Results: $BENCH_OUT/unkchunks-<arch>.tsv (case, port us, Wolfi us, speed ratio, per-pair range, hash) and the printed table. cg.sh counts the same reads under callgrind.
#   --selftest  checks the summary and the mismatch check on planted run output; needs no build or library
set -eu

here=$(cd "$(dirname "$0")" && pwd)

# summarize FILE: one line per case of the `lib|case|us|hash` lines in FILE (the runs alternate port, ref, so the nth port line and the nth ref line of a case are a pair): each library's median, the speed ratio and the range of the per-pair ratios; exits 1 after printing MISMATCH for a case whose hashes differ.
summarize() {
  awk -F'|' '
    function median(s,   n, a, i, j, t) {
      n = split(s, a, " ")
      for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }
      return n % 2 ? a[(n + 1) / 2] : (a[n / 2] + a[n / 2 + 1]) / 2
    }
    {
      c = $2; if (!(c in seen)) { seen[c] = 1; order[++n] = c }
      if ($1 == "port") { np[c]++; pu[c, np[c]] = $3 } else { nr[c]++; ru[c, nr[c]] = $3 }
      us[$1, c] = us[$1, c] " " $3
      if (h[c] == "") h[c] = $4; else if (h[c] != $4) bad[c] = 1
    }
    END {
      status = 0
      for (k = 1; k <= n; k++) {
        c = order[k]
        if (c in bad) { printf "MISMATCH\t%s\n", c; status = 1; continue }
        lo = 1e9; hi = 0
        for (i = 1; i <= np[c]; i++) { q = ru[c, i] / pu[c, i]; if (q < lo) lo = q; if (q > hi) hi = q }
        p = median(us["port", c]); r = median(us["ref", c])
        printf "%s\t%.1f\t%.1f\t%.3f\t%.3f-%.3f\t%s\n", c, p, r, r / p, lo, hi, h[c]
      }
      exit status
    }' "$1"
}

if [ "${1:-}" = --selftest ]; then
  t=$(mktemp -d)
  trap 'rm -rf "$t"' EXIT
  printf '%s\n' 'port|a|10|h1' 'ref|a|20|h1' 'port|a|40|h1' 'ref|a|60|h1' 'port|a|20|h1' 'ref|a|30|h1' \
    'port|b|5|h2' 'ref|b|4|h2' > "$t/ok"
  got=$(summarize "$t/ok") || { echo "FAIL selftest: a run with equal hashes failed"; exit 1; }
  want=$(printf 'a\t20.0\t30.0\t1.500\t1.500-2.000\th1\nb\t5.0\t4.0\t0.800\t0.800-0.800\th2')
  [ "$got" = "$want" ] || { echo "FAIL selftest: summary"; printf '%s\n' "$got"; exit 1; }
  printf '%s\n' 'port|a|10|h1' 'ref|a|10|h2' > "$t/bad"
  if out=$(summarize "$t/bad"); then echo "FAIL selftest: differing hashes passed"; exit 1; fi
  case $out in *MISMATCH*) ;; *) echo "FAIL selftest: no MISMATCH line"; exit 1 ;; esac
  echo "PASS bench/unkchunks selftest: medians, the speed ratio and its per-pair range, and MISMATCH on differing hashes"
  exit 0
fi

pairs=8 reps=15
while [ $# -gt 0 ]; do
  case $1 in
    --pairs) pairs=$2; shift 2 ;;
    --reps) reps=$2; shift 2 ;;
    *) echo "bench/unkchunks/run.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done
: "${PORT_LIB:?run through ci/bench.sh}" "${BENCH_SONAME:?}" "${BENCH_OUT:?}" "${REPO_ROOT:?}"
ref_lib=/usr/lib/$BENCH_SONAME
[ -f "$ref_lib" ] || { echo "SKIP bench/unkchunks: $ref_lib not installed (libpng)"; exit 0; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cc -O2 -o "$work/gen" "$here/gen.c"
"$work/gen" "$work"
cc -O2 -o "$work/speed-port" "$here/speed.c" -I "$REPO_ROOT/include" -L "$PORT_LIB" -Wl,-rpath,"$PORT_LIB" -Wl,--no-as-needed -l:"$BENCH_SONAME"
cc -O2 -o "$work/speed-ref" "$here/speed.c" -I "$REPO_ROOT/include" "$ref_lib"
# The port's build must load the port: a missed rpath falls back to Wolfi's.
if ! LD_TRACE_LOADED_OBJECTS=1 "$work/speed-port" | grep -q "=> $PORT_LIB/"; then
  echo "FAIL bench/unkchunks: the port's build does not load $PORT_LIB/$BENCH_SONAME"; exit 1
fi
for c in many_large few_small one_huge; do
  p=0
  while [ "$p" -lt "$pairs" ]; do
    p=$((p + 1))
    for w in port ref; do
      line=$("$work/speed-$w" "$work/$c.png" "$reps")
      echo "$w|$c|$(printf '%s\n' "$line" | sed 's/ us hash .*//')|$(printf '%s\n' "$line" | sed 's/.* hash //')"
    done
  done
done > "$work/runs"
mkdir -p "$BENCH_OUT"
out="$BENCH_OUT/unkchunks-$(uname -m).tsv"
status=0
summarize "$work/runs" > "$out" || status=1
printf 'case\tport us\tWolfi us\tspeed ratio\tper-pair range\thash\n'
cat "$out"
[ "$status" = 0 ] || echo "FAIL bench/unkchunks: a case's stored unknown chunks differ between the libraries (MISMATCH above)"
exit "$status"
