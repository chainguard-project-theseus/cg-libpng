#!/bin/sh
# bench/consumers/noise.sh TSV...: the noise band that a null run measures.
#
# A null run (`run.sh --null`, `make bench-vm ... ARGS=--null`) times
# Wolfi's library against a copy of itself, so every case's ratio should be
# 1.00x and what it reads instead is the run's noise. This script reads each
# case's 95% interval from scorecard.sh (run with --band 0) and prints, per
# architecture and over all of them, the largest distance of any interval
# end from 1.00x: the smallest band (scorecard.sh --band) at which every
# case of the null run reads "within noise".
#
#   sh bench/consumers/noise.sh \
#     target/vm-out/<run>/arm64/consumers/consumers-aarch64.tsv \
#     target/vm-out/<run>/amd64/consumers/consumers-x86_64.tsv
set -eu

unset CDPATH
here=$(cd "$(dirname "$0")" && pwd)

# --selftest: a planted null run with constant samples, whose intervals are
# exact: one case at 1.00x and one whose port took 25% longer (0.80x), so
# the band must read 20%. It fails if scorecard.sh's table stops giving
# noise.sh the intervals it reads. (scorecard.sh rounds an interval
# outwards to two decimals, so a band is never narrower than measured.)
if [ "${1:-}" = --selftest ]; then
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  printf 'demo\tsame\ts\t1.0\t1.0\t1.00x\tok\t1.0,1.0,1.0\t1.0,1.0,1.0\t1000\t1000\n' > "$tmp/consumers-aarch64.tsv"
  printf 'demo\tslow\ts\t1.0\t1.25\t0.80x\tok\t1.0,1.0,1.0\t1.25,1.25,1.25\t1000\t1000\n' >> "$tmp/consumers-aarch64.tsv"
  out=$(sh "$0" "$tmp/consumers-aarch64.tsv") || { echo "$out"; echo "noise.sh selftest: a planted null run failed" >&2; exit 1; }
  printf '%s\n' "$out" | grep -qx 'band: 20%' || { echo "$out"; echo "noise.sh selftest: want band: 20%" >&2; exit 1; }
  printf '%s\n' "$out" | grep -q '^aarch64: 2 cases; widest interval end 20% from 1.00x (demo / slow)' ||
    { echo "$out"; echo "noise.sh selftest: want 2 aarch64 cases, the widest demo / slow at 20%" >&2; exit 1; }
  echo "noise.sh selftest: ok"
  exit 0
fi
[ $# -gt 0 ] || { echo "usage: noise.sh TSV... | --selftest" >&2; exit 2; }
for f in "$@"; do [ -s "$f" ] || { echo "noise.sh: no results in $f" >&2; exit 2; }; done

# The architectures the files hold, from their names (consumers-<arch>.tsv).
arches=$(for f in "$@"; do basename "$f" .tsv | sed 's/^consumers-//'; done | sort -u | tr '\n' ' ')

# scorecard.sh exits non-zero when a case blocks, which a noisy null case
# may; its table is still complete.
card=$(sh "$here/scorecard.sh" --band 0 --arches "${arches% }" "$@" || true)

printf '%s\n' "$card" | awk '
  /^## / { arch = $2; next }
  # | workload | case | ratio | LO to HI | verdict | target | exception |
  /^\| / && $0 ~ /x to [0-9.]+x/ {
    n = split($0, c, "|")
    split(c[5], iv, " to "); lo = iv[1]; hi = iv[2]
    gsub(/[ x]/, "", lo); gsub(/[ x]/, "", hi)
    r = c[4]; gsub(/[ x]/, "", r)
    d = (hi - 1 > 1 - lo) ? hi - 1 : 1 - lo
    m = (r - 1 > 0) ? r - 1 : 1 - r
    cases[arch]++
    if (d > dmax[arch]) { dmax[arch] = d; dcase[arch] = c[2] "/" c[3] }
    if (m > mmax[arch]) mmax[arch] = m
    if (d > all) all = d
  }
  END {
    if (all == "") { print "noise.sh: no case with an interval in the scorecard" > "/dev/stderr"; exit 2 }
    for (a in cases) {
      w = dcase[a]; gsub(/ +/, " ", w); gsub(/^ | $/, "", w)
      printf "%s: %d cases; widest interval end %.0f%% from 1.00x (%s); largest median %.0f%% from 1.00x\n", \
        a, cases[a], dmax[a] * 100, w, mmax[a] * 100
    }
    printf "band: %.0f%%\n", all * 100
  }'
