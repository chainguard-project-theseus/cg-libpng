#!/bin/sh
# bench/consumers/scorecard.sh [--pass R] [--floor R] [--target R] [--band PCT]
#     [--arches "A B"] [--exceptions FILE] TSV... | --selftest
# The consumer benchmark scorecard (README.md, "Consumer benchmark
# scorecard"): every case of the consumer results gets a verdict against
# a tiered bar. The ratio is the port's speed over the reference
# library's, as the program uses it (>1 is faster).
#
#   pass       ratio >= --pass (0.95)
#   exception  --floor <= ratio < --pass, and FILE lists the case with an
#              issue (exceptions.txt beside this script)
#   block      ratio < --floor (0.90), or below --pass with no exception
#
# The target is --target (1.00x, at least the reference's speed), to be
# met with a margin over the run's noise. Each row gives a 95% interval on
# the ratio: a percentile bootstrap that resamples each library's
# per-repetition samples (TSV columns 8 and 9), with a fixed seed, so the
# same results always give the same interval. Against the target, with
# --band (5, in percent: the noise of the bench VMs that #823 measured
# with a null run, docs/research/bench-noise/):
#
#   met           the whole interval is above the target by more than the band
#   within noise  the whole interval is within the band of the target
#   below         the whole interval is below the target by more than the band
#   unclear       none of these: the run cannot tell
#
# A row with no samples (an older TSV) gets no interval, and its target
# is met or below by the median ratio alone. A case short of the target
# is work to do, but does not hold the release: the tiers above use the
# median ratio.
#
# Each TSV is one run.sh result, consumers-<arch>.tsv. Every architecture
# in --arches (aarch64 x86_64) needs one. It prints a Markdown scorecard
# and exits 0 when the release is ready (no block, no missing
# architecture), 1 when it is not, 2 on bad usage.
#
# exceptions.txt, one line per exception (# starts a comment):
#   WORKLOAD CASE ARCH|* #ISSUE REASON...
set -eu

die() { echo "scorecard: $*" >&2; exit 2; }
# No CDPATH of the caller's: with one, cd writes the directory it found to
# stdout, and the substitution below would hold that line too.
unset CDPATH
here=$(cd "$(dirname "$0")" && pwd)

# ------------------------------------------------------------- selftest
selftest() {
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  row() { printf 'w\t%s\t%s\t%s\t%s\t-\tout\n' "$@"; }
  {
    row fast s 1.0 0.5        # 2.00x: pass, meets the target
    row edge s 0.95 1.0       # 0.95x: pass, at the bar, below the target
    row waived 'req/s' 100 92 # 0.92x: exception below
    row near s 0.4051 0.4505  # 0.899x: shown as 0.89x, not 0.90x
    row slow s 1.0 4.0        # 0.25x: block
  } > "$tmp/consumers-x86_64.tsv"
  sed -e 's/\tslow\ts\t1.0\t4.0/\tslow\ts\t1.0\t1.0/' -e '/\tnear\t/d' "$tmp/consumers-x86_64.tsv" \
    > "$tmp/consumers-aarch64.tsv"
  printf 'w waived * #1 known\nw fast * #2 stale\nw gone x86_64 #3 old\n' > "$tmp/exc"
  # Rows with samples (columns 8 and 9), for the interval and the target
  # verdicts: seconds, so the ratio is the reference's median over the port's.
  srow() { printf 'w\t%s\ts\t%s\t%s\t-\tout\t%s\t%s\n' "$@"; }
  {
    srow quick 1.0 0.8 1.0,1.01,0.99,1.0,1.02 0.8,0.81,0.79,0.8,0.82       # 1.25x: met
    srow even 1.0 1.0 1.0,1.005,0.995,1.0,1.0 1.0,1.004,0.996,1.0,1.001    # 1.00x: within noise
    srow slower 1.0 1.2 1.0,1.01,0.99,1.0,1.02 1.2,1.21,1.19,1.2,1.22      # 0.83x: below
    srow noisy 1.0 0.95 1.0,1.3,0.8,1.1,0.9 0.95,1.25,0.8,1.05,0.9         # 1.05x: unclear
    srow edgy 1.013 1.0 1.013,1.013,1.013 1.0,1.0,1.0                      # 1.013x every draw: 1.01x to 1.02x
    srow exact 1.01 1.0 1.01,1.01,1.01 1.0,1.0,1.0                         # 1.01x every draw: 1.01x to 1.01x
  } > "$tmp/consumers-s390x.tsv"

  # expect WANT_RC TEXT ARG...: scorecard ARG... exits WANT_RC and prints
  # TEXT, a fixed string.
  expect() {
    want=$1 text=$2
    shift 2
    rc=0
    sh "$0" --exceptions "$tmp/exc" "$@" > "$tmp/log" 2>&1 || rc=$?
    if [ "$rc" != "$want" ] || ! grep -qF -- "$text" "$tmp/log"; then
      cat "$tmp/log"
      echo "scorecard selftest: '$*' exited $rc, want $want with '$text'" >&2
      exit 1
    fi
    echo "ok: '$*' exits $want with '$text'"
  }
  x=$tmp/consumers-x86_64.tsv a=$tmp/consumers-aarch64.tsv
  expect 1 '| w | slow | 0.25x | - | block |' "$x" "$a"
  expect 1 'NOT READY' "$x" "$a"
  expect 0 '| w | waived | 0.92x | - | exception | below | #1 known |' --arches aarch64 "$a"
  expect 0 '| w | edge | 0.95x | - | pass | below |' --arches aarch64 "$a"
  expect 0 '| w | fast | 2.00x | - | pass | met |' --arches aarch64 "$a"
  expect 0 'aarch64: 3 pass, 1 exception, 0 block; against the 1.00x target: 2 met, 0 within noise, 2 below, 0 unclear' --arches aarch64 "$a"
  expect 1 '| w | near | 0.89x | - | block | below |' --arches x86_64 "$x"
  expect 0 'stale exception: w fast *' --arches aarch64 "$a"
  expect 0 'unused exception: w gone x86_64' --arches aarch64 "$a"
  expect 0 '**READY**' --arches aarch64 "$a"
  expect 1 'missing architecture: x86_64' "$a"
  expect 1 '| w | waived | 0.92x | - | block | below |' --pass 0.95 --floor 0.93 --arches aarch64 "$a"
  expect 0 '| w | edge | 0.95x | - | pass | met |' --target 0.95 --arches aarch64 "$a"
  # Peak memory: rows with columns 10 and 11, in KiB, shown in MiB with
  # the port's ratio rounded up; a row without them (an older TSV) shows
  # dashes. Memory has no bar, so it changes no verdict.
  mrow() { printf 'w\t%s\ts\t1.0\t1.0\t-\tout\t\t\t%s\t%s\n' "$@"; }
  {
    mrow lean 102400 92160   # 0.90x
    mrow more 102400 128103  # 1.2510x: shown as 1.26x
    printf 'w\told\ts\t1.0\t1.0\t-\tout\n'
  } > "$tmp/consumers-riscv64.tsv"
  m=$tmp/consumers-riscv64.tsv
  expect 0 '### riscv64 peak memory' --arches riscv64 "$m"
  expect 0 '| w | lean | 100.0 | 90.0 | 0.90x |' --arches riscv64 "$m"
  expect 0 '| w | more | 100.0 | 125.1 | 1.26x |' --arches riscv64 "$m"
  expect 0 '| w | old | - | - | - |' --arches riscv64 "$m"
  expect 0 '**READY**' --arches riscv64 "$m"
  s=$tmp/consumers-s390x.tsv
  expect 1 '| w | quick | 1.25x | ' --arches s390x "$s"
  for v in 'quick .* pass | met' 'even .* pass | within noise' 'slower .* block | below' 'noisy .* pass | unclear'; do
    sh "$0" --exceptions /dev/null --arches s390x "$s" | grep -q "| w | $v |" ||
      { sh "$0" --exceptions /dev/null --arches s390x "$s"; echo "scorecard selftest: no row '$v'" >&2; exit 1; }
    echo "ok: a row matches '$v'"
  done
  # An upper bound between hundredths is rounded up, never truncated.
  expect 1 '| w | edgy | 1.01x | 1.01x to 1.02x |' --arches s390x "$s"
  expect 1 '| w | exact | 1.01x | 1.01x to 1.01x |' --arches s390x "$s"
  # The interval itself, and the same output on every run (the
  # bootstrap's seed is fixed).
  expect 1 '| w | slower | 0.83x | 0.81x to 0.85x | block | below |' --arches s390x "$s"
  sh "$0" --exceptions /dev/null --arches s390x "$s" > "$tmp/once" || true
  sh "$0" --exceptions /dev/null --arches s390x "$s" > "$tmp/twice" || true
  cmp -s "$tmp/once" "$tmp/twice" || { diff "$tmp/once" "$tmp/twice"; echo "scorecard selftest: two runs differ" >&2; exit 1; }
  echo "ok: two runs over the same samples print the same scorecard"
  expect 2 'wants a percentage' --band x "$a"
  expect 2 'not a consumers-<arch>.tsv' "$tmp/exc"
  printf 'w waived * 1 no hash\n' > "$tmp/exc"
  expect 2 'ARCH|* #ISSUE REASON' --arches aarch64 "$a"
  # Started by a relative path with CDPATH in the caller's environment, a
  # copy of this script reads the exceptions.txt beside it. The run enters
  # $tmp/tree with cd -P: under a TMPDIR through a symbolic link and then
  # `..`, a cd without it would read the path by its text and miss the
  # directory.
  mkdir -p "$tmp/tree/bench"
  cp "$0" "$tmp/tree/bench/scorecard.sh"
  cp "$a" "$tmp/tree/"
  printf 'w waived * #1 known\n' > "$tmp/tree/bench/exceptions.txt"
  rc=0
  (cd -P "$tmp/tree" && CDPATH=. && export CDPATH &&
    sh bench/scorecard.sh --arches aarch64 consumers-aarch64.tsv) > "$tmp/log" 2>&1 || rc=$?
  if [ "$rc" != 0 ] || ! grep -qF '| w | waived | 0.92x | - | exception | below | #1 known |' "$tmp/log"; then
    cat "$tmp/log"
    echo "scorecard selftest: 'sh bench/scorecard.sh' with CDPATH=. exited $rc, want 0 with the exception of the exceptions.txt beside the script" >&2
    exit 1
  fi
  echo "ok: started by a relative path with CDPATH set, it reads the exceptions.txt beside it"
  echo "scorecard selftest: ok"
}

# -------------------------------------------------------------- options
pass=0.95 floor=0.90 target=1.00 band=5 arches="aarch64 x86_64" exceptions=$here/exceptions.txt
while [ $# -gt 0 ]; do
  case $1 in
    --selftest) selftest; exit 0 ;;
    --pass) pass=${2:?--pass wants a ratio}; shift ;;
    --floor) floor=${2:?--floor wants a ratio}; shift ;;
    --target) target=${2:?--target wants a ratio}; shift ;;
    --band) band=${2:?--band wants a percentage}; shift ;;
    --arches) arches=${2:?--arches wants a list}; shift ;;
    --exceptions) exceptions=${2:?--exceptions wants a file}; shift ;;
    -h | --help) sed -n '2,/^set -eu/p' "$0" | sed '$d; s/^# \{0,1\}//'; exit 0 ;;
    -*) die "unknown option '$1' (--help lists them)" ;;
    *) break ;;
  esac
  shift
done
[ $# -gt 0 ] || die "no results given (consumers-<arch>.tsv ...)"
awk -v p="$pass" -v f="$floor" 'BEGIN { exit !(f > 0 && p >= f) }' ||
  die "--floor ($floor) must be above 0 and at most --pass ($pass)"
awk -v b="$band" 'BEGIN { exit !(b ~ /^[0-9.]+$/ && b + 0 < 100) }' ||
  die "--band wants a percentage from 0 to 100, not '$band'"
[ -f "$exceptions" ] || exceptions=/dev/null

# Each TSV's architecture comes from its name.
for f in "$@"; do
  case $(basename "$f") in
    consumers-*.tsv) [ -f "$f" ] || die "$f: no such file" ;;
    *) die "$f: not a consumers-<arch>.tsv" ;;
  esac
done

awk -F '\t' -v pass="$pass" -v floor="$floor" -v target="$target" -v band="$band" -v arches="$arches" -v exf="$exceptions" '
  function ratio(unit, a, b) {
    if (a <= 0 || b <= 0) return -1
    return (unit ~ /^(s|ms|us|ns)$/) ? a / b : b / a
  }
  # The bootstrap draws from a Park-Miller generator, not rand(): its
  # products stay below 2^53, so every awk computes the same draws.
  function draw(n) { seed = (seed * 16807) % 2147483647; return 1 + int(seed / 2147483647 * n) }
  function shellsort(v, n,   g, i, j, t) {
    for (g = int(n / 2); g > 0; g = int(g / 2))
      for (i = g + 1; i <= n; i++) {
        t = v[i]
        for (j = i; j > g && v[j - g] > t; j -= g) v[j] = v[j - g]
        v[j] = t
      }
  }
  # ceil2(x): x rounded up to two places (int() in awk truncates toward zero).
  # The 1e-9 keeps a whole hundredth, such as 1.01, from rounding up on
  # float error (1.01 * 100 is a little over 101).
  function ceil2(x,   c) { c = int(x * 100); return ((x * 100 - c > 1e-9) ? c + 1 : c) / 100 }
  function med(v, n) { shellsort(v, n); return (n % 2) ? v[(n + 1) / 2] : (v[n / 2] + v[n / 2 + 1]) / 2 }
  # ci(UNIT, REF, PORT): sets lo and hi, the 95% percentile bootstrap
  # interval on the ratio of medians from the comma-separated samples;
  # returns 0 when either side has fewer than two samples.
  function ci(unit, sa, sb,   na, nb, A, B, x, y, k, i, R, nr) {
    na = split(sa, A, ","); nb = split(sb, B, ",")
    if (na < 2 || nb < 2) return 0
    seed = 12345; nr = 0
    for (k = 1; k <= 2000; k++) {
      for (i = 1; i <= na; i++) x[i] = A[draw(na)] + 0
      for (i = 1; i <= nb; i++) y[i] = B[draw(nb)] + 0
      R[++nr] = ratio(unit, med(x, na), med(y, nb))
    }
    shellsort(R, nr)
    lo = R[int(0.025 * nr) + 1]; hi = R[int(0.975 * nr)]
    return 1
  }
  BEGIN {
    while ((getline line < exf) > 0) {
      sub(/#[^0-9].*$|^#.*$/, "", line)
      if (line ~ /^[ \t]*$/) continue
      n = split(line, w, /[ \t]+/)
      if (w[1] == "") { for (i = 1; i < n; i++) w[i] = w[i + 1]; n-- }
      if (n < 5 || w[4] !~ /^#[0-9]+$/) {
        print "scorecard: " exf ": \"" line "\" wants WORKLOAD CASE ARCH|* #ISSUE REASON" > "/dev/stderr"
        bad = 1; exit 2
      }
      reason = w[5]; for (i = 6; i <= n; i++) reason = reason " " w[i]
      k = w[1] SUBSEP w[2] SUBSEP w[3]
      exc[k] = w[4] " " reason; exkey[k] = w[1] " " w[2] " " w[3]
    }
    na = split(arches, want, " ")
  }
  FNR == 1 {
    a = FILENAME; sub(/.*consumers-/, "", a); sub(/\.tsv$/, "", a)
    seen[a] = 1; order[++nf] = a
  }
  {
    r = ratio($3, $4 + 0, $5 + 0)
    k = $1 SUBSEP $2
    e = (($1 SUBSEP $2 SUBSEP a) in exc) ? $1 SUBSEP $2 SUBSEP a : \
        (($1 SUBSEP $2 SUBSEP "*") in exc) ? $1 SUBSEP $2 SUBSEP "*" : ""
    if (r < 0) v = "block"
    else if (r >= pass) v = "pass"
    else if (r >= floor && e != "") v = "exception"
    else v = "block"
    if (e != "") { used[e] = 1; if (v == "pass") stale[e] = 1 }
    cnt[a, v]++
    up = target * (1 + band / 100); down = target * (1 - band / 100)
    if (r >= 0 && ci($3, $8, $9)) {
      # Rounded outward, so the printed interval holds the one computed.
      iv = sprintf("%.2fx to %.2fx", int(lo * 100) / 100, ceil2(hi))
      t = (lo > up) ? "met" : (hi < down) ? "below" : (lo >= down && hi <= up) ? "within noise" : "unclear"
    } else {
      iv = "-"
      t = (r >= target) ? "met" : "below"
    }
    cnt[a, t]++
    rows[a] = rows[a] sprintf("| %s | %s | %.2fx | %s | %s | %s | %s |\n", $1, $2, int(r * 100) / 100, iv, v, t,
      (v == "exception") ? exc[e] : (e != "" && v == "block") ? "exception below the floor: " exc[e] : "")
    # Peak memory (TSV columns 10 and 11, KiB): recorded, with no bar yet.
    if ($10 ~ /^[0-9]+$/ && $11 ~ /^[0-9]+$/ && $10 > 0 && $11 > 0)
      mrows[a] = mrows[a] sprintf("| %s | %s | %.1f | %.1f | %.2fx |\n", $1, $2, $10 / 1024, $11 / 1024, ceil2($11 / $10))
    else
      mrows[a] = mrows[a] sprintf("| %s | %s | - | - | - |\n", $1, $2)
    if (v == "block") blocked = 1
  }
  END {
    if (bad) exit 2
    printf "# Consumer benchmark scorecard\n\n%s against %s, timed inside real programs on their critical paths (bench/consumers).\n" \
      "The ratio is the speed of %s over the speed of %s (>1 is faster).\n\n" \
      "pass at %.2fx or better; exception from %.2fx with an issue; block below; target %.2fx, with a %s%% noise band\n\n", \
      "cg-libpng", "libpng", "cg-libpng", "libpng", pass, floor, target, band
    for (i = 1; i <= nf; i++) {
      a = order[i]
      printf "## %s\n\n| workload | case | ratio | 95%% interval | verdict | target | exception |\n|---|---|---:|---|---|---|---|\n%s\n", a, rows[a]
      printf "%s: %d pass, %d exception, %d block; against the %.2fx target: %d met, %d within noise, %d below, %d unclear\n\n", a, cnt[a, "pass"], cnt[a, "exception"], cnt[a, "block"], target, cnt[a, "met"], cnt[a, "within noise"], cnt[a, "below"], cnt[a, "unclear"]
      printf "### %s peak memory\n\n| workload | case | libpng MiB | cg-libpng MiB | ratio |\n|---|---|---:|---:|---:|\n%s\n", a, mrows[a]
      printf "The ratio is the median peak RSS of cg-libpng over that of libpng, rounded up (>1 uses more). It is recorded, with no bar.\n\n"
    }
    for (i = 1; i <= na; i++) if (!(want[i] in seen)) { print "missing architecture: " want[i]; blocked = 1 }
    for (k in exc) {
      if (!(k in used)) print "unused exception: " exkey[k] " (no such case in these results)"
      else if (k in stale) print "stale exception: " exkey[k] " (the case passes: remove it)"
    }
    print ""
    print blocked ? "**NOT READY**: a consumer benchmark blocks the release" : "**READY**: no consumer benchmark blocks the release"
    exit blocked ? 1 : 0
  }' "$@"
