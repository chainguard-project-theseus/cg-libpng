#!/bin/sh
# bench/consumers/pngfix.sh: Wolfi's pngfix (libpng-utils),
# `pngfix --out=OUT IN`, which reads the file through libpng and writes it
# again, on imagemagick.sh's Adam7-interlaced 2048x2048 input
# (imagemagick/inputs.sh). The case prints the SHA-256 of the file
# written. The other three inputs are left out: libpng had 0.6% to 1.5%
# of pngfix's samples on them (zlib and pngfix take the rest), the 1%
# that docs/release-readiness.md (step 3) says cannot show a regression.
# Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

pngfix=/usr/bin/pngfix
readelf -d "$pngfix" | grep -q "NEEDED.*$BENCH_SONAME" ||
  die "pngfix: $pngfix is not linked against $BENCH_SONAME"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

prove "$pngfix" "$in/adam7.png"

# The timed run rewrites the input twice, so that a run takes about a
# second (README.md, "Size"), and then prints the SHA-256 of the last
# file. The output is removed before each run, so a run that wrote
# nothing cannot hash an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so the
# case first runs once on Wolfi's libpng and stops the workload if that
# fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='n=$1 pngfix=$2 in=$3 out=$4; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; "$pngfix" --out="$out" "$in" || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/pngfix
mkdir -p "$out"
on reference sh -c "$loop" sh 1 "$pngfix" "$in/adam7.png" "$out/adam7.png" \
  > /dev/null 2>&1 || die "pngfix adam7: pngfix failed on Wolfi's libpng"
measure pngfix adam7 sh -c "$loop" sh 2 "$pngfix" "$in/adam7.png" "$out/adam7.png"
