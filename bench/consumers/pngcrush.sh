#!/bin/sh
# bench/consumers/pngcrush.sh: Wolfi's pngcrush, `pngcrush -s -m 1` on
# imagemagick.sh's four 2048x2048 inputs (imagemagick/inputs.sh): 8-bit
# RGB, RGBA, 16-bit RGB and Adam7-interlaced RGB. libpng reads the image
# and writes it again. Each case prints the SHA-256 of the file written.
# Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

pngcrush=/usr/bin/pngcrush
readelf -d "$pngcrush" | grep -q "NEEDED.*$BENCH_SONAME" ||
  die "pngcrush: $pngcrush is not linked against $BENCH_SONAME"
echo "pngcrush: $("$pngcrush" -version 2>&1 | grep -m 1 pngcrush)"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)
for f in rgb rgba rgb16 adam7; do
  echo "pngcrush: $f.png $(wc -c < "$in/$f.png" | tr -d ' ') bytes," \
    "sha256 $(sha256sum < "$in/$f.png" | cut -c1-12)"
done

prove "$pngcrush" -q -s -m 1 "$in/adam7.png" /dev/null

# Each timed run crushes the input N times (3, 2 for rgb16), so that a
# run takes about a second (README.md, "Size"), and then prints the
# SHA-256 of what the last one wrote. The output is removed before each
# crush, so a run that wrote nothing cannot hash an earlier run's file.
# `measure` compares the two libraries' outputs, and a run that failed
# on both would agree, so each case first crushes once on Wolfi's libpng
# and stops the workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='i=0; while [ "$i" -lt "$1" ]; do rm -f "$4"; "$2" -q -s -m 1 "$3" "$4" || exit; i=$((i + 1)); done; sha256sum < "$4"'
out=$CB_WORK/out/pngcrush
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  n=3
  [ "$f" != rgb16 ] || n=2
  on reference sh -c "$loop" sh 1 "$pngcrush" "$in/$f.png" "$out/$f.png" \
    > /dev/null 2>&1 || die "pngcrush $f: pngcrush failed on Wolfi's libpng"
  measure pngcrush "$f" sh -c "$loop" sh "$n" "$pngcrush" "$in/$f.png" "$out/$f.png"
done
