#!/bin/sh
# bench/consumers/jp2a.sh: Wolfi's jp2a, `jp2a --width=160 IN`: libpng
# decoding a 2048x2048 PNG, which jp2a scales to 160 columns of ASCII
# art, on imagemagick.sh's four inputs (imagemagick/inputs.sh): 8-bit
# RGB, RGBA, 16-bit RGB and Adam7-interlaced RGB. Each case prints the
# SHA-256 of the art. Run by run.sh (README.md); lib.sh does the
# measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

jp2a=/usr/bin/jp2a
readelf -d "$jp2a" | grep -q "NEEDED.*$BENCH_SONAME" ||
  die "jp2a: $jp2a is not linked against $BENCH_SONAME"
echo "jp2a: $("$jp2a" --version 2>&1 | head -n 1)"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

prove "$jp2a" --width=16 "$in/rgb.png"

# Each timed run decodes the input 10 times, so that a run takes about a
# second (README.md, "Size"), and then prints the SHA-256 of the last
# decode's art. The output is removed before each decode, so a run that
# wrote nothing cannot hash an earlier run's file. `measure` compares
# the two libraries' outputs, and a run that failed on both would agree,
# so each case first decodes once on Wolfi's libpng and stops the
# workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='n=$1 jp2a=$2 in=$3 out=$4; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; "$jp2a" --width=160 "$in" > "$out" || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/jp2a
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$loop" sh 1 "$jp2a" "$in/$f.png" "$out/$f.txt" \
    > /dev/null 2>&1 || die "jp2a $f: jp2a failed on Wolfi's libpng"
  measure jp2a "$f" sh -c "$loop" sh 10 "$jp2a" "$in/$f.png" "$out/$f.txt"
done
