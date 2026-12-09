#!/bin/sh
# bench/consumers/imagemagick.sh: Wolfi's ImageMagick (imagemagick-7),
# `magick` reading a 2048x2048 PNG and writing it as PAM (case
# <input>-pam: libpng's reader) and as PNG (case <input>-png: the reader
# and the writer), for four inputs made from imagemagick/genimg.awk's
# pixels: 8-bit RGB, RGBA, 16-bit RGB and Adam7-interlaced RGB. Each
# case prints the SHA-256 of what magick wrote. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

magick=/usr/bin/magick
core=
for c in /usr/lib/libMagickCore-7.*.so.*.*; do
  [ ! -f "$c" ] || { core=$c; break; }
done
if [ -z "$core" ] || ! readelf -d "$core" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "imagemagick: ${core:-libMagickCore-7} is not linked against $BENCH_SONAME"
fi
echo "imagemagick: $("$magick" -version | head -n 1)"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)
for f in rgb rgba rgb16 adam7; do
  echo "imagemagick: $f.png $(wc -c < "$in/$f.png" | tr -d ' ') bytes," \
    "pixels $("$magick" identify -format '%[channels] %[bit-depth]-bit %#' "$in/$f.png")"
done

prove "$magick" "$in/rgb.png" pam:/dev/null

# Each timed run converts N times (6 for -pam, 2 for -png), so that a
# run takes about a second or more (README.md, "Size"), and then prints
# the SHA-256 of what the last conversion wrote.
# The output is removed before each conversion, so a run that wrote
# nothing cannot hash an earlier run's file.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='i=0; while [ "$i" -lt "$1" ]; do rm -f "${5#*:}"; "$2" "$3" $4 "$5" || exit; i=$((i + 1)); done; sha256sum < "${5#*:}"'
# `measure` compares the two libraries' outputs, and a conversion that
# failed on both would agree; so each case first converts once on
# Wolfi's libpng and stops the workload if that fails.
out=$CB_WORK/out/imagemagick
mkdir -p "$out"
# case_ NAME N OPTIONS OUT: check, then time, NAME's loop of N conversions.
case_() {
  on reference sh -c "$loop" sh 1 "$magick" "$in/${1%-*}.png" "$3" "$4" \
    > /dev/null 2>&1 || die "imagemagick $1: magick failed on Wolfi's libpng"
  measure imagemagick "$1" sh -c "$loop" sh "$2" "$magick" "$in/${1%-*}.png" \
    "$3" "$4"
}
for f in rgb rgba rgb16 adam7; do
  case_ "$f-pam" 6 "" pam:"$out/$f.pam"
  case_ "$f-png" 2 "-define png:exclude-chunks=date,time" png:"$out/$f.png"
done
