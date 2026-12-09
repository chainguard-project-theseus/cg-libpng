#!/bin/sh
# bench/consumers/graphicsmagick.sh: Wolfi's GraphicsMagick
# (graphicsmagick), `gm convert` reading a 2048x2048 PNG and writing it
# as PAM (case <input>-pam: libpng's reader) and as PNG (case
# <input>-png: the reader and the writer), for the inputs of
# imagemagick.sh, made from the same pixels (imagemagick/genimg.awk) by
# gm itself: 8-bit RGB, RGBA, 16-bit RGB and Adam7-interlaced RGB. Each
# case prints the SHA-256 of what gm wrote. Run by run.sh (README.md);
# lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

gm=/usr/bin/gm
# Wolfi builds GraphicsMagick --with-modules: libpng comes in with the
# PNG coder, which gm opens with dlopen (prove sees it).
lib=
for c in /usr/lib/GraphicsMagick-*/modules-*/coders/png.so; do
  [ ! -f "$c" ] || { lib=$c; break; }
done
if [ -z "$lib" ] || ! readelf -d "$lib" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "graphicsmagick: ${lib:-the PNG coder module} is not linked against $BENCH_SONAME"
fi
echo "graphicsmagick: $("$gm" version | head -n 1)"

# The inputs, made once per generator in $CB_WORK, on Wolfi's libpng.
gen=$CB_DIR/imagemagick/genimg.awk
in=$CB_WORK/graphicsmagick-$(sha256sum "$gen" | cut -c1-12)
if [ ! -f "$in/done" ]; then
  echo "graphicsmagick: generating the inputs in $in"
  rm -rf "$in"
  mkdir -p "$in"
  awk -v size=2048 -f "$gen" > "$in/rgb.ppm"
  awk -v size=2048 -v depth=16 -f "$gen" > "$in/rgb16.ppm"
  awk -v size=2048 -v gray=1 -f "$gen" > "$in/mask.pgm"
  on reference "$gm" convert "$in/rgb.ppm" PNG24:"$in/rgb.png"
  on reference "$gm" composite -compose CopyOpacity "$in/mask.pgm" \
    "$in/rgb.ppm" PNG32:"$in/rgba.png"
  on reference "$gm" convert "$in/rgb16.ppm" PNG48:"$in/rgb16.png"
  on reference "$gm" convert -interlace Line "$in/rgb.ppm" \
    PNG24:"$in/adam7.png"
  rm -f "$in"/*.ppm "$in"/*.pgm
  touch "$in/done"
fi
for f in rgb rgba rgb16 adam7; do
  echo "graphicsmagick: $f.png $(wc -c < "$in/$f.png" | tr -d ' ') bytes," \
    "pixels $("$gm" identify -format '%m %wx%h %#' "$in/$f.png")"
done

prove "$gm" convert "$in/rgb.png" pam:/dev/null

# Each timed run converts N times (6 for -pam, 1 for -png), so that a
# run takes about a second or more (README.md, "Size"), and then prints
# the SHA-256 of what the last conversion wrote.
# The output is removed before each conversion, so a run that wrote
# nothing cannot hash an earlier run's file.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='i=0; while [ "$i" -lt "$1" ]; do rm -f "${4#*:}"; "$2" convert "$3" "$4" || exit; i=$((i + 1)); done; sha256sum < "${4#*:}"'
# `measure` compares the two libraries' outputs, and a conversion that
# failed on both would agree; so each case first converts once on
# Wolfi's libpng and stops the workload if that fails.
out=$CB_WORK/out/graphicsmagick
mkdir -p "$out"
# case_ NAME N OUT: check, then time, NAME's loop of N conversions.
case_() {
  on reference sh -c "$loop" sh 1 "$gm" "$in/${1%-*}.png" "$3" \
    > /dev/null 2>&1 || die "graphicsmagick $1: gm failed on Wolfi's libpng"
  measure graphicsmagick "$1" sh -c "$loop" sh "$2" "$gm" "$in/${1%-*}.png" "$3"
}
for f in rgb rgba rgb16 adam7; do
  case_ "$f-pam" 6 pam:"$out/$f.pam"
  case_ "$f-png" 1 png:"$out/$f.png"
done
