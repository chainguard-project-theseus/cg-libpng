#!/bin/sh
# bench/consumers/gstreamer.sh: Wolfi's GStreamer 1.28 with
# gst-plugins-good's png elements, whose pngdec reads through libpng's
# progressive reader (png_process_data). On three of imagemagick.sh's
# 2048x2048 inputs (imagemagick/inputs.sh), two cases each:
# <input>-dec, `filesrc ! pngdec ! filesink` of the decoded frame, and
# <input>-png, `filesrc ! pngdec ! videoconvert ! pngenc ! filesink`, the
# decode and the encode. Each case prints the SHA-256 of what the
# pipeline wrote. The 16-bit input is left out: pngdec turns it into a
# 32 MB ARGB64 frame, and on the c4a VM that path's time is bimodal with
# the same library on both sides (the null run of #823: 95% intervals of
# 0.94x to 1.12x and 0.99x to 1.09x), and on a VM that does not choose its
# CPU it spread by half from run to run with fakesink as well. TODO(#860): a
# 16-bit progressive-read case that a null run finds steady. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

gst=/usr/bin/gst-launch-1.0
plugin=/usr/lib/gstreamer-1.0/libgstpng.so
if [ ! -f "$plugin" ] || ! readelf -d "$plugin" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "gstreamer: $plugin is not linked against $BENCH_SONAME"
fi
echo "gstreamer: $("$gst" --version | head -n 1), $plugin"

# One plugin registry for both libraries, kept in $CB_WORK and built
# again on each run, so that no run times GStreamer's plugin scan or
# reads a registry another version wrote.
GST_REGISTRY=$CB_WORK/gstreamer-registry.bin
export GST_REGISTRY
rm -f "$GST_REGISTRY"
on reference gst-inspect-1.0 pngdec > /dev/null

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

prove "$gst" -q filesrc location="$in/rgb.png" ! pngdec ! fakesink

# Each timed run runs the pipeline N times (6 for -dec, 2 for -png), so
# that a run takes about a second (README.md,
# "Size"), and then prints the SHA-256 of what the last one wrote. The
# output is removed before each run, so a run that wrote nothing cannot
# hash an earlier run's file. `measure` compares the two libraries'
# outputs, and a run that failed on both would agree, so each case first
# runs once on Wolfi's libpng and stops the workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='n=$1 gst=$2 in=$3 out=$4; shift 4; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; "$gst" -q filesrc location="$in" ! pngdec ! "$@" ! filesink location="$out" || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/gstreamer
mkdir -p "$out"
# case_ NAME N ELEMENT...: check, then time, NAME's loop of N runs, with
# ELEMENT... between pngdec and filesink.
case_() {
  _c=$1 _n=$2
  shift 2
  on reference sh -c "$loop" sh 1 "$gst" "$in/${_c%-*}.png" "$out/$_c" "$@" \
    > /dev/null 2>&1 || die "gstreamer $_c: the pipeline failed on Wolfi's libpng"
  measure gstreamer "$_c" sh -c "$loop" sh "$_n" "$gst" "$in/${_c%-*}.png" "$out/$_c" "$@"
}
for f in rgb rgba adam7; do
  case_ "$f-dec" 6 identity
  case_ "$f-png" 2 videoconvert ! pngenc
done
