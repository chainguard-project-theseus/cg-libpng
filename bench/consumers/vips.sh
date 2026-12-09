#!/bin/sh
# bench/consumers/vips.sh: Wolfi's libvips, `vips copy IN OUT.v`: libvips's
# PNG loader decoding a 2048x2048 PNG into its own format, on
# imagemagick.sh's four inputs (imagemagick/inputs.sh): 8-bit RGB, RGBA,
# 16-bit RGB and Adam7-interlaced RGB. Each case prints the SHA-256 of
# the decoded image. `vips pngsave` is not timed: libvips writes with
# libpng, but libpng had 0.0-0.24% of its samples, below the 1% that
# docs/release-readiness.md (step 3) leaves out. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

vips=/usr/bin/vips
lib=
for c in /usr/lib/libvips.so.42.*.*; do
  [ ! -f "$c" ] || { lib=$c; break; }
done
if [ -z "$lib" ] || ! readelf -d "$lib" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "vips: ${lib:-libvips.so.42} is not linked against $BENCH_SONAME"
fi
echo "vips: $("$vips" --version), $lib"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

prove "$vips" copy "$in/rgb.png" "$CB_WORK/vips-prove.v"

# Each timed run decodes the input 8 times, so that a run takes about a
# second (README.md, "Size"), and then prints the SHA-256 of the last
# decode. The output is removed before each decode, so a run that wrote
# nothing cannot hash an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so each
# case first decodes once on Wolfi's libpng and stops the workload if
# that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='i=0; while [ "$i" -lt "$1" ]; do rm -f "$4"; "$2" copy "$3" "$4" || exit; i=$((i + 1)); done; sha256sum < "$4"'
out=$CB_WORK/out/vips
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$loop" sh 1 "$vips" "$in/$f.png" "$out/$f.v" \
    > /dev/null 2>&1 || die "vips $f: vips copy failed on Wolfi's libpng"
  measure vips "$f" sh -c "$loop" sh 8 "$vips" "$in/$f.png" "$out/$f.v"
done
