#!/bin/sh
# bench/consumers/gd.sh: Wolfi's libgd tools (gd) on imagemagick.sh's four
# 2048x2048 inputs (imagemagick/inputs.sh), two cases each:
# <input>-dec, `pngtogd IN OUT`, libgd's PNG decode (Wolfi's libgd has
# GD image support disabled, so OUT stays empty and the case can show
# only the exit status and messages, #792), and <input>-png,
# `webpng -i y` on a copy of the input, which decodes it and writes it
# again interlaced, and prints the SHA-256 of that PNG. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

lib=
for c in /usr/lib/libgd.so.3.*; do
  [ ! -f "$c" ] || { lib=$c; break; }
done
if [ -z "$lib" ] || ! readelf -d "$lib" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "gd: ${lib:-libgd.so.3} is not linked against $BENCH_SONAME"
fi
echo "gd: $lib"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

# pngtogd and webpng each run in their cases, so both must load the port.
prove /usr/bin/pngtogd "$in/rgb.png" "$CB_WORK/gd-prove.gd"
prove /usr/bin/webpng -l "$in/rgb.png"

# Each timed run runs N times (8 pngtogd decodes, or 2 webpng rewrites),
# so that a run takes about a second (README.md, "Size"). pngtogd's run
# prints its exit status and messages; webpng's prints the SHA-256 of
# the last PNG, written to a fresh copy of the input each time, so a
# rewrite that failed cannot hash an earlier run's file. `measure`
# compares the two libraries' outputs, and a run that failed on both
# would agree, so each case first runs once on Wolfi's libpng and stops
# the workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
dec='n=$1 in=$2 out=$3; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; /usr/bin/pngtogd "$in" "$out" 2>&1 || exit; i=$((i + 1)); done'
# shellcheck disable=SC2016 # expanded by the inner sh
png='n=$1 in=$2 out=$3; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; cp "$in" "$out" && /usr/bin/webpng -i y "$out" || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/gd
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$dec" sh 1 "$in/$f.png" "$out/$f.gd" > /dev/null 2>&1 ||
    die "gd $f-dec: pngtogd failed on Wolfi's libpng"
  measure gd "$f-dec" sh -c "$dec" sh 8 "$in/$f.png" "$out/$f.gd"
  on reference sh -c "$png" sh 1 "$in/$f.png" "$out/$f.png" > /dev/null 2>&1 ||
    die "gd $f-png: webpng failed on Wolfi's libpng"
  measure gd "$f-png" sh -c "$png" sh 2 "$in/$f.png" "$out/$f.png"
done
