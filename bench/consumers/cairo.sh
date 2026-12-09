#!/bin/sh
# bench/consumers/cairo.sh: Wolfi's rsvg-convert (librsvg on cairo)
# rendering cairo/chart.svg, a fixed SVG with a gradient, to a 2048x2048
# PNG, which cairo writes with libpng: `alpha` on no background (RGBA),
# `opaque` on white (`-b white`, RGB). Each case prints the SHA-256 of the
# PNG written. Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

rsvg=/usr/bin/rsvg-convert
lib=
for c in /usr/lib/libcairo.so.2.*; do
  [ ! -f "$c" ] || { lib=$c; break; }
done
if [ -z "$lib" ] || ! readelf -d "$lib" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "cairo: ${lib:-libcairo.so.2} is not linked against $BENCH_SONAME"
fi
echo "cairo: $("$rsvg" --version | head -n 1), $lib"

svg=$CB_DIR/cairo/chart.svg
prove "$rsvg" -w 64 -h 64 "$svg" -o "$CB_WORK/cairo-prove.png"

# Each timed run renders N times (8), so that a run takes about a second
# (README.md, "Size"), and then prints the SHA-256 of the last PNG. The
# output is removed before each render, so a run that wrote nothing
# cannot hash an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so each
# case first renders once on Wolfi's libpng and stops the workload if
# that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='n=$1 rsvg=$2 svg=$3 out=$4; shift 4; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; "$rsvg" -w 2048 -h 2048 "$@" "$svg" -o "$out" || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/cairo
mkdir -p "$out"
for c in alpha opaque; do
  set --
  [ "$c" != opaque ] || set -- -b white
  on reference sh -c "$loop" sh 1 "$rsvg" "$svg" "$out/$c.png" "$@" \
    > /dev/null 2>&1 || die "cairo $c: rsvg-convert failed on Wolfi's libpng"
  measure cairo "$c" sh -c "$loop" sh 8 "$rsvg" "$svg" "$out/$c.png" "$@"
done
