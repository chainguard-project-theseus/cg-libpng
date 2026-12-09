#!/bin/sh
# bench/consumers/rrdtool.sh: Wolfi's rrdtool, `rrdtool graph` drawing a
# 1600x800 PNG of 10 hours of one-minute samples from a fixed rrd
# (rrdtool/series.awk): `line`, a line graph, and `area`, a translucent
# area under a line. librrd draws with cairo, and cairo writes the PNG
# with libpng. Each case prints the SHA-256 of the PNG. TZ=UTC, so the
# axis labels are the same on every machine. Run by run.sh (README.md);
# lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
TZ=UTC
export TZ

rrdtool=/usr/bin/rrdtool
lib=
for c in /usr/lib/libcairo.so.2.*; do
  [ ! -f "$c" ] || { lib=$c; break; }
done
if [ -z "$lib" ] || ! readelf -d "$lib" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "rrdtool: ${lib:-libcairo.so.2}, which writes rrdtool's PNGs, is not linked against $BENCH_SONAME"
fi
echo "rrdtool: $("$rrdtool" --version | head -n 1), $lib"

# The rrd, made once per series in $CB_WORK, on Wolfi's libpng.
gen=$CB_DIR/rrdtool/series.awk
rrd=$CB_WORK/rrdtool-$(sha256sum "$gen" | cut -c1-12).rrd
if [ ! -f "$rrd" ]; then
  on reference "$rrdtool" create "$rrd.part" --start 1000000000 --step 60 \
    DS:a:GAUGE:120:U:U RRA:AVERAGE:0.5:1:1000
  awk -f "$gen" | xargs "$rrdtool" update "$rrd.part"
  mv "$rrd.part" "$rrd"
fi

prove "$rrdtool" graph /dev/null --start 1000000000 --end 1000036000 \
  -w 64 -h 32 "DEF:a=$rrd:a:AVERAGE" LINE1:a#ff0000

# Each timed run draws the graph 8 times, so that a run takes about a
# second (README.md, "Size"), and then prints the SHA-256 of the last
# PNG. The output is removed before each graph, so a run that wrote
# nothing cannot hash an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so each
# case first draws once on Wolfi's libpng and stops the workload if that
# fails.
# shellcheck disable=SC2016 # expanded by the inner sh
loop='n=$1 rrdtool=$2 out=$3; shift 3; i=0; while [ "$i" -lt "$n" ]; do rm -f "$out"; "$rrdtool" graph "$out" --start 1000000000 --end 1000036000 -w 1600 -h 800 "$@" > /dev/null || exit; i=$((i + 1)); done; sha256sum < "$out"'
out=$CB_WORK/out/rrdtool
mkdir -p "$out"
for c in line area; do
  if [ "$c" = line ]; then
    set -- "DEF:a=$rrd:a:AVERAGE" LINE1:a#ff0000
  else
    set -- "DEF:a=$rrd:a:AVERAGE" AREA:a#3366994c LINE2:a#336699
  fi
  on reference sh -c "$loop" sh 1 "$rrdtool" "$out/$c.png" "$@" \
    > /dev/null 2>&1 || die "rrdtool $c: rrdtool graph failed on Wolfi's libpng"
  measure rrdtool "$c" sh -c "$loop" sh 8 "$rrdtool" "$out/$c.png" "$@"
done
