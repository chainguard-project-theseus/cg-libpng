#!/bin/sh
# tests/consumers/rrdtool/run.sh: rrdtool graph, which draws a PNG graph of
# a round-robin database (README.md). Each file of inputs/ is a series,
# one TIME:VALUE per line from a fixed start, U for unknown: work loads it
# into an rrd and draws it three ways. librrd draws through libcairo,
# whose cairo_surface_write_to_png_stream writes the PNG; librrd and
# libcairo both link libpng16.so.16 (librrd for reading PNG), rrdtool
# does not. This consumer writes PNG and does not read it, so its
# inputs are series of its own (common/workload.sh), not the corpus. The
# rrd file differs between runs, so work removes it once the graphs are
# drawn; TZ=UTC fixes the time axis.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

input_dir=$PWD/inputs
input_ext=txt
TZ=UTC
export TZ

elves() { ls /usr/lib/librrd.so.*.* /usr/lib/libcairo.so.2.*; }
work() {
  cmd create rrdtool create t.rrd --start 1000000000 --step 60 \
    DS:a:GAUGE:120:U:U RRA:AVERAGE:0.5:1:1000
  cmd update sh -c 'xargs rrdtool update t.rrd < in.txt'
  cmd line rrdtool graph line.png --start 1000000000 --end 1000036000 \
    -w 800 -h 300 DEF:a=t.rrd:a:AVERAGE LINE1:a#ff0000
  cmd area rrdtool graph area.png --start 1000000000 --end 1000036000 \
    -w 400 -h 200 DEF:a=t.rrd:a:AVERAGE AREA:a#3366994c LINE2:a#336699
  cmd small rrdtool graph small.png --start 1000000000 --end 1000036000 \
    -w 120 -h 40 --only-graph DEF:a=t.rrd:a:AVERAGE LINE1:a#000000
  rm -f t.rrd
}

consumer_run
