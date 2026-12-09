#!/bin/sh
# tests/consumers/cairo/run.sh: cairo, through rsvg-convert, which renders
# each SVG of inputs/ to PNG, written by cairo_surface_write_to_png
# (README.md). libcairo links libpng16.so.16; rsvg-convert does not. This
# consumer writes PNG and does not read it, so its inputs are SVGs of its
# own (common/workload.sh), not the corpus. broken.svg does not parse: the
# failure is part of the workload.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

input_dir=$PWD/inputs
input_ext=svg

elves() { ls /usr/lib/libcairo.so.2.*; }
work() {
  cmd small rsvg-convert -w 64 -h 64 in.svg -o small.png
  cmd large rsvg-convert -w 1024 -h 1024 in.svg -o large.png
  cmd opaque rsvg-convert -w 256 -h 256 -b '#336699' in.svg -o opaque.png
}

consumer_run
