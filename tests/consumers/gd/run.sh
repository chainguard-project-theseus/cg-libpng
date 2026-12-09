#!/bin/sh
# tests/consumers/gd/run.sh: libgd on each corpus file (README.md). Wolfi's
# libgd is built without GD and GD2 support, so pngtogd writes an empty
# file and prints "GD image support has been disabled", and there is no
# GD file for gdtopng. webpng reads the PNG with libgd instead: -d -l
# prints what libgd decoded (dimensions, colour type, the palette), -a
# every pixel that is not opaque, and -i y writes the image libgd decoded
# back to PNG, through libgd's encoder, in place of a copy of the input.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/lib/libgd.so.3; }
work() {
  cmd decode pngtogd in.png out.gd
  cmd info webpng -d -l in.png
  cmd alpha webpng -a in.png
  cp in.png out.png
  cmd rewrite webpng -i y out.png
}

consumer_run
