#!/bin/sh
# tests/consumers/heif/run.sh: libheif's heif-enc -L (lossless) on each
# corpus file, then heif-dec of its output to PNG: the PNG decode of
# heif-enc and the PNG encode of heif-dec (README.md). Both programs link
# libpng16.so.16 themselves; libheif does not.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/bin/heif-enc /usr/bin/heif-dec; }
work() {
  cmd encode heif-enc -L in.png -o out.heic
  [ ! -s out.heic ] || cmd decode heif-dec out.heic out.png
}

consumer_run
