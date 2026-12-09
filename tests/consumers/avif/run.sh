#!/bin/sh
# tests/consumers/avif/run.sh: libavif's avifenc on each corpus file, then
# avifdec of its output to PNG: the PNG decode of avifenc and the PNG encode
# of avifdec (README.md). Both programs link libpng16.so.16 themselves;
# libavif does not. -j 1 keeps the encoder on one thread.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/bin/avifenc /usr/bin/avifdec; }
work() {
  cmd encode avifenc -q 100 -s 10 -j 1 in.png out.avif
  [ ! -s out.avif ] || cmd decode avifdec -j 1 out.avif out.png
}

consumer_run
