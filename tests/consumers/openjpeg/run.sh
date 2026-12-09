#!/bin/sh
# tests/consumers/openjpeg/run.sh: openjpeg's opj_compress on each corpus
# file to JP2, then opj_decompress of its output to PNG: the PNG decode of
# opj_compress and the PNG encode of opj_decompress (README.md). Both
# programs link libpng16.so.16 themselves; libopenjp2 does not.
# opj_compress has no -quiet and ends its output with the time it took,
#   encode time: 3 ms
# so encq removes that line and keeps its status (the status goes through
# .status, which it removes), as the vips consumer does; opj_decompress
# takes -quiet.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/bin/opj_compress /usr/bin/opj_decompress; }

# encq ID PROGRAM ARGS...: cmd, with the encode time removed from the
# output.
encq() {
  _id=$1
  shift
  cmd "$_id" sh -c '
    { "$@" 2>&1; echo $? >.status; } |
      sed -e "/^encode time: [0-9]* ms *$/d"
    rc=$(cat .status)
    rm -f .status
    exit "$rc"' sh "$@"
}

work() {
  encq encode opj_compress -i in.png -o out.jp2
  [ ! -s out.jp2 ] || cmd decode opj_decompress -quiet -i out.jp2 -o out.png
}

consumer_run
