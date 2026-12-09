#!/bin/sh
# tests/consumers/webp/run.sh: libwebp's cwebp -lossless on each corpus
# file, then dwebp of its output: the PNG decode of cwebp and the PNG
# encode of dwebp (README.md). dwebp 1.6 writes PNG by default and has no
# -png option. cwebp reads PNG metadata only with -metadata: without it,
# libwebp passes no metadata structure to its PNG reader and png_get_text,
# png_get_eXIf_1 and png_get_iCCP are not called (docs/research/
# webp-metadata/).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/bin/cwebp /usr/bin/dwebp; }
work() {
  cmd encode cwebp -quiet -lossless -metadata all in.png -o out.webp
  [ ! -s out.webp ] || cmd decode dwebp -quiet out.webp -o out.png
}

consumer_run
