#!/bin/sh
# tests/consumers/imagemagick/run.sh: magick, as graphicsmagick's run.sh,
# without the date and time chunks ImageMagick would stamp (README.md).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/lib/libMagickCore-7.*.so.*.*; }
work() {
  cmd decode magick in.png pam:out.pam
  cmd encode magick in.png -define png:exclude-chunks=date,time png:out.png
}

consumer_run
