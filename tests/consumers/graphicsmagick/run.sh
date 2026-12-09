#!/bin/sh
# tests/consumers/graphicsmagick/run.sh: gm convert of each corpus file to
# PAM (decode) and to PNG (decode and encode), through its png coder
# (README.md).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/lib/GraphicsMagick-*/modules-*/coders/png.so; }
work() {
  cmd decode gm convert in.png pam:out.pam
  cmd encode gm convert in.png png:out.png
}

consumer_run
