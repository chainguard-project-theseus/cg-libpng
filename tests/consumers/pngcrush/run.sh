#!/bin/sh
# tests/consumers/pngcrush/run.sh: pngcrush -s -m 1 on each corpus file: a
# read, then a write with one filter and compression method (README.md).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { echo /usr/bin/pngcrush; }
# -s: without it pngcrush prints the CPU time each step took.
work() { cmd crush pngcrush -s -m 1 in.png out.png; }

consumer_run
