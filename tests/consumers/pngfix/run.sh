#!/bin/sh
# tests/consumers/pngfix/run.sh: libpng-utils' pngfix --out on each corpus
# file: chunk and CRC checks, and the rewritten file (README.md).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { echo /usr/bin/pngfix; }
work() { cmd fix pngfix --out=out.png in.png; }

consumer_run
