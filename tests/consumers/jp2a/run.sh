#!/bin/sh
# tests/consumers/jp2a/run.sh: jp2a --width=80 on each corpus file, which
# decodes the PNG and prints it as text (README.md). Its output is the
# command's log, which the runs compare.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { echo /usr/bin/jp2a; }
work() {
  cmd text jp2a --width=80 in.png
  cmd colour jp2a --width=80 --colors --color-depth=24 in.png
}

consumer_run
