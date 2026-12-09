#!/bin/sh
# tests/consumers/tesseract/run.sh: tesseract --psm 6 on each corpus file,
# which libtesseract decodes through its PNG input before it reads the
# text (README.md). The text goes to the command's log, which the runs
# compare. OMP_THREAD_LIMIT=1 keeps the recognizer on one thread.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

OMP_THREAD_LIMIT=1
export OMP_THREAD_LIMIT

elves() { ls /usr/bin/tesseract /usr/lib/libtesseract.so.5.*.*; }
work() {
  cmd ocr tesseract in.png stdout --psm 6 quiet
}

consumer_run
