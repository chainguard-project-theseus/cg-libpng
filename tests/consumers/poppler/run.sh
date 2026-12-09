#!/bin/sh
# tests/consumers/poppler/run.sh: poppler, through pdftoppm, which renders
# each PDF of ghostscript's inputs/ to one PNG per page (README.md): RGB at
# 72 and 300 dpi, gray and monochrome. libpoppler links libpng16.so.16;
# pdftoppm does not. This consumer writes PNG and does not read it, so its
# inputs are PDFs (common/workload.sh), not the corpus: the ones the
# ghostscript consumer renders, so that the two render the same documents.
# broken.pdf is no PDF: the failure is part of the workload.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

input_dir=$REPO_ROOT/tests/consumers/ghostscript/inputs
input_ext=pdf

elves() { ls /usr/lib/libpoppler.so.*.*; }
work() {
  cmd rgb pdftoppm -png -r 72 in.pdf rgb
  cmd rgb-large pdftoppm -png -r 300 in.pdf rgb-large
  cmd gray pdftoppm -png -gray -r 72 in.pdf gray
  cmd mono pdftoppm -png -mono -r 72 in.pdf mono
}

consumer_run
