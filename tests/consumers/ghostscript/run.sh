#!/bin/sh
# tests/consumers/ghostscript/run.sh: ghostscript, which renders each PDF of
# inputs/ to one PNG per page with its png devices (README.md): png16m (RGB,
# the device #781 names), pngalpha (RGBA), png256 (palette), pnggray and
# png48 (16 bits a channel). gs links libpng16.so.16 itself and does not
# load libgs. This consumer writes PNG and does not read it, so its inputs
# are PDFs of its own (common/workload.sh), not the corpus. broken.pdf is no
# PDF: the failure is part of the workload.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

input_dir=$PWD/inputs
input_ext=pdf

elves() { echo /usr/bin/gs; }
# render ID DEVICE DPI: every page of in.pdf to ID-NN.png.
render() {
  cmd "$1" gs -q -dNOPAUSE -dBATCH -dSAFER -sDEVICE="$2" -r"$3" \
    -sOutputFile="$1-%02d.png" in.pdf
}
work() {
  render rgb png16m 72
  render rgb-large png16m 300
  render alpha pngalpha 72
  render palette png256 72
  render gray pnggray 72
  render deep png48 72
}

consumer_run
