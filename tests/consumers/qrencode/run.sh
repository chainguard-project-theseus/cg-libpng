#!/bin/sh
# tests/consumers/qrencode/run.sh: qrencode, which encodes the text of each
# file of inputs/ as a QR code and writes it as PNG (README.md): palette
# PNG at two sizes and error-correction levels, 8-bit mode, and PNG32 with
# translucent colours. This consumer writes PNG and does not read it, so
# its inputs are text files of its own (common/workload.sh), not the
# corpus. long.txt does not fit a QR code at level H: that failure is part
# of the workload.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

input_dir=$PWD/inputs
input_ext=txt

elves() { echo /usr/bin/qrencode; }
work() {
  cmd png qrencode -s 8 -r in.txt -o png.png
  cmd high qrencode -l H -m 0 -s 3 -r in.txt -o high.png
  cmd eightbit qrencode -8 -s 2 -r in.txt -o eightbit.png
  cmd rgba qrencode -t PNG32 -s 4 --foreground=33669980 \
    --background=FFFFFF00 -r in.txt -o rgba.png
}

consumer_run
