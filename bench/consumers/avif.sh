#!/bin/sh
# bench/consumers/avif.sh: Wolfi's libavif tools (libavif-apps),
# `avifenc -q 100 -s 10 -j 1 IN OUT.avif`, which reads the PNG through
# libpng, then `avifdec -j 1 OUT.avif OUT.png`, which writes one, on
# imagemagick.sh's four 2048x2048 inputs (imagemagick/inputs.sh), with
# `-j 1` as in tests/consumers/avif: one thread each. Each case prints
# the SHA-256 of the AVIF and of the PNG. Run by run.sh (README.md);
# lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

avifenc=/usr/bin/avifenc
avifdec=/usr/bin/avifdec
for b in "$avifenc" "$avifdec"; do
  readelf -d "$b" | grep -q "NEEDED.*$BENCH_SONAME" ||
    die "avif: $b is not linked against $BENCH_SONAME"
done
echo "avif: $("$avifenc" --version 2>&1 | head -n 1)"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

# Both programs run in each case, so both must load the port.
prove "$avifenc" -q 100 -s 10 -j 1 "$in/rgb.png" "$CB_WORK/avif-prove.avif"
prove "$avifdec" --version

# Each timed run converts once (about 2 seconds) and prints the SHA-256
# of the AVIF and of the PNG. Both outputs are removed first, so a run
# that wrote nothing cannot hash an earlier run's file; the programs'
# own messages go to stderr. `measure` compares the two libraries'
# outputs, and a run that failed on both would agree, so each case first
# converts once on Wolfi's libpng and stops the workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
run='rm -f "$4.avif" "$4.png"; "$1" -q 100 -s 10 -j 1 "$3" "$4.avif" >&2 && "$2" -j 1 "$4.avif" "$4.png" >&2 || exit; sha256sum < "$4.avif"; sha256sum < "$4.png"'
out=$CB_WORK/out/avif
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$run" sh "$avifenc" "$avifdec" "$in/$f.png" "$out/$f" \
    > /dev/null 2>&1 || die "avif $f: avifenc or avifdec failed on Wolfi's libpng"
  measure avif "$f" sh -c "$run" sh "$avifenc" "$avifdec" "$in/$f.png" "$out/$f"
done
