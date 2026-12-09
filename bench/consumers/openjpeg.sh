#!/bin/sh
# bench/consumers/openjpeg.sh: Wolfi's OpenJPEG tools (openjpeg-tools),
# `opj_compress -i IN -o OUT.jp2`, which reads the PNG through libpng,
# then `opj_decompress -i OUT.jp2 -o OUT.png`, which writes one, on
# imagemagick.sh's four 2048x2048 inputs (imagemagick/inputs.sh). Each
# case prints the SHA-256 of the JP2 and of the PNG. Run by run.sh
# (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

enc=/usr/bin/opj_compress
dec=/usr/bin/opj_decompress
for b in "$enc" "$dec"; do
  readelf -d "$b" | grep -q "NEEDED.*$BENCH_SONAME" ||
    die "openjpeg: $b is not linked against $BENCH_SONAME"
done

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

# Both programs run in each case, so both must load the port.
prove "$enc" -i "$in/rgb.png" -o "$CB_WORK/openjpeg-prove.jp2"
prove "$dec" -i "$CB_WORK/openjpeg-prove.jp2" -o "$CB_WORK/openjpeg-prove.png"

# Each timed run converts once and prints the SHA-256 of the JP2 and of
# the PNG. The programs' messages, which include an encode time, go to
# stderr. Both outputs are removed first, so a run that wrote nothing
# cannot hash an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so each
# case first converts once on Wolfi's libpng and stops the workload if
# that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
run='rm -f "$4.jp2" "$4.png"; "$1" -i "$3" -o "$4.jp2" >&2 && "$2" -i "$4.jp2" -o "$4.png" >&2 || exit; sha256sum < "$4.jp2"; sha256sum < "$4.png"'
out=$CB_WORK/out/openjpeg
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$run" sh "$enc" "$dec" "$in/$f.png" "$out/$f" \
    > /dev/null 2>&1 || die "openjpeg $f: opj_compress or opj_decompress failed on Wolfi's libpng"
  measure openjpeg "$f" sh -c "$run" sh "$enc" "$dec" "$in/$f.png" "$out/$f"
done
