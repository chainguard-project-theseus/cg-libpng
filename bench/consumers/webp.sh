#!/bin/sh
# bench/consumers/webp.sh: Wolfi's libwebp tools (libwebp-tools),
# `cwebp -lossless IN -o OUT.webp`, which reads the PNG through libpng,
# then `dwebp OUT.webp -o OUT.png`, which writes one, on
# imagemagick.sh's four 2048x2048 inputs (imagemagick/inputs.sh) and a
# palette input that magick makes from the RGB one (`-colors 256`).
# Each case prints the SHA-256 of the WebP and of the PNG. Run by
# run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

cwebp=/usr/bin/cwebp
dwebp=/usr/bin/dwebp
for b in "$cwebp" "$dwebp"; do
  readelf -d "$b" | grep -q "NEEDED.*$BENCH_SONAME" ||
    die "webp: $b is not linked against $BENCH_SONAME"
done
echo "webp: cwebp $("$cwebp" -version | head -n 1), dwebp $("$dwebp" -version | head -n 1)"

# The inputs (imagemagick/inputs.sh), and the palette input, made once
# beside them on Wolfi's libpng.
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)
pal=$CB_WORK/webp-pal-$(basename "$in").png
if [ ! -f "$pal" ]; then
  on reference magick "$in/rgb.png" -colors 256 \
    -define png:exclude-chunks=date,time PNG8:"$pal.part"
  mv "$pal.part" "$pal"
fi
echo "webp: palette input $(wc -c < "$pal" | tr -d ' ') bytes, sha256 $(sha256sum < "$pal" | cut -c1-12)"

# Both programs run in each case, so both must load the port.
prove "$cwebp" -quiet -lossless "$in/rgb.png" -o /dev/null
prove "$dwebp" -version

# Each timed run converts once (about 2 seconds) and prints the SHA-256
# of the WebP and of the PNG. Both outputs are removed first, so a run
# that wrote nothing cannot hash an earlier run's file. `measure`
# compares the two libraries' outputs, and a run that failed on both
# would agree, so each case first converts once on Wolfi's libpng and
# stops the workload if that fails.
# shellcheck disable=SC2016 # expanded by the inner sh
run='rm -f "$4.webp" "$4.png"; "$1" -quiet -lossless "$3" -o "$4.webp" && "$2" -quiet "$4.webp" -o "$4.png" || exit; sha256sum < "$4.webp"; sha256sum < "$4.png"'
out=$CB_WORK/out/webp
mkdir -p "$out"
for f in rgb rgba rgb16 pal adam7; do
  src=$in/$f.png
  [ "$f" != pal ] || src=$pal
  on reference sh -c "$run" sh "$cwebp" "$dwebp" "$src" "$out/$f" \
    > /dev/null 2>&1 || die "webp $f: cwebp or dwebp failed on Wolfi's libpng"
  measure webp "$f" sh -c "$run" sh "$cwebp" "$dwebp" "$src" "$out/$f"
done
