#!/bin/sh
# bench/consumers/php-gd.sh: Wolfi's php 8.5 with its gd extension
# (php-8.5-gd), php-gd/roundtrip.php: `imagecreatefrompng` then
# `imagepng`, one process per timed run, on imagemagick.sh's four
# 2048x2048 inputs (imagemagick/inputs.sh): 8-bit RGB, RGBA, 16-bit RGB
# and Adam7-interlaced RGB. `php -n -d extension=gd`: PHP's defaults and
# the extension alone. Each case prints the image's size and the SHA-256
# of the PNG written. Run by run.sh (README.md); lib.sh does the
# measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

php=/usr/bin/php
gd=$("$php" -n -r 'echo ini_get("extension_dir");')/gd.so
if [ ! -f "$gd" ] || ! readelf -d "$gd" | grep -q "NEEDED.*$BENCH_SONAME"; then
  die "php-gd: $gd is not linked against $BENCH_SONAME"
fi
echo "php-gd: $("$php" -n -v | head -n 1), $gd"

# The inputs (imagemagick/inputs.sh).
# shellcheck source=bench/consumers/imagemagick/inputs.sh
. "$CB_DIR/imagemagick/inputs.sh"
in=$(im_inputs)

script=$CB_DIR/php-gd/roundtrip.php
prove "$php" -n -d extension=gd "$script" "$in/rgb.png" /dev/null

# The output is removed before each run, so a run that wrote nothing
# cannot report an earlier run's file. `measure` compares the two
# libraries' outputs, and a run that failed on both would agree, so each
# case first runs once on Wolfi's libpng and stops the workload if that
# fails.
# shellcheck disable=SC2016 # expanded by the inner sh
run='rm -f "$4"; exec "$1" -n -d extension=gd "$2" "$3" "$4"'
out=$CB_WORK/out/php-gd
mkdir -p "$out"
for f in rgb rgba rgb16 adam7; do
  on reference sh -c "$run" sh "$php" "$script" "$in/$f.png" "$out/$f.png" \
    > /dev/null 2>&1 || die "php-gd $f: roundtrip.php failed on Wolfi's libpng"
  measure php-gd "$f" sh -c "$run" sh "$php" "$script" "$in/$f.png" "$out/$f.png"
done
