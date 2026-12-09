#!/bin/sh
# tests/consumers/php-gd/run.sh: php 8.5's gd extension on each corpus
# file: imagecreatefrompng, then imagepng with alpha saved (README.md).
# PHP's gd.so links libpng16.so.16 itself. Errors go to stderr without a
# log timestamp, so the output is the same between runs.
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/lib/php/modules/gd.so; }
work() {
  cmd roundtrip php -d display_errors=stderr -d log_errors=0 -d html_errors=0 -r '
    $i = imagecreatefrompng("in.png");
    if ($i === false) { exit(1); }
    imagesavealpha($i, true);
    if (!imagepng($i, "out.png")) { exit(2); }'
}

consumer_run
