#!/bin/sh
# ci/challoc-check.sh: the challoc checks (.chainguard/ci/challoc.yaml):
# install the newest challoc the guest's repositories ship, build cg-libpng,
# and run ci/challoc.sh, the ABI checks and the conformance ratchet with
# challoc preloaded.
#
# challoc is optional: no other check and no environment installs it, so
# a local run and every other check run on libc's malloc. The
# challoc checks run on a pull request labelled ci/run:challoc and weekly
# on main (advisory), and take the newest release each time, so a new
# challoc release that breaks cg-libpng shows up without a pin to move.
#
# challoc ships from Chainguard's repositories (apk.cgr.dev), not from
# packages.wolfi.dev, so the guest's own repositories file is used. With
# an index it cannot fetch, `apk add --upgrade` of a package already
# installed exits 0 having upgraded nothing (apk-tools 2.14), so the
# refresh is checked first, as ci/conformance-latest.sh does.
set -eu

. "$(dirname "$0")/lib.sh"

echo "=== Refreshing the package index ==="
if ! apk update; then
  fail "challoc: could not fetch the package index, so the newest challoc is unknown"
  exit 1
fi
echo "=== Installing the newest challoc ==="
apk add --upgrade challoc
apk list --installed challoc

sh "$REPO_ROOT/scripts/build.sh"
exec sh "$REPO_ROOT/ci/challoc.sh"
