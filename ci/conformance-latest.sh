#!/bin/sh
# ci/conformance-latest.sh: the conformance suite against the newest
# reference Wolfi ships, not the pinned one.
#
# The check environments pin the reference library and its headers
# (LIB_PKG and HEADER_PKG in ci/lib.sh) to the release cg-libpng targets,
# and the deps agent's reference entry moves that pin. This script, run on
# a schedule (the conformance-latest check), upgrades the two packages to
# whatever Wolfi ships now and runs the vendored conformance tests against
# that reference (ci/conformance.sh --reference, the path
# conformance-reference takes against the pinned one): they were taken
# from the pinned release, so a test the new reference fails is behaviour
# a new upstream release, or a new -rN, changed, and it shows up before
# the pin moves. Running cg-libpng again would not show it: the port and
# the tests are the same as on the pull request. It is advisory: red
# means read the log, not that main is broken.
set -eu

. "$(dirname "$0")/lib.sh"

if [ "$TEMPLATE_MODE" -eq 1 ]; then
  skip conformance-latest "template mode, no reference package"
  exit 0
fi

# Wolfi's own repository, named here: a check guest's repositories file may
# name a host it cannot reach, and with an index it cannot fetch,
# `apk add --upgrade` of packages already installed exits 0 having
# upgraded nothing (apk-tools 2.14), so the run would pass against the
# release the environment was built with. `apk update` exits non-zero when
# the index cannot be fetched, so the refresh is checked first.
wolfi="--repositories-file /dev/null --repository https://packages.wolfi.dev/os"

echo "=== Refreshing Wolfi's index ==="
# shellcheck disable=SC2086 # wolfi is a list of apk options
if ! apk update $wolfi; then
  fail "conformance-latest: could not fetch Wolfi's index from https://packages.wolfi.dev/os, so the newest release is unknown"
  exit 1
fi
echo "=== Upgrading $LIB_PKG and $HEADER_PKG to the newest Wolfi ships ==="
# shellcheck disable=SC2086
apk add --upgrade $wolfi "$LIB_PKG" "$HEADER_PKG"
apk info -v "$LIB_PKG" "$HEADER_PKG"

exec sh "$REPO_ROOT/ci/conformance.sh" --reference
