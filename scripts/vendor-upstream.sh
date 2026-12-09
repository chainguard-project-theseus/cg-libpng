#!/bin/sh
# scripts/vendor-upstream.sh LIBPNG_CHECKOUT PNGLIBCONF_H: regenerate
# include/, pkgconfig/ and tests/upstream/src/ from libpng's tag.
#
# LIBPNG_CHECKOUT is a git checkout of github.com/pnggroup/libpng that has
# the tag. PNGLIBCONF_H is the pnglibconf.h of Wolfi's libpng-dev (the
# configuration cg-libpng matches); the tag has no such file, as configure
# generates it. The tag's commit is checked against the one Wolfi's
# libpng.yaml expects.
set -eu

TAG=v1.6.59
COMMIT=cd952f49f95bb27154ae77dbb103032d95f6e580

[ $# -eq 2 ] || { echo "usage: $0 LIBPNG_CHECKOUT PNGLIBCONF_H" >&2; exit 2; }
src=$1
conf=$2
repo=$(cd "$(dirname "$0")/.." && pwd)

actual=$(git -C "$src" rev-parse "$TAG^{commit}")
[ "$actual" = "$COMMIT" ] || {
  echo "$TAG is $actual in $src, expected $COMMIT" >&2
  exit 1
}
[ -f "$conf" ] || { echo "$conf not found" >&2; exit 2; }

# Headers: the tag's, unchanged (ci/header-check.sh compares them).
rm -rf "$repo/include"
mkdir -p "$repo/include"
for h in png.h pngconf.h; do
  git -C "$src" show "$TAG:$h" >"$repo/include/$h"
done
cp "$conf" "$repo/include/pnglibconf.h"

# The templates of libpng16.pc and libpng16-config, unchanged:
# scripts/install.sh fills them in as libpng's configure does.
rm -rf "$repo/pkgconfig"
mkdir -p "$repo/pkgconfig"
for t in libpng.pc.in libpng-config.in; do
  git -C "$src" show "$TAG:$t" >"$repo/pkgconfig/$t"
done

# Test programs, scripts and inputs, at their upstream paths so that the
# programs' relative includes and the scripts' ${srcdir} paths hold.
dest=$repo/tests/upstream/src
rm -rf "$dest"
mkdir -p "$dest"
git -C "$src" archive "$TAG" \
  pngtest.c pngtest.png \
  contrib/libtests/pnggetset.c contrib/libtests/pngimage.c \
  contrib/libtests/pngstest.c contrib/libtests/pngstest-errors.h \
  contrib/libtests/pngunknown.c contrib/libtests/pngvalid.c \
  contrib/libtests/timepng.c \
  contrib/tools/pngcp.c contrib/tools/sRGB.h contrib/visupng/cexcept.h \
  contrib/pngsuite contrib/testpngs tests |
  tar -x -C "$dest"

cat >"$dest/UPSTREAM" <<EOF
libpng $TAG
commit $COMMIT
https://github.com/pnggroup/libpng
Regenerate with scripts/vendor-upstream.sh.
EOF
echo "vendored libpng $TAG ($COMMIT) into include/, pkgconfig/ and tests/upstream/src/"
