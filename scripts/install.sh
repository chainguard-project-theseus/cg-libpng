#!/bin/sh
# scripts/install.sh — install cg-libpng as the upstream library layout.
#
# Writes the file names Wolfi's libpng and libpng-dev ship, under
# DESTDIR/PREFIX: LIBDIR/libpng16.so.16.59.0 with its libpng16.so.16,
# development and compatibility links (LINK_NAMES, ci/lib.sh), and, once
# they exist, the headers in include/, and LIBDIR/pkgconfig/libpng16.pc
# and bin/libpng16-config from libpng's templates in pkgconfig/, each with
# the libpng.pc or libpng-config link libpng's install makes.
#
# Usage:
#   DESTDIR=target/destdir sh scripts/install.sh [--prefix PREFIX] \
#     [--libdir LIBDIR] [--includedir INCLUDEDIR] [--no-build]
# LIBDIR and INCLUDEDIR are relative to PREFIX (defaults lib and include).
#
# Wolfi's libpng-dev also ships libpng.so -> libpng16.so, which -lpng uses.
set -eu

. "$(dirname "$0")/../ci/lib.sh"

# ---------------------------------------------------------------- defaults
PREFIX="/usr"
LIBDIR="lib"
INCLUDEDIR="include"
NO_BUILD=0

while [ $# -gt 0 ]; do
  case "$1" in
    --prefix)     PREFIX="$2"; shift 2 ;;
    --libdir)     LIBDIR="$2"; shift 2 ;;
    --includedir) INCLUDEDIR="$2"; shift 2 ;;
    --no-build)   NO_BUILD=1; shift ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
done

DESTDIR="${DESTDIR:?DESTDIR is required}"
libdir="$DESTDIR$PREFIX/$LIBDIR"
includedir="$DESTDIR$PREFIX/$INCLUDEDIR"
bindir="$DESTDIR$PREFIX/bin"

# ------------------------------------------------------------------- build
if [ "$NO_BUILD" -eq 0 ]; then
  sh "$REPO_ROOT/scripts/build.sh"
fi

# ----------------------------------------------------------------- install
echo "=== Installing to $DESTDIR ==="

install -d "$libdir"
install -m 0755 "$RELEASE_DIR/$SONAME_FULL" "$libdir/"
for name in $LINK_NAMES; do
  ln -sfn "$SONAME_FULL" "$libdir/$name"
done
ln -sfn "$LINKNAME" "$libdir/libpng.so"

if ls "$REPO_ROOT"/include/*.h >/dev/null 2>&1; then
  install -d "$includedir/libpng16"
  for h in "$REPO_ROOT"/include/*.h; do
    install -m 0644 "$h" "$includedir/libpng16/"
    ln -sfn "libpng16/$(basename "$h")" "$includedir/$(basename "$h")"
  done
else
  info "no headers in include/ to install"
fi

# libpng's configure fills in the templates (scripts/vendor-upstream.sh)
# with these values. exec_prefix and includedir keep autoconf's defaults,
# ${prefix} and ${prefix}/include, unexpanded, as Wolfi's libpng-dev
# ships them; LIBS is what configure found to link libpng on Wolfi
# (Libs.private and libpng-config --static).
# fill TEMPLATE: TEMPLATE with each @name@ replaced in one pass, as
# configure does: a value is written as given and never read again, so
# &, \ or an @name@ in the prefix stays as it is. An unknown @name@ is
# left alone.
fill() {
  FILL_PREFIX=$PREFIX FILL_LIBDIR=$PREFIX/$LIBDIR FILL_INCLUDEDIR="\${prefix}/$INCLUDEDIR" awk '
    BEGIN {
      v["prefix"] = ENVIRON["FILL_PREFIX"]; v["exec_prefix"] = "${prefix}"
      v["libdir"] = ENVIRON["FILL_LIBDIR"]; v["includedir"] = ENVIRON["FILL_INCLUDEDIR"]
      v["PNGLIB_MAJOR"] = "1"; v["PNGLIB_MINOR"] = "6"; v["PNGLIB_VERSION"] = "1.6.59"
      v["LIBS"] = "-lm -lz -lm "
    }
    { out = ""; s = $0
      while (match(s, /@[A-Za-z_]+@/)) {
        k = substr(s, RSTART + 1, RLENGTH - 2)
        out = out substr(s, 1, RSTART - 1) ((k in v) ? v[k] : substr(s, RSTART, RLENGTH))
        s = substr(s, RSTART + RLENGTH)
      }
      print out s }' "$1"
}
# put TEMPLATE MODE DEST: fill TEMPLATE into a temporary file and install
# it as DEST with MODE. A link at DEST is removed first, so neither the
# file nor the directory behind it is written; a directory at DEST is
# refused, since install would copy into it. The trap removes the
# temporary file when a step fails and set -e ends the run.
put() {
  if [ -L "$3" ]; then
    rm -f "$3"
  elif [ -d "$3" ]; then
    echo "scripts/install.sh: $3 is a directory" >&2
    exit 1
  fi
  _t=$(mktemp)
  trap 'rm -f "$_t"' EXIT
  fill "$1" > "$_t"
  install -m "$2" "$_t" "$3"
  rm -f "$_t"
  trap - EXIT
}
if [ -f "$REPO_ROOT/pkgconfig/libpng.pc.in" ]; then
  install -d "$libdir/pkgconfig"
  put "$REPO_ROOT/pkgconfig/libpng.pc.in" 0644 "$libdir/pkgconfig/libpng16.pc"
  ln -sfn libpng16.pc "$libdir/pkgconfig/libpng.pc"
else
  info "no pkgconfig/libpng.pc.in to install"
fi
if [ -f "$REPO_ROOT/pkgconfig/libpng-config.in" ]; then
  install -d "$bindir"
  put "$REPO_ROOT/pkgconfig/libpng-config.in" 0755 "$bindir/libpng16-config"
  ln -sfn libpng16-config "$bindir/libpng-config"
else
  info "no pkgconfig/libpng-config.in to install"
fi

# ------------------------------------------------------------------ verify
actual_soname=$(soname_of "$libdir/$SONAME_FULL")
if [ "$actual_soname" != "$SONAME" ]; then
  fail "SONAME is '$actual_soname', expected '$SONAME'"
  exit 1
fi
pass "installed $libdir/$SONAME_FULL (SONAME $actual_soname)"
