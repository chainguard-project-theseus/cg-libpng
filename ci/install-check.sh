#!/bin/sh
# ci/install-check.sh — verify that scripts/install.sh produces the layout
# of Wolfi's libpng and libpng-dev.
#
# Builds and installs into target/install-check with PREFIX /usr, checks the
# library files, and, with apk and both packages installed, fails a header,
# library, pkg-config file or usr/bin/ entry of Wolfi's packages that ours
# lacks, holds libpng16.pc, libpng16-config and their links to Wolfi's
# (each entry's type, link target, mode and bytes, and what pkg-config and
# libpng-config print), and lists the other files Wolfi's packages install
# that ours does not yet. A comparison it cannot make prints SKIP.
#
# WOLFI_ROOT (default empty, so /) is the root under which Wolfi's files
# are read; ci/install-test.sh plants a reference there.
set -eu

. "$(dirname "$0")/lib.sh"

destdir="$REPO_ROOT/target/install-check"
rm -rf "$destdir"
mkdir -p "$destdir"

echo "=== Installing cg-libpng ==="
if ! DESTDIR="$destdir" sh "$REPO_ROOT/scripts/install.sh" --prefix /usr --libdir lib; then
  fail "scripts/install.sh failed"
  exit 1
fi

echo "=== Checking installed files ==="
check_file() {
  if [ -e "$destdir/usr/lib/$1" ]; then
    pass "usr/lib/$1 present"
  else
    fail "usr/lib/$1 missing from install"
  fi
}
check_link() {
  target=$(readlink "$destdir/usr/lib/$1" 2>/dev/null || true)
  if [ "$target" = "$2" ]; then
    pass "usr/lib/$1 -> $2"
  else
    fail "usr/lib/$1 links to '${target:-nothing}', expected $2"
  fi
}
check_file "$SONAME_FULL"
for name in $LINK_NAMES; do
  check_link "$name" "$SONAME_FULL"
done
check_link libpng.so "$LINKNAME"

echo "=== Comparing with Wolfi's packages ==="
if command -v apk >/dev/null 2>&1 && apk info -e libpng16-16 libpng-dev >/dev/null 2>&1; then
  sys_files=$(apk info -L libpng16-16 libpng-dev 2>/dev/null | grep '^usr/' | sort)
  our_files=$(cd "$destdir" && find . \( -type f -o -type l \) | sed 's|^\./||' | sort)
  missing=$(only_in "$sys_files" "$our_files")
  # Headers, libraries, pkg-config files and usr/bin/ (libpng-config)
  # are required; the rest come later.
  req='^usr/(include/|lib/[^/]+$|lib/pkgconfig/|bin/)'
  required=$(printf '%s\n' "$missing" | grep -E "$req" || true)
  for f in $required; do
    fail "$f is installed by Wolfi's libpng16-16 or libpng-dev and missing from our install"
  done
  # Each entry Wolfi ships is held to Wolfi's: a link to a link with the
  # same target, a regular file to a regular file with the same mode and
  # bytes. A dangling link or a copy where Wolfi has a link fails.
  ref=${WOLFI_ROOT:-}
  for f in usr/lib/pkgconfig/libpng16.pc usr/lib/pkgconfig/libpng.pc \
    usr/bin/libpng16-config usr/bin/libpng-config; do
    w=$ref/$f o=$destdir/$f
    if [ -L "$w" ]; then
      if [ ! -L "$o" ]; then
        fail "$f is not a link; Wolfi's links to '$(readlink "$w")'"
      elif [ "$(readlink "$o")" = "$(readlink "$w")" ]; then
        pass "$f -> $(readlink "$w"), as Wolfi's"
      else
        fail "$f links to '$(readlink "$o")', Wolfi's to '$(readlink "$w")'"
      fi
    elif [ -f "$w" ]; then
      if [ -L "$o" ] || [ ! -f "$o" ]; then
        fail "$f is not a regular file, as Wolfi's is"
      elif [ "$(stat -c %a "$o")" != "$(stat -c %a "$w")" ]; then
        fail "$f has mode $(stat -c %a "$o"), Wolfi's $(stat -c %a "$w")"
      elif cmp -s "$o" "$w"; then
        pass "$f is byte-identical to Wolfi's, mode $(stat -c %a "$w")"
      else
        fail "$f differs from Wolfi's:"
        diff "$w" "$o" | sed 's/^/  /' || true
      fi
    else
      skip "install-compare-$(basename "$f")" "Wolfi's $f is not at $w"
    fi
  done
  # What pkg-config and libpng-config print, each from its own install's
  # files. A command that fails is a FAIL with its message.
  if [ ! -f "$ref/usr/lib/pkgconfig/libpng.pc" ]; then
    skip install-pkg-config "Wolfi's libpng.pc is not at $ref/usr/lib/pkgconfig"
  elif ! command -v pkg-config >/dev/null 2>&1; then
    skip install-pkg-config "pkg-config is not installed"
  elif [ ! -f "$destdir/usr/lib/pkgconfig/libpng.pc" ]; then
    # PKG_CONFIG_PATH comes before pkg-config's own directories, not in
    # place of them: without our libpng.pc it would read another.
    fail "pkg-config --cflags --libs libpng: our usr/lib/pkgconfig/libpng.pc is missing or dangling"
  elif ! ours=$(PKG_CONFIG_PATH="$destdir/usr/lib/pkgconfig" pkg-config --cflags --libs libpng 2>&1); then
    fail "pkg-config --cflags --libs libpng on ours failed: $ours"
  elif ! theirs=$(PKG_CONFIG_PATH="$ref/usr/lib/pkgconfig" pkg-config --cflags --libs libpng 2>&1); then
    fail "pkg-config --cflags --libs libpng on Wolfi's failed: $theirs"
  elif [ "$ours" = "$theirs" ]; then
    pass "pkg-config --cflags --libs libpng: $ours, as Wolfi's"
  else
    fail "pkg-config --cflags --libs libpng: ours '$ours', Wolfi's '$theirs'"
  fi
  if [ ! -f "$ref/usr/bin/libpng-config" ]; then
    skip install-libpng-config "Wolfi's libpng-config is not at $ref/usr/bin"
  elif ! ours=$("$destdir/usr/bin/libpng-config" --cflags --libs 2>&1); then
    fail "libpng-config --cflags --libs on ours failed: $ours"
  elif ! theirs=$("$ref/usr/bin/libpng-config" --cflags --libs 2>&1); then
    fail "libpng-config --cflags --libs on Wolfi's failed: $theirs"
  elif [ "$ours" = "$theirs" ]; then
    pass "libpng-config --cflags --libs: $(printf '%s' "$ours" | tr '\n' ' '), as Wolfi's"
  else
    fail "libpng-config --cflags --libs: ours '$ours', Wolfi's '$theirs'"
  fi
  later=$(printf '%s\n' "$missing" | grep -vE "$req" || true)
  if [ -n "$later" ]; then
    info "files Wolfi's libpng16-16 and libpng-dev install that ours does not yet:"
    printf '%s\n' "$later" | sed 's/^/  /'
  fi
else
  skip install-compare "libpng16-16 and libpng-dev are not installed"
fi

rm -rf "$destdir"

finish
