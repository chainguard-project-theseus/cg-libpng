#!/bin/sh
# ci/install-test.sh: fixture tests for the library's links in port mode.
#
# A run of ci/install-check.sh on cg-libpng shows only cg-libpng's links,
# never how COMPAT_LINKS changes them. This script copies ci/lib.sh, scripts/link-shared.sh, scripts/install.sh and
# ci/install-check.sh into a planted tree whose ci/lib.sh names an FFI crate
# and a SONAME (port mode), with a scripts/build.sh that builds a fixture
# staticlib and runs scripts/link-shared.sh, and holds, for each COMPAT_LINKS
# value:
#   - scripts/build.sh leaves target/release/ with the library and exactly
#     the links LINK_NAMES names, each a symlink to the full soname;
#   - scripts/install.sh installs the same set under DESTDIR;
#   - ci/install-check.sh passes and prints PASS for each link.
# A fake apk on PATH reports no package installed, so ci/install-check.sh
# does not compare the fixture's install with Wolfi's libpng: it fails a
# header or library Wolfi's packages install that the fixture lacks.
# An empty COMPAT_LINKS gives the SONAME and development links only (#10).
# Then, with a fake apk that reports Wolfi's packages installed and lists
# the fixture's library files with libpng-dev's pkg-config files and
# config script: the planted tree with libpng's templates (pkgconfig/)
# installs libpng16.pc, libpng16-config and their links, and
# ci/install-check.sh passes; without the templates, it fails for each of
# the four (#818). With a planted reference under WOLFI_ROOT (the planted
# install itself), the comparisons' FAIL arms each fire on an install
# changed to break them: a copy where the reference has a link, a dangling
# link where it has a file, an alias linked to another target, our
# libpng.pc missing, a libpng16.pc pkg-config cannot read, a config
# script installed 0644, other contents, and a reference whose own files
# fail; with no reference, each comparison prints SKIP. A --prefix
# with &, | and \, or with an @name@, reaches the generated files as
# given; an install over links to other files or to a directory replaces
# the links, one over a directory at a file's path is refused, and a run
# that fails leaves nothing in TMPDIR or under DESTDIR's usr/bin.
# Every reference case runs with another libpng.pc on PKG_CONFIG_PATH.
# The lint check install-tests and `make lint` run it.
#
set -eu

. "$(dirname "$0")/lib.sh"

plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
mkdir -p "$plant/ci" "$plant/scripts" "$plant/src"
cp "$REPO_ROOT/scripts/link-shared.sh" "$REPO_ROOT/scripts/install.sh" "$plant/scripts/"
cp "$REPO_ROOT/ci/install-check.sh" "$plant/ci/"
mkdir -p "$plant/bin"
printf '#!/bin/sh\nexit 1\n' > "$plant/bin/apk"
chmod +x "$plant/bin/apk"
echo 'int fixture_ping(void) { return 0; }' > "$plant/src/fixture.c"
printf '{\n  global: fixture_*;\n  local: *;\n};\n' > "$plant/scripts/symbols.map"
# The build: the fixture staticlib where cargo would put the FFI crate's,
# then the real link step.
cat > "$plant/scripts/build.sh" <<'EOF'
#!/bin/sh
set -eu
. "$(dirname "$0")/../ci/lib.sh"
mkdir -p "$RELEASE_DIR"
cc -c -fPIC -o "$RELEASE_DIR/fixture.o" "$REPO_ROOT/src/fixture.c"
rm -f "$RELEASE_DIR/$FFI_ARCHIVE"
ar rcs "$RELEASE_DIR/$FFI_ARCHIVE" "$RELEASE_DIR/fixture.o"
sh "$REPO_ROOT/scripts/link-shared.sh"
EOF

# links DIR: the names in DIR that are symlinks to libfixture.so.1.0.0,
# then any other file but the full soname marked "other:", one per line.
links() {
  for _f in "$1"/*; do
    _n=${_f##*/}
    if [ -L "$_f" ] && [ "$(readlink "$_f")" = libfixture.so.1.0.0 ]; then
      echo "$_n"
    elif [ "$_n" != libfixture.so.1.0.0 ] && [ "$_n" != fixture.o ] &&
      [ "$_n" != libfixture_capi.a ]; then
      echo "other:$_n"
    fi
  done | sort
}

# check NAME COMPAT WANT: in the planted tree with COMPAT_LINKS=COMPAT, the
# build and the install hold the library and the links WANT (one name per
# line, sorted), and ci/install-check.sh passes with a PASS line for each.
check() {
  _name=$1 _compat=$2 _want=$3
  rm -rf "$plant/target" "$plant/dest"
  sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
    -e 's/^SONAME=.*/SONAME=libfixture.so.1/' \
    -e 's/^SONAME_FULL=.*/SONAME_FULL=libfixture.so.1.0.0/' \
    -e "s/^COMPAT_LINKS=.*/COMPAT_LINKS=\"$_compat\"/" \
    "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"

  _rc=0
  _out=$(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$plant/dest" sh scripts/install.sh 2>&1) || _rc=$?
  if [ "$_rc" -ne 0 ]; then
    fail "install: $_name: scripts/install.sh exited $_rc"
    printf '%s\n' "$_out" | sed 's/^/  /'
    return
  fi
  for _where in target/release dest/usr/lib; do
    _got=$(links "$plant/$_where")
    # The install also has libpng-dev's libpng.so, which points at the
    # development link, not at the file (ci/lib.sh, COMPAT_LINKS).
    _expect=$_want
    if [ "$_where" = dest/usr/lib ]; then
      _expect=$(printf '%s\nother:libpng.so\n' "$_want" | sort)
      if [ "$(readlink "$plant/$_where/libpng.so" 2>/dev/null)" != libfixture.so ]; then
        fail "install: $_name: $_where/libpng.so does not point at libfixture.so"
      fi
    fi
    if [ "$_got" = "$_expect" ] && [ -f "$plant/$_where/libfixture.so.1.0.0" ]; then
      pass "install: $_name: $_where holds the library and its links"
    else
      fail "install: $_name: $_where: got = '$(printf '%s' "$_got" | tr '\n' ' ')', want = '$(printf '%s' "$_expect" | tr '\n' ' ')'"
    fi
  done

  _rc=0
  _out=$(cd "$plant" && unset CARGO_TARGET_DIR && PATH="$plant/bin:$PATH" sh ci/install-check.sh 2>&1) || _rc=$?
  _missing=
  for _l in $_want; do
    printf '%s\n' "$_out" | grep -qF "PASS usr/lib/$_l -> libfixture.so.1.0.0" || _missing="$_missing $_l"
  done
  if [ "$_rc" -eq 0 ] && [ -z "$_missing" ]; then
    pass "install: $_name: ci/install-check.sh passes each link"
  else
    fail "install: $_name: ci/install-check.sh: got = exit $_rc, no PASS for:${_missing:- none}"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

# A fake apk that reports libpng16-16 and libpng-dev installed and lists
# the fixture's library files and libpng-dev's pkg-config files and
# config script.
mkdir -p "$plant/bin-dev"
cat > "$plant/bin-dev/apk" <<'EOF'
#!/bin/sh
case "$*" in
  "info -e"*) exit 0 ;;
  "info -L"*)
    printf '%s\n' usr/lib/libfixture.so.1.0.0 usr/lib/libfixture.so \
      usr/lib/libfixture.so.1 usr/lib/libpng.so \
      usr/lib/pkgconfig/libpng16.pc usr/lib/pkgconfig/libpng.pc \
      usr/bin/libpng16-config usr/bin/libpng-config ;;
  *) exit 1 ;;
esac
EOF
chmod +x "$plant/bin-dev/apk"
# An empty reference root: check_dev's comparisons with Wolfi's files
# print SKIP, whatever the caller's WOLFI_ROOT.
mkdir -p "$plant/noref"

# check_dev NAME TEMPLATES: in the planted tree, with libpng's templates
# copied into pkgconfig/ when TEMPLATES is 1, ci/install-check.sh against
# the fake apk above passes (1) or fails for each of the four files (0).
check_dev() {
  _name=$1 _templates=$2
  rm -rf "$plant/target" "$plant/pkgconfig"
  sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
    -e 's/^SONAME=.*/SONAME=libfixture.so.1/' \
    -e 's/^SONAME_FULL=.*/SONAME_FULL=libfixture.so.1.0.0/' \
    -e 's/^COMPAT_LINKS=.*/COMPAT_LINKS=""/' \
    "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"
  [ "$_templates" = 0 ] || cp -R "$REPO_ROOT/pkgconfig" "$plant/pkgconfig"
  _rc=0
  _out=$(cd "$plant" && unset CARGO_TARGET_DIR && PATH="$plant/bin-dev:$PATH" WOLFI_ROOT="$plant/noref" \
    sh ci/install-check.sh 2>&1) || _rc=$?
  if [ "$_templates" = 1 ]; then
    if [ "$_rc" -eq 0 ]; then
      pass "install: $_name: ci/install-check.sh passes"
    else
      fail "install: $_name: ci/install-check.sh exited $_rc"
      printf '%s\n' "$_out" | sed 's/^/  /'
    fi
    return
  fi
  _missing=
  for _f in usr/lib/pkgconfig/libpng16.pc usr/lib/pkgconfig/libpng.pc \
    usr/bin/libpng16-config usr/bin/libpng-config; do
    printf '%s\n' "$_out" | grep -qF "FAIL $_f is installed by Wolfi's" || _missing="$_missing $_f"
  done
  if [ "$_rc" -ne 0 ] && [ -z "$_missing" ]; then
    pass "install: $_name: ci/install-check.sh fails for each pkg-config file and config script"
  else
    fail "install: $_name: ci/install-check.sh: got = exit $_rc, no FAIL for:${_missing:- none}"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

# check_ref NAME SED WANT TEXT...: with libpng's templates, a reference
# install under $plant/ref, and the planted scripts/install.sh edited by
# SED (none when empty), ci/install-check.sh with WOLFI_ROOT=$plant/ref
# against the fake apk exits 0 (WANT pass) or not (WANT fail) and prints
# each TEXT.
check_ref() {
  _name=$1 _sed=$2 _want=$3
  shift 3
  cp "$REPO_ROOT/scripts/install.sh" "$plant/scripts/install.sh"
  [ -z "$_sed" ] || sed -i "$_sed" "$plant/scripts/install.sh"
  _rc=0
  # PKG_CONFIG_PATH holds another libpng.pc, which neither run may read.
  _out=$(cd "$plant" && unset CARGO_TARGET_DIR && PATH="$plant/bin-dev:$PATH" WOLFI_ROOT="${REF:-$plant/ref}" \
    PKG_CONFIG_PATH="$plant/otherpc" sh ci/install-check.sh 2>&1) || _rc=$?
  cp "$REPO_ROOT/scripts/install.sh" "$plant/scripts/install.sh"
  _missing=
  for _t in "$@"; do
    printf '%s\n' "$_out" | grep -qF -- "$_t" || _missing="$_missing '$_t'"
  done
  if { [ "$_want" = pass ] && [ "$_rc" -eq 0 ]; } || { [ "$_want" = fail ] && [ "$_rc" -ne 0 ]; }; then :; else
    _missing="$_missing (exit $_rc, want $_want)"
  fi
  if [ -z "$_missing" ]; then
    pass "install: reference: $_name"
  else
    fail "install: reference: $_name: missing:$_missing"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

echo "=== scripts/link-shared.sh, scripts/install.sh, ci/install-check.sh ==="
check "no COMPAT_LINKS" "" "$(printf '%s\n' libfixture.so libfixture.so.1)"
check "a compatibility link" "libfixture.so.1.0" \
  "$(printf '%s\n' libfixture.so libfixture.so.1 libfixture.so.1.0)"
check "COMPAT_LINKS repeating the SONAME and naming the file" \
  "libfixture.so.1 libfixture.so.1.0.0" "$(printf '%s\n' libfixture.so libfixture.so.1)"
check_dev "libpng's templates" 1
check_dev "no templates" 0

mkdir -p "$plant/otherpc"
printf 'Name: libpng\nDescription: another\nVersion: 9\nLibs: -lother\nCflags: -I/elsewhere\n' > "$plant/otherpc/libpng.pc"
# The reference: the planted tree's own install, with the templates.
sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
  -e 's/^SONAME=.*/SONAME=libfixture.so.1/' \
  -e 's/^SONAME_FULL=.*/SONAME_FULL=libfixture.so.1.0.0/' \
  -e 's/^COMPAT_LINKS=.*/COMPAT_LINKS=""/' \
  "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"
rm -rf "$plant/pkgconfig" "$plant/target" "$plant/ref"
cp -R "$REPO_ROOT/pkgconfig" "$plant/pkgconfig"
(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$plant/ref" sh scripts/install.sh --prefix /usr --libdir lib) > /dev/null 2>&1 ||
  fail "install: reference: the planted reference install failed"
if command -v pkg-config > /dev/null 2>&1; then
  pc_ok="PASS pkg-config --cflags --libs libpng:" pc_bad="FAIL pkg-config --cflags --libs libpng: ours"
  pc_ours="FAIL pkg-config --cflags --libs libpng on ours failed:"
  pc_theirs="FAIL pkg-config --cflags --libs libpng on Wolfi's failed:"
  pc_nopc="FAIL pkg-config --cflags --libs libpng: our usr/lib/pkgconfig/libpng.pc is missing or dangling"
else
  pc_ok="SKIP install-pkg-config pkg-config is not installed"
  pc_bad=$pc_ok pc_ours=$pc_ok pc_theirs=$pc_ok pc_nopc=$pc_ok
fi
check_ref "an install like the reference passes each comparison" "" pass \
  "PASS usr/lib/pkgconfig/libpng16.pc is byte-identical to Wolfi's, mode 644" \
  "PASS usr/bin/libpng16-config is byte-identical to Wolfi's, mode 755" \
  "PASS usr/lib/pkgconfig/libpng.pc -> libpng16.pc, as Wolfi's" \
  "PASS usr/bin/libpng-config -> libpng16-config, as Wolfi's" \
  "$pc_ok" "PASS libpng-config --cflags --libs:"
check_ref "a copy where Wolfi has a link" \
  's|ln -sfn libpng16-config "$bindir/libpng-config"|cp "$bindir/libpng16-config" "$bindir/libpng-config"|' fail \
  "FAIL usr/bin/libpng-config is not a link; Wolfi's links to 'libpng16-config'"
check_ref "an alias linked to another target" \
  's|ln -sfn libpng16-config "$bindir/libpng-config"|ln -sfn libpng17-config "$bindir/libpng-config"|' fail \
  "FAIL usr/bin/libpng-config links to 'libpng17-config', Wolfi's to 'libpng16-config'"
check_ref "our libpng.pc missing" \
  '/ln -sfn libpng16.pc "$libdir\/pkgconfig\/libpng.pc"/d' fail \
  "FAIL usr/lib/pkgconfig/libpng.pc is installed by Wolfi's" "$pc_nopc"
check_ref "a libpng16.pc pkg-config cannot read" \
  's|^  ln -sfn libpng16.pc "$libdir/pkgconfig/libpng.pc"|  sed -i "s/^Requires.private: zlib/Requires: no-such-module-818/" "$libdir/pkgconfig/libpng16.pc"; &|' fail \
  "FAIL usr/lib/pkgconfig/libpng16.pc differs from Wolfi's:" "$pc_ours"
check_ref "a dangling link where Wolfi has a file" \
  's|^  put "$REPO_ROOT/pkgconfig/libpng.pc.in" 0644 .*|  ln -sf nowhere.pc "$libdir/pkgconfig/libpng16.pc"|' fail \
  "FAIL usr/lib/pkgconfig/libpng16.pc is not a regular file, as Wolfi's is"
check_ref "a config script installed 0644" \
  's|put "$REPO_ROOT/pkgconfig/libpng-config.in" 0755|put "$REPO_ROOT/pkgconfig/libpng-config.in" 0644|' fail \
  "FAIL usr/bin/libpng16-config has mode 644, Wolfi's 755" \
  "FAIL libpng-config --cflags --libs on ours failed:"
check_ref "other contents" 's/v\["PNGLIB_MINOR"\] = "6"/v["PNGLIB_MINOR"] = "7"/' fail \
  "FAIL usr/lib/pkgconfig/libpng16.pc differs from Wolfi's:" \
  "FAIL usr/bin/libpng16-config differs from Wolfi's:" \
  "$pc_bad" "FAIL libpng-config --cflags --libs: ours"
REF=$plant/noref
check_ref "no reference on disk" "" pass \
  "SKIP install-compare-libpng16.pc Wolfi's usr/lib/pkgconfig/libpng16.pc is not at" \
  "SKIP install-compare-libpng-config Wolfi's usr/bin/libpng-config is not at" \
  "SKIP install-pkg-config Wolfi's libpng.pc is not at" \
  "SKIP install-libpng-config Wolfi's libpng-config is not at"
REF=
# A reference whose own files fail: libpng16.pc requiring a module that
# does not exist, and libpng16-config without its exec bit.
rm -rf "$plant/badref"
cp -RP "$plant/ref" "$plant/badref"
sed -i 's/^Requires.private: zlib/Requires: no-such-module-818/' "$plant/badref/usr/lib/pkgconfig/libpng16.pc"
chmod 0644 "$plant/badref/usr/bin/libpng16-config"
REF=$plant/badref
check_ref "a reference whose pkg-config file and config script fail" "" fail \
  "$pc_theirs" "FAIL libpng-config --cflags --libs on Wolfi's failed:"
REF=
# An install into a DESTDIR whose libpng16.pc and libpng16-config are
# links to other files replaces the links and leaves those files alone.
ld=$plant/linkdest
rm -rf "$ld"
mkdir -p "$ld/usr/bin" "$ld/usr/lib/pkgconfig"
echo keep > "$ld/usr/bin/other" && chmod 0600 "$ld/usr/bin/other"
echo keep > "$ld/usr/lib/pkgconfig/other.pc" && chmod 0600 "$ld/usr/lib/pkgconfig/other.pc"
ln -s other "$ld/usr/bin/libpng16-config"
ln -s other.pc "$ld/usr/lib/pkgconfig/libpng16.pc"
(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$ld" sh scripts/install.sh --prefix /usr --no-build) > /dev/null 2>&1 ||
  fail "install: over links: scripts/install.sh failed"
_bad=
for _f in usr/bin/other usr/lib/pkgconfig/other.pc; do
  [ "$(cat "$ld/$_f")" = keep ] && [ "$(stat -c %a "$ld/$_f")" = 600 ] || _bad="$_bad $_f changed;"
done
for _f in usr/bin/libpng16-config usr/lib/pkgconfig/libpng16.pc; do
  [ -f "$ld/$_f" ] && [ ! -L "$ld/$_f" ] || _bad="$_bad $_f is not a regular file;"
done
if [ -z "$_bad" ]; then
  pass "install: over links to other files: the links are replaced, the files left alone"
else
  fail "install: over links to other files:$_bad"
fi
# A run whose install of libpng16-config fails (a fake install on PATH),
# with TMPDIR set to an empty directory: it fails, and leaves no entry in
# that TMPDIR and none in usr/bin under DESTDIR.
mkdir -p "$plant/bin-failinst"
cat > "$plant/bin-failinst/install" <<'EOF'
#!/bin/sh
for a; do case $a in */libpng16-config) exit 1 ;; esac; done
PATH=${PATH#*:} exec install "$@"
EOF
chmod +x "$plant/bin-failinst/install"
rm -rf "$plant/faildest" "$plant/failtmp"
mkdir -p "$plant/failtmp"
if (cd "$plant" && unset CARGO_TARGET_DIR && PATH="$plant/bin-failinst:$PATH" TMPDIR="$plant/failtmp" \
  DESTDIR="$plant/faildest" sh scripts/install.sh --prefix /usr --no-build) > /dev/null 2>&1; then
  fail "install: a failing install of libpng16-config: scripts/install.sh passed"
elif [ ! -f "$plant/faildest/usr/lib/pkgconfig/libpng16.pc" ]; then
  fail "install: a failing install of libpng16-config: the run stopped before libpng16.pc"
elif [ -n "$(ls -A "$plant/failtmp")$(ls -A "$plant/faildest/usr/bin" 2> /dev/null)" ]; then
  fail "install: a failing install of libpng16-config left: $(ls -A "$plant/failtmp" "$plant/faildest/usr/bin" 2> /dev/null | tr '\n' ' ')"
else
  pass "install: a failing install of libpng16-config leaves nothing in TMPDIR or usr/bin"
fi
# A directory where libpng16-config goes is refused. A link to a
# directory at the path of each kind of entry the script makes (the
# library's links, libpng.so, a header's link, libpng16.pc and the two
# aliases) is replaced, and the directory behind them gets no entry.
dd=$plant/dirdest
rm -rf "$dd"
mkdir -p "$dd/usr/bin/libpng16-config"
if (cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$dd" sh scripts/install.sh --prefix /usr --no-build) > "$plant/dd.log" 2>&1; then
  fail "install: a directory at usr/bin/libpng16-config: scripts/install.sh passed"
elif grep -q 'usr/bin/libpng16-config is a directory' "$plant/dd.log"; then
  pass "install: a directory at usr/bin/libpng16-config is refused"
else
  fail "install: a directory at usr/bin/libpng16-config: $(tail -n 1 "$plant/dd.log")"
fi
rm -rf "$dd"
mkdir -p "$dd/usr/bin" "$dd/usr/lib/pkgconfig" "$dd/usr/include" "$dd/elsewhere" "$plant/include"
echo '/* fixture */' > "$plant/include/fixture.h"
for _l in usr/bin/libpng-config usr/lib/libfixture.so usr/lib/libpng.so usr/include/fixture.h; do
  ln -s ../../elsewhere "$dd/$_l"
done
for _l in usr/lib/pkgconfig/libpng16.pc usr/lib/pkgconfig/libpng.pc; do
  ln -s ../../../elsewhere "$dd/$_l"
done
(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$dd" sh scripts/install.sh --prefix /usr --no-build) > /dev/null 2>&1 ||
  fail "install: over links to a directory: scripts/install.sh failed"
rm -rf "$plant/include"
_bad=
for _w in usr/bin/libpng-config:libpng16-config usr/lib/pkgconfig/libpng.pc:libpng16.pc \
  usr/lib/libfixture.so:libfixture.so.1.0.0 usr/lib/libpng.so:libfixture.so usr/include/fixture.h:libpng16/fixture.h; do
  _l=${_w%%:*} _t=${_w#*:}
  [ "$(readlink "$dd/$_l")" = "$_t" ] || _bad="$_bad $_l -> $(readlink "$dd/$_l");"
done
[ -f "$dd/usr/lib/pkgconfig/libpng16.pc" ] && [ ! -L "$dd/usr/lib/pkgconfig/libpng16.pc" ] ||
  _bad="$_bad usr/lib/pkgconfig/libpng16.pc is not a regular file;"
[ -z "$(ls -A "$dd/elsewhere")" ] || _bad="$_bad elsewhere holds $(ls -A "$dd/elsewhere" | tr '\n' ' ');"
if [ -z "$_bad" ]; then
  pass "install: over links to a directory: the six links are replaced, the directory gets no entry"
else
  fail "install: over links to a directory:$_bad"
fi
# An @name@ in the prefix is written as given, as configure writes it.
at='/opt/@PNGLIB_VERSION@'
rm -rf "$plant/at"
(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$plant/at" sh scripts/install.sh --prefix "$at" --no-build) > /dev/null 2>&1 ||
  fail "install: --prefix $at: scripts/install.sh failed"
if grep -qxF "prefix=$at" "$plant/at$at/lib/pkgconfig/libpng16.pc" 2> /dev/null &&
  grep -qxF "libdir=$at/lib" "$plant/at$at/lib/pkgconfig/libpng16.pc" 2> /dev/null &&
  grep -qxF "prefix=\"$at\"" "$plant/at$at/bin/libpng16-config" 2> /dev/null; then
  pass "install: --prefix $at reaches libpng16.pc and libpng16-config as given"
else
  fail "install: --prefix $at: the generated files say $(grep -h '^prefix=\|^libdir=' "$plant/at$at/lib/pkgconfig/libpng16.pc" 2> /dev/null | tr '\n' ' ')"
fi
# A --prefix with &, | and \ reaches both generated files as given.
amp='/opt/A&B|C\D'
rm -rf "$plant/amp"
(cd "$plant" && unset CARGO_TARGET_DIR && DESTDIR="$plant/amp" sh scripts/install.sh --prefix "$amp" --no-build) > /dev/null 2>&1 ||
  fail "install: --prefix $amp: scripts/install.sh failed"
if grep -qxF "prefix=$amp" "$plant/amp$amp/lib/pkgconfig/libpng16.pc" 2> /dev/null &&
  grep -qxF "prefix=\"$amp\"" "$plant/amp$amp/bin/libpng16-config" 2> /dev/null; then
  pass "install: --prefix $amp reaches libpng16.pc and libpng16-config as given"
else
  fail "install: --prefix $amp: the generated files say $(grep -h '^prefix=' "$plant/amp$amp/lib/pkgconfig/libpng16.pc" "$plant/amp$amp/bin/libpng16-config" 2> /dev/null | tr '\n' ' ')"
fi

finish
