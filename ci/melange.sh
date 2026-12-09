#!/bin/sh
# ci/melange.sh — build and check the Wolfi draft package
# (packaging/melange/README.md).
#
# Prints SKIP while there is no draft at packaging/melange/cg-libpng.yaml.
# With the draft there:
#
#   1. melange build, for this machine's architecture, with the bubblewrap
#      runner, from a copy of this tree's files (scripts/copy-tree.sh: the
#      tracked and untracked files, nothing ignored, so no target/ of an
#      earlier build reaches the package), signed with a key made for the
#      run, against this host's apk repositories and keys.
#   2. melange test: the test pipelines of cg-libpng and cg-libpng-dev, with
#      Wolfi's test/tw and test/pkgconf pipelines, which melange does not
#      carry, fetched from wolfi-dev/os at a pinned commit and checked
#      against their SHA-256.
#   3. The APKs: .PKGINFO's provides, replaces and provider_priority, the
#      dependency of cg-libpng-dev on cg-libpng, the library's SONAME, and
#      the file set: libpng16.so.16.59.0 and LINK_NAMES (lib.sh), the
#      headers, libpng.so, the pkg-config files and the *-config scripts,
#      which is what Wolfi's libpng16-16 and libpng-dev ship, and the
#      licence text beside the headers, which they do not.
#
# A draft that cannot be built and checked fails here: a missing tool, a
# failed build or test and a missing APK are FAIL lines, never SKIP. With a
# draft, the one SKIP is the comparison with Wolfi's own file lists and
# dependencies where libpng16-16 and libpng-dev are not installed; the file
# set is checked against lib.sh's names either way.
#
# Where it runs: the on-request melange CI check, which has the packages and
# the repository access melange needs. Elsewhere it needs apk repositories
# that melange can read without credentials: melange is given
# /etc/apk/repositories, and a private index stops it with status 401.
#
# Needs melange, bubblewrap (as root in a VM, which a CI check is, or in a
# privileged container), git and GNU tar (scripts/copy-tree.sh), curl and
# readelf: the packages of the melange check. Everything it writes is under
# $TARGET_DIR/melange.
set -eu

. "$(dirname "$0")/lib.sh"

recipe=packaging/melange/cg-libpng.yaml
work=$TARGET_DIR/melange
out=$work/packages
src=$work/src
pipelines=$work/pipelines
key=$work/melange.rsa
# Wolfi's test pipelines (pipelines/PATH.yaml) at this commit of
# wolfi-dev/os, each with its SHA-256.
os_commit=c0f75e03d5d94b004f857849dcb8091f16546577
os_pipelines="test/tw/ldd-check 5c91d3a5756a45676607755de77ba92ad71197071e1b4fc27005be67ff54ed89
test/tw/devpackage 474ab3dd990ed5359c3de62bdb00ec451b73cbdace97c85c826b70050767728d
test/pkgconf f3848954f4497414b1425ceb248c9e9334b926014c02a344f5d89db5c2d9f9ff"

echo "=== Melange draft ==="
cd "$REPO_ROOT"
if [ ! -f "$recipe" ]; then
  skip melange "no draft package at $recipe"
  exit 0
fi
for tool in melange bwrap git tar curl readelf; do
  command -v "$tool" >/dev/null 2>&1 || fail "$tool is not on PATH (.chainguard/ci/melange.yaml lists the packages)"
done
arch=$(uname -m)
case $arch in
  x86_64 | aarch64) ;;
  *) fail "unsupported machine $arch" ;;
esac
[ -r /etc/apk/repositories ] || fail "no /etc/apk/repositories: the build takes its packages from this host's repositories"
finish || exit 1
melange version 2>&1 | grep '^GitVersion' || true

# show LOG: a melange log from its first pipeline step on, without the
# timestamps and the lines naming each package it installs.
show() {
  sed -n '/ running step /,$p' "$1" | grep -v ' INFO installing ' | sed 's/^[0-9/]* [0-9:]* //'
}

# pkginfo APK FIELD: the values of FIELD in APK's .PKGINFO, one per line.
pkginfo() {
  tar -xzOf "$1" .PKGINFO 2>/dev/null | sed -n "s/^$2 = //p"
}

# same_set WHAT WANT GOT: PASS when the lists WANT and GOT hold the same
# lines, FAIL with the lines only one of them has otherwise.
same_set() {
  _missing=$(only_in "$2" "$3")
  _extra=$(only_in "$3" "$2")
  if [ -z "$_missing" ] && [ -z "$_extra" ]; then
    pass "$1: $(printf '%s\n' "$2" | sort | tr '\n' ' ')"
  else
    fail "$1: expected $(printf '%s\n' "$2" | sort | tr '\n' ' ')"
    [ -z "$_missing" ] || info "missing: $(printf '%s\n' "$_missing" | tr '\n' ' ')"
    [ -z "$_extra" ] || info "unexpected: $(printf '%s\n' "$_extra" | tr '\n' ' ')"
  fi
}

# ---------------------------------------------------------------- inputs

# This host's repositories and keys. Its CA bundle goes to melange's guests
# too: the CI answers a check's HTTPS with certificates of an
# authority it makes for the check's VM, which the VM's bundle trusts and
# the bundle a guest installs does not, so cargo's fetch in the build would
# fail.
set --
while read -r repo; do
  case $repo in '' | '#'*) continue ;; esac
  set -- "$@" --repository-append "$repo"
done </etc/apk/repositories
for k in /etc/apk/keys/*.pub; do
  [ ! -f "$k" ] || set -- "$@" --keyring-append "$k"
done
[ ! -f /etc/ssl/certs/ca-certificates.crt ] || set -- "$@" --ca-certificate-append /etc/ssl/certs/ca-certificates.crt
info "melange flags from this host: $*"

rm -rf "$src" "$out" "$pipelines"
mkdir -p "$src" "$pipelines/test/tw"
# copy-tree.sh's status is its last tar's: a tree git does not list (no .git,
# or one git refuses for its owner) gives status 0 and an empty copy.
if ! sh scripts/copy-tree.sh "$src" || [ ! -f "$src/$recipe" ]; then
  fail "scripts/copy-tree.sh did not copy the tree to $src (it needs a checkout that git lists, and GNU tar)"
  exit 1
fi
fetched=yes
while read -r name sum; do
  pinned_download "https://raw.githubusercontent.com/wolfi-dev/os/$os_commit/pipelines/$name.yaml" \
    "$sum" "$pipelines/$name.yaml" || fetched=no
done <<EOF
$os_pipelines
EOF
if [ "$fetched" != yes ]; then
  fail "could not fetch Wolfi's test pipelines at wolfi-dev/os $os_commit"
  exit 1
fi
if [ ! -f "$key" ] && ! melange keygen "$key" >/dev/null 2>&1; then
  fail "melange keygen $key"
  exit 1
fi

# ----------------------------------------------------------------- build

echo "=== melange build ($arch, bubblewrap) ==="
if ! melange build "$recipe" --arch "$arch" --runner bubblewrap \
  --source-dir "$src" --out-dir "$out" --signing-key "$key" \
  --cache-dir "$work/cache" --pipeline-dirs "$pipelines" "$@" >"$work/build.log" 2>&1; then
  tail -n 80 "$work/build.log"
  fail "melange build $recipe (log: $work/build.log)"
  exit 1
fi
show "$work/build.log"
pass "melange build $recipe"

# ------------------------------------------------------------------ test

echo "=== melange test ==="
if melange test "$recipe" --arch "$arch" --runner bubblewrap \
  --source-dir "$src" --pipeline-dirs "$pipelines" \
  --repository-append "$out" --keyring-append "$key.pub" "$@" >"$work/test.log" 2>&1; then
  show "$work/test.log"
  pass "melange test $recipe"
else
  tail -n 80 "$work/test.log"
  fail "melange test $recipe (log: $work/test.log)"
fi

# ------------------------------------------------------------------ APKs

echo "=== Checking the APKs ==="
# The build wrote one APK per package into the emptied $out.
lib_apk=$(ls "$out/$arch"/cg-libpng-[0-9]*.apk 2>/dev/null || true)
dev_apk=$(ls "$out/$arch"/cg-libpng-dev-[0-9]*.apk 2>/dev/null || true)
[ -f "$lib_apk" ] || fail "no cg-libpng APK in $out/$arch"
[ -f "$dev_apk" ] || fail "no cg-libpng-dev APK in $out/$arch"
finish || exit 1

# What Wolfi's packages provide and what their consumers depend on: the
# SONAME at its soversion, and the package names at libpng's version, with
# the pc: and cmd: provides melange's automatic ones gave Wolfi's libpng-dev
# (its APKINDEX entry) and no-provides takes away.
soversion=${SONAME##*.so.}
libpng_version=1.6.59
same_set "cg-libpng provides" "$(printf '%s\n' "so:$SONAME=$soversion" "libpng16-16=$libpng_version")" \
  "$(pkginfo "$lib_apk" provides)"
same_set "cg-libpng replaces" "libpng16-16" "$(pkginfo "$lib_apk" replaces)"
same_set "cg-libpng provider_priority" "200" "$(pkginfo "$lib_apk" provider_priority)"
same_set "cg-libpng-dev provides" "$(printf '%s\n' "libpng-dev=$libpng_version" pc:libpng "pc:libpng16=$libpng_version" \
  "cmd:libpng16-config=$libpng_version")" "$(pkginfo "$dev_apk" provides)"
same_set "cg-libpng-dev replaces" "libpng-dev" "$(pkginfo "$dev_apk" replaces)"
same_set "cg-libpng-dev provider_priority" "200" "$(pkginfo "$dev_apk" provider_priority)"
lib_pkgver=$(pkginfo "$lib_apk" pkgver)
if pkginfo "$dev_apk" depend | grep -qxF "cg-libpng=$lib_pkgver"; then
  pass "cg-libpng-dev depends on cg-libpng=$lib_pkgver"
else
  fail "cg-libpng-dev does not depend on cg-libpng=$lib_pkgver: $(pkginfo "$dev_apk" depend | tr '\n' ' ')"
fi
# What melange finds in the files: the C library, the loader and zlib for the
# library, the pkg-config module zlib and the library's SONAME for libpng16.pc.
case $arch in x86_64) loader=ld-linux-x86-64.so.2 ;; *) loader=ld-linux-aarch64.so.1 ;; esac
same_set "cg-libpng depends" "$(printf '%s\n' "so:$loader" so:libc.so.6 so:libm.so.6 so:libz.so.1)" "$(pkginfo "$lib_apk" depend)"
same_set "cg-libpng-dev depends" "$(printf '%s\n' "cg-libpng=$lib_pkgver" pc:zlib "so:$SONAME")" "$(pkginfo "$dev_apk" depend)"

# The development links, headers, pkg-config files and *-config scripts are
# cg-libpng-dev's; the library and its other links are cg-libpng's.
if ! lib_files=$(files_of "$lib_apk" "$work/apk/cg-libpng") || ! dev_files=$(files_of "$dev_apk" "$work/apk/cg-libpng-dev"); then
  fail "could not unpack the APKs under $work/apk"
  exit 1
fi
same_set "cg-libpng files" "$(for n in $SONAME_FULL $LINK_NAMES; do [ "$n" = "$LINKNAME" ] || echo "usr/lib/$n"; done)" "$lib_files"
same_set "cg-libpng-dev files" "$(
  printf '%s\n' "usr/lib/$LINKNAME" usr/lib/libpng.so usr/lib/pkgconfig/libpng16.pc usr/lib/pkgconfig/libpng.pc \
    usr/bin/libpng16-config usr/bin/libpng-config usr/include/libpng16/LICENSE
  for h in include/*.h; do echo "usr/include/$(basename "$h")"; echo "usr/include/libpng16/$(basename "$h")"; done
)" "$dev_files"

actual_soname=$(soname_of "$work/apk/cg-libpng/usr/lib/$SONAME_FULL")
if [ "$actual_soname" = "$SONAME" ]; then
  pass "SONAME of the packaged $SONAME_FULL is $SONAME"
else
  fail "SONAME of the packaged $SONAME_FULL is '$actual_soname', expected $SONAME"
fi

# The licence text is the PNG Reference Library License version 2 of png.h.
if grep -q 'PNG Reference Library License version 2' "$work/apk/cg-libpng-dev/usr/include/libpng16/LICENSE" 2>/dev/null; then
  pass "usr/include/libpng16/LICENSE holds the PNG Reference Library License version 2"
else
  fail "usr/include/libpng16/LICENSE does not hold the PNG Reference Library License version 2"
fi

echo "=== Comparing with Wolfi's packages ==="
if command -v apk >/dev/null 2>&1 && apk info -e libpng16-16 libpng-dev >/dev/null 2>&1; then
  sys_files=$(apk info -L libpng16-16 libpng-dev 2>/dev/null | grep '^usr/' | sort)
  our_files=$(printf '%s\n' "$lib_files" "$dev_files" | grep '^usr/')
  missing=$(only_in "$sys_files" "$our_files")
  extra=$(only_in "$our_files" "$sys_files")
  if [ -z "$missing" ] && [ "$extra" = usr/include/libpng16/LICENSE ]; then
    pass "the APKs hold the files of Wolfi's libpng16-16 and libpng-dev, and usr/include/libpng16/LICENSE"
  else
    fail "the APKs and Wolfi's libpng16-16 and libpng-dev differ by more than usr/include/libpng16/LICENSE"
    info "only Wolfi's: $(printf '%s\n' "$missing" | tr '\n' ' ')"
    info "only ours: $(printf '%s\n' "$extra" | tr '\n' ' ')"
  fi
else
  skip melange-compare "libpng16-16 and libpng-dev are not installed"
fi

finish
