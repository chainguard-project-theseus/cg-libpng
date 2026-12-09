#!/bin/sh
# ci/lib.sh — shared helpers for CI scripts.
#
# Source this file at the top of other ci/*.sh scripts:
#   . "$(dirname "$0")/lib.sh"
set -eu

# ------------------------------------------------------------------- paths

# The repository is the directory above the one of the script that sources
# this file (ci/, bench/, scripts/). A script that lies deeper, as a
# consumer's tests/consumers/<name>/run.sh, names the repository in
# LIB_REPO_ROOT before it sources the file (ci/consumers.sh).
REPO_ROOT="${LIB_REPO_ROOT:-$(cd "$(dirname "$0")/.." && pwd)}"
export REPO_ROOT

# ----------------------------------------------------------- library names

# The upstream library's file names, which the built and installed library
# reproduces (scripts/link-shared.sh, scripts/install.sh), defined once.
# shellcheck disable=SC2034  # read by the scripts that source this file
SONAME=libpng16.so.16
# shellcheck disable=SC2034
SONAME_FULL=libpng16.so.16.59.0
# shellcheck disable=SC2034
LINKNAME=$(printf '%s' "$SONAME" | sed 's/\.so\..*/.so/')
# COMPAT_LINKS lists the extra links to libpng16.so.16.59.0 that Wolfi's
# libpng ships beside the SONAME and development links, separated by
# spaces: an older SONAME kept for binaries built against it, say.
# ci/install-check.sh lists a file Wolfi's package installs that ours
# does not. Every link points at libpng16.so.16.59.0 itself, so
# libpng-dev's libpng.so, which points at libpng16.so, is not one:
# scripts/install.sh makes it and ci/install-check.sh checks it.
COMPAT_LINKS=""
# The links to libpng16.so.16.59.0 that upstream ships: SONAME, LINKNAME and
# COMPAT_LINKS, each once, and none that is the file's own name.
# scripts/link-shared.sh, scripts/install.sh and ci/install-check.sh read it.
# shellcheck disable=SC2034,SC2086
LINK_NAMES=$(for n in "$SONAME" "$LINKNAME" $COMPAT_LINKS; do [ "$n" = "$SONAME_FULL" ] || echo "$n"; done | sort -u)
# shellcheck disable=SC2034
FFI_CRATE=cg-libpng-capi
# The Wolfi packages the check environments install: the Rust toolchain, and
# the reference library and its headers. ci/bootstrap-check.sh holds
# .chainguard/ to them. RUST_VER is the Verus stream: the rust-1.NN that
# the verus package .chainguard/ci/verus.yaml pins depends on, since
# Wolfi's rust-1.NN streams conflict and the development environment
# installs verus beside RUST_VER.
# shellcheck disable=SC2034
RUST_VER=rust-1.99
# shellcheck disable=SC2034
LIB_PKG=libpng
# shellcheck disable=SC2034
HEADER_PKG=libpng-dev
# Template mode is the porting template's state before its bootstrap. This
# port is past it, so ci/bootstrap-check.sh runs its port checks.
# shellcheck disable=SC2034
TEMPLATE_MODE=0
# shellcheck disable=SC2034
FFI_ARCHIVE=lib$(printf '%s' "$FFI_CRATE" | tr - _).a
# The target directory: cargo's default target/, or CARGO_TARGET_DIR when it
# is set. Cargo resolves a relative value against its working directory,
# which is REPO_ROOT for the cargo the scripts run (scripts/build.sh), so the
# scripts resolve it the same way. What a script writes beside cargo's output
# goes under TARGET_DIR, never under a literal target/, which a tree with no
# target/ lacks when the target directory is relocated.
# shellcheck disable=SC2034
TARGET_DIR=${CARGO_TARGET_DIR:-target}
case $TARGET_DIR in /*) ;; *) TARGET_DIR=$REPO_ROOT/$TARGET_DIR ;; esac
# shellcheck disable=SC2034
RELEASE_DIR=$TARGET_DIR/release

# ------------------------------------------------------------------ colors

if [ -t 1 ]; then
  RED='\033[0;31m'
  GREEN='\033[0;32m'
  YELLOW='\033[0;33m'
  NC='\033[0m'
else
  RED='' GREEN='' YELLOW='' NC=''
fi

# fail counts each failure; a script ends with finish, whose status is whether
# nothing failed.
fail_count=0
pass() { printf "${GREEN}PASS${NC} %s\n" "$1"; }
fail() { fail_count=$((fail_count + 1)); printf "${RED}FAIL${NC} %s\n" "$1"; }
info() { printf "     %s\n" "$1"; }
# skip NAME REASON: a check that cannot check its claim (CONTRIBUTING.md).
skip() { printf "${YELLOW}SKIP${NC} %s %s\n" "$1" "$2"; }
finish() { [ "$fail_count" -eq 0 ]; }

# ------------------------------------------------------------------- lists

# with_list B PROGRAM A: run the awk PROGRAM over the lines of A, with s[LINE]
# set for each line of B. B goes through a temporary file, since a list (a
# library's exports) can outgrow what an argument or environment string may
# hold. The status is awk's, so a caller that assigns the output
# (x=$(with_list ...)) stops under set -e when awk fails.
with_list() {
  _list=$(mktemp)
  printf '%s\n' "$1" >"$_list"
  _rc=0
  printf '%s\n' "$3" | awk 'NR == FNR { s[$0] = 1; next } '"$2" "$_list" - || _rc=$?
  rm -f "$_list"
  return "$_rc"
}

# only_in A B: the non-blank lines of A that are not lines of B, sorted. A and
# B are newline-separated lists, in any order.
only_in() {
  _only=$(with_list "$2" 'NF && !($0 in s)' "$1") || return
  [ -z "$_only" ] || printf '%s\n' "$_only" | sort -u
}

# ----------------------------------------------------------- unsafe blocks

# unsafe_count FILE: the "unsafe {" in FILE outside comments and inline
# "mod tests {" blocks: one at any indent, "pub" or "pub(crate)" too, after
# a #[cfg(test)] on its line or not (found by counting braces).
unsafe_count() {
  awk '{
    line = $0; code = ""
    while (line != "") {
      if (in_comment) {
        i = index(line, "*/")
        if (!i) break
        line = substr(line, i + 2); in_comment = 0; continue
      }
      i = index(line, "/*"); j = index(line, "//")
      if (j && (!i || j < i)) { code = code substr(line, 1, j - 1); break }
      if (!i) { code = code line; break }
      code = code substr(line, 1, i - 1); line = substr(line, i + 2); in_comment = 1
    }
    if (!skip && code ~ /^[ \t]*(#\[cfg\(test\)\][ \t]*)?(pub(\([a-z]+\))?[ \t]+)?mod tests[ \t]*[{]/) skip = 1
    if (skip) {
      depth += gsub(/[{]/, "{", code) - gsub(/[}]/, "}", code)
      if (depth <= 0) { skip = 0; depth = 0 }
      next
    }
    n += gsub(/unsafe [{]/, "", code)
  } END { print n + 0 }' "$1"
}

# unsafe_per_file SRC: "<module> <count>" for each file under the source
# directory SRC that holds a counted unsafe block (unsafe_count), sorted
# by module: the path below SRC without .rs (lib, sub/two). The files of
# a module named tests (tests.rs, tests/mod.rs, anything under tests/)
# are test code and not read, and so are those of each module SRC/lib.rs
# declares under #[cfg(test)] (`#[cfg(test)]` then `mod NAME;`: NAME.rs
# and NAME/), which ci/lint-guard.sh reads as test code too.
# scripts/metrics.sh and ci/unsafe-budget.sh count with it.
unsafe_per_file() {
  _testmods=" $(awk '/^#\[cfg\(test\)\]/ { t = 1; next } t && /^mod [a-z_0-9]+;/ { sub(/;.*/, "", $2); print $2 } { t = 0 }' \
    "$1/lib.rs" 2>/dev/null | tr '\n' ' ')"
  find "$1" -name '*.rs' | LC_ALL=C sort | while IFS= read -r _f; do
    _rel=${_f#"$1"/}
    case /$_rel in */tests.rs | */tests/*) continue ;; esac
    _top=${_rel%%/*}
    case $_testmods in *" ${_top%.rs} "*) continue ;; esac
    _n=$(unsafe_count "$_f")
    [ "$_n" -eq 0 ] || printf '%s %s\n' "${_rel%.rs}" "$_n"
  done
}

# ------------------------------------------------------- ratchet reasons

# reason_problem REASON: why REASON cannot justify a ratchet entry
# (tests/upstream/deviations.txt, tests/consumers/*/expected-failures), or
# nothing when it can. A reason opens with exactly ABI-nnn, an entry whose
# ledger file docs/abi/ABI-nnn.md holds a `### ABI-nnn:` heading and an
# active Status bullet (abi_status), or exactly TODO(#n), and either ends
# there or goes on after a colon or a blank. ABI_LEDGER names another
# ledger directory (the fixtures of ci/consumers-port-test.sh and
# scripts/docs-test.sh).
reason_problem() {
  _tok=${1%%[[:space:]:]*}
  if printf '%s\n' "$_tok" | grep -Eqx 'TODO\(#[0-9]+\)'; then
    return 0
  elif printf '%s\n' "$_tok" | grep -Eqx 'ABI-[0-9]+'; then
    _abi=${ABI_LEDGER:-$REPO_ROOT/docs/abi}
    if ! grep -qF "### $_tok:" "$_abi/$_tok.md" 2>/dev/null; then
      echo "$_tok is not in docs/abi/ (no docs/abi/$_tok.md)"
    elif [ "$(abi_status "$_abi/$_tok.md")" != active ]; then
      echo "$_tok is not active in docs/abi/$_tok.md"
    fi
  else
    echo "unrecognized reason format (ABI-nnn or TODO(#n)): $1"
  fi
}

# ---------------------------------------------------------- per-file docs

# abi_status FILE: the status word of the ABI entry FILE, the letters that
# start the text after its "- **Status:**" bullet ("active, until M2"
# gives active), or nothing with no such bullet. Only the bullet counts:
# a heading or a Why line that says "Status:" does not.
# scripts/abi-ledger.sh and reason_problem read the status this way.
abi_status() {
  awk '/^- \*\*Status:\*\*/ { sub(/^- \*\*Status:\*\*[ \t]*/, ""); match($0, /^[a-z]*/)
    print substr($0, 1, RLENGTH); exit }' "$1"
}

# id_lines ERE FILE: the lines of FILE, as "<n>: <line>", that hold an
# entry whose ID matches ERE: a heading of any level, or a table row whose
# first cell, without links, backticks and emphasis, starts with the ID.
# The per-file docs scripts fail an index that keeps such a line.
id_lines() {
  awk -v re="^($1)([^A-Za-z0-9-]|\$)" '/^#+[ \t]/ || /^\|/ {
    t = $0
    if (t ~ /^\|/) { sub(/^\|/, "", t); sub(/\|.*/, "", t) } else sub(/^#+/, "", t)
    gsub(/[]][(][^)]*[)]/, "", t)
    gsub(/[][`*_]/, "", t)
    sub(/^[ \t]+/, "", t)
    if (t ~ re) printf "%d: %s\n", NR, $0
  }' "$2"
}

# deviation_reasons DEVIATIONS ABI: check each reason in the deviations
# file DEVIATIONS (tests/upstream/deviations.txt), calling fail once per
# bad entry, against the ledger directory ABI (docs/abi): the rule is
# reason_problem's. ci/conformance.sh calls it; scripts/docs-test.sh
# tests it.
deviation_reasons() {
  while IFS= read -r line; do
    [ -n "$line" ] || continue
    id=$(printf '%s\n' "$line" | awk '{print $1}')
    reason=$(printf '%s\n' "$line" | awk '{$1=""; sub(/^ +/, ""); print}')
    if [ -z "$reason" ]; then
      fail "$id has no reason"
    else
      problem=$(ABI_LEDGER=$2 reason_problem "$reason")
      [ -z "$problem" ] || fail "$id: $problem"
    fi
  done <<ENTRIES
$(awk 'NF && $1 !~ /^#/' "$1")
ENTRIES
}

# ------------------------------------------------------------- consumers

# consumers_dir_problem VALUE: what is wrong with VALUE as CONSUMERS_DIR
# (ci/consumers.sh), or nothing: it names a directory of the repository,
# relative, without . or .. and without an empty component, and is not
# empty (unset, CONSUMERS_DIR is tests/consumers). ci/consumers.sh refuses
# such a value before anything runs, and ci/consumers-test.sh holds each
# cmd of .chainguard/ci/consumers.yaml to the same rule.
consumers_dir_problem() {
  if [ -z "$1" ]; then
    echo "it is empty: unset, it is tests/consumers; set, it names a tree of consumers"
    return 0
  fi
  case /${1%/}/ in
    //* | *//* | */../* | */./*)
      echo "it names a directory of the repository, relative, without . or .. and without an empty component"
      return 0 ;;
  esac
  [ -d "$REPO_ROOT/${1%/}" ] || echo "it is no directory of the repository"
}

# -------------------------------------------------------- pinned downloads

# Pinned tool download. Usage: pinned_download URL SHA256 DEST
# DEST is kept when it has the digest. Otherwise it is removed and the URL is
# fetched (three retries) into DEST.part, which becomes DEST only once it has
# the digest: DEST never holds bytes that were not checked, and a download that
# fails or has another digest leaves no file.
pinned_download() {
  url="$1"; sha="$2"; dest="$3"
  if [ -f "$dest" ]; then
    actual=$(sha256sum "$dest" | awk '{print $1}')
    if [ "$actual" = "$sha" ]; then return 0; fi
    rm -f "$dest"
  fi
  if ! curl -fsSL --retry 3 -o "$dest.part" "$url"; then
    rm -f "$dest.part"
    fail "could not download $url"
    return 1
  fi
  actual=$(sha256sum "$dest.part" | awk '{print $1}')
  if [ "$actual" != "$sha" ]; then
    fail "checksum mismatch for $dest"
    info "expected: $sha"
    info "actual:   $actual"
    rm -f "$dest.part"
    return 1
  fi
  mv "$dest.part" "$dest"
}

# files_of APK DIR: unpack APK into DIR and list its files and links, one
# per line: not the directories, and not the metadata melange writes (.PKGINFO,
# .SIGN.*, .melange.yaml, .source.sha256) or the package's SBOM. A payload path
# that starts with a dot is listed.
files_of() {
  rm -rf "$2"
  mkdir -p "$2"
  tar -xzf "$1" -C "$2" 2>/dev/null || return 1
  (cd "$2" && find . ! -type d) | sed 's|^\./||' |
    grep -v -E '^(\.PKGINFO|\.SIGN\.[^/]*|\.melange\.yaml|\.source\.sha256|var/lib/db/sbom/.*)$' | sort
}

# ----------------------------------------------------------- ELF utilities

# soname_of FILE — print the SONAME from an ELF shared library.
soname_of() {
  readelf -d "$1" 2>/dev/null | awk '/SONAME/ { gsub(/[][]/, "", $NF); print $NF }'
}

# needed_of FILE — print the sorted NEEDED entries of an ELF shared library.
needed_of() {
  readelf -d "$1" 2>/dev/null | awk '/NEEDED/ { gsub(/[][]/, "", $NF); print $NF }' | sort -u
}

# versioned_exports_of FILE — print the symbols an ELF file exports, each with
# its version if it has one (foo@@VERS_1).
versioned_exports_of() {
  nm -gD --defined-only "$1" 2>/dev/null | awk '$2 ~ /[TDBCRVW]/ { print $3 }'
}

# exports_of FILE — print sorted exported symbol names from an ELF file,
# without their version (foo@@VERS_1 prints as foo), each name once.
exports_of() {
  versioned_exports_of "$1" | sed 's/@.*//' | sort -u
}

# version_nodes_of FILE — print the version nodes an ELF file defines, sorted,
# without the BASE definition (its own name). Only the definition section
# counts: the needs section names other libraries' nodes.
version_nodes_of() {
  readelf -V -W "$1" 2>/dev/null | awk '
    /^Version definition section/ { indef = 1; next }
    /^Version (needs|symbols) section/ { indef = 0 }
    indef && /Name:/ && !/Flags: BASE/ { for (i = 1; i < NF; i++) if ($i == "Name:") print $(i + 1) }' | sort -u
}
