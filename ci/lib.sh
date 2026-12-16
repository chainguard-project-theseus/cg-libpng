#!/bin/sh
# ci/lib.sh — shared helpers for CI scripts.
#
# Source this file at the top of other ci/*.sh scripts:
#   . "$(dirname "$0")/lib.sh"
set -eu

# ------------------------------------------------------------------- paths

# No CDPATH of the caller's, here or in a script that sources this file:
# with one, cd looks a relative directory up under its entries first and
# writes the directory it found to stdout, so $(cd DIR && pwd) would hold
# two lines, or name a directory of another tree (ci/lib-test.sh).
unset CDPATH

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
# (x=$(with_list ...)) stops under set -e when awk fails. Where the file
# cannot be made (a TMPDIR that names no directory, or one the user cannot
# write to) or B cannot be written to it (a full filesystem), the function
# says so on stderr and returns 1 before awk runs: set -e does not stop it
# inside a command substitution in every shell, and awk would read A
# alone, as B, and print nothing, so only_in would report no difference.
# Under a relative TMPDIR the file's path is relative too, and begins with
# TMPDIR's text: as an operand, awk would read a path such as
# a=b/tmp.XXXXXX as an assignment, not a file, and take A, from stdin, as
# B, and rm would read one that begins with a dash as options. So awk
# reads B by the name in its environment, where no text is an assignment,
# and rm gets -- before it. Neither adds to the path, which may already be
# as long as the system takes. A list awk cannot open ends it with status
# 2 before it reads A.
with_list() {
  _list=$(mktemp) || {
    echo "with_list: mktemp failed: no temporary file for the list" >&2
    return 1
  }
  printf '%s\n' "$1" >"$_list" || {
    rm -f -- "$_list"
    echo "with_list: cannot write the list to $_list" >&2
    return 1
  }
  _rc=0
  printf '%s\n' "$3" | WITH_LIST_FILE=$_list awk '
    BEGIN {
      while ((_wl_r = (getline _wl_line < ENVIRON["WITH_LIST_FILE"])) > 0) s[_wl_line] = 1
      if (_wl_r < 0) {
        print "with_list: awk cannot read the list in " ENVIRON["WITH_LIST_FILE"] | "cat >&2"
        exit 2
      }
    }
    '"$2" || _rc=$?
  rm -f -- "$_list"
  return "$_rc"
}

# only_in A B: the non-blank lines of A that are not lines of B, sorted. A and
# B are newline-separated lists, in any order.
only_in() {
  _only=$(with_list "$2" 'NF && !($0 in s)' "$1") || return
  [ -z "$_only" ] || printf '%s\n' "$_only" | sort -u
}

# ------------------------------------------------------------ filesystems

# noexec_dir [MOUNTS [MOUNTINFO]]: make a directory on a filesystem that is
# mounted noexec, and print its path; status 1, with nothing made, when MOUNTS
# names no such filesystem whose mount point this user can write to. MOUNTS is
# /proc/mounts and MOUNTINFO /proc/self/mountinfo, or files of such lines that
# a test of this function gives (ci/lib-test.sh). Only a tmpfs, ext2 to ext4,
# xfs and btrfs count, so that a test plants nothing on a filesystem of another
# kind: the kernel's own interfaces (proc, sysfs, the cgroup ones) take no
# file, or make something else of a new directory, and a vfat, as a boot
# partition is, need not show the x bits that chmod sets and takes no backslash
# in a name. The directory is probed: a script in it, made executable, does not
# run. It is for a test of what a script does with the programs it writes there
# (the tests of the scripts' stand-ins), and the caller removes it.
# For root, who may write on every filesystem that is not mounted read-only, a
# mount point counts only where it, or a directory above it in its path as
# written on the same filesystem, lets every user write in it and look it up
# and has the sticky bit, as /dev/shm and /tmp do: so a test run as root plants
# nothing on a filesystem of the system, such as a /run mounted noexec, where
# no other user could. The walk up stops at the first directory on another
# filesystem: a sticky /tmp above a private mount at /tmp/private/cache does
# not make that mount one others may write on. Nor does it pass a directory
# that MOUNTINFO names as a mount point, as the system's own mounts are: such a
# one counts only by its own mode, so a bind mount from a sticky /tmp, on the
# same filesystem, counts no more than a mount of its own (where MOUNTINFO
# cannot be read, every one is taken for such). Every directory on the mount
# point's own path, from it up to / itself, must let every user look it up: a
# sticky mount below a private directory is not one others reach. The walk up
# is for the lists of directories below a directory this function made that the
# tests give. A user whose id fails or gives no number is taken for root.
# The function runs in a subshell of its own, whose traps remove the
# directory it made where a signal ends it before it has printed the path:
# dash and busybox sh would not, and the caller does not know the path yet.
# mktemp runs where those signals are ignored, so that it prints the path
# of what it made and the trap, which runs once the substitution has ended,
# finds it. A signal does not stop that mktemp: it makes one directory and
# ends, and the signal ends noexec_dir after it.
noexec_dir() (
  _nx_mounts=${1:-/proc/mounts}
  _nx_info=${2:-/proc/self/mountinfo}
  _nx_nl='
'
  _nx_tab=$(printf '\t')
  [ -r "$_nx_mounts" ] || return 1
  _nx_dir=
  trap '[ -z "$_nx_dir" ] || rm -rf "$_nx_dir"; exit 129' HUP
  trap '[ -z "$_nx_dir" ] || rm -rf "$_nx_dir"; exit 130' INT
  trap '[ -z "$_nx_dir" ] || rm -rf "$_nx_dir"; exit 143' TERM
  _nx_root=
  _nx_uid=$(id -u 2>/dev/null) || _nx_uid=
  case $_nx_uid in '' | *[!0-9]* | 0) _nx_root=yes ;; esac
  while read -r _nx_dev _nx_at _nx_type _nx_opts _nx_rest; do
    case ,$_nx_opts, in *,noexec,*) ;; *) continue ;; esac
    case $_nx_type in tmpfs | ext[234] | xfs | btrfs) ;; *) continue ;; esac
    # A space, a tab, a newline and a backslash in a mount point are written
    # as a backslash and the character's three octal digits. For %b, printf
    # reads a code that has a 0 before its digits, and only then leaves a
    # digit of the name that follows the code alone: so sed puts the 0
    # there. The full stop keeps a newline at the end of the name, which a
    # command substitution would drop.
    case $_nx_at in
      *\\*)
        _nx_at=$(printf '%s\n' "$_nx_at" | sed 's/\\\([0-7][0-7][0-7]\)/\\0\1/g')
        _nx_at=$(printf '%b.' "$_nx_at")
        _nx_at=${_nx_at%.}
        ;;
    esac
    if [ ! -d "$_nx_at" ] || [ ! -w "$_nx_at" ]; then continue; fi
    if [ -n "$_nx_root" ]; then
      _nx_up=$_nx_at _nx_shared=
      _nx_fs=$(stat -L -c %d "$_nx_at" 2>/dev/null) || _nx_fs=
      # The mount point's own path, as MOUNTINFO writes one in its fifth
      # field: the full stop keeps a newline at its end, and the newline
      # printf adds keeps it for sed, which reads one as a line's end.
      _nx_alone=
      _nx_phys=
      if _nx_key=$(cd -P -- "$_nx_at" && pwd -P && echo .); then
        _nx_key=${_nx_key%.}
        _nx_phys=${_nx_key%"$_nx_nl"}
        _nx_key=$(printf '%s\n' "$_nx_phys" | sed -e ':a' -e '$!N' -e '$!ba' \
          -e 's/\\/\\134/g' -e 's/ /\\040/g' -e "s/$_nx_tab/\\\\011/g" -e 's/\n/\\012/g')
        if _NX_KEY=$_nx_key awk '$5 == ENVIRON["_NX_KEY"] { f = 1 } END { exit !f }' "$_nx_info" 2>/dev/null; then
          _nx_alone=yes
        else
          [ "$?" -eq 1 ] || _nx_alone=yes
        fi
      else
        _nx_alone=yes
      fi
      while [ -n "$_nx_up" ] && [ -n "$_nx_fs" ]; do
        [ "$(stat -L -c %d "$_nx_up" 2>/dev/null)" = "$_nx_fs" ] || break
        if [ -n "$(find "$_nx_up" -prune -type d -perm -1003 2>/dev/null)" ]; then
          _nx_shared=yes
          break
        fi
        [ -z "$_nx_alone" ] || break
        case $_nx_up in */*) _nx_up=${_nx_up%/*} ;; *) _nx_up= ;; esac
      done
      _nx_p=$_nx_phys
      [ -n "$_nx_p" ] || _nx_shared=
      while [ -n "$_nx_shared" ] && [ -n "$_nx_p" ]; do
        [ -n "$(find "$_nx_p" -prune -perm -0001 2>/dev/null)" ] || _nx_shared=
        case $_nx_p in
          / | [!/]*) _nx_p= ;;
          *)
            _nx_p=${_nx_p%/*}
            _nx_p=${_nx_p:-/}
            ;;
        esac
      done
      [ -n "$_nx_shared" ] || continue
    fi
    _nx_dir=$(trap '' HUP INT TERM; mktemp -d "$_nx_at/noexec.XXXXXX" 2>/dev/null) || continue
    if { printf '#!/bin/sh\n' >"$_nx_dir/probe" && chmod u+x "$_nx_dir/probe"; } 2>/dev/null \
        && ! "$_nx_dir/probe" >/dev/null 2>&1 </dev/null; then
      rm -f "$_nx_dir/probe"
      printf '%s\n' "$_nx_dir"
      return 0
    fi
    rm -rf "$_nx_dir"
    _nx_dir=
  done <"$_nx_mounts"
  return 1
)

# ------------------------------------------------------------ an sh on PATH

# blind_sh FILE: write FILE, a program for a test to put first on PATH under
# the name sh: an sh that does not find what lies below the directory
# $BLIND_BELOW, which whoever calls it exports. It starts the first sh
# after itself on PATH that can be started, as a shell that is asked for sh
# does, with its own arguments and with a PATH that has not the entries
# below $BLIND_BELOW; an sh below that directory is not started either.
# Its status is 127 where no sh after it can be started, and where it was
# not found on PATH itself. An entry is its own where it is the
# directory of $0 as written, or where its sh is the same file as $0: so
# it finds itself through an empty or a relative entry too, where $0 is
# sh or ./sh, and an entry that names its directory again under another
# name is not one after it. Each sh is tried with `-c :` first: one with
# its x bits on a filesystem mounted noexec cannot be started, and busybox
# sh and dash still name it for `command -v`. An entry of PATH is read
# whole, as a directory's name: busybox sh and dash pass over one with
# %builtin or %func in it, so where PATH has such an entry they may start
# another sh than this one does. The colon after $PATH lets the first loop
# end, and keeps an empty entry at its end. It is for a test of what a
# script does where the shell it is started in finds a program and the sh
# that runs its commands does not (the tests of the scripts' stand-ins).
blind_sh() {
  cat >"$1" <<'EOF'
#!/bin/sh
_all=$PATH: _kept= _after= _past=
while [ -n "$_all" ]; do
  _d=${_all%%:*} _all=${_all#*:}
  case $_d in "${BLIND_BELOW:?}"/*) continue ;; esac
  _kept=$_kept$_d:
  if [ "$_d" = "${0%/*}" ] || [ "${_d:-.}/sh" -ef "$0" ]; then
    _past=yes
  elif [ -n "$_past" ]; then
    _after=$_after$_d:
  fi
done
PATH=${_kept%:}
while [ -n "$_after" ]; do
  _d=${_after%%:*} _after=${_after#*:}
  "${_d:-.}/sh" -c : >/dev/null 2>&1 </dev/null || continue
  exec "${_d:-.}/sh" "$@"
done
exit 127
EOF
  chmod +x "$1"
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
