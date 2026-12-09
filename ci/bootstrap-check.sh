#!/bin/sh
# ci/bootstrap-check.sh: the tree is the template as it ships, or a port
# whose bootstrap (USAGE.md) is complete. A tree in between fails.
#
# ci/lib.sh decides which one this is: template mode lasts while its
# FFI_CRATE is a placeholder. In template mode every gate script prints SKIP
# and exits 0, so a port that a half-done bootstrap left there would pass
# every gate unchecked. This check is the one that fails it.
#
# In template mode:
#   - each placeholder (PLACEHOLDERS, below) still occurs in some file, and
#     no other token of that shape does, so that the list here and the table
#     in USAGE.md stay complete;
#   - the placeholder crates are in crates/.
# In a port:
#   - no placeholder is left in any file;
#   - no placeholder crate is left in crates/, Cargo.toml or Cargo.lock, and
#     crates/$FFI_CRATE is the package $FFI_CRATE;
#   - .chainguard/ci/env/dev.yaml installs the reference packages (LIB_PKG
#     and HEADER_PKG in ci/lib.sh), without which ci/abi.sh,
#     ci/header-check.sh and ci/install-check.sh skip their comparisons with
#     Wolfi's packages;
#   - LICENSE is not the template's Apache-2.0 text, unless Cargo.toml's
#     license names Apache-2.0.
# In both, some crate ships, so that the counter's shipped row, which
# verus/FLOOR holds to its figures, is not empty; the check skips where
# neither verus/count.toml nor .chainguard/ci/verus.yaml exists, as in
# the public copy. The crates and whether
# each ships are the counter's (verus/count.toml's [crates] dir and
# members, each manifest read as TOML with yq), and a self-test holds
# that reading to the counter's on planted trees. And every Rust
# toolchain package named in .chainguard/ is RUST_VER
# (ci/lib.sh), so the checks run on the toolchain the port declares, but
# the msrv check's (.chainguard/ci/test.yaml): that one is the toolchain
# Cargo.toml's rust-version names, no newer than RUST_VER. And
# .chainguard/ci/env/dev.yaml pins the verus, kani and theseus-proved-port
# packages exactly as .chainguard/ci/verus.yaml does, so that `make verus`
# and `make kani` in that environment run as the verus checks run them.
# Wolfi's verus and kani depend on one rust-1.NN stream, and the streams
# conflict, so that environment installs only when RUST_VER is the Verus
# stream: every check that runs in it (test, conformance, install and
# the rest with `environment: dev`) fails to provision for a port whose
# RUST_VER is not. A self-test holds the comparison to planted files in
# both YAML list forms.
#
#
# "Any file" in the placeholder scan is a file git lists: the tracked ones
# and the untracked ones git does not ignore (git ls-files --cached
# --others --exclude-standard, as scripts/copy-tree.sh lists a tree), so
# notes, logs and build outputs under .gitignore, .git/info/exclude or the
# global excludes are not read, and the verdict is the tree's, not the
# checkout's. Without git (the bootstrap check's environment), or in a tree
# that is not a repository's top (an unpacked archive), the scan reads
# every regular file but those under a directory named .git or target. A
# tree with a .git that git cannot read fails. A self-test holds both
# listings to planted trees.
#
# Customize: a port that keeps its reference packages in another environment
# file names it in env_file.
set -eu

. "$(dirname "$0")/lib.sh"

env_file=.chainguard/ci/env/dev.yaml

# The placeholders, without the two underscores on each side: written out in
# full, a name here would be replaced by the bootstrap like any other.
PLACEHOLDERS="PROJECT UPSTREAM UPSTREAM_VER SONAME SONAME_FULL LIB_PKG HEADER_PKG HEADER FFI_CRATE EXPORT_PREFIX RUST_VER ARCH_LIST MAINTAINERS LICENSE"
# The shape of a placeholder: capitals and digits, single underscores inside.
token='__[A-Z][A-Z0-9]*(_[A-Z0-9]+)*__'

cd "$REPO_ROOT"

# is_placeholder TOKEN: TOKEN is one of PLACEHOLDERS, underscores included.
is_placeholder() {
  for _name in $PLACEHOLDERS; do
    [ "$1" = "__${_name}__" ] && return 0
  done
  return 1
}

# installs FILE PACKAGE: FILE lists PACKAGE outside a comment, with or
# without a version constraint (name~1.2), in a block or a flow sequence.
installs() {
  awk -v want="$2" '
    { line = $0; sub(/#.*/, "", line)
      n = split(line, word, /[][ \t,"'\'']+/)
      for (i = 1; i <= n; i++) {
        name = word[i]; sub(/[~=<>].*/, "", name)
        if (name == want) found = 1
      } }
    END { exit !found }' "$1"
}

# list_mode: how the placeholder scan lists the current directory's files:
# git when it is the top of a work tree git reads, broken when git is
# installed but cannot read the .git here, and find otherwise (no git, or
# not a repository's top).
list_mode() {
  if ! command -v git >/dev/null 2>&1; then
    echo find
  elif _top=$(git rev-parse --show-toplevel 2>/dev/null); then
    if [ "$_top" = "$(pwd -P)" ]; then echo git; else echo find; fi
  elif [ -e .git ]; then
    echo broken
  else
    echo find
  fi
}

# placeholder_hits: every token of the placeholder shape in the current
# directory's files (list_mode), as FILE:TOKEN, sorted. In git mode a path
# the index lists but the work tree lacks, and a symbolic link, are not
# read, as find -type f reads neither. git lists a path without find's ./,
# so grep's options end at -- before the paths (a file named -notes.md is
# a file). It fails, with git's or grep's message, when git cannot list
# the files or grep cannot read one (a status above 1).
placeholder_hits() {
  case $(list_mode) in
    git)
      _list=$(mktemp)
      _found=$(mktemp)
      _rc=0
      git ls-files -z --cached --others --exclude-standard >"$_list" || _rc=$?
      if [ "$_rc" -eq 0 ]; then
        # xargs stops and fails when a batch exits 255: grep's status
        # above 1, an error, becomes that; 1, no match, does not.
        # shellcheck disable=SC2016 # expanded by the inner sh
        TOKEN=$token xargs -0 sh -c '
          n=$#
          for f; do if [ -f "$f" ] && [ ! -L "$f" ]; then set -- "$@" "$f"; fi; done
          shift "$n"
          [ "$#" -gt 0 ] || exit 0
          s=0; grep -oHE -- "$TOKEN" "$@" || s=$?
          [ "$s" -le 1 ] || exit 255' sh <"$_list" >"$_found" || _rc=$?
      fi
      [ "$_rc" -ne 0 ] || sort -u "$_found"
      rm -f "$_list" "$_found"
      return "$_rc"
      ;;
    find)
      find . \( -name .git -o -name target \) -prune -o -type f -exec grep -oHE "$token" {} + 2>/dev/null | sed 's|^\./||' | sort -u
      ;;
    *)
      echo "git cannot read the repository at $(pwd -P)" >&2
      return 1
      ;;
  esac
}

# ------------------------------------------------------------ placeholders
echo "=== Placeholders ==="
# Every token of the placeholder shape, as FILE:TOKEN, from the files git
# lists (the header).
if ! hits=$(placeholder_hits); then
  fail "the files to scan for placeholders could not be listed (the reason is above)"
  exit 1
fi
if [ "$TEMPLATE_MODE" -eq 1 ]; then
  tokens=$(printf '%s\n' "$hits" | sed 's/.*://' | sort -u)
  gone=
  for name in $PLACEHOLDERS; do
    printf '%s\n' "$tokens" | grep -qxF "__${name}__" || gone="$gone $name"
  done
  if [ -n "$gone" ]; then
    fail "FFI_CRATE in ci/lib.sh is still a placeholder, but these placeholders occur nowhere:$gone"
    info "a bootstrap that stopped half way: finish it (USAGE.md). In the template itself, a"
    info "placeholder nothing uses any more: drop it from PLACEHOLDERS here and from USAGE.md."
  fi
  for t in $tokens; do
    is_placeholder "$t" && continue
    fail "$t is not a placeholder this check knows: add its name to PLACEHOLDERS here and to the table in USAGE.md, or spell it differently"
    printf '%s\n' "$hits" | grep -F ":$t" | sed 's/:.*//; s/^/  /' | sort -u
  done
  finish && pass "template mode: all $(printf '%s\n' "$PLACEHOLDERS" | wc -w | tr -d ' ') placeholders are in place, and nothing else of their shape"
else
  left=
  for name in $PLACEHOLDERS; do
    files=$(printf '%s\n' "$hits" | grep -F ":__${name}__" | sed 's/:[^:]*$//' | sort -u || true)
    [ -n "$files" ] || continue
    left=1
    fail "the placeholder for $name is still in:"
    printf '%s\n' "$files" | sed 's/^/  /'
  done
  [ -n "$left" ] || pass "no placeholder is left"
fi

# Self-test: planted trees, each holding a token of the placeholder shape
# (spelled in pieces here, so that the scan above does not read it) in
# files git tracks, leaves untracked, ignores, or has deleted. Git in the
# plant reads only the plant's configuration: no system file, and a global
# one in scan_home whose core.excludesFile names global.md, so the
# caller's own excludes cannot change the verdict.
scan_plant=$(mktemp -d)
scan_home=$(mktemp -d)
scan_token=__"PLANTED"__
printf '[core]\n\texcludesFile = %s/excludes\n' "$scan_home" >"$scan_home/gitconfig"
printf 'global.md\n' >"$scan_home/excludes"
# in_plant COMMAND...: COMMAND in the plant, with git isolated as above.
in_plant() {
  (cd "$scan_plant" && unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR \
    && HOME=$scan_home XDG_CONFIG_HOME=$scan_home/xdg GIT_CONFIG_GLOBAL=$scan_home/gitconfig \
       GIT_CONFIG_NOSYSTEM=1 GIT_CEILING_DIRECTORIES=$(dirname "$scan_plant") \
    && export HOME XDG_CONFIG_HOME GIT_CONFIG_GLOBAL GIT_CONFIG_NOSYSTEM GIT_CEILING_DIRECTORIES \
    && "$@")
}
# expect_hits NAME WANT: placeholder_hits in the plant succeeds and gives
# the files WANT (space-separated, in the C locale's order).
expect_hits() {
  _rc=0
  _out=$(in_plant placeholder_hits) || _rc=$?
  _got=$(printf '%s\n' "$_out" | sed -n 's/:.*//p' | LC_ALL=C sort -u | tr '\n' ' ' | sed 's/ $//')
  if [ "$_rc" -ne 0 ]; then
    fail "self-test: $1: status: got = $_rc, want = 0"
  elif [ "$_got" = "$2" ]; then
    pass "self-test: $1"
  else
    fail "self-test: $1: got = '$_got', want = '$2'"
  fi
}
# plant_token FILE: FILE under the plant holds the planted token.
plant_token() {
  mkdir -p "$(dirname "$scan_plant/$1")"
  printf 'x %s y\n' "$scan_token" >"$scan_plant/$1"
}
plant_token tracked.md
plant_token notes/ignored.md
plant_token excluded.md
plant_token untracked.md
plant_token target/built.txt
plant_token global.md
plant_token -notes.md
printf 'notes/\n' >"$scan_plant/.gitignore"
expect_hits "no repository: every file but those under target/ is read" \
  "-notes.md excluded.md global.md notes/ignored.md tracked.md untracked.md"
if command -v git >/dev/null 2>&1; then
  plant_token gone.md
  # shellcheck disable=SC2016 # expanded by the inner sh
  if in_plant sh -c 'git init -q && printf "excluded.md\n" >>.git/info/exclude \
      && git add tracked.md gone.md .gitignore && rm gone.md'; then
    expect_hits "a repository: tracked and untracked files are read, a root file named -notes.md among them; ignored, excluded, globally excluded and deleted ones are not" \
      "-notes.md target/built.txt tracked.md untracked.md"
    # A grep that fails as on a file it cannot read (status 2), first on
    # PATH: a chmod 000 file does not do it for root.
    mkdir "$scan_home/bin"
    printf '#!/bin/sh\necho "grep: cannot read" >&2\nexit 2\n' >"$scan_home/bin/grep"
    chmod +x "$scan_home/bin/grep"
    if PATH=$scan_home/bin:$PATH in_plant placeholder_hits >/dev/null 2>&1; then
      fail "self-test: a grep error (status 2): status: got = 0, want = non-zero"
    else
      pass "self-test: a grep error (status 2) fails"
    fi
    rm -rf "$scan_plant/.git"
    printf 'gitdir: %s/nowhere\n' "$scan_plant" >"$scan_plant/.git"
    if in_plant placeholder_hits >/dev/null 2>&1; then
      fail "self-test: a .git that git cannot read: status: got = 0, want = non-zero"
    else
      pass "self-test: a .git that git cannot read fails"
    fi
  else
    fail "self-test: git could not plant a repository in $scan_plant"
  fi
else
  skip scan-self-test "git is not installed: the git listing is not tested here"
fi
rm -rf "$scan_plant" "$scan_home"

# ------------------------------------------------------------------ crates
echo "=== Crates ==="
stand_ins=$(find crates -maxdepth 1 -name 'placeholder-*' 2>/dev/null | sort || true)
if [ "$TEMPLATE_MODE" -eq 1 ]; then
  for crate in placeholder-core "$FFI_CRATE"; do
    if [ -f "crates/$crate/Cargo.toml" ]; then
      pass "crates/$crate stands in for the port's crates"
    else
      fail "crates/$crate is missing: template mode builds and checks the placeholder crates"
    fi
  done
else
  crates_ok=yes
  if [ -n "$stand_ins" ]; then
    crates_ok=
    fail "placeholder crates are still in crates/: replace them with the port's crates (USAGE.md)"
    printf '%s\n' "$stand_ins" | sed 's/^/  /'
  fi
  for f in Cargo.toml Cargo.lock; do
    if grep -q 'placeholder-' "$f" 2>/dev/null; then
      crates_ok=
      fail "$f still names a placeholder crate:"
      grep -n 'placeholder-' "$f" | sed 's/^/  /'
    fi
  done
  manifest="crates/$FFI_CRATE/Cargo.toml"
  if [ ! -f "$manifest" ]; then
    crates_ok=
    fail "$manifest not found: FFI_CRATE in ci/lib.sh names the crate that scripts/build.sh builds"
  elif ! grep -Eq "^[[:space:]]*name[[:space:]]*=[[:space:]]*\"$FFI_CRATE\"" "$manifest"; then
    crates_ok=
    fail "$manifest is not the package $FFI_CRATE (FFI_CRATE in ci/lib.sh)"
  fi
  [ -z "$crates_ok" ] || pass "crates/$FFI_CRATE is the FFI crate, and no placeholder crate is left"
fi

# ---------------------------------------------------------- shipped crates
echo "=== Shipped crates ==="
# The counter's rule (the kit's kit/count/README.md, "Configuration"):
# its crates are each subdirectory of [crates] dir with a src/, then each of
# [crates] members. A member's ships says whether it ships; without one,
# as for every dir crate, a crate ships unless its Cargo.toml, read as
# TOML, sets [package] publish = false. A manifest that is missing or does
# not parse ships, as the counter reads it.

# manifest_ships DIR: DIR/Cargo.toml does not set [package] publish = false.
manifest_ships() {
  [ "$(yq -p toml -o yaml '.package.publish' "$1/Cargo.toml" 2>/dev/null || true)" != false ]
}

# shipped_crates ROOT: each crate the counter ships under ROOT, by its
# directory under ROOT, one a line, read from ROOT/verus/count.toml. It
# succeeds whatever it ships, an unpublished crate included, and fails
# only when yq cannot read the configuration.
shipped_crates() {
  _cfg=$1/verus/count.toml
  _dir=$(yq -p toml -o yaml '.crates.dir // ""' "$_cfg") || return 1
  _members=$(yq -p toml -o yaml '.crates.members[] | .path + "	" + (.ships | tostring)' "$_cfg") || return 1
  if [ -n "$_dir" ]; then
    for _d in "$1/$_dir"/*/; do
      _d=${_d%/}
      [ -d "$_d/src" ] || continue
      if manifest_ships "$_d"; then printf '%s\n' "${_d#"$1"/}"; fi
    done
  fi
  while IFS='	' read -r _path _ships; do
    [ -n "$_path" ] || continue
    case $_ships in
      true) printf '%s\n' "$_path" ;;
      false) ;;
      *) if manifest_ships "$1/$_path"; then printf '%s\n' "$_path"; fi ;;
    esac
  done <<MEMBERS
$_members
MEMBERS
}

# counter_state ROOT: the counter check's verdict on ROOT, as one word
# on the first line (skip, no-yq, no-config, unparsable, unreadable,
# ships or none), then, for ships, the shipped crates one a line. The
# public copy leaves verus/ and .chainguard/ out, and with them the
# counter and the verus check that runs it, so a tree with neither
# verus/count.toml nor .chainguard/ci/verus.yaml skips; a tree with only
# one of them fails.
counter_state() {
  if [ ! -f "$1/verus/count.toml" ] && [ ! -f "$1/.chainguard/ci/verus.yaml" ]; then
    echo skip
  elif ! command -v yq >/dev/null 2>&1; then
    echo no-yq
  elif [ ! -f "$1/verus/count.toml" ]; then
    echo no-config
  elif ! yq -p toml -o yaml '.' "$1/verus/count.toml" >/dev/null 2>&1; then
    echo unparsable
  elif ! _shipped=$(shipped_crates "$1"); then
    echo unreadable
  elif [ -n "$_shipped" ]; then
    printf 'ships\n%s\n' "$_shipped"
  else
    echo none
  fi
}

state=$(counter_state "$REPO_ROOT")
case $state in
skip)
  skip counter "no verus/count.toml and no .chainguard/ci/verus.yaml" ;;
no-yq)
  fail "yq is not installed, so verus/count.toml and the crates' manifests cannot be read as TOML" ;;
no-config)
  fail "verus/count.toml not found: the counter's configuration names the crates it ships" ;;
unparsable)
  fail "verus/count.toml does not parse as TOML" ;;
unreadable)
  fail "yq could not read verus/count.toml's [crates]" ;;
ships*)
  pass "the counter's shipped row counts: $(printf '%s\n' "$state" | sed 1d | tr '\n' ' ')" ;;
*)
  fail "no crate ships, so the counter's shipped row is empty and verus/FLOOR measures nothing"
  info "delete publish = false from the [package] of each crate the port ships (USAGE.md, step 3),"
  info "or name the crate in verus/count.toml's [crates] members with ships = true" ;;
esac

# Self-test: planted trees, each with the crates the counter ships in it
# (its crates_come_from_the_configuration and
# publish_is_read_from_the_package_table tests).
if command -v yq >/dev/null 2>&1; then
  plant=$(mktemp -d)
  # plant_crate DIR MANIFEST: a crate at DIR under the plant, with
  # MANIFEST (printf's format) as its Cargo.toml.
  plant_crate() {
    mkdir -p "$plant/$1/src"
    # shellcheck disable=SC2059  # MANIFEST is a format, for its \n
    printf "$2" > "$plant/$1/Cargo.toml"
  }
  # expect_shipped NAME CONFIG WANT: with CONFIG (printf's format) as
  # verus/count.toml, shipped_crates succeeds and the plant ships WANT
  # (directories, space-separated).
  expect_shipped() {
    mkdir -p "$plant/verus"
    # shellcheck disable=SC2059
    printf "$2" > "$plant/verus/count.toml"
    _rc=0
    _out=$(shipped_crates "$plant") || _rc=$?
    _got=$(printf '%s' "$_out" | tr '\n' ' ')
    if [ "$_rc" -ne 0 ]; then
      fail "self-test: $1: status: got = $_rc, want = 0"
    elif [ "$_got" = "$3" ]; then
      pass "self-test: $1"
    else
      fail "self-test: $1: got = '$_got', want = '$3'"
    fi
  }
  plant_crate crates/a '[package]\nname = "a"\n'
  plant_crate crates/b '[package]\nname = "b"\npublish = false\n'
  plant_crate crates/c '[package]\ndescription = """\npublish = false\n"""\n'
  plant_crate crates/d 'package = { name = "d", publish = false }\n'
  plant_crate crates/e '[package]\nname = "e"\n\n[package.metadata]\npublish = false\n'
  plant_crate crates/f '[package\npublish = false\n'
  plant_crate crates/g '[package]\n# publish = false\n'
  mkdir -p "$plant/crates/notes"
  plant_crate other/m '[package]\nname = "m"\n'
  plant_crate other/n '[package]\nname = "n"\npublish = false\n'
  expect_shipped "dir: publish = false in [package] or an inline package table does not ship; a multi-line string, [package.metadata], a comment or an unparsed manifest does" \
    '[crates]\ndir = "crates"\n' "crates/a crates/c crates/e crates/f crates/g"
  expect_shipped "members only: a publishable crate under crates/ not named is not read" \
    '[crates]\nmembers = [{ name = "b", path = "crates/b", ships = false }]\n' ""
  expect_shipped "a member outside crates/ without ships ships by its manifest" \
    '[crates]\nmembers = [{ name = "m", path = "other/m" }, { name = "n", path = "other/n" }]\n' "other/m"
  expect_shipped "ships = true over publish = false, ships = false over a publishable manifest" \
    '[crates]\n[[crates.members]]\nname = "n"\npath = "other/n"\nships = true\n[[crates.members]]\nname = "m"\npath = "other/m"\nships = false\n' "other/n"
  expect_shipped "no [crates]" '[floor]\npath = "verus/FLOOR"\n' ""
  expect_shipped "dir and members, the last member unpublished: the crates before it stay, and the status is 0" \
    '[crates]\ndir = "crates"\nmembers = [{ name = "m", path = "other/m" }, { name = "n", path = "other/n" }]\n' \
    "crates/a crates/c crates/e crates/f crates/g other/m"
  printf '[crates\ndir = "crates"\n' > "$plant/verus/count.toml"
  if shipped_crates "$plant" >/dev/null 2>&1; then
    fail "self-test: an unparsable verus/count.toml: status: got = 0, want = non-zero"
  else
    pass "self-test: an unparsable verus/count.toml fails"
  fi
  rm -rf "$plant"

  # The counter check's verdict on planted trees: with neither file it
  # skips, with only the verus check it fails, with both it reads the
  # crates.
  # expect_state NAME ROOT WANT: counter_state ROOT prints WANT, its
  # lines joined by spaces.
  expect_state() {
    _got=$(counter_state "$2" | tr '\n' ' ')
    if [ "$_got" = "$3 " ]; then
      pass "self-test: $1"
    else
      fail "self-test: $1: got = '$_got', want = '$3 '"
    fi
  }
  plant=$(mktemp -d)
  expect_state "neither verus/count.toml nor .chainguard/ci/verus.yaml skips" "$plant" skip
  mkdir -p "$plant/.chainguard/ci"
  : > "$plant/.chainguard/ci/verus.yaml"
  expect_state ".chainguard/ci/verus.yaml without verus/count.toml fails" "$plant" no-config
  mkdir -p "$plant/verus"
  printf '[crates]\ndir = "crates"\n' > "$plant/verus/count.toml"
  plant_crate crates/a '[package]\nname = "a"\n'
  expect_state "both files read the crates" "$plant" "ships crates/a"
  rm -rf "$plant"
fi

# ---------------------------------------------------------- Rust toolchain
echo "=== Rust toolchain ==="
case $RUST_VER in
  rust-[0-9]*.[0-9]*) rust_ok=yes ;;
  *) rust_ok=; fail "RUST_VER in ci/lib.sh is '$RUST_VER', not a Wolfi toolchain package such as rust-1.99" ;;
esac
# Every toolchain package the check environments name, as
# FILE:LINE: PACKAGE, comments left out. A package of the msrv check in
# $msrv_file ends in " msrv": it builds with the toolchain Cargo.toml's
# rust-version names, which may trail RUST_VER once the toolchain moves on
# (the msrv entry of .chainguard/deps.yaml moves the two together).
msrv_file=.chainguard/ci/test.yaml
toolchains=$(find .chainguard -type f -name '*.yaml' -exec awk -v msrv_file="$msrv_file" '
  FNR == 1 { check = "" }
  { line = $0; sub(/#.*/, "", line)
    if (line ~ /^[^ \t]/) check = ""
    else if (match(line, /^  [a-z][a-z0-9_-]*:/)) check = substr(line, 3, RLENGTH - 3)
    tag = (FILENAME == msrv_file && check == "msrv") ? " msrv" : ""
    while (match(line, /rust-[0-9]+\.[0-9]+/)) {
      printf "%s:%d: %s%s\n", FILENAME, FNR, substr(line, RSTART, RLENGTH), tag
      line = substr(line, RSTART + RLENGTH)
    } }' {} + | sort)
msrv=$(awk -F'"' '/^[[:space:]]*rust-version[[:space:]]*=/ { print $2; exit }' Cargo.toml)

# version_le A B: version A (1.NN) is no newer than version B.
version_le() {
  awk -v a="$1" -v b="$2" 'BEGIN {
    split(a, x, "."); split(b, y, ".")
    exit !((x[1] + 0 < y[1] + 0) || (x[1] + 0 == y[1] + 0 && x[2] + 0 <= y[2] + 0)) }'
}

if [ -z "$rust_ok" ]; then :
elif [ -z "$toolchains" ]; then
  skip toolchain "no Rust toolchain package is named in .chainguard/"
else
  others=$(printf '%s\n' "$toolchains" | grep -v ' msrv$' | grep -v ": $RUST_VER\$" || true)
  if [ -n "$others" ]; then
    fail "these environments are not on $RUST_VER (RUST_VER in ci/lib.sh):"
    printf '%s\n' "$others" | sed 's/^/  /'
  else
    pass "every environment in .chainguard/ but the msrv check's is on $RUST_VER"
  fi
  msrv_lines=$(printf '%s\n' "$toolchains" | grep ' msrv$' | sed 's/ msrv$//' || true)
  if [ -n "$msrv_lines" ]; then
    wrong=$(printf '%s\n' "$msrv_lines" | grep -v ": rust-$msrv\$" || true)
    if [ -z "$msrv" ]; then
      fail "Cargo.toml declares no rust-version for the msrv check ($msrv_file) to build with"
    elif [ -n "$wrong" ]; then
      fail "the msrv check ($msrv_file) is not on rust-$msrv, the rust-version Cargo.toml declares:"
      printf '%s\n' "$wrong" | sed 's/^/  /'
    elif ! version_le "$msrv" "${RUST_VER#rust-}"; then
      fail "Cargo.toml's rust-version $msrv is newer than $RUST_VER (RUST_VER in ci/lib.sh)"
    else
      pass "the msrv check ($msrv_file) is on rust-$msrv, Cargo.toml's rust-version, no newer than $RUST_VER"
    fi
  fi
fi

# ------------------------------------------------------------- proof tools
echo "=== Proof tools in the development environment ==="
verus_file=.chainguard/ci/verus.yaml
# proof_pins FILE: the verus, kani and theseus-proved-port pins FILE
# names (NAME~VERSION), sorted, comments left out.
proof_pins() {
  awk '{ line = $0; sub(/#.*/, "", line)
      n = split(line, word, /[][ \t,"'\'']+/)
      for (i = 1; i <= n; i++) if (word[i] ~ /^(verus|kani|theseus-proved-port)~/) print word[i] }' "$1" | sort -u
}
# proof_tools VERUS_FILE ENV_FILE: the verdict on ENV_FILE pinning the
# proof tools as VERUS_FILE does, as a pass, a fail or a skip.
proof_tools() {
  if [ ! -f "$1" ]; then
    skip proof-tools "no $1"
  elif [ ! -f "$2" ]; then
    fail "$2 not found: the development environment, which pins the proof tools as $1 does"
  else
    _want=$(proof_pins "$1")
    _have=$(proof_pins "$2")
    _missing=$(only_in "$_want" "$_have")
    _extra=$(only_in "$_have" "$_want")
    if [ -z "$_want" ]; then
      skip proof-tools "$1 pins no verus, kani or theseus-proved-port"
    elif [ -n "$_missing$_extra" ]; then
      fail "$2 does not pin the proof tools as $1 does:"
      [ -z "$_missing" ] || printf '%s\n' "$_missing" | sed "s|^|  only in $1: |"
      [ -z "$_extra" ] || printf '%s\n' "$_extra" | sed "s|^|  only in $2: |"
    else
      pass "$2 pins the proof tools as $1 does: $(printf '%s\n' "$_want" | paste -sd ' ' -)"
    fi
  fi
}
proof_tools "$verus_file" "$env_file"

# Self-test: planted pairs, verus.yaml's flow list against dev.yaml's
# block list. Each verdict runs in a subshell, so its pass or fail is read
# from its status and does not count here.
pins_plant=$(mktemp -d)
# expect_pins NAME WANT DEV-YAML: proof_tools on the planted verus.yaml and
# DEV-YAML (printf format) passes (WANT=pass) or fails (WANT=fail).
expect_pins() {
  # shellcheck disable=SC2059  # the planted file is the format
  printf "$3" > "$pins_plant/dev.yaml"
  _rc=0
  # fail_count is lib.sh's, which fail and finish read: reset in the
  # subshell so the planted verdict alone decides its status.
  # shellcheck disable=SC2034
  _out=$(fail_count=0; proof_tools "$pins_plant/verus.yaml" "$pins_plant/dev.yaml"; finish) || _rc=$?
  case $2,$_rc in
    pass,0|fail,[1-9]*) pass "self-test: $1" ;;
    *) fail "self-test: $1: got = exit $_rc, want = $2"; printf '%s\n' "$_out" | sed 's/^/  /' ;;
  esac
}
printf 'environment:\n  # kani~0.1.0 in a comment is not a pin\n  packages: [verus~0.2026.10.18, kani~0.68.0, theseus-proved-port~0.3.0, build-base, "make"]\n' > "$pins_plant/verus.yaml"
expect_pins "the same pins, in a block list" pass \
  'environment:\n  packages:\n    - rust-1.99\n    - theseus-proved-port~0.3.0\n    # - kani~0.67.0\n    - verus~0.2026.10.18\n    - kani~0.68.0\n'
expect_pins "a mismatched kani pin (kani~0.67.0)" fail \
  'environment:\n  packages:\n    - theseus-proved-port~0.3.0\n    - verus~0.2026.10.18\n    - kani~0.67.0\n'
expect_pins "no verus pin" fail \
  'environment:\n  packages:\n    - theseus-proved-port~0.3.0\n    - kani~0.68.0\n'
expect_pins "a pin verus.yaml lacks" fail \
  'environment:\n  packages:\n    - theseus-proved-port~0.3.0\n    - verus~0.2026.10.18\n    - kani~0.68.0\n    - verus~0.2026.11.01\n'
rm -rf "$pins_plant"

if [ "$TEMPLATE_MODE" -eq 1 ]; then
  finish
  exit
fi

# ------------------------------------------------------ reference packages
echo "=== Reference packages ==="
if [ ! -f "$env_file" ]; then
  fail "$env_file not found: the environment that installs Wolfi's $LIB_PKG and $HEADER_PKG"
else
  for var in LIB_PKG HEADER_PKG; do
    eval "pkg=\$$var"
    if [ -z "$pkg" ]; then
      fail "$var is empty in ci/lib.sh"
    elif installs "$env_file" "$pkg"; then
      pass "$env_file installs $pkg ($var)"
    else
      fail "$env_file does not install $pkg ($var in ci/lib.sh): without it the comparisons with Wolfi's package print SKIP"
    fi
  done
fi

# ----------------------------------------------------------------- license
echo "=== License ==="
declared=$(awk -F'"' '/^[[:space:]]*license[[:space:]]*=/ { print $2; exit }' Cargo.toml)
if [ -z "$declared" ]; then
  fail "Cargo.toml declares no license"
elif [ ! -f LICENSE ]; then
  fail "LICENSE not found (Cargo.toml declares $declared)"
elif head -n 5 LICENSE | grep -q 'Apache License' && ! printf '%s\n' "$declared" | grep -q 'Apache-2\.0'; then
  fail "LICENSE is still the template's Apache-2.0 text, but Cargo.toml declares $declared: replace LICENSE with that license's text"
else
  pass "Cargo.toml declares $declared, and LICENSE is not left over from the template"
fi

finish
