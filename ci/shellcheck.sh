#!/bin/sh
# ci/shellcheck.sh: lint every *.sh in the tree (the lint / shellcheck
# check, and `make lint`), so a script a port adds anywhere (bench/run.sh,
# fuzz/, tests/consumers/) is linted without a new glob. find, not git,
# lists them (the check has no git): it skips .git and the build output
# .gitignore names (target/ at any depth, fuzz/corpus, fuzz/artifacts,
# dist); keep that list in step with .gitignore. It also skips
# tests/upstream/src, where tests/upstream/README.md has a port vendor
# upstream's test source: upstream's scripts there are written for
# upstream's own test setup, and a port does not edit them to suit this
# lint. A port's own scripts go beside src/, in tests/upstream, or
# elsewhere, where they are linted. Other untracked files in a local
# checkout are linted too; the check runs on a clean copy of the tree.
# The program comes from the environment: the check's packages pin it
# (.chainguard/ci/lint.yaml), as .chainguard/ci/env/dev.yaml does for a
# session.
#
# The self-test at the end plants trees and checks the listing and the lint
# on them. Then it starts this script once more, without the lint of the
# tree (--no-tree-lint), under what a caller may have set: a relative
# TMPDIR, LIB_REPO_ROOT=. and CDPATH=.; that run starts it a third time,
# its self-test cases alone (--cases-only).
set -eu
tree_lint=1 rerun=1
case ${1:-} in
--no-tree-lint) tree_lint='' ;;
--cases-only) tree_lint='' rerun='' ;;
esac

. "$(dirname "$0")/lib.sh"

# This script, by an absolute path, for the next run, which starts in
# another directory: REPO_ROOT may be relative (LIB_REPO_ROOT). After
# ci/lib.sh, which clears the caller's CDPATH. Physical (-P): through a
# link and .., the directory sh opened the script in, as the kernel
# resolves the path, is not the one a logical cd names.
self=$(cd -P "$(dirname "$0")" && pwd -P)/${0##*/}

# list_scripts DIR: print the *.sh files under DIR, one ./path per line,
# sorted. Fails when find fails or finds none.
list_scripts() {
  _files=$(cd "$1" && find . \( -name .git -o -name target \
    -o -path ./fuzz/corpus -o -path ./fuzz/artifacts -o -path ./dist \
    -o -path ./tests/upstream/src \) \
    -prune -o -type f -name '*.sh' -print) || return 1
  if [ -z "$_files" ]; then
    echo "ci/shellcheck.sh: no *.sh files found under $1" >&2
    return 1
  fi
  printf '%s\n' "$_files" | sort
}

# lint_tree DIR: shellcheck -S warning every file list_scripts DIR prints.
lint_tree() {
  _files=$(list_scripts "$1") || return 1
  # One path per line: split on newlines only, and no globbing.
  (
    cd "$1" || exit 1
    IFS='
'
    set -f
    # shellcheck disable=SC2086 # one word per path
    shellcheck -S warning $_files
  )
}

shellcheck --version
if [ -n "$tree_lint" ]; then
  if lint_tree "$REPO_ROOT"; then
    pass "shellcheck -S warning over every *.sh in the tree, build output and tests/upstream/src excepted"
  else
    fail "shellcheck found warnings, or listed no files (above)"
  fi
fi

# --------------------------------------------------------------- self-test
echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
tree=$plant/tree
mkdir -p "$plant/empty"
# put PATH LINE...: plant LINE... as $tree/PATH.
put() {
  mkdir -p "$(dirname "$tree/$1")"
  _path=$1
  shift
  printf '%s\n' "$@" > "$tree/$_path"
}
clean='#!/bin/sh'
bad='#!/bin/sh
unused=1'
# Listed: clean scripts anywhere outside the pruned directories. A nested
# checkout's .git file prunes only itself, so its sibling is listed. Beside
# upstream's test source, tests/upstream itself is the port's.
for f in bench/run.sh tests/consumers/x/run.sh ci/a.sh crates/w/x.sh \
  tests/upstream/run.sh; do
  put "$f" "$clean"
done
put crates/w/.git 'gitdir: /elsewhere'
# Pruned: scripts with a warning, which the lint below must not see.
for f in target/a.sh crates/c/target/b.sh fuzz/corpus/c.sh \
  fuzz/artifacts/d.sh dist/e.sh .git/hooks/f.sh tests/upstream/src/g.sh \
  tests/upstream/src/tests/h.sh; do
  put "$f" "$bad"
done
list=$(list_scripts "$tree")
# expect NAME WANT PATH: check that PATH is (listed) or is not (unlisted)
# in the listing of $tree.
expect() {
  if printf '%s\n' "$list" | grep -qxF "./$3"; then _got=listed; else _got=unlisted; fi
  if [ "$_got" = "$2" ]; then
    pass "self-test: $1: $2"
  else
    fail "self-test: $1: got = $_got, want = $2"
  fi
}
expect "a bench runner" listed bench/run.sh
expect "a consumer runner" listed tests/consumers/x/run.sh
expect "a ci script" listed ci/a.sh
expect "beside a nested checkout's .git file" listed crates/w/x.sh
expect "under target" unlisted target/a.sh
expect "under a nested crate's target" unlisted crates/c/target/b.sh
expect "under fuzz/corpus" unlisted fuzz/corpus/c.sh
expect "under fuzz/artifacts" unlisted fuzz/artifacts/d.sh
expect "under dist" unlisted dist/e.sh
expect "under .git" unlisted .git/hooks/f.sh
expect "beside upstream's test source" listed tests/upstream/run.sh
expect "under tests/upstream/src" unlisted tests/upstream/src/g.sh
expect "deeper under tests/upstream/src" unlisted tests/upstream/src/tests/h.sh
if [ "$(printf '%s\n' "$list" | wc -l)" -eq 5 ]; then
  pass "self-test: exactly the five planted scripts are listed"
else
  fail "self-test: listed $(printf '%s\n' "$list" | wc -l) files, want 5"
fi
if list_scripts "$plant/empty" >/dev/null 2>&1; then
  fail "self-test: an empty tree passes"
else
  pass "self-test: an empty tree fails"
fi
# A find that lists a script and fails: the listing fails all the same. A
# function, not a program on PATH, which the shell would pass over for the
# host's find where the scratch directory is mounted noexec, or where
# TMPDIR is relative and list_scripts has changed directory.
if (find() { echo ./a.sh; return 1; } && list_scripts "$tree" >/dev/null 2>&1); then
  fail "self-test: a failing find passes"
else
  pass "self-test: a failing find fails"
fi
if lint_tree "$tree" >/dev/null 2>&1; then
  pass "self-test: the plant lints clean (the pruned warnings are unseen)"
else
  fail "self-test: the plant does not lint clean"
fi
put bench/run.sh "$bad"
if lint_tree "$tree" >/dev/null 2>&1; then
  fail "self-test: a warning in bench/run.sh passes"
else
  pass "self-test: a warning in bench/run.sh fails"
fi

# entries DIR: the names in DIR, as ./name, sorted, on one line; fails
# when DIR cannot be listed, which a caller reports, never as empty. find,
# not ls, whose output a caller's QUOTING_STYLE changes. Each stage's
# status is checked on its own (a pipeline returns only its last one's),
# and the lines are joined in the shell. A subshell, so that set -f and
# IFS stay inside it.
entries() (
  _e=$(cd "$1" && find . ! -name . -prune -print) || exit 1
  _s=$(printf '%s\n' "$_e" | sort) || exit 1
  set -f
  IFS='
'
  _j=''
  for _n in $_s; do
    _j=${_j:+$_j }$_n
  done
  printf '%s\n' "$_j"
)
mkdir "$plant/two"
: >"$plant/two/b"
: >"$plant/two/a"
_got=$(entries "$plant/two") || _got='(cannot be listed)'
if [ "$_got" = "./a ./b" ]; then
  pass "self-test: a listing gives the names, sorted, on one line"
else
  fail "self-test: a listing: got = '$_got'; want = './a ./b'"
fi
# A listing whose find fails fails, also where find printed a name.
if (find() { echo ./x; return 1; } && entries "$plant/empty" >/dev/null 2>&1); then
  fail "self-test: a listing whose find fails passes"
else
  pass "self-test: a listing whose find fails fails"
fi
# A listing whose sort fails fails, also where sort printed nothing.
if (sort() { cat >/dev/null; return 1; } && entries "$plant/two" >/dev/null 2>&1); then
  fail "self-test: a listing whose sort fails passes"
else
  pass "self-test: a listing whose sort fails fails"
fi
# link_or_skip TARGET LINK WHAT: make LINK a symbolic link to the
# directory TARGET, and check that TARGET's shellcheck.sh can be read
# through it. Where either fails (a TMPDIR on VFAT, or mounted
# nosymfollow), remove LINK, print SKIP WHAT and fail.
link_or_skip() {
  if ln -s "$1" "$2" 2>/dev/null && [ -r "$2/shellcheck.sh" ]; then
    return 0
  fi
  rm -f "$2"
  skip "$3" "(no symbolic link to $1 can be made at $2 and followed, under TMPDIR)"
  return 1
}
# unusable NAME TARGET LINK: link_or_skip TARGET LINK gives SKIP, fails,
# and leaves nothing in $plant/links. Without colours: ci/lib.sh sets them
# where this script's output is a terminal, and they would come before
# SKIP.
unusable() {
  # shellcheck disable=SC2034 # read by skip (ci/lib.sh)
  if _out=$(YELLOW='' NC='' && link_or_skip "$2" "$3" probe); then
    fail "self-test: $1: link_or_skip passes"
    return
  fi
  _left=$(entries "$plant/links") || _left='(cannot be listed)'
  if printf '%s\n' "$_out" | grep -q '^SKIP probe (no symbolic link' &&
    [ -z "$_left" ]; then
    pass "self-test: $1: SKIP, and nothing left"
  else
    fail "self-test: $1: got = '$_out' and '$_left' left; want = a SKIP line and nothing left"
  fi
}
mkdir "$plant/links"
unusable "a link that cannot be made" "$plant/empty" "$plant/links/none/lnk"
unusable "a link that cannot be followed" "$plant/nowhere" "$plant/links/lnk"

if [ -n "$rerun" ] && [ -n "$tree_lint" ]; then
  echo "=== ci/shellcheck.sh itself, under what a caller may have set ==="
  # It starts in a directory that holds lnk, a link to this script's
  # directory, and an empty ci, and is started as lnk/../ci/shellcheck.sh:
  # sh opens this script through the link, while a logical cd of that
  # path names the empty ci, and CDPATH applies to it (no leading ./).
  # LIB_REPO_ROOT=. names that directory as the tree, and the relative
  # TMPDIR makes mktemp name the self-test's directories by relative
  # paths, both there and in the run it starts.
  what="self-test: under a relative TMPDIR, LIB_REPO_ROOT=. and CDPATH=., started through a link and .."
  mkdir "$plant/caller" "$plant/caller/ci"
  if link_or_skip "$(dirname "$self")" "$plant/caller/lnk" "$what"; then
    rc=0
    out=$(cd "$plant/caller" && LIB_REPO_ROOT=. CDPATH=. TMPDIR=. sh lnk/../ci/shellcheck.sh --no-tree-lint 2>&1 < /dev/null) || rc=$?
    left=$(entries "$plant/caller") || left='(cannot be listed)'
    left_ci=$(entries "$plant/caller/ci") || left_ci='(cannot be listed)'
    if [ "$rc" -eq 0 ] && ! printf '%s\n' "$out" | grep -q '^FAIL' &&
      printf '%s\n' "$out" | grep -qxF 'PASS self-test: a failing find fails' &&
      printf '%s\n' "$out" | grep -qxF 'PASS self-test: its cases alone, started from another directory, pass and leave nothing there' &&
      [ "$left" = "./ci ./lnk" ] && [ -z "$left_ci" ]; then
      pass "$what: it passes, and leaves nothing where it was started"
    else
      fail "$what: got = exit $rc, '$left' there and '$left_ci' in ci; want = exit 0, no FAIL, the PASS lines of the failing find and of its own run, and only ci (empty) and lnk there"
      printf '%s\n' "$out" | grep -v '^PASS' | sed 's/^/  /'
    fi
  fi
elif [ -n "$rerun" ]; then
  mkdir "$plant/caller"
  rc=0
  out=$(cd "$plant/caller" && env -u LIB_REPO_ROOT sh "$self" --cases-only 2>&1 < /dev/null) || rc=$?
  left=$(entries "$plant/caller") || left='(cannot be listed)'
  if [ "$rc" -eq 0 ] && ! printf '%s\n' "$out" | grep -q '^FAIL' &&
    printf '%s\n' "$out" | grep -qxF 'PASS self-test: a failing find fails' &&
    [ -z "$left" ]; then
    pass "self-test: its cases alone, started from another directory, pass and leave nothing there"
  else
    fail "self-test: its cases alone, started from another directory: got = exit $rc and '$left' left; want = exit 0, no FAIL, the failing find's PASS and nothing left"
    printf '%s\n' "$out" | grep -v '^PASS' | sed 's/^/  /'
  fi
fi

finish
