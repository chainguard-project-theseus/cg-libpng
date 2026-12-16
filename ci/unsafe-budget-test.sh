#!/bin/sh
# ci/unsafe-budget-test.sh: fixture tests for ci/unsafe-budget.sh as the
# check runs it, base revision and all.
#
# ci/unsafe-budget.sh's own --self-test holds its comparison to planted
# budgets and bases, handed to it directly; this script holds the path from
# CHAINGUARD_BASE_REVISION to that comparison. It copies the script into a
# scratch git repository whose ci/lib.sh names an FFI crate (port mode),
# commits a base, and runs the script at a head after it:
#   - a line raised from 1 to 2 with no reason fails, with
#     RATCHET_BASE_REQUIRED=1 and the base set;
#   - the same raise with a reason of its own passes;
#   - the same raise carrying the base's reason fails;
#   - RATCHET_BASE_REQUIRED=1 with no base fails; with neither, the
#     reason check prints SKIP and the raise passes;
#   - a base that is not in the checkout fails;
#   - a base whose budget git lists but cannot read (its blob deleted)
#     fails;
#   - a base with no ci/unsafe-budget.txt has nothing to compare, so a new
#     line with no reason passes;
#   - --update writes the head's count and keeps the line's reason;
#   - the cases above, by this script started anew in a scratch caller's
#     repository under what a git hook's environment holds: a linked
#     worktree's GIT_DIR and GIT_INDEX_FILE, an absolute GIT_INDEX_FILE (as
#     under git commit -a), GIT_INDEX_FILE=.git/index (as under git commit
#     in a main checkout), a GIT_TEMPLATE_DIR whose pre-commit hook fails,
#     and the same hook by the user's git configuration and by a
#     GIT_CONFIG_GLOBAL, with an ignore file that ignores every file. Each
#     run passes and leaves that repository as it was; with an env, or a
#     sed, that fails, the run stops before its first case.
# The unsafe-budget check (.chainguard/ci/lint.yaml) and `make lint` run
# it. Needs git.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

# No GIT_ variable of the caller's. Under a git hook GIT_DIR and
# GIT_INDEX_FILE name the caller's repository and index, where the
# fixtures' git init, add and commit would write (init marks that
# repository bare), and that commit would run the caller's hooks, this test
# again among them; GIT_TEMPLATE_DIR gives each fixture hooks, which its
# commits would run. An env or a sed that fails lists nothing to clear, so
# the test stops there. sed reads env's lines as bytes (LC_ALL=C): in a UTF-8 locale
# its . stops at a byte that is no UTF-8, and a name would come out with
# the rest of its value behind it. Nor the system's or the user's git
# configuration, whose init.templateDir or core.hooksPath would give the
# fixtures hooks as well: GIT_CONFIG_GLOBAL=/dev/null stands in for a
# caller's GIT_CONFIG_GLOBAL, which the loop clears.
if ! caller_env=$(env) \
    || ! git_vars=$(printf '%s\n' "$caller_env" | LC_ALL=C sed -n 's/^\(GIT_[A-Za-z0-9_]*\)=.*/\1/p'); then
  fail "env and sed could not list the environment's GIT_ variables, so the caller's could not be cleared"
  exit 1
fi
for var in $git_vars; do unset "$var"; done
# Nor the user's default ignore file ($XDG_CONFIG_HOME/git/ignore, else
# ~/.config/git/ignore), which git reads without any configuration and
# which would keep files out of a git add.
GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.excludesFile GIT_CONFIG_VALUE_0=/dev/null
export GIT_CONFIG_NOSYSTEM GIT_CONFIG_GLOBAL GIT_CONFIG_COUNT GIT_CONFIG_KEY_0 GIT_CONFIG_VALUE_0

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# The directory's own path, whatever TMPDIR is: the runs of this test
# under a hook's variables start in the scratch caller's directory, where
# a relative one would name nothing, and a `..` that mktemp took after a
# link in $PWD would name another place once cd dropped the two together.
if ! _work=$(cd -P "$work" && pwd); then
  fail "cd cannot enter the scratch directory $work"
  exit 1
fi
work=$_work
crate=fixture-capi

# repo DIR: a scratch repository with the script, a port-mode lib.sh and
# the crate's src/, and no commits.
repo() {
  mkdir -p "$1/ci" "$1/crates/$crate/src"
  cp "$REPO_ROOT/ci/unsafe-budget.sh" "$1/ci/"
  sed -e "s/^FFI_CRATE=.*/FFI_CRATE=$crate/" "$REPO_ROOT/ci/lib.sh" >"$1/ci/lib.sh"
  git -C "$1" init -q
}
# blocks DIR N: the crate's lib.rs holds N counted unsafe blocks.
blocks() {
  : >"$1/crates/$crate/src/lib.rs"
  _i=0
  while [ "$_i" -lt "$2" ]; do
    printf 'pub fn f%s() { unsafe { g() } }\n' "$_i" >>"$1/crates/$crate/src/lib.rs"
    _i=$((_i + 1))
  done
}
# commit DIR: commit everything in DIR; the commit's id.
commit() {
  git -C "$1" add -A
  git -C "$1" -c user.name=fixture -c user.email=fixture@example.com commit -q -m fixture
  git -C "$1" rev-parse HEAD
}
# expect NAME WANT PATTERN DIR ENV...: run DIR's ci/unsafe-budget.sh
# under env ENV... (the base variables and a LIB_REPO_ROOT the caller
# exports unset first, so the run reads DIR); WANT is ok (status 0) or fail (not 0), and PATTERN,
# when not empty, a fixed string its output holds.
expect() {
  _name=$1 _want=$2 _pat=$3 _dir=$4
  shift 4
  _rc=0
  _out=$(env -u CHAINGUARD_BASE_REVISION -u RATCHET_BASE_REQUIRED -u LIB_REPO_ROOT "$@" sh "$_dir/ci/unsafe-budget.sh" 2>&1) || _rc=$?
  if [ "$_rc" -eq 0 ]; then _got=ok; else _got=fail; fi
  if [ "$_got" != "$_want" ]; then
    printf '%s\n' "$_out"
    fail "$_name: got = $_got (status $_rc), want = $_want"
  elif [ -n "$_pat" ] && ! printf '%s\n' "$_out" | grep -qF -- "$_pat"; then
    printf '%s\n' "$_out"
    fail "$_name: the output lacks: $_pat"
  else
    pass "$_name: $_want"
  fi
}

# The base: one block, budgeted with a reason.
r=$work/raise
repo "$r"
blocks "$r" 1
printf '# header\n%s/lib 1  # old\n' "$crate" >"$r/ci/unsafe-budget.txt"
base=$(commit "$r")
# The head: two blocks.
blocks "$r" 2
printf '# header\n%s/lib 2\n' "$crate" >"$r/ci/unsafe-budget.txt"
commit "$r" >/dev/null
expect "raised with no reason" fail "rose from 1 to 2" "$r" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION="$base"
printf '# header\n%s/lib 2  # old\n' "$crate" >"$r/ci/unsafe-budget.txt"
expect "raised with the base's reason" fail "the base's own # reason" "$r" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION="$base"
printf '# header\n%s/lib 2  # new\n' "$crate" >"$r/ci/unsafe-budget.txt"
expect "raised with a reason of its own" ok "" "$r" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION="$base"
printf '# header\n%s/lib 2\n' "$crate" >"$r/ci/unsafe-budget.txt"
expect "no base, required" fail "no base revision" "$r" RATCHET_BASE_REQUIRED=1
expect "no base, not required" ok "SKIP" "$r"
expect "a base not in the checkout" fail "not in the checkout" "$r" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION=0123456789abcdef0123456789abcdef01234567

# --update keeps the reason and writes the head's count.
printf '# header\n%s/lib 1  # kept\n' "$crate" >"$r/ci/unsafe-budget.txt"
env -u LIB_REPO_ROOT sh "$r/ci/unsafe-budget.sh" --update >/dev/null
if [ "$(cat "$r/ci/unsafe-budget.txt")" = "$(printf '# header\n%s/lib 2  # kept\n' "$crate")" ]; then
  pass "--update writes the count and keeps the reason"
else
  fail "--update wrote: $(cat "$r/ci/unsafe-budget.txt")"
fi

# A base whose budget git lists but cannot read: its blob is deleted.
u=$work/unreadable
repo "$u"
blocks "$u" 1
printf '%s/lib 1  # why\n' "$crate" >"$u/ci/unsafe-budget.txt"
ubase=$(commit "$u")
blob=$(git -C "$u" rev-parse "$ubase:ci/unsafe-budget.txt")
printf '%s/lib 1  # why\nx\n' "$crate" >"$u/ci/unsafe-budget.txt"
commit "$u" >/dev/null
printf '%s/lib 1  # why\n' "$crate" >"$u/ci/unsafe-budget.txt"
rm -f "$u/.git/objects/$(printf '%s' "$blob" | cut -c1-2)/$(printf '%s' "$blob" | cut -c3-)"
expect "a base budget git cannot read" fail "cannot read" "$u" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION="$ubase"

# A base with no budget file: nothing to compare.
n=$work/nobudget
repo "$n"
blocks "$n" 1
nbase=$(commit "$n")
printf '%s/lib 1\n' "$crate" >"$n/ci/unsafe-budget.txt"
commit "$n" >/dev/null
expect "a base with no budget" ok "nothing to compare" "$n" \
  RATCHET_BASE_REQUIRED=1 CHAINGUARD_BASE_REVISION="$nbase"

# ---------------------------------------------------------- the test itself
# This test under what a git hook's environment holds. It runs again, with
# UNSAFE_BUDGET_TEST_NESTED set, which starts no other, in a scratch
# caller's repository: a main checkout and a linked worktree of it, each
# with a change staged on top of the one commit. Each run has to pass and
# leave that repository as it was.
if [ -n "${UNSAFE_BUDGET_TEST_NESTED:-}" ]; then
  skip unsafe-budget-nested "this run was started by ci/unsafe-budget-test.sh, and starts no other"
else
  echo "=== ci/unsafe-budget-test.sh under a git hook's variables ==="
  self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
  caller=$work/caller
  linked=$work/caller-linked
  git -c init.defaultBranch=main init -q "$caller"
  printf 'one\n' >"$caller/kept"
  git -C "$caller" add kept
  git -C "$caller" -c user.name=fixture -c user.email=fixture@example.com commit -q -m kept
  git -C "$caller" worktree add -q -b linked "$linked"
  for dir in "$caller" "$linked"; do
    printf 'staged\n' >"$dir/staged"
    git -C "$dir" add staged
  done
  # caller_state: the caller's two indexes, its branches, its worktrees
  # with their HEADs, and its configuration.
  caller_state() {
    git -C "$caller" ls-files -s
    git -C "$linked" ls-files -s
    git -C "$caller" for-each-ref
    git -C "$caller" worktree list --porcelain
    cat "$caller/.git/config"
  }
  mkdir "$work/tmp"
  # under WHAT DIR VAR=VALUE...: this test, started in DIR with the VARs in
  # its environment, an absolute TMPDIR, and no LIB_REPO_ROOT of the
  # caller's, which a relative path would make name a place below DIR.
  # PASS when it exits 0, having passed a case, and the caller's repository
  # is as it was. A git that fails in caller_state is part of the state
  # compared, not the end of this test.
  under() {
    _what=$1 _dir=$2
    shift 2
    _before=$(caller_state 2>&1 || :)
    _rc=0
    (cd "$_dir" && env -u LIB_REPO_ROOT TMPDIR="$work/tmp" UNSAFE_BUDGET_TEST_NESTED=1 "$@" sh "$self") \
      >"$work/under.out" 2>&1 </dev/null || _rc=$?
    _after=$(caller_state 2>&1 || :)
    if [ "$_rc" -eq 0 ] && grep -q '^PASS ' "$work/under.out" && [ "$_after" = "$_before" ]; then
      pass "under $_what: it passes, the caller's repository as it was"
    else
      _changed=
      [ "$_after" = "$_before" ] || _changed=", the caller's repository changed"
      fail "under $_what: status $_rc$_changed; its FAIL lines and the end of its output:"
      grep '^FAIL' "$work/under.out" | sed 's/^/       /' || :
      tail -n 8 "$work/under.out" | sed 's/^/       /'
    fi
  }
  # What git gives a pre-commit hook: in a linked worktree, in a main
  # checkout under git commit -a (there the index's lock file), and in a
  # main checkout under git commit.
  gitdir=$(git -C "$linked" rev-parse --absolute-git-dir)
  under "a linked worktree's hook variables, GIT_DIR and GIT_INDEX_FILE" "$linked" \
    GIT_DIR="$gitdir" GIT_INDEX_FILE="$gitdir/index"
  under "an absolute GIT_INDEX_FILE, as under git commit -a" "$caller" GIT_INDEX_FILE="$caller/.git/index"
  under "GIT_INDEX_FILE=.git/index, as under git commit in a main checkout" "$caller" GIT_INDEX_FILE=.git/index
  # A template directory whose pre-commit hook fails: git init would copy
  # the hook into each fixture, where the fixtures' commits run it.
  mkdir -p "$work/template/hooks"
  printf '#!/bin/sh\necho "the pre-commit hook of GIT_TEMPLATE_DIR, failing as ci/unsafe-budget-test.sh asks" >&2\nexit 1\n' \
    >"$work/template/hooks/pre-commit"
  chmod +x "$work/template/hooks/pre-commit"
  under "a GIT_TEMPLATE_DIR whose pre-commit hook fails" "$caller" GIT_TEMPLATE_DIR="$work/template"
  # The same hook by the user's git configuration (init.templateDir), and
  # by a caller's GIT_CONFIG_GLOBAL, which names that configuration. The
  # user's default ignore file ignores every file, which would leave the
  # fixtures' git add -A nothing to add.
  mkdir -p "$work/home/.config/git"
  printf '[init]\n\ttemplateDir = %s\n' "$work/template" >"$work/home/.gitconfig"
  printf '*\n' >"$work/home/.config/git/ignore"
  under "a user's git configuration whose init.templateDir has a failing pre-commit hook, and an ignore file that ignores every file" \
    "$caller" HOME="$work/home" XDG_CONFIG_HOME="$work/home/.config"
  under "a GIT_CONFIG_GLOBAL whose init.templateDir has a failing pre-commit hook" "$caller" \
    GIT_CONFIG_GLOBAL="$work/home/.gitconfig"
  # An env that fails, and a sed that fails on the list of GIT_ variables
  # (and runs the real sed otherwise): the test stops before its first
  # case, under the linked worktree's variables, and leaves the caller's
  # repository alone. The stand-ins come first on PATH as ../bad<tool>,
  # relative to the linked worktree where the run starts: PATH cannot
  # carry a colon, busybox sh and dash read an option after a percent
  # sign, and $work's path may hold either.
  mkdir "$work/badenv" "$work/badsed"
  printf '#!/bin/sh\nexit 1\n' >"$work/badenv/env"
  printf '#!/bin/sh\ncase "$*" in *GIT_*) exit 1 ;; esac\nexec "$REAL_SED" "$@"\n' >"$work/badsed/sed"
  chmod +x "$work/badenv/env" "$work/badsed/sed"
  REAL_SED=$(command -v sed)
  export REAL_SED
  # A stand-in that cannot start (TMPDIR on a filesystem mounted noexec)
  # sends the PATH search on to the real tool, and the runs could check
  # nothing.
  if ! "$work/badsed/sed" -n p </dev/null >/dev/null 2>&1; then
    skip unsafe-budget-stand-ins "the stand-ins under $work cannot be started, so the runs under an env and a sed that fail were not made"
  else
    for _tool in env sed; do
      _before=$(caller_state 2>&1 || :)
      _rc=0
      (cd "$linked" && unset LIB_REPO_ROOT && GIT_DIR=$gitdir GIT_INDEX_FILE=$gitdir/index TMPDIR=$work/tmp \
        UNSAFE_BUDGET_TEST_NESTED=1 PATH=../bad$_tool:$PATH && export GIT_DIR GIT_INDEX_FILE TMPDIR \
        UNSAFE_BUDGET_TEST_NESTED PATH && sh "$self") >"$work/under.out" 2>&1 </dev/null || _rc=$?
      _after=$(caller_state 2>&1 || :)
      if [ "$_rc" -ne 0 ] && grep -q '^FAIL env and sed could not list the environment' "$work/under.out" \
          && ! grep -q '^PASS ' "$work/under.out" && [ "$_after" = "$_before" ]; then
        pass "under an $_tool that fails: it stops before its first case, the caller's repository as it was"
      else
        fail "under an $_tool that fails: status $_rc; want a non-zero status, its FAIL line, no PASS line and the caller's repository as it was:"
        tail -n 8 "$work/under.out" | sed 's/^/       /'
      fi
    done
  fi
fi

finish
