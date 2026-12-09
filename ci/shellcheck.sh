#!/bin/sh
# ci/shellcheck.sh: lint every *.sh in the tree (the lint / shellcheck
# check, and `make lint`), so a script a port adds anywhere (bench/run.sh,
# fuzz/, tests/consumers/) is linted without a new glob. find, not git,
# lists them (the check has no git): it skips .git and the build output
# .gitignore names (target/ at any depth, fuzz/corpus, fuzz/artifacts,
# dist); keep that list in step with .gitignore. Other untracked files in a
# local checkout are linted too; the check runs on a clean copy of the
# tree. shellcheck comes from the environment: the check's packages pin it
# (.chainguard/ci/lint.yaml), as .chainguard/ci/env/dev.yaml does for the
# other checks.
#
# The self-test at the end plants trees and checks the listing and the lint
# on them.
set -eu

. "$(dirname "$0")/lib.sh"

# list_scripts DIR: print the *.sh files under DIR, one ./path per line,
# sorted. Fails when find fails or finds none.
list_scripts() {
  _files=$(cd "$1" && find . \( -name .git -o -name target \
    -o -path ./fuzz/corpus -o -path ./fuzz/artifacts -o -path ./dist \) \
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
if lint_tree "$REPO_ROOT"; then
  pass "shellcheck -S warning over every *.sh in the tree"
else
  fail "shellcheck found warnings, or listed no files (above)"
fi

# --------------------------------------------------------------- self-test
echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
tree=$plant/tree
mkdir -p "$plant/bin" "$plant/empty"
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
# checkout's .git file prunes only itself, so its sibling is listed.
for f in bench/run.sh tests/consumers/x/run.sh ci/a.sh crates/w/x.sh; do
  put "$f" "$clean"
done
put crates/w/.git 'gitdir: /elsewhere'
# Pruned: scripts with a warning, which the lint below must not see.
for f in target/a.sh crates/c/target/b.sh fuzz/corpus/c.sh \
  fuzz/artifacts/d.sh dist/e.sh .git/hooks/f.sh; do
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
if [ "$(printf '%s\n' "$list" | wc -l)" -eq 4 ]; then
  pass "self-test: exactly the four planted scripts are listed"
else
  fail "self-test: listed $(printf '%s\n' "$list" | wc -l) files, want 4"
fi
if list_scripts "$plant/empty" >/dev/null 2>&1; then
  fail "self-test: an empty tree passes"
else
  pass "self-test: an empty tree fails"
fi
printf '#!/bin/sh\nexit 1\n' > "$plant/bin/find"
chmod +x "$plant/bin/find"
if (PATH=$plant/bin:$PATH && list_scripts "$tree" >/dev/null 2>&1); then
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

finish
