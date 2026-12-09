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
#   - --update writes the head's count and keeps the line's reason.
# The unsafe-budget check (.chainguard/ci/lint.yaml) and `make lint` run
# it. Needs git.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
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

finish
