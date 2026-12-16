#!/bin/sh
# ci/unsafe-budget.sh [--update | --self-test]: the unsafe budget, a
# ratchet on the production `unsafe {}` blocks of zone F (AGENTS.md,
# Principles, Two zones). ci/lint-unsafe.sh keeps unsafe inside cg-libpng-capi; this check
# bounds how much of it each file of the fence holds, so a change that
# adds blocks says so in the tree, not only in review.
#
# ci/unsafe-budget.txt has one line per file of cg-libpng-capi's src/
# that holds counted blocks:
#
#   <crate>/<module> <count>[  # reason]
#
# where <module> is the path below src/ without .rs (lib, sub/two), and
# the count is what ci/lib.sh's unsafe_per_file gives (the counter
# scripts/metrics.sh reports): each "unsafe {" outside comments and test
# modules. Lines that start with # and blank lines are the header. The
# check fails when:
#
#   - a file's count is above its line, or a file has blocks and no line;
#   - a count is below its line, or a line names a file with no blocks
#     (lower or delete the line in the same change);
#   - a line is malformed, names another crate, or repeats a module;
#   - a line's count rose against the base revision's copy (a line the
#     base lacks rose from 0) and its `# reason` is empty or the base's
#     own: a raise carries a reason of its own, and that is zone F review.
#
# The base is CHAINGUARD_BASE_REVISION, which the CI sets on every run,
# as in ci/conformance.sh. With RATCHET_BASE_REQUIRED=1, which
# the check definition sets, a run with no base fails; with neither (a
# local run) the reason check prints SKIP. A base whose tree has no
# ci/unsafe-budget.txt has nothing to compare; one git cannot list or read
# fails.
#
# --update rewrites ci/unsafe-budget.txt from the tree: the header kept,
# one line per file, each line's reason kept. A raised line keeps its old
# reason, so the reason check fails until a new one is written.
# --self-test runs the check on planted trees; the default run does that
# first, then checks the repository.
set -eu

. "$(dirname "$0")/lib.sh"

budget=$REPO_ROOT/ci/unsafe-budget.txt
src=$REPO_ROOT/crates/$FFI_CRATE/src

# budget_compare CRATE TREE BUDGET BASE: the budget's failures, one per
# line, for the tree counts TREE ("<module> <count>" lines), the budget
# file BUDGET and the base revision's copy BASE ("" for no comparison).
budget_compare() {
  _tree=$(mktemp)
  printf '%s\n' "$2" >"$_tree"
  awk -v crate="$1" -v treefile="$_tree" -v base="$4" '
    # parse LINE: key, count and reason of a budget line, or 0 for a
    # header line; -1 when it is malformed.
    function parse(l,   body, i) {
      if (l ~ /^[ \t]*(#|$)/) return 0
      i = index(l, "#")
      if (i) { body = substr(l, 1, i - 1); reason = substr(l, i + 1) } else { body = l; reason = "" }
      gsub(/^[ \t]+|[ \t]+$/, "", reason)
      gsub(/^[ \t]+|[ \t]+$/, "", body)
      if (split(body, f, /[ \t]+/) != 2) return -1
      if (f[2] !~ /^[0-9]+$/) return -1
      key = f[1]; count = f[2] + 0
      return 1
    }
    FILENAME == treefile { if (NF) tree[crate "/" $1] = $2 + 0; next }
    FILENAME == base {
      if (parse($0) == 1) { bcount[key] = count; breason[key] = reason }
      next
    }
    {
      p = parse($0)
      if (p == 0) next
      if (p < 0) { print "line " FNR " is not \"<crate>/<module> <count>[  # reason]\": " $0; next }
      if (index(key, crate "/") != 1 || length(key) == length(crate) + 1) {
        print "line " FNR " names " key ", not a module of " crate; next
      }
      if (key in want) { print key " has a second line (line " FNR ")"; next }
      want[key] = count; why[key] = reason; order[++n] = key
    }
    END {
      for (k in tree)
        if (!(k in want))
          print k " has " tree[k] " unsafe block(s) and no line in the budget (add one, with a # reason)"
      for (i = 1; i <= n; i++) {
        k = order[i]; have = (k in tree) ? tree[k] : 0
        if (have > want[k])
          print k " has " have " unsafe block(s), above its budget of " want[k] " (raise the line, with a # reason)"
        else if (have < want[k])
          print k " has " have " unsafe block(s), below its budget of " want[k] " (" (have ? "lower" : "delete") " the line)"
        if (base != "") {
          was = (k in bcount) ? bcount[k] : 0
          if (want[k] > was && (why[k] == "" || ((k in breason) && why[k] == breason[k])))
            print k " rose from " was " to " want[k] " since the base revision with " \
              (why[k] == "" ? "no # reason" : "the base'"'"'s own # reason") " (a raise says why)"
        }
      }
    }' "$_tree" "$3" ${4:+"$4"} | LC_ALL=C sort
  rm -f "$_tree"
}

# budget_update CRATE TREE BUDGET: the budget file BUDGET rewritten for the
# tree counts TREE, its header and its lines' reasons kept.
budget_update() {
  # The header (the lines before the first budget line), then the tree's
  # lines with the reasons the old file gave.
  awk '/^[ \t]*(#|$)/ { print; next } { exit }' "$3"
  _tree=$(mktemp)
  printf '%s\n' "$2" >"$_tree"
  awk -v crate="$1" -v treefile="$_tree" '
    FILENAME != treefile {
      if ($0 ~ /^[ \t]*(#|$)/) next
      i = index($0, "#")
      if (i) { r = substr($0, i + 1); gsub(/^[ \t]+|[ \t]+$/, "", r); if (r != "") reason[$1] = r }
      next
    }
    NF { k = crate "/" $1; printf "%s %s%s\n", k, $2, (k in reason) ? "  # " reason[k] : "" }' "$3" "$_tree"
  rm -f "$_tree"
}

# tree_counts SRC: the counted blocks of SRC, "" when it does not exist.
tree_counts() {
  [ ! -d "$1" ] || unsafe_per_file "$1"
}

# ------------------------------------------------------------- self-test
self_test() {
  echo "=== Self-test ==="
  st=$(mktemp -d)
  # plant CASE FILE... : a fresh source tree, each FILE "<path>|<text>"
  # (printf escapes in text).
  plant() {
    rm -rf "$st/src"
    mkdir -p "$st/src"
    for _p in "$@"; do
      mkdir -p "$(dirname "$st/src/${_p%%|*}")"
      # shellcheck disable=SC2059 # the text's escapes are the point
      printf "${_p#*|}" >"$st/src/${_p%%|*}"
    done
  }
  # expect NAME VERDICT BUDGET BASE: the check on the planted tree, with
  # BUDGET's text as the budget and BASE's as the base ("-" for none),
  # gives VERDICT (ok or fail).
  expect() {
    printf '%b' "$3" >"$st/budget"
    _base=
    if [ "$4" != - ]; then printf '%b' "$4" >"$st/base"; _base=$st/base; fi
    _out=$(budget_compare c "$(tree_counts "$st/src")" "$st/budget" "$_base")
    if [ -z "$_out" ]; then _got=ok; else _got=fail; fi
    if [ "$_got" = "$2" ]; then
      pass "self-test: $1: $2"
    else
      fail "self-test: $1: got = $_got, want = $2${_out:+ ($_out)}"
    fi
  }
  two='lib.rs|fn a() { unsafe { x() }; unsafe { y() } }\n'
  plant
  expect "no blocks, no lines" ok '# header\n' -
  plant "$two" 'sub/m.rs|fn b() { unsafe { x() } }\n'
  expect "lines that match" ok '# header\nc/lib 2\nc/sub/m 1  # why\n' -
  expect "a file with no line" fail 'c/lib 2\n' -
  expect "a count above its line" fail 'c/lib 1\nc/sub/m 1\n' -
  expect "a count below its line" fail 'c/lib 3\nc/sub/m 1\n' -
  expect "a line for a file with no blocks" fail 'c/lib 2\nc/sub/m 1\nc/gone 1\n' -
  expect "a line repeated" fail 'c/lib 2\nc/lib 2\nc/sub/m 1\n' -
  expect "another crate" fail 'd/lib 2\nc/lib 2\nc/sub/m 1\n' -
  expect "no count" fail 'c/lib\nc/lib 2\nc/sub/m 1\n' -
  expect "a word for a count" fail 'c/lib two\nc/lib 2\nc/sub/m 1\n' -
  expect "an extra field" fail 'c/lib 2 extra\nc/sub/m 1\n' -
  # The base comparison.
  expect "unchanged since the base" ok 'c/lib 2\nc/sub/m 1\n' 'c/lib 2\nc/sub/m 1\n'
  expect "fallen since the base" ok 'c/lib 2\nc/sub/m 1\n' 'c/lib 5\nc/sub/m 1\n'
  expect "risen with no reason" fail 'c/lib 2\nc/sub/m 1\n' 'c/lib 1\nc/sub/m 1\n'
  expect "risen with the base's reason" fail 'c/lib 2  # old\nc/sub/m 1\n' 'c/lib 1  # old\nc/sub/m 1\n'
  expect "risen with a new reason" ok 'c/lib 2  # new\nc/sub/m 1\n' 'c/lib 1  # old\nc/sub/m 1\n'
  expect "new since the base, no reason" fail 'c/lib 2\nc/sub/m 1\n' 'c/lib 2\n'
  expect "new since the base, a reason" ok 'c/lib 2\nc/sub/m 1  # why\n' 'c/lib 2\n'
  expect "an empty reason" fail 'c/lib 2  #\nc/sub/m 1\n' 'c/lib 1\nc/sub/m 1\n'
  expect "an empty base" fail 'c/lib 2\nc/sub/m 1  # why\n' '# header only\n'
  # What the counter leaves out: comments, test modules and their files.
  plant 'lib.rs|// unsafe { x() }\n/* unsafe {\n unsafe { */\n#[cfg(test)]\nmod tests {\n    fn t() { unsafe { w() } }\n}\n' \
    'tests.rs|fn t() { unsafe { a() } }\n' 'sub/tests/mod.rs|fn t() { unsafe { b() } }\n'
  expect "only comments and tests" ok '' -
  # --update keeps the header and the reasons, drops a gone file's line,
  # adds a new file's, and its output passes.
  plant "$two" 'new.rs|fn n() { unsafe { x() } }\n'
  printf '# header\n\nc/lib 1  # kept\nc/gone 4  # dropped\n' >"$st/budget"
  budget_update c "$(tree_counts "$st/src")" "$st/budget" >"$st/updated"
  want=$(printf '# header\n\nc/lib 2  # kept\nc/new 1\n')
  if [ "$(cat "$st/updated")" = "$want" ]; then
    pass "self-test: --update keeps the header and reasons"
  else
    fail "self-test: --update gave: $(cat "$st/updated")"
  fi
  if [ -z "$(budget_compare c "$(tree_counts "$st/src")" "$st/updated" "")" ]; then
    pass "self-test: --update's output passes"
  else
    fail "self-test: --update's output fails the check"
  fi
  : >"$st/budget"
  budget_update c "$(tree_counts "$st/src")" "$st/budget" >"$st/updated"
  if [ "$(cat "$st/updated")" = "$(printf 'c/lib 2\nc/new 1\n')" ]; then
    pass "self-test: --update writes an empty budget's lines"
  else
    fail "self-test: --update on an empty budget gave: $(cat "$st/updated")"
  fi
  rm -rf "$st"
}

# ------------------------------------------------------------ base copy
# base_copy OUT: the base revision's ci/unsafe-budget.txt in OUT, with
# base_file set to OUT; base_file stays empty when there is no comparison
# to make.
rgit() { git -c safe.directory="$REPO_ROOT" -C "$REPO_ROOT" "$@"; }
base_file=
base_copy() {
  b=${CHAINGUARD_BASE_REVISION:-}
  if [ -z "$b" ]; then
    if [ "${RATCHET_BASE_REQUIRED:-0}" = 1 ]; then
      fail "no base revision (CHAINGUARD_BASE_REVISION is unset), so raised lines cannot be checked for a reason"
    else
      skip unsafe-budget-reasons "no base revision (CHAINGUARD_BASE_REVISION is unset)"
    fi
    return 0
  fi
  if ! rgit cat-file -e "$b^{commit}" 2>/dev/null; then
    fail "the base revision $b is not in the checkout"
    return 0
  fi
  if ! listed=$(rgit ls-tree --name-only "$b" -- ci/unsafe-budget.txt); then
    fail "git cannot list the base revision $b's tree"
    return 0
  fi
  if [ -z "$listed" ]; then
    info "the base revision $b has no ci/unsafe-budget.txt: nothing to compare"
    return 0
  fi
  if ! rgit show "$b:ci/unsafe-budget.txt" >"$1"; then
    fail "git cannot read ci/unsafe-budget.txt at the base revision $b"
    return 0
  fi
  base_file=$1
  pass "raised lines need a reason of their own (base $b)"
}

case ${1:-} in
  --self-test)
    self_test
    finish
    exit
    ;;
  --update)
    [ -f "$budget" ] || : >"$budget"
    out=$(budget_update "$FFI_CRATE" "$(tree_counts "$src")" "$budget")
    printf '%s\n' "$out" >"$budget"
    echo "wrote ci/unsafe-budget.txt"
    exit 0
    ;;
  "") ;;
  *)
    echo "usage: sh ci/unsafe-budget.sh [--update | --self-test]" >&2
    exit 2
    ;;
esac

self_test
echo "=== Budget ==="
if [ ! -f "$budget" ]; then
  fail "ci/unsafe-budget.txt is missing (sh ci/unsafe-budget.sh --update writes it)"
  finish
  exit
fi
base_tmp=$(mktemp)
trap 'rm -f "$base_tmp"' EXIT
base_copy "$base_tmp"
problems=$(budget_compare "$FFI_CRATE" "$(tree_counts "$src")" "$budget" "$base_file")
if [ -n "$problems" ]; then
  while IFS= read -r p; do fail "$p"; done <<PROBLEMS
$problems
PROBLEMS
  info "sh ci/unsafe-budget.sh --update rewrites the counts; a raised line needs a new # reason"
else
  pass "every file of $FFI_CRATE is within its unsafe budget ($(tree_counts "$src" | awk '{ s += $2 } END { print s + 0 }') block(s))"
fi
finish
