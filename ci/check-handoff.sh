#!/bin/sh
# ci/check-handoff.sh: the facts docs/handoff.md states about the tree that a
# command can count are the counts the command gives. A handoff that has
# drifted from the tree sends the next person after what is not there.
#
# Checked: the number of upstream tests and whether the ratchet is empty,
# the CI checks and the lint check's parts, the mutation sites and
# survivors, and that every ABI entry the handoff names exists. Prose is not
# checked. The exports, ABI entries by status and `unsafe` blocks are not in
# the handoff: scripts/metrics.sh prints them (AGENTS.md, "Shared files").
set -eu

. "$(dirname "$0")/lib.sh"

HANDOFF="$REPO_ROOT/docs/handoff.md"
ABI="$REPO_ROOT/docs/abi"

# oneline LIST: a newline-separated list on one line.
oneline() {
  printf '%s\n' "$1" | tr '\n' ' '
}

# The handoff with its lines joined and runs of spaces made one, so that a
# claim still matches where the text is wrapped.
FLAT=$(tr '\n' ' ' <"$HANDOFF" | tr -s ' ')

# has TEXT: the handoff holds TEXT, as written but for line breaks.
has() {
  _text=$(printf '%s' "$1" | tr -s ' ' | sed 's/^ //')
  printf '%s\n' "$FLAT" | grep -qF -- "$_text"
}

# claim TEXT: pass when the handoff holds TEXT; else fail, saying what the
# tree says it should hold.
claim() {
  if has "$1"; then
    pass "$1"
  else
    fail "docs/handoff.md does not say: $1"
  fi
}

echo "=== Upstream tests ==="
tests=0
for t in "$REPO_ROOT"/tests/upstream/src/tests/*; do
  [ "$(basename "$t")" = pngstest ] || tests=$((tests + 1))
done
claim "libpng's $tests tests"
claim "| Upstream test pass rate | $tests / $tests |"
ratchet=$(grep -vc '^[[:space:]]*\(#\|$\)' "$REPO_ROOT/tests/upstream/deviations.txt" || true)
if [ "$ratchet" -eq 0 ]; then
  claim "All $tests pass and the ratchet is empty"
else
  fail "tests/upstream/deviations.txt lists $ratchet failing tests; docs/handoff.md says the ratchet is empty"
fi

echo "=== ABI entries ==="
grep -o 'ABI-[0-9][0-9]*' "$HANDOFF" | sort -u | while IFS= read -r id; do
  if [ ! -f "$ABI/$id.md" ]; then
    echo "docs/handoff.md names $id, which docs/abi/ does not have"
  fi
done >"${TMPDIR:-/tmp}/handoff-abi-missing.$$"
if [ -s "${TMPDIR:-/tmp}/handoff-abi-missing.$$" ]; then
  while IFS= read -r line; do fail "$line"; done <"${TMPDIR:-/tmp}/handoff-abi-missing.$$"
else
  pass "every ABI entry docs/handoff.md names exists"
fi
rm -f "${TMPDIR:-/tmp}/handoff-abi-missing.$$"

echo "=== CI checks ==="
# Each check with a presubmit trigger, in the order of the files; the lint
# file's checks are one entry, "lint", with its parts in brackets.
ci_names=""
for f in "$REPO_ROOT"/.chainguard/ci/*.yaml; do
  base=$(basename "$f" .yaml)
  names=$(awk '
    /^[[:space:]]*#/ { next }
    /^checks:/ { c = 1; next }
    c && /^  [a-z][a-z0-9-]*:/ { n = $1; sub(/:$/, "", n) }
    c && /trigger:.*presubmit/ { print n }
  ' "$f")
  [ -n "$names" ] || continue
  if [ "$base" = lint ]; then
    parts=$(printf '%s\n' "$names" | tr '\n' ',' | sed 's/,$//; s/,/, /g')
    claim "- lint ($parts)"
    ci_names="$ci_names lint"
  else
    ci_names="$ci_names $(oneline "$names")"
    for n in $names; do
      claim "- $n ("
    done
  fi
done
ci_list=$(printf '%s\n' "$ci_names" | tr -s ' ' | sed 's/^ //; s/ $//; s/ /, /g')
claim "| CI checks | $ci_list |"

# survivors N: "N survivors are" or "1 survivor is".
survivors() {
  if [ "$1" -eq 1 ]; then
    echo "1 survivor is"
  else
    echo "$1 survivors are"
  fi
}

echo "=== Mutation sites ==="
if sites=$(sh "$REPO_ROOT/ci/mutate-memory.sh" --sites 2>/dev/null); then
  frees=$(printf '%s\n' "$sites" | awk '$1 == "frees" { print $2 }')
  allocs=$(printf '%s\n' "$sites" | awk '$1 == "allocs" { print $2 }')
  free_survivors=$(grep -vc '^[[:space:]]*\(#\|$\)' "$REPO_ROOT/ci/mutate-frees.accepted" || true)
  alloc_survivors=$(grep -vc '^[[:space:]]*\(#\|$\)' "$REPO_ROOT/ci/mutate-allocs.accepted" || true)
  claim "\`make mutate-frees\` switches each of the $frees single-line frees"
  claim "$(survivors "$free_survivors") in \`ci/mutate-frees.accepted\`"
  claim "\`make mutate-allocs\` runs each of the $allocs single-line allocations"
  claim "$(survivors "$alloc_survivors") in \`ci/mutate-allocs.accepted\`"
else
  fail "ci/mutate-memory.sh --sites failed"
fi

# An accepted survivor must still name a site: the mutation run is slow and by hand, so an entry whose statement was edited or removed would otherwise wait for the next run to be found stale.
echo "=== Accepted survivors name sites ==="
for m in frees allocs; do
  flag=
  [ "$m" = allocs ] && flag=--allocs
  # shellcheck disable=SC2086 # $flag is empty or one word
  if keys=$(sh "$REPO_ROOT/ci/mutate-memory.sh" $flag --keys 2>/dev/null); then
    accepted=$(grep -v '^[[:space:]]*\(#\|$\)' "$REPO_ROOT/ci/mutate-$m.accepted" || true)
    while IFS= read -r key; do
      [ -n "$key" ] || continue
      if printf '%s\n' "$keys" | grep -qxF -- "$key"; then
        pass "ci/mutate-$m.accepted: $key"
      else
        fail "ci/mutate-$m.accepted: $key names no site of ci/mutate-memory.sh"
      fi
    done <<EOF
$accepted
EOF
  else
    fail "ci/mutate-memory.sh $flag --keys failed"
  fi
done

finish
