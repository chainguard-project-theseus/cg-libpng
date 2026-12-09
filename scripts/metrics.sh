#!/bin/sh
# scripts/metrics.sh [DIR]: the counts docs/handoff.md's Metrics section
# points to, computed from the tree, as a Markdown table. PRs do not edit
# the counts by hand (AGENTS.md, "Shared files").
#
#   Exports        the names in ci/expected-exports.txt
#   C ABI tests    the tests/abi/*.c and *.cpp programs
#   ABI entries    docs/abi/ABI-nnn.md by status (scripts/abi-ledger.sh)
#   Theorems       the files under verus/theorems/ (scripts/theorems.sh)
#   unsafe blocks  each "unsafe {" in zone F's src/ (FFI_CRATE in
#                  ci/lib.sh) outside comments and test modules, per file,
#                  most first, as ci/lib.sh's unsafe_per_file counts them
#                  (the counter ci/unsafe-budget.sh holds to its budget)
#
# Which tests pass, skip or fail is a run's result, not the tree's: the
# PASS, SKIP and FAIL lines of the checks give it. DIR is the repository
# (default: this one); scripts/docs-test.sh passes a fixture.
#
# Customize: add the port's own counts (a pending-exports list, say).
set -eu

. "$(dirname "$0")/../ci/lib.sh"

repo=${1:-$REPO_ROOT}
here=$(dirname "$0")

# ids_with STATUS: the IDs of the entries with STATUS, space-separated.
ids_with() {
  printf '%s\n' "$ledger" | awk -v s="$1" '$2 == s { printf "%s%s", sep, $1; sep = " " }'
}
count_of() { if [ -n "$1" ]; then printf '%s\n' "$1" | wc -w | tr -d ' '; else echo 0; fi; }

exports=0
[ ! -f "$repo/ci/expected-exports.txt" ] ||
  exports=$(awk 'NF && $1 !~ /^#/ { print $1 }' "$repo/ci/expected-exports.txt" | sort -u | grep -c . || true)

c_tests=0 cpp_tests=0
for f in "$repo"/tests/abi/*.c; do [ ! -f "$f" ] || c_tests=$((c_tests + 1)); done
for f in "$repo"/tests/abi/*.cpp; do [ ! -f "$f" ] || cpp_tests=$((cpp_tests + 1)); done

ledger=$(sh "$here/abi-ledger.sh" "$repo")
active=$(ids_with active)
planned=$(ids_with planned)
removed=$(ids_with removed)

theorems=$(sh "$here/theorems.sh" "$repo" | grep -c . || true)

unsafe_total=0 per_file=
src=$repo/crates/$FFI_CRATE/src
if [ -d "$src" ]; then
  per_file=$(unsafe_per_file "$src" | awk '{ print $2, $1 }' | sort -k1,1nr -k2,2)
fi
if [ -n "$per_file" ]; then
  unsafe_total=$(printf '%s\n' "$per_file" | awk '{ s += $1 } END { print s }')
  per_file=$(printf '%s\n' "$per_file" | awk '{ printf "%s%s %s", sep, $2, $1; sep = ", " }')
fi

echo "| Metric | Value |"
echo "|---|---|"
echo "| Exports implemented | $exports (ci/expected-exports.txt) |"
echo "| C ABI tests | $((c_tests + cpp_tests)): $c_tests tests/abi/*.c, $cpp_tests tests/abi/*.cpp |"
echo "| ABI entries | $(count_of "$active") active (${active:-none}); $(count_of "$planned") planned (${planned:-none}); $(count_of "$removed") removed (${removed:-none}) |"
echo "| Theorems | $theorems |"
echo "| \`unsafe\` blocks | $unsafe_total outside tests in $FFI_CRATE (${per_file:-none}) |"
