#!/bin/sh
# scripts/docs-test.sh: fixture tests for the scripts that read the
# per-file docs. Each case plants a small tree under a directory named
# g[1] (so every case also runs with glob characters in the path), runs
# the real script on the tree, and compares its status and output.
#
# The cases hold, for scripts/abi-ledger.sh:
#   - the list gives each entry's ID, status word and summary, in ID order;
#   - --next is one more than the highest file, and ABI-001 with none;
#   - --check passes a good ledger, also one with ABI-008 and ABI-009 (no
#     number reads as octal); fails ABI-000 by name and still reports a
#     fault in a later file; and fails a tree with no docs/abi/, a
#     hidden file, a file not named ABI-<nnn>.md, a heading naming another
#     ID, an unknown status (also when a heading holds "**Status:**"), a
#     number below the highest with no file, an entry kept in README.md (a
#     heading of any level, or a table row), and a missing README.md;
# and for ci/lib.sh's deviation_reasons (ci/conformance.sh's reason
# check): an active entry is accepted, and a removed one refused even when
# a Why line says "status: active";
# and for scripts/theorems.sh:
#   - the list gives each theorem's ID, title and file, in ID order (by
#     the letters, then the number: T1, T2, T10);
#   - --check passes good files and a tree with no theorem yet, and fails
#     a hidden file, a heading naming another ID, a file whose name is no
#     theorem ID, and an index row in THEOREMS.md, plain, linked or
#     backticked;
# and for scripts/metrics.sh, on one planted tree: each row's count (a
# name listed twice in the exports counts once), the unsafe blocks outside
# test modules only, per file, most first (not alphabetical); and on a
# second, the unsafe blocks in test modules declared out of line
# (tests.rs, tests/mod.rs), in an indented "mod tests {" and in comments
# are not counted.
# The lint check docs-tests and `make lint` run it.
set -eu

. "$(dirname "$0")/../ci/lib.sh"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
root="$tmp/g[1]/w"
scripts=$REPO_ROOT/scripts

# expect LABEL WANT OUTPUT CMD...: run CMD; WANT is pass (status 0) or
# fail (status not 0), and OUTPUT, if set, must appear in what CMD prints.
expect() {
  _label=$1 _want=$2 _out=$3
  shift 3
  _rc=0
  "$@" >"$tmp/out" 2>&1 || _rc=$?
  _ok=yes
  case $_want in
    pass) [ "$_rc" -eq 0 ] || _ok= ;;
    fail) [ "$_rc" -ne 0 ] || _ok= ;;
  esac
  if [ -n "$_out" ] && ! grep -qF -- "$_out" "$tmp/out"; then _ok=; fi
  if [ -n "$_ok" ]; then
    pass "$_label"
  else
    fail "$_label (status $_rc)"
    sed 's/^/  | /' "$tmp/out"
  fi
}

# ------------------------------------------------------- scripts/abi-ledger.sh

# ledger: a fresh fixture ledger with three entries.
ledger() {
  rm -rf "$root"
  mkdir -p "$root/docs/abi"
  printf '# ABI changes\n\n### <ID>: <one-line summary>\n' >"$root/docs/abi/README.md"
  printf '### ABI-001: first\n\n- **Status:** removed (2026-11-15, PR #1): gone\n' >"$root/docs/abi/ABI-001.md"
  printf '### ABI-002: second\n\n- **Status:** active, until M2\n' >"$root/docs/abi/ABI-002.md"
  printf '### ABI-003: third\n\n- **Status:** planned: later\n' >"$root/docs/abi/ABI-003.md"
}

ledger
expect "abi-ledger: the list gives ID, status and summary" pass "ABI-002 active second" \
  sh "$scripts/abi-ledger.sh" "$root"
sh "$scripts/abi-ledger.sh" "$root" | awk '{print $1}' | paste -sd ' ' - >"$tmp/ids"
expect "abi-ledger: the list is in ID order" pass "ABI-001 ABI-002 ABI-003" cat "$tmp/ids"
expect "abi-ledger: --next is one more than the highest file" pass "ABI-004" \
  sh "$scripts/abi-ledger.sh" --next "$root"
expect "abi-ledger: --check passes a good ledger" pass "3 entries" \
  sh "$scripts/abi-ledger.sh" --check "$root"

rm -f "$root"/docs/abi/ABI-*.md
expect "abi-ledger: --next with no entry is ABI-001" pass "ABI-001" \
  sh "$scripts/abi-ledger.sh" --next "$root"

ledger
rm "$root/docs/abi/ABI-002.md"
expect "abi-ledger: --check fails a number below the highest with no file" fail "docs/abi/ABI-002.md is missing" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-000: zero\n\n- **Status:** active\n' >"$root/docs/abi/ABI-000.md"
expect "abi-ledger: --check fails ABI-000 by name" fail "docs/abi/ABI-000.md: IDs start at ABI-001" \
  sh "$scripts/abi-ledger.sh" --check "$root"
printf '### ABI-003: third\n\n- **Status:** bogus\n' >"$root/docs/abi/ABI-003.md"
expect "abi-ledger: --check still reports the files after ABI-000" fail "docs/abi/ABI-003.md: the Status line" \
  sh "$scripts/abi-ledger.sh" --check "$root"

# 008 and 009 are not octal numbers, so shell arithmetic on them as
# written fails.
ledger
for n in 4 5 6 7 8 9; do
  printf '### ABI-00%s: entry %s\n\n- **Status:** active\n' "$n" "$n" >"$root/docs/abi/ABI-00$n.md"
done
expect "abi-ledger: --check passes ABI-008 and ABI-009" pass "9 entries" \
  sh "$scripts/abi-ledger.sh" --check "$root"
expect "abi-ledger: --next after ABI-009 is ABI-010" pass "ABI-010" \
  sh "$scripts/abi-ledger.sh" --next "$root"
rm "$root/docs/abi/ABI-008.md"
expect "abi-ledger: --check reads ABI-009 as 9 and fails the missing ABI-008" fail "docs/abi/ABI-008.md is missing" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-004: hidden\n\n- **Status:** active\n' >"$root/docs/abi/.ABI-004.md"
expect "abi-ledger: --check fails a hidden file" fail "docs/abi/.ABI-004.md: an entry file is named ABI-<nnn>.md" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
rm -rf "$root/docs/abi"
expect "abi-ledger: --check fails a tree with no docs/abi/" fail "docs/abi/ is missing" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-3: short\n\n- **Status:** active\n' >"$root/docs/abi/ABI-3.md"
expect "abi-ledger: --check fails a file not named ABI-<nnn>.md" fail "docs/abi/ABI-3.md: an entry file is named ABI-<nnn>.md" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-005: renamed\n\n- **Status:** active\n' >"$root/docs/abi/ABI-004.md"
expect "abi-ledger: --check fails a heading that names another ID" fail "not '### ABI-004: <summary>'" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-004: odd\n\n- **Status:** Active\n' >"$root/docs/abi/ABI-004.md"
expect "abi-ledger: --check fails an unknown status" fail "docs/abi/ABI-004.md: the Status line" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-004: no status\n' >"$root/docs/abi/ABI-004.md"
expect "abi-ledger: --check fails an entry with no Status line" fail "docs/abi/ABI-004.md: the Status line" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '### ABI-004: **Status:** removed in the heading\n\n- **Status:** bogus\n' >"$root/docs/abi/ABI-004.md"
expect "abi-ledger: the list reads the Status bullet, not a heading" pass "ABI-004 bogus" \
  sh "$scripts/abi-ledger.sh" "$root"
expect "abi-ledger: --check reads the Status bullet, not a heading" fail "docs/abi/ABI-004.md: the Status line" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '\n### ABI-004: kept in the index\n\n- **Status:** active\n' >>"$root/docs/abi/README.md"
expect "abi-ledger: --check fails an entry kept in README.md" fail "docs/abi/README.md holds an entry" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '\n## ABI-100: a level-two heading\n' >>"$root/docs/abi/README.md"
expect "abi-ledger: --check fails a level-two heading entry in README.md" fail "## ABI-100: a level-two heading" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
printf '\n| ABI-101 | a table row |\n' >>"$root/docs/abi/README.md"
expect "abi-ledger: --check fails a table row entry in README.md" fail "| ABI-101 | a table row |" \
  sh "$scripts/abi-ledger.sh" --check "$root"

ledger
rm "$root/docs/abi/README.md"
expect "abi-ledger: --check fails a missing README.md" fail "docs/abi/README.md is missing" \
  sh "$scripts/abi-ledger.sh" --check "$root"

# ----------------------------------------------- ci/lib.sh's deviation_reasons

# reasons DEVIATIONS: ci/lib.sh's deviation_reasons on DEVIATIONS, against
# the fixture ledger; the status is whether every reason holds.
# shellcheck disable=SC2034  # fail_count is read by ci/lib.sh's fail and finish
reasons() { (fail_count=0; deviation_reasons "$1" "$root/docs/abi"; finish); }

ledger
printf 'a.test:1 ABI-002: a documented change\n' >"$tmp/dev"
expect "deviation reasons: an active entry is accepted" pass "" reasons "$tmp/dev"
printf '### ABI-004: gone\n\n- **Status:** removed (2026-11-20, PR #2)\n- **Why:** status: active upstream\n' \
  >"$root/docs/abi/ABI-004.md"
printf 'a.test:1 ABI-004: no longer a difference\n' >"$tmp/dev"
expect "deviation reasons: only the Status bullet decides, not a Why line" fail \
  "a.test:1: ABI-004 is not active in docs/abi/ABI-004.md" reasons "$tmp/dev"

# --------------------------------------------------------- scripts/theorems.sh

# theorems: a fresh fixture with two theorem files and a THEOREMS.md.
theorems() {
  rm -rf "$root"
  mkdir -p "$root/verus/theorems"
  printf '# Theorems\n\n## Index\n\nThe files are the index.\n' >"$root/verus/THEOREMS.md"
  printf '# AB2. The second\n\nText.\n' >"$root/verus/theorems/AB2.md"
  printf '# AB1. The first\n\nText.\n' >"$root/verus/theorems/AB1.md"
}

theorems
expect "theorems: the list gives ID, title and file" pass "AB1 The first (verus/theorems/AB1.md)" \
  sh "$scripts/theorems.sh" "$root"
sh "$scripts/theorems.sh" "$root" | awk '{print $1}' | paste -sd ' ' - >"$tmp/ids"
expect "theorems: the list is in ID order" pass "AB1 AB2" cat "$tmp/ids"
expect "theorems: --check passes good files" pass "2 theorems" \
  sh "$scripts/theorems.sh" --check "$root"

# T10 sorts after T2: by the letters, then the number as a number.
printf '# T10. Ten\n' >"$root/verus/theorems/T10.md"
printf '# T2. Two\n' >"$root/verus/theorems/T2.md"
printf '# T1. One\n' >"$root/verus/theorems/T1.md"
sh "$scripts/theorems.sh" "$root" | awk '{print $1}' | paste -sd ' ' - >"$tmp/ids"
expect "theorems: the list sorts by letters, then number (T1 T2 T10)" pass "AB1 AB2 T1 T2 T10" cat "$tmp/ids"

rm -rf "$root/verus/theorems"
expect "theorems: --check passes a tree with no theorem yet" pass "0 theorems" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '# AB1. Copied\n' >"$root/verus/theorems/AB3.md"
expect "theorems: --check fails a heading that names another ID" fail "not '# AB3. <title>'" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '# T1. Hidden\n' >"$root/verus/theorems/.T1.md"
expect "theorems: --check fails a hidden file" fail "verus/theorems/.T1.md: a theorem ID" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '# Notes\n' >"$root/verus/theorems/notes.md"
expect "theorems: --check fails a file whose name is no theorem ID" fail "verus/theorems/notes.md: a theorem ID" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '| AB1 | The first | [theorems/AB1.md](theorems/AB1.md) |\n' >>"$root/verus/THEOREMS.md"
expect "theorems: --check fails an index row in THEOREMS.md" fail "verus/THEOREMS.md holds index rows" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '| [AB1](theorems/AB1.md) | The first |\n' >>"$root/verus/THEOREMS.md"
expect "theorems: --check fails a linked index row in THEOREMS.md" fail "| [AB1](theorems/AB1.md) |" \
  sh "$scripts/theorems.sh" --check "$root"

theorems
printf '| `AB2` | The second |\n' >>"$root/verus/THEOREMS.md"
expect "theorems: --check fails a backticked index row in THEOREMS.md" fail "| \`AB2\` |" \
  sh "$scripts/theorems.sh" --check "$root"

# ---------------------------------------------------------- scripts/metrics.sh

ledger
mkdir -p "$root/ci" "$root/tests/abi" "$root/verus/theorems" "$root/crates/$FFI_CRATE/src/sub"
printf '# exports\nfn_a\nfn_b\n\nfn_c\nfn_a\n' >"$root/ci/expected-exports.txt"
: >"$root/tests/abi/one.c"
: >"$root/tests/abi/two.c"
: >"$root/tests/abi/three.cpp"
: >"$root/tests/abi/check.h"
printf '# AB1. The first\n' >"$root/verus/theorems/AB1.md"
printf 'fn a() { unsafe { x() }; unsafe { y() } }\n#[cfg(test)]\nfn helper() { unsafe { z() } }\n#[cfg(test)]\nmod tests {\n    fn t() { unsafe { w() } }\n}\n' \
  >"$root/crates/$FFI_CRATE/src/one.rs"
printf 'fn b() { unsafe { x() } }\n#[cfg(test)]\npub(crate) mod tests {\n    fn t() { unsafe { w() } }\n}\n' \
  >"$root/crates/$FFI_CRATE/src/sub/two.rs"
printf 'fn e() { unsafe { x() }; unsafe { y() } }\n' >"$root/crates/$FFI_CRATE/src/zz.rs"
printf 'fn d() {}\n' >"$root/crates/$FFI_CRATE/src/lib.rs"
sh "$scripts/metrics.sh" "$root" >"$tmp/metrics" 2>&1 || echo "status $?" >>"$tmp/metrics"
for want in \
  '| Exports implemented | 3 (ci/expected-exports.txt) |' \
  '| C ABI tests | 3: 2 tests/abi/*.c, 1 tests/abi/*.cpp |' \
  '| ABI entries | 1 active (ABI-002); 1 planned (ABI-003); 1 removed (ABI-001) |' \
  '| Theorems | 1 |' \
  "| \`unsafe\` blocks | 6 outside tests in $FFI_CRATE (one 3, zz 2, sub/two 1) |"; do
  expect "metrics: $want" pass "$want" cat "$tmp/metrics"
done

# Test modules declared out of line (tests.rs, tests/mod.rs), an indented
# "mod tests {" and comments hold no counted unsafe block: the count is 1.
src="$root/crates/$FFI_CRATE/src"
rm -rf "$src"
mkdir -p "$src/sub/tests"
printf 'fn a() { unsafe { x() } }\n// unsafe { in a line comment }\n/* unsafe { in a block\n   unsafe { comment */\n#[cfg(test)]\nmod tests;\n' >"$src/lib.rs"
printf 'fn t() { unsafe { a() } }\nfn u() { unsafe { b() } }\n' >"$src/tests.rs"
printf 'pub mod inner {\n    #[cfg(test)]\n    mod tests {\n        fn t() { unsafe { c() } }\n    }\n}\n' >"$src/sub/m.rs"
printf 'fn t() { unsafe { d() } }\n' >"$src/sub/tests/mod.rs"
want="| \`unsafe\` blocks | 1 outside tests in $FFI_CRATE (lib 1) |"
expect "metrics: out-of-line and indented test modules and comments: $want" pass "$want" \
  sh "$scripts/metrics.sh" "$root"

finish
