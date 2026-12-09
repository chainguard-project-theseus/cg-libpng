#!/bin/sh
# scripts/theorems.sh [--check] [DIR]: the index of the Verus theorems,
# one file per theorem under verus/theorems/ (verus/THEOREMS.md, "Index").
#
#   (no option)  one line per theorem, in ID order (T1, T2, T10): its ID,
#                its title and its file
#   --check      fail when a file under verus/theorems/ (none before the
#                first theorem) is not named <ID>.md (capital letters, then
#                digits), when its first line is not "# <ID>. <title>" with
#                the file's own ID, or when verus/THEOREMS.md holds an index
#                row or heading of its own, linked or backticked too
#                (ci/lib.sh's id_lines; the theorems lint check runs this
#                mode)
#
# DIR is the repository (default: this one); scripts/docs-test.sh passes
# a fixture.
set -eu

. "$(dirname "$0")/../ci/lib.sh"

mode=list
case ${1:-} in
  --check) mode=check; shift ;;
  -*) echo "usage: $0 [--check] [DIR]" >&2; exit 2 ;;
esac
repo=${1:-$REPO_ROOT}
dir=$repo/verus/theorems

# files: the theorem files in ID order: by the letters, then by the number
# as a number (T1, T2, T10), since IDs are not zero-padded.
files() {
  for f in "$dir"/*.md; do
    [ -f "$f" ] || continue
    id=${f##*/}
    id=${id%.md}
    letters=${id%%[0-9]*}
    printf '%s\t%s\t%s\n' "$letters" "${id#"$letters"}" "$f"
  done | LC_ALL=C sort -t "$tab" -k1,1 -k2,2n | cut -f3-
}
tab=$(printf '\t')

case $mode in
  list)
    files | while IFS= read -r f; do
      name=${f##*/}
      id=${name%.md}
      title=$(sed -n "1s/^# $id\. *//p" "$f")
      printf '%s %s (verus/theorems/%s)\n' "$id" "$title" "$name"
    done
    ;;
  check)
    count=0
    for f in "$dir"/* "$dir"/.[!.]*; do
      [ -e "$f" ] || continue
      name=${f##*/}
      id=${name%.md}
      case $name in
        *.md) ;;
        *) fail "verus/theorems/$name: a theorem file is named <ID>.md"; continue ;;
      esac
      if ! printf '%s\n' "$id" | grep -Eqx '[A-Z]+[0-9]+'; then
        fail "verus/theorems/$name: a theorem ID is capital letters, then digits"
        continue
      fi
      count=$((count + 1))
      first=$(sed -n 1p "$f")
      case $first in
        "# $id. "?*) ;;
        *) fail "verus/theorems/$name: the first line is '$first', not '# $id. <title>'" ;;
      esac
    done
    rows=
    [ ! -f "$repo/verus/THEOREMS.md" ] || rows=$(id_lines '[A-Z]+[0-9]+' "$repo/verus/THEOREMS.md")
    if [ -n "$rows" ]; then
      fail "verus/THEOREMS.md holds index rows; the index is each theorem file's first line (sh scripts/theorems.sh):"
      printf '%s\n' "$rows" | cut -c1-80 | sed 's/^/  /'
    fi
    finish && pass "verus/theorems/: $count theorems, each headed '# <ID>. <title>'"
    ;;
esac
