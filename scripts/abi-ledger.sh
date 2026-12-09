#!/bin/sh
# scripts/abi-ledger.sh [--next | --check] [DIR]: the ABI ledger, one file
# per entry under docs/abi/ (docs/abi/README.md).
#
#   (no option)  one line per entry: its ID, its status and its summary
#   --next       the next free ID: one more than the highest file's
#   --check      fail when a file under docs/abi/, other than README.md, is
#                not named ABI-<nnn>.md, when a file's first line is not
#                "### ABI-<nnn>: <summary>" with the file's own ID, or when
#                the text after its "- **Status:**" bullet does not start
#                with the word active, planned or removed (ci/lib.sh's
#                abi_status), when a number below the highest file's has
#                no file (a deleted entry), or when README.md is missing or
#                holds an entry, as a heading of any level or a table row
#                (ci/lib.sh's id_lines; the abi-ledger lint check runs this
#                mode)
#
# DIR is the repository (default: this one); scripts/docs-test.sh passes
# a fixture.
set -eu

. "$(dirname "$0")/../ci/lib.sh"

mode=list
case ${1:-} in
  --next) mode=next; shift ;;
  --check) mode=check; shift ;;
  -*) echo "usage: $0 [--next | --check] [DIR]" >&2; exit 2 ;;
esac
repo=${1:-$REPO_ROOT}
ledger=$repo/docs/abi

# entries: the entry files, sorted by ID.
entries() {
  for f in "$ledger"/ABI-*.md; do
    [ -f "$f" ] && printf '%s\n' "$f"
  done | sort
}

case $mode in
  list)
    entries | while IFS= read -r f; do
      id=${f##*/}
      id=${id%.md}
      summary=$(sed -n '1s/^### [^:]*: *//p' "$f")
      printf '%s %s %s\n' "$id" "$(abi_status "$f")" "$summary"
    done
    ;;
  next)
    last=$(entries | sed -n '$s|.*/ABI-\([0-9]*\)\.md$|\1|p')
    n=$(printf '%s' "${last:-0}" | sed 's/^0*//')
    printf 'ABI-%03d\n' $((${n:-0} + 1))
    ;;
  check)
    [ -d "$ledger" ] || { fail "docs/abi/ is missing"; exit 1; }
    count=0 highest=0
    for f in "$ledger"/* "$ledger"/.[!.]*; do
      [ -e "$f" ] || continue
      name=${f##*/}
      [ "$name" != README.md ] || continue
      case $name in
        ABI-000.md) fail "docs/abi/$name: IDs start at ABI-001"; continue ;;
        ABI-[0-9][0-9][0-9].md) ;;
        *) fail "docs/abi/$name: an entry file is named ABI-<nnn>.md, three digits"; continue ;;
      esac
      count=$((count + 1))
      id=${name%.md}
      # The leading 1 keeps 008 and 009 from reading as octal; expr would
      # exit 1 on a result of 0 and end the check under set -e.
      n=$((1${id#ABI-} - 1000))
      [ "$n" -le "$highest" ] || highest=$n
      first=$(sed -n 1p "$f")
      case $first in
        "### $id: "?*) ;;
        *) fail "docs/abi/$name: the first line is '$first', not '### $id: <summary>'" ;;
      esac
      case $(abi_status "$f") in
        active | planned | removed) ;;
        *) fail "docs/abi/$name: the Status line does not start with active, planned or removed" ;;
      esac
    done
    # A removed entry keeps its file, so a missing number is a deleted entry.
    n=1
    while [ "$n" -lt "$highest" ]; do
      gap=$(printf 'ABI-%03d' "$n")
      [ -f "$ledger/$gap.md" ] ||
        fail "docs/abi/$gap.md is missing: a removed entry keeps its file, with Status removed, so its ID is never reused"
      n=$((n + 1))
    done
    if [ ! -f "$ledger/README.md" ]; then
      fail "docs/abi/README.md is missing: the ledger's format and ID rule live there"
    else
      rows=$(id_lines 'ABI-[0-9]+' "$ledger/README.md")
      if [ -n "$rows" ]; then
        fail "docs/abi/README.md holds an entry; each entry is a file of its own:"
        printf '%s\n' "$rows" | cut -c1-80 | sed 's/^/  /'
      fi
    fi
    finish && pass "docs/abi/: $count entries, each named for its ID with a known status"
    ;;
esac
