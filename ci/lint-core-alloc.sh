#!/bin/sh
# ci/lint-core-alloc.sh: cg-libpng-core allocates nothing (docs/design.md
# 5.5, stage 4). The fence serves every allocation through the application's
# hooks, so the core works on slices it is given and on the stack.
#
# clippy.toml in the core crate disallows the types and macros that allocate (Vec, Box, String, CString, vec!, format!). This script covers what clippy cannot name: the methods and collections that allocate under another type. Test code may allocate: the item each #[cfg(test)] line at column 0 covers (a module or function up to its closing brace at column 0, or a one-line item) is skipped, and the code after it is checked again; a test module that uses what clippy.toml disallows says so in an `#[allow(...)]` under its #[cfg(test)]. Comments are not checked. Any other mention of clippy's disallowed lints (an `allow` or `expect` that would let a function past clippy.toml) is a hit. Every .rs file under the directory is searched, and none found is a failure.
#
# CORE_SRC overrides the directory searched.
set -eu

. "$(dirname "$0")/lib.sh"

SRC="${CORE_SRC:-$REPO_ROOT/crates/cg-libpng-core/src}"

PATTERN='\.sort\(|\.sort_by\(|\.sort_by_key\(|\.sort_by_cached_key\(|\.concat\(|\.join\(|\.repeat\(|\.to_lowercase\(|\.to_uppercase\(|to_ascii_lowercase\(|to_ascii_uppercase\(|into_owned\(|\.into_vec\(|\.into_string\(|BinaryHeap|LinkedList|to_vec\(|\.collect[:(<]|::collect\b|to_owned\(|to_string\(|\.into_boxed|Rc<|Arc<|HashMap|HashSet|BTreeMap|BTreeSet|VecDeque|Cow<|Vec::|Box::|String::|vec!|format!|alloc::|(^|[^A-Za-z_])(Rc|Arc)::|clippy::disallowed_'

echo "=== The core allocates nothing ==="
files=$(find "$SRC" -name '*.rs' -type f | sort)
if [ -z "$files" ]; then
  fail "no core source files under $SRC"
  finish
  exit 1
fi
hits=$(for f in $files; do
  awk -v f="$f" '
    skip == 2 { if ($0 ~ /^}/) skip = 0; next }
    skip == 1 {
      # Attributes (on one line or several) and comments come before the item.
      if ($0 !~ /^[a-z]/) next
      skip = ($0 ~ /\{[[:space:]]*$/) ? 2 : 0
      next
    }
    /^#\[cfg\(test\)\]/ { skip = 1; next }
    /^[[:space:]]*\/\// { next }
    { print f ":" NR ": " $0 }
  ' "$f"
done | grep -E "$PATTERN" || true)

if [ -n "$hits" ]; then
  printf '%s\n' "$hits"
  fail "the core crate allocates in code that is not a test"
else
  pass "no allocating method or collection in $(printf '%s\n' "$files" | wc -l | tr -d ' ') core source files"
fi

finish
