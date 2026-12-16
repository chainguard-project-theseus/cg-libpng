#!/bin/sh
# ci/lint-unsafe.sh: the root Cargo.toml denies unsafe_code for the
# workspace; every workspace member lives under crates/ and inherits the
# workspace lints (`[lints] workspace = true`); every crate but
# cg-libpng-capi has #![forbid(unsafe_code)] at its crate roots (the
# library's and each binary's: src/lib.rs, src/main.rs, src/bin/), or the
# Verus pair (below); and every target of every crate but cg-libpng-capi
# checks with unsafe_code forbidden on the command line, which no attribute
# can lower.
#
# The Verus pair is the root of a crate Verus verifies, its two lines
# always together:
#   #![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#   #![cfg_attr(verus_keep_ghost, deny(unsafe_code))]
# Every ordinary build forbids unsafe code; only Verus's build, whose
# assume_specification contracts expand to unsafe items that ordinary
# builds erase, denies it instead. The forbid check below runs an ordinary
# build, so it holds such a crate to the forbid as well.
#
# The manifest checks make a plain cargo build deny unsafe code too; clippy's
# undocumented_unsafe_blocks (deny) requires a SAFETY: comment for each
# unsafe block in cg-libpng-capi, and missing_safety_doc and
# unnecessary_safety_doc (deny, check-private-items in clippy.toml) a
# "# Safety" section on every unsafe fn and on no safe one.
#
# Clippy accepts one SAFETY: comment above a statement for every block in
# it, so the last check here requires each unsafe block to have a comment
# of its own (CONTRIBUTING S2): between two blocks, a new SAFETY: comment.
#
# The self-test at the end runs the root rule on planted roots, those it
# must accept and those it must refuse.
set -eu

. "$(dirname "$0")/lib.sh"

# forbid_lists_name FILE: some #![forbid(...)] attribute of FILE, at the
# start of a line and outside a block comment, has unsafe_code as an
# element of its list, read up to its )] since rustfmt may wrap the list
# across lines. Each line first loses its backslash escapes (so an escaped
# quote cannot end a string early), then has its string literals blanked,
# then loses its // comment, so a `reason = "..."` string or a comment
# neither names the lint nor closes the attribute, and the list is matched
# only between #![forbid( and its )]: unsafe_code counts only with a
# comma, a space or the ( before it and a comma, a space or the ) after
# it, so a lint whose name merely contains it does not.
#
# Spellings a line-based reader cannot follow stop the reading, so that
# only the attributes read before them count: a raw string (r"..",
# r#".."#, br"..", cr"..") on a line, since it has no escapes and may hold
# quotes; an odd number of quotes left after the strips (counted by a gsub
# that replaces each with itself, `&`), which is a string the line opens
# and does not close (a backslash-newline continuation, or a newline in
# the literal); a quote on a line that opens or closes a block comment;
# and on an attribute's lines, any /* that survives the strips, inside the
# list or after its )]. Block comments that open on a line of their own
# are followed, nested as Rust nests them, so an attribute inside one does
# not count. All of these refuse more than Rust does (a plain string
# ending in a space and `r`, a '"' char literal, a reason wrapped across
# lines, a block comment after the )]), the safe direction.
#
# The same reading takes the Verus pair: each of its two lines counts
# only as the whole line (trailing whitespace allowed, no comment), outside
# a block comment and outside a wrapped #![forbid(...)], and read before
# any spelling that stops the reading; both lines must count.
forbid_lists_name() {
  awk 'function strip(s) { gsub(/\\./, "", s); gsub(/"[^"]*"/, "\"\"", s); sub(/\/\/.*$/, "", s); return s }
       function odd_quotes(s) { return gsub(/"/, "&", s) % 2 }
       function walk(s,   i, t) {
         for (i = 1; i < length(s); i++) {
           t = substr(s, i, 2)
           if (t == "/*") { d++; moved = 1; i++ }
           else if (t == "*/" && d > 0) { d--; moved = 1; i++ }
         }
       }
       !attr && d == 0 && /^#!\[forbid\(/ { attr = " " }
       !attr && d == 0 && /^#!\[cfg_attr\(not\(verus_keep_ghost\), forbid\(unsafe_code\)\)\][[:space:]]*$/ { pair_forbid = 1 }
       !attr && d == 0 && /^#!\[cfg_attr\(verus_keep_ghost, deny\(unsafe_code\)\)\][[:space:]]*$/ { pair_deny = 1 }
       /(^|[^[:alnum:]_])[bc]?r#*"/ && (attr || d == 0) { exit }
       attr {
         l = strip($0)
         if (l ~ /\/\*/ || odd_quotes(l)) exit
         attr = attr l " "
         if (l ~ /\)\]/) {
           sub(/\)\].*$/, ")", attr)
           if (attr ~ /[(,[:space:]]unsafe_code[,)[:space:]]/) found = 1
           attr = ""
         }
         next
       }
       d > 0 { moved = 0; walk($0); if (moved && /"/) exit; next }
       {
         l = strip($0)
         if (odd_quotes(l)) exit
         moved = 0; walk(l)
         if (moved && /"/) exit
       }
       END { exit !(found || (pair_forbid && pair_deny)) }' "$1"
}

# root_forbids FILE: the crate root FILE forbids unsafe code, with
# #![forbid(unsafe_code)] (alone or in a list) or with both lines of the
# Verus pair, as forbid_lists_name reads them.
root_forbids() {
  forbid_lists_name "$1"
}

# ------------------------------------------------------- workspace lint
echo "=== Workspace lint ==="
# unsafe_code = "deny" (or an inline table with level = "deny") in
# [workspace.lints.rust].
if awk '/^[[:space:]]*\[/ { inrust = ($0 ~ /^[[:space:]]*\[workspace\.lints\.rust\][[:space:]]*(#.*)?$/) }
    inrust && /^[[:space:]]*unsafe_code[[:space:]]*=[[:space:]]*("deny"|\{[^}]*level[[:space:]]*=[[:space:]]*"deny")/ { found = 1 }
    END { exit !found }' "$REPO_ROOT/Cargo.toml"; then
  pass "Cargo.toml denies unsafe_code for the workspace"
else
  fail "Cargo.toml lacks unsafe_code = \"deny\" in [workspace.lints.rust]"
fi

# ------------------------------------------- workspace members audit
echo "=== Workspace members audit ==="
manifests=$(cd "$REPO_ROOT" && cargo metadata --no-deps --format-version 1 --offline \
  | grep -o '"manifest_path":"[^"]*"' | sed 's/^"manifest_path":"//; s/"$//')
if [ -z "$manifests" ]; then
  fail "cargo metadata lists no workspace members"
fi
# One path per line, read in this shell (a here-document, not a pipe), so
# paths with spaces stay whole and fail still counts.
while IFS= read -r m; do
  [ -n "$m" ] || continue
  rel=${m#"$REPO_ROOT"/}
  case "$rel" in
    crates/*/Cargo.toml) pass "member ${rel%/Cargo.toml} is under crates/" ;;
    *) fail "member ${rel%/Cargo.toml} is NOT under crates/" ;;
  esac
  # workspace = true in a [lints] table, or, before the first table,
  # lints.workspace = true or lints = { workspace = true }.
  if awk '/^[[:space:]]*\[/ { intable = 1; inlints = ($0 ~ /^[[:space:]]*\[lints\][[:space:]]*(#.*)?$/); next }
      inlints && /^[[:space:]]*workspace[[:space:]]*=[[:space:]]*true/ { found = 1 }
      !intable && /^[[:space:]]*lints[[:space:]]*(\.[[:space:]]*workspace[[:space:]]*=[[:space:]]*true|=[[:space:]]*\{[^}]*workspace[[:space:]]*=[[:space:]]*true)/ { found = 1 }
      END { exit !found }' "$m"; then
    pass "$rel inherits the workspace lints"
  else
    fail "$rel lacks [lints] workspace = true"
  fi
done <<MANIFESTS
$manifests
MANIFESTS

# ----------------------------------------------------------- zone check
echo "=== Zone check ==="
while IFS= read -r m; do
  [ -n "$m" ] || continue
  dir=$(dirname "$m")
  [ "$(basename "$dir")" = "$FFI_CRATE" ] && continue
  # The crate roots cargo finds by itself: the library's, and each binary's.
  roots=0
  for root in "$dir/src/lib.rs" "$dir/src/main.rs" "$dir"/src/bin/*.rs "$dir"/src/bin/*/main.rs; do
    [ -f "$root" ] || continue
    roots=$((roots + 1))
    rel=${root#"$REPO_ROOT"/}
    if root_forbids "$root"; then
      pass "$rel"
    else
      fail "$rel lacks #![forbid(unsafe_code)] (or the Verus pair, both lines)"
    fi
  done
  [ "$roots" -gt 0 ] || fail "${dir#"$REPO_ROOT"/} has no crate root (src/lib.rs, src/main.rs, src/bin/)"
done <<MANIFESTS
$manifests
MANIFESTS

# ---------------------------------------------------------- forbid check
echo "=== Forbid check ==="
# A command-line forbid cannot be lowered by any attribute (rustc names the
# line, E0453), reaches bins, tests, benches, examples, build.rs and
# macro-expanded code, and RUSTFLAGS replaces every .cargo/config rustflags.
# cg-libpng-capi stays a leaf of the member graph, so excluding it
# leaves nothing that needs it.
if (cd "$REPO_ROOT" && RUSTFLAGS=-Funsafe_code cargo check --locked --workspace --all-targets --exclude "$FFI_CRATE"); then
  pass "every target but $FFI_CRATE's checks with unsafe_code forbidden"
else
  fail "a crate other than $FFI_CRATE uses unsafe code or lowers unsafe_code (cargo check above)"
fi

# --------------------------------------------- one SAFETY comment per block
echo "=== One SAFETY comment per unsafe block ==="
shared=$(for f in "$REPO_ROOT"/crates/*/src/*.rs; do
  awk -v f="$f" '
    /\/\/[[:space:]]*SAFETY:/ { owner = NR; used = 0 }
    {
      code = $0
      sub(/\/\/.*$/, "", code)
      n = gsub(/(^|[^A-Za-z0-9_])unsafe \{/, "&", code)
      while (n-- > 0) {
        if (owner == 0 || used) print f ":" NR ": an unsafe block without a SAFETY: comment of its own"
        used = 1
      }
    }
  ' "$f"
done)
if [ -z "$shared" ]; then
  pass "each unsafe block has a SAFETY: comment of its own"
else
  printf '%s\n' "$shared" | sed 's/^/  /'
  fail "a SAFETY: comment covers more than one unsafe block (CONTRIBUTING S2)"
fi

# --------------------------------------------------------------- self-test
echo "=== Self-test ==="
# Each planted root is NAME, the verdict root_forbids must give (ok or
# refuse), and its lines.
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
# expect NAME VERDICT LINE...: plant LINE... as a root and check VERDICT.
expect() {
  _name=$1 _want=$2
  shift 2
  printf '%s\n' "$@" > "$plant/lib.rs"
  if root_forbids "$plant/lib.rs"; then _got=ok; else _got=refuse; fi
  if [ "$_got" = "$_want" ]; then
    pass "self-test: $_name: $_want"
  else
    fail "self-test: $_name: got = $_got, want = $_want"
  fi
}
pair_forbid='#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]'
pair_deny='#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]'
expect "forbid" ok '#![forbid(unsafe_code)]'
expect "forbid in a list" ok '#![forbid(missing_docs, unsafe_code)]'
expect "forbid wrapped by rustfmt" ok '#![forbid(' '    missing_docs,' '    unsafe_code' ')]'
expect "the Verus pair" ok "$pair_forbid" "$pair_deny" 'pub fn f() {}'
expect "the Verus pair, deny first" ok "$pair_deny" "$pair_forbid"
expect "no attribute" refuse 'pub fn f() {}'
expect "deny alone" refuse '#![deny(unsafe_code)]'
expect "another lint forbidden" refuse '#![forbid(unsafe_op_in_unsafe_fn)]'
expect "the pair's forbid alone" refuse "$pair_forbid"
expect "the pair's deny alone" refuse "$pair_deny"
expect "the pair commented out" refuse "// $pair_forbid" "// $pair_deny"
expect "the pair with its cfgs swapped" refuse \
  '#![cfg_attr(verus_keep_ghost, forbid(unsafe_code))]' \
  '#![cfg_attr(not(verus_keep_ghost), deny(unsafe_code))]'
expect "forbid under another cfg" refuse '#![cfg_attr(test, forbid(unsafe_code))]'
# The list as Rust reads it (the cases of another port's reader,
# then this reader's own).
expect "after doc comments" ok '//! doc comment' '' '#![forbid(unsafe_code)]' 'fn x() {}'
expect "a trailing comment" ok '#![forbid(unsafe_code)] // Zone S'
expect "wrapped with a trailing comma" ok '#![forbid(' '    missing_docs,' '    unsafe_code,' ')]'
expect "brackets in a comment in the list" ok '#![forbid(' '    missing_docs, // see )]' '    unsafe_code' ')]'
expect "a URL in the reason" ok '#![forbid(unsafe_code, reason = "see https://example.org")]'
expect "an escaped quote in the reason" ok '#![forbid(unsafe_code, reason = "a \"quoted\" word")]'
expect "a quote in a comment" ok '#![forbid(unsafe_code)] // a "quote'
expect "a second attribute" ok '#![forbid(missing_docs)]' '#![forbid(unsafe_code)]'
expect "after another inner attribute" ok '#![no_std]' '#![forbid(unsafe_code)]'
expect "after a one-line block comment" ok '/* block comment */' '#![forbid(unsafe_code)]'
expect "after a block doc comment" ok '/*!' ' * Crate docs, /* nested */.' ' */' '#![forbid(unsafe_code)]'
# rustc refuses an inner attribute after an item, so the build fails it.
expect "after code" ok 'fn x() {}' '#![forbid(unsafe_code)]'
expect "the lint in a trailing comment" refuse '#![forbid(missing_docs)] // unsafe_code'
expect "the lint in the reason" refuse '#![forbid(missing_docs, reason = "no unsafe_code here")]'
expect "the lint padded in the reason" refuse '#![forbid(missing_docs, reason = " unsafe_code ")]'
expect "the lint in an escaped reason" refuse '#![forbid(missing_docs, reason = "a \" unsafe_code \" b")]'
expect "the lint in a comment in the list" refuse '#![forbid(' '    missing_docs, // unsafe_code,' ')]'
expect "a lint whose name ends in it" refuse '#![forbid(not_unsafe_code)]'
expect "a lint whose name starts with it" refuse '#![forbid(unsafe_code_extra)]'
expect "a tool lint of that name" refuse '#![forbid(clippy::unsafe_code)]'
expect "allow" refuse '#![allow(unsafe_code)]'
expect "deny with the lint in a comment" refuse '#![deny(missing_docs)] // #![forbid(unsafe_code)]'
expect "unclosed" refuse '#![forbid(unsafe_code'
expect "a block comment in the list" refuse '#![forbid(missing_docs /* unsafe_code */)]'
expect "a block comment after the list" refuse '#![forbid(unsafe_code)] /* Zone S */'
expect "inside a block comment" refuse '/*' '#![forbid(unsafe_code)]' '*/'
expect "inside a nested block comment" refuse '/* /* */' '#![forbid(unsafe_code)]' '*/'
expect "a raw string with a backslash" refuse '#![forbid(missing_docs, reason = r"\")] // " unsafe_code )]'
expect "a raw string with quotes" refuse '#![forbid(missing_docs, reason = r#"a" unsafe_code "b"#)]'
expect "a raw C string with a backslash" refuse '#![forbid(missing_docs, reason = cr"\")] // " unsafe_code )]'
expect "a string continued" refuse '#![forbid(missing_docs, reason = "a \' '  unsafe_code ")]'
expect "a string across lines" refuse '#![forbid(missing_docs, reason = "a' '  unsafe_code ")]'
expect "a reason wrapped across lines" refuse '#![forbid(unsafe_code, reason = "a \' '  b")]'
expect "inside a string across lines" refuse '#![doc = "a' '#![forbid(unsafe_code)]' '"]'
# The Verus pair as the same reader reads it.
expect "the pair with trailing whitespace" ok "$pair_forbid  " "$pair_deny	"
expect "the pair after a one-line block comment" ok '/* block comment */' "$pair_forbid" "$pair_deny"
expect "the pair after a block doc comment" ok '/*!' ' * Crate docs.' ' */' "$pair_forbid" "$pair_deny"
expect "the pair inside a block comment" refuse '/*' "$pair_forbid" "$pair_deny" '*/'
expect "the pair inside a nested block comment" refuse '/* /* */' "$pair_forbid" "$pair_deny" '*/'
expect "the pair's forbid inside a block comment" refuse '/*' "$pair_forbid" '*/' "$pair_deny"
expect "the pair's deny inside a block comment" refuse "$pair_forbid" '/*' "$pair_deny" '*/'
expect "the pair with a trailing comment" refuse "$pair_forbid // Zone S" "$pair_deny // Zone S"
expect "the pair inside a string across lines" refuse '#![doc = "a' "$pair_forbid" "$pair_deny" '"]'

# The root Cargo.toml takes every directory under crates/ as a member: a
# copy of it, with two crates planted under crates/ that no line of it
# names, has exactly those two as members.
# An absolute path with its links resolved, as cargo prints the members,
# also when TMPDIR is relative or a link.
ws=$(cd "$plant" && pwd -P)/ws
for c in zz-one zz-two; do
  mkdir -p "$ws/crates/$c/src"
  printf '%s\n' '[package]' "name = \"$c\"" 'version = "0.0.0"' 'edition.workspace = true' \
    '' '[lints]' 'workspace = true' > "$ws/crates/$c/Cargo.toml"
  : > "$ws/crates/$c/src/lib.rs"
done
cp "$REPO_ROOT/Cargo.toml" "$ws/Cargo.toml"
if _members=$(cd "$ws" && cargo metadata --no-deps --format-version 1 --offline \
  | grep -o '"manifest_path":"[^"]*"' | sed 's/^"manifest_path":"//; s/"$//' | sort | tr '\n' ' '); then
  _want="$ws/crates/zz-one/Cargo.toml $ws/crates/zz-two/Cargo.toml "
  if [ "$_members" = "$_want" ]; then
    pass "self-test: a crate planted under crates/ is a member without a line in Cargo.toml"
  else
    fail "self-test: crates planted under crates/: members = '$_members', want = '$_want'"
  fi
else
  fail "self-test: cargo metadata failed on the planted workspace"
fi

finish
