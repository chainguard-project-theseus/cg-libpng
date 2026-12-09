#!/bin/sh
# scripts/division-sites.sh [--list] [DIR]: the inventory of divisions and
# remainders in the shipped crates (class D, divide by zero), by a command
# anyone can rerun.
#
#   (no option)  the count of lines with a division site per region
#   --list       one line per site: file:line:region: the source line
#
# A site is a `/`, `/=`, `%` or `%=` operator, or a call to a function whose
# name is a division or remainder: div_*, rem_*, checked_div, checked_rem,
# wrapping_/saturating_/overflowing_ forms of those, muldiv, is_multiple_of,
# next_multiple_of. Comments, string literals and char literals are blanked
# first, so `//`, `/* */`, "50%" and '/' are not sites. The definition of
# such a function (after `fn`) and a `use` of one are not sites.
#
# Each site has one region, the first that applies:
#
#   test   inside an item under #[cfg(test)], or in a file that
#          `#[cfg(test)] mod name;` declares
#   kani   inside an item under #[cfg(kani)] (the Kani harnesses)
#   external  inside the body of a function under #[verifier::external_body],
#          which Verus does not verify: its divisions are not under the
#          non-zero divisor obligation (gamma.rs: muldiv, reciprocal,
#          reciprocal2, correct_16bit, pow_16, the Kani seams S-cm1 to S-cm5)
#   verus  inside a `verus! { ... }` block, outside those bodies, where Verus
#          requires the divisor of an executable `/` or `%` to be non-zero.
#          The region includes spec and proof code, whose divisions are not
#          executable
#   plain  everything else: shipped code that nothing proves, which the
#          audit reads
#
# The unit is the source line: a line with two sites counts once. The
# scanner knows the forms the crates use and warns on stderr about a raw
# string (r"..", r#".."#), which it does not blank; it does not parse Rust.
# Only `#[cfg(test)]` and `#[cfg(kani)]` exactly are recognised as
# attributes; an item under another cfg(...) of test or kani counts as plain
# or verus. An attribute on an item with a body covers its braces; on a field,
# variant, match arm, argument or statement it covers that element, up to the
# next `,` or `;` at its level or a closing `}`; where unsure a line counts as
# plain, the audited region.
#
# scripts/division-sites-test.sh plants a tree and asserts the region of each
# site. Neither script is wired into CI.
#
# DIR is the repository (default: this one). Needs sh, find, sort and awk
# (POSIX awk only) and tr.
set -eu

mode=count
case ${1:-} in
  --list) mode=list; shift ;;
  -*) echo "usage: $0 [--list] [DIR]" >&2; exit 2 ;;
esac
repo=${1:-$(cd "$(dirname "$0")/.." && pwd)}
cd "$repo"

crates="crates/cg-libpng-core/src crates/cg-libpng-capi/src"
# shellcheck disable=SC2086
files=$(find $crates -name '*.rs' | LC_ALL=C sort)

# shellcheck disable=SC2016
prog='
# strip(line): LINE with comments and string and char literals blanked to
# spaces, in the state kept across lines (block comment depth, open string).
function strip(s,    out, i, n, c, c2, c3, j) {
  out = ""; n = length(s); i = 1
  while (i <= n) {
    c = substr(s, i, 1); c2 = substr(s, i + 1, 1)
    if (blockdepth > 0) {
      if (c == "/" && c2 == "*") { blockdepth++; i += 2; out = out "  "; continue }
      if (c == "*" && c2 == "/") { blockdepth--; i += 2; out = out "  "; continue }
      out = out " "; i++; continue
    }
    if (instr) {
      if (c == "\\") { out = out "  "; i += 2; continue }
      if (c == "\"") instr = 0
      out = out " "; i++; continue
    }
    if (c == "/" && c2 == "/") break
    if (c == "/" && c2 == "*") { blockdepth = 1; i += 2; out = out "  "; continue }
    if (c == "\"") { instr = 1; out = out " "; i++; continue }
    if (c == "r" && (c2 == "\"" || c2 == "#") && (i == 1 || substr(s, i - 1, 1) !~ /[A-Za-z0-9_]/)) {
      j = i + 1
      while (substr(s, j, 1) == "#") j++
      if (substr(s, j, 1) == "\"") print FILENAME ":" FNR ": raw string, not blanked" > "/dev/stderr"
    }
    if (c == "\x27") {
      c3 = substr(s, i + 2, 1)
      if (c2 == "\\") {
        j = i + 2
        while (j <= n && substr(s, j + 1, 1) != "\x27") j++
        j += 2
        while (i < j && i <= n) { out = out " "; i++ }
        continue
      }
      if (c3 == "\x27") { out = out "   "; i += 3; continue }
    }
    out = out c; i++
  }
  return out
}

# isname(w): whether the identifier W is a division or remainder function.
function isname(w) {
  if (w ~ /^(div|rem)_/) return 1
  if (w ~ /^(checked|wrapping|saturating|overflowing)_(div|rem)/) return 1
  if (w == "muldiv" || w == "is_multiple_of" || w == "next_multiple_of") return 1
  return 0
}

# region(): the region of the innermost enclosing items, by precedence.
function region(    k, t, kn, v, ex) {
  t = 0; kn = 0; v = 0; ex = 0
  if (filetest) return "test"
  for (k = 1; k <= sp; k++) {
    if (stk_kind[k] == "test") t = 1
    else if (stk_kind[k] == "kani") kn = 1
    else if (stk_kind[k] == "external") ex = 1
    else if (stk_kind[k] == "verus") v = 1
  }
  if (pending == "test") t = 1
  else if (pending == "kani") kn = 1
  if (t) return "test"
  if (kn) return "kani"
  if (ex) return "external"
  if (v) return "verus"
  return "plain"
}

function reset() { blockdepth = 0; instr = 0; sp = 0; pending = ""; pmode = ""; pdepth = 0; paren = 0; vpend = 0; epend = 0; prevtok = ""; filetest = 0; depth = 0 }

FNR == 1 {
  reset()
  file = FILENAME
  if (file in testfile) filetest = 1
}

{
  raw = $0
  code = strip(raw)
  hit = ""
  line = code
  gsub(/[ \t]+/, "", line)
  if (line ~ /^#\[cfg\(test\)\]/ || line ~ /^#\[cfg\(kani\)\]/) {
    pending = (line ~ /^#\[cfg\(test\)\]/) ? "test" : "kani"
    pmode = ""
    pdepth = depth
    paren = 0
    sub(/^[ \t]*#\[[^]]*\]/, "", code)
  }
  # What the attribute sits on, from the first word after the attributes
  # and the modifiers (pub, unsafe, async, const, extern ...): an item with
  # a body (fn, mod, impl, struct, enum, trait, union, macro_rules) runs to
  # its `{...}` or to a `;`; anything else (a field, variant, match arm,
  # argument, `let`, `use`, expression) runs to the next `,` or `;` at its
  # own nesting level, or to the `}` that closes the enclosing item.
  if (pending != "" && pmode == "") {
    w = code
    while (w ~ /^[ \t]*#\[[^]]*\]/) sub(/^[ \t]*#\[[^]]*\]/, "", w)
    gsub(/[^A-Za-z0-9_]/, " ", w)
    m = split(w, tok, " ")
    for (t = 1; t <= m; t++) {
      if (tok[t] ~ /^(pub|crate|in|super|self|unsafe|async|const|extern|default)$/) continue
      pmode = (tok[t] ~ /^(fn|mod|impl|struct|enum|trait|union|macro_rules)$/) ? "item" : "span"
      break
    }
  }
  if (code ~ /verus!/) vpend = 1
  if (line ~ /^#\[verifier::external_body\]/) epend = 1

  # Division function names, in the region at the start of the item.
  w = code
  gsub(/[^A-Za-z0-9_]/, " ", w)
  m = split(w, tok, " ")
  if (code ~ /^[ \t]*(pub(\([a-z]+\))?[ \t]+)?use[ \t]/) m = 0
  for (t = 1; t <= m; t++) {
    if (isname(tok[t]) && prevtok != "fn" && (t == 1 || tok[t - 1] != "fn")) {
      if (hit == "") hit = region()
    }
    prevtok = tok[t]
  }
  prevtok = ""

  n = length(code)
  for (i = 1; i <= n; i++) {
    c = substr(code, i, 1)
    if (c == "(" || c == "[") paren++
    else if (c == ")" || c == "]") paren--
    else if (c == "{") {
      if (pending != "" && pmode != "span") { sp++; stk_kind[sp] = pending; stk_depth[sp] = depth; pending = ""; pmode = "" }
      else if (epend && pending == "") { sp++; stk_kind[sp] = "external"; stk_depth[sp] = depth }
      else if (vpend && pending == "") { sp++; stk_kind[sp] = "verus"; stk_depth[sp] = depth }
      if (pending == "") { epend = 0; vpend = 0 }
      depth++
    } else if (c == "}") {
      depth--
      if (sp > 0 && stk_depth[sp] == depth) sp--
      # The enclosing item closes: the attribute was on its last element.
      if (pending != "" && depth < pdepth) { pending = ""; pmode = "" }
      # A block closing at the attribute level ends a non-item (an arm
      # `X => { ... }` has no comma): the rest of an expression such as an
      # `else` block then counts as plain, the audited region.
      else if (pending != "" && pmode == "span" && depth == pdepth) { pending = ""; pmode = "" }
    } else if (c == ";" && paren <= 0) {
      # An item with no body ends the attribute (`mod name;`: see testfiles),
      # as does a statement. A `;` ends a pending verifier attribute too.
      if (pending != "" && depth == pdepth) { pending = ""; pmode = "" }
      epend = 0
    } else if (c == "," && pending != "" && pmode == "span" && paren <= 0 && depth == pdepth) {
      pending = ""; pmode = ""
    } else if (c == "/" || c == "%") {
      if (c == "/" && substr(code, i + 1, 1) == "=") i++
      hit = region()
    }
  }
  if (hit != "") {
    count[hit]++
    if (mode == "list") {
      txt = raw; sub(/^[ \t]+/, "", txt)
      printf "%s:%d:%s: %s\n", file, FNR, hit, txt
    }
  }
}

END {
  if (mode != "list") {
    nr = split("plain verus external test kani", order, " ")
    total = 0
    for (r = 1; r <= nr; r++) { printf "%-8s %d\n", order[r], count[order[r]] + 0; total += count[order[r]] }
    printf "%-8s %d\n", "total", total
  }
}
'

# The files that `#[cfg(test)] mod name;` declares are test files: a
# line-oriented pre-pass names them for the scan.
testfiles=$(
  for f in $files; do
    awk -v f="$f" '
      /^[ \t]*#\[cfg\(test\)\][ \t]*$/ { want = 1; next }
      want && /^[ \t]*(pub(\([a-z]+\))?[ \t]+)?mod[ \t]+[A-Za-z0-9_]+[ \t]*;/ {
        n = $0; sub(/^[ \t]*(pub(\([a-z]+\))?[ \t]+)?mod[ \t]+/, "", n); sub(/[ \t]*;.*/, "", n)
        d = f; sub(/[^\/]*$/, "", d); print d n ".rs"
      }
      { want = 0 }
    ' "$f"
  done | tr '\n' ' '
)

# shellcheck disable=SC2086
awk -v mode="$mode" -v testlist="$testfiles" '
  BEGIN { n = split(testlist, a, " "); for (i = 1; i <= n; i++) if (a[i] != "") testfile[a[i]] = 1 }
  '"$prog" $files
