#!/bin/sh
# scripts/division-sites-test.sh: fixture test for scripts/division-sites.sh.
# It plants a small tree under a directory named g[1] (so the run also has
# glob characters in the path), runs the script over it with --list, and
# asserts the exact region of every planted site, or that a line is no site
# at all. The cases are the ways a `#[cfg(test)]` or `#[cfg(kani)]`
# attribute can sit on code (a struct field, an enum variant, a match arm,
# a call argument, a statement, a `use`, an item with a body, one with
# generics, `mod name;`), each followed by a shipped division that must
# come out `plain`, a verus! block, an external_body body followed by a
# verus function, and the negative controls (comment, block comment, string,
# char, lifetime, `fn muldiv`, `use` of muldiv).
#
# The last case breaks a copy of the scanner back to the rule that a pending
# attribute ends only at a `{` or a `;` and expects the cases to fail on
# it: a test that cannot go red proves nothing.
#
# This script is not wired into CI (that is a maintainer decision).
set -eu

. "$(dirname "$0")/../ci/lib.sh"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
root="$tmp/g[1]/w"
scripts=$REPO_ROOT/scripts

plant() {
  rm -rf "$root"
  mkdir -p "$root/crates/cg-libpng-core/src" "$root/crates/cg-libpng-capi/src"
  cat >"$root/crates/cg-libpng-core/src/lib.rs" <<'EOF'
#[cfg(test)]
mod only_test;

struct S {
    #[cfg(test)]
    hook: u32,
}
fn s_field(a: u32, b: u32) -> u32 { a / b }

struct T {
    #[cfg(test)]
    hook: u32
}
fn s_last_field(a: u32, b: u32) -> u32 { a / b }

enum E {
    #[cfg(test)]
    V(u32),
    W,
}
fn s_variant(a: u32, b: u32) -> u32 { a / b }

fn arms(x: u32) -> u32 {
    match x {
        #[cfg(test)]
        1 => a_arm_t / 2,
        #[cfg(test)]
        2 => { a_arm_block_t / 2 }
        _ => a_arm_p / 3,
    }
}

fn args() {
    call(
        #[cfg(test)]
        a_arg_t / 2,
        a_arg_p / 3,
    );
}

#[cfg(test)]
fn item_t(a: u32) -> u32 { a / 2 }
fn s_after_item(a: u32) -> u32 { a / 3 }

#[cfg(test)]
fn generic_t<A, B>(a: u32) -> u32 {
    let in_generic_t = a / 2;
    in_generic_t
}
fn s_after_generic(a: u32) -> u32 { a / 3 }

fn stmts(a: u32) -> u32 {
    #[cfg(test)]
    let st_t = a / 2;
    let st_p = a / 3;
    st_p
}

#[cfg(test)]
use crate::x::y;
fn s_after_use(a: u32) -> u32 { a / 3 }

#[cfg(kani)]
mod k { fn kn(a: i32) -> i32 { a / 3 } }

#[cfg(test)]
mod tests {
    fn in_mod_t(x: u32, y: u32) -> u32 { x /= y }
}
fn s_after_mod(x: u32, y: u32) -> u32 { x / y }

verus! {
fn v_first(x: u32, y: u32) -> u32 { x / y }
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn ex(x: f64, y: f64) -> f64
    ensures
        true,
{
    let ex_in = { x / y };
    let ex_out = x / y;
    ex_out
}
fn v_after_ext(x: u32, y: u32) -> u32 { x / y }
}

// neg_comment: a / b
/* neg_block: a / b */
fn negatives() {
    let neg_string = "a / b and 50% and // not a comment";
    let neg_char = '/';
    let neg_quote = '"';
    let neg_life: &'static str = "";
}
fn muldiv(a: i32) -> i32 { a }
use crate::gamma::muldiv;
fn pos_rem(x: u32, y: u32) -> u32 { x % y }
fn pos_name(x: u32, y: u32) -> Option<u32> { x.checked_div(y) }
EOF
  printf '%s\n' 'fn only_t(a: u32) -> u32 { a / 2 }' >"$root/crates/cg-libpng-core/src/only_test.rs"
  printf '%s\n' 'fn f(a: u32) -> u32 { a }' >"$root/crates/cg-libpng-capi/src/lib.rs"
}

# check SCRIPT: run SCRIPT over the planted tree; set `bad` to the number of
# sites in a wrong region and `report` to one line per case.
check() {
  list=$(sh "$1" --list "$root" 2>&1) || true
  bad=0
  report=
  while read -r token want; do
    case $token in
      \#*|'') continue ;;
    esac
    got=$(printf '%s\n' "$list" | awk -v t="$token" 'index($0, t) { split($0, f, ":"); print f[3]; exit }')
    [ -n "$got" ] || got=none
    if [ "$got" = "$want" ]; then
      report="$report
ok $token $want"
    else
      bad=$((bad + 1))
      report="$report
BAD $token: want $want, got $got"
    fi
  done <<'EOF'
# token (a string only that source line holds)   region
s_field                 plain
s_last_field            plain
s_variant               plain
a_arm_t                 test
a_arm_block_t           test
a_arm_p                 plain
a_arg_t                 test
a_arg_p                 plain
item_t                  test
s_after_item            plain
in_generic_t            test
s_after_generic         plain
st_t                    test
st_p                    plain
s_after_use             plain
kn(                     kani
in_mod_t                test
s_after_mod             plain
v_first                 verus
ex_in                   external
ex_out                  external
v_after_ext             verus
only_t                  test
pos_rem                 plain
pos_name                plain
neg_comment             none
neg_block               none
neg_string              none
neg_char                none
neg_quote               none
neg_life                none
muldiv(a:               none
gamma::muldiv;         none
EOF
}

plant
check "$scripts/division-sites.sh"
if [ "$bad" -eq 0 ]; then
  pass "division-sites: every planted site is in its region"
else
  fail "division-sites: $bad planted sites in the wrong region"
  printf '%s\n' "$report" | grep '^BAD' | sed 's/^/  | /'
fi

# The counts of the planted tree, in the summary mode.
want_total=$(printf '%s\n' "$list" | grep -c .)
got_total=$(sh "$scripts/division-sites.sh" "$root" | awk '$1 == "total" { print $2 }')
if [ "$got_total" = "$want_total" ]; then
  pass "division-sites: the summary's total is the number of listed sites ($got_total)"
else
  fail "division-sites: summary total $got_total, listed $want_total"
fi

# Self-check: the old rule, a pending attribute ending only at `{` or `;`.
sed -e 's/? "item" : "span"/? "item" : "item"/' -e 's/depth < pdepth/0/' \
  "$scripts/division-sites.sh" >"$tmp/old-rule.sh"
if cmp -s "$tmp/old-rule.sh" "$scripts/division-sites.sh"; then
  fail "division-sites: the self-check could not break the scanner (the patterns no longer match)"
else
  check "$tmp/old-rule.sh"
  if [ "$bad" -gt 0 ]; then
    pass "division-sites: the old rule puts $bad planted sites in the wrong region"
  else
    fail "division-sites: the old rule passes every case, so the cases cannot go red"
  fi
fi

finish
