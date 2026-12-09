#!/bin/sh
# ci/mutate-memory.sh [--allocs] [--only FILE] [--sites]: mutation check of the memory
# the library takes from the application's hooks and gives back.
#
# Default, the frees. Every place cg-libpng-capi hands memory back to the
# hooks is a single-line statement: `unsafe { ...free...(...) };`, or the
# `x.end();` of a zlib stream, which frees what zlib held. For each one, this
# script switches it off in a scratch copy of the tree (`if false { ... }`),
# runs the unit tests of cg-libpng-capi, and expects one of them to fail: a
# free nothing tests is a leak nobody would notice. The tests track every
# block against a pool (src/mem_family.rs).
#
# --allocs, the allocations. Each single-line `let x = unsafe { ...alloc... };`, and each single-line `unsafe { ...alloc... }` that is the value of a block (an `if` arm, a function's tail), is run twice in a scratch copy, the first time in a block of its own, so one block is made that nothing records or frees: a leak at that site. A test that checks the pool at the end must fail. A survivor is an allocation no test that checks the pool reaches.
#
# A survivor must be listed in ci/mutate-frees.accepted (ci/mutate-allocs.accepted
# for --allocs) with the reason it cannot leak or cannot be reached. The key
# is the file, the statement and which occurrence of that statement in the
# file it is, not a line number. Lines can be removed from the list, and one
# that now fails is stale, as in the conformance ratchet.
#
# --sites prints the number of sites of each mode ("frees N", "allocs M") and stops; docs/handoff.md states them (ci/check-handoff.sh). --keys prints the key of each site of the mode, one per line, and stops: ci/check-handoff.sh checks that every accepted entry still names a site.
#
# Slow: one incremental build and run of the crate's tests per site (about
# 2 seconds each on a large VM: the runs at c723537 took 4 min 17 s for
# 129 frees and 2 min 14 s for 59 allocations, VM start included), so it is not part of `make lint`. --only FILE runs the sites
# in FILE, one `path:line` per line, as the report prints them.
set -eu

. "$(dirname "$0")/lib.sh"

only=
mode=frees
count_sites=
print_keys=
while [ $# -gt 0 ]; do
  case $1 in
    --allocs) mode=allocs; shift ;;
    --sites) count_sites=1; shift ;;
    --keys) print_keys=1; shift ;;
    --only)
      only=${2:?--only needs a file}
      only=$(cd "$(dirname "$only")" && pwd)/$(basename "$only")
      shift 2 ;;
    *) echo "usage: $0 [--allocs] [--only FILE] [--sites] [--keys]" >&2; exit 2 ;;
  esac
done

accepted="$REPO_ROOT/ci/mutate-$mode.accepted"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tar --exclude=./target --exclude=./.git -C "$REPO_ROOT" -cf - . | tar -xf - -C "$work"
cd "$work"
# A target directory of its own: the copy keeps the tree's mtimes, which are
# older than the last mutant a shared target directory holds, so cargo would
# take that mutant for the build of the unmutated copy.
export CARGO_TARGET_DIR="$work/target"
SRC=crates/$FFI_CRATE/src

FREE_PAT='(free_base|free_raw|free_one|free_exif|free_iccp|free_pcal|free_scal|free_any|hookmem::free|free_info_data|free_slot|free_pieces|free_z|free_block|free_chunk_buf|free_write_bufs|free_read_bufs|free_list|free_working|free_save|free_read_tables|free_blobs|free_tables|free_table|free_kind|free_written|free_writing|free_arrays|free_old_arrays|png_free_data|png_destroy_info_struct|destroy_struct|end_streams|inflateEnd|deflateEnd)\(|\.end\(\);'
# Allocations that are not also frees (`fresh_slot` and `fresh_block` free
# first, so running them twice leaks nothing). `copy_block`, `alloc_pair` and
# `block` only allocate, so running them twice leaks one block; `grow`,
# `push_piece` and the like change the struct, and a second call would not.
ALLOC_PAT='(alloc_base|alloc_zeroed|try_alloc|malloc_or_fail|hookmem::alloc|alloc_array|alloc_rows|png_malloc|png_calloc|copy_block|alloc_pair)\b|(^|[^_a-z])block\('

# select_sites MODE OUT: file:line of each single-line statement of MODE,
# outside the tests and outside the simplified API, whose internal struct has
# no hooks of its own, written to OUT.
select_sites() {
  _mode=$1
  : >"$2"
  for f in "$SRC"/*.rs; do
    case $f in */simplified*|*/mem_family.rs|*/mem_hooks.rs|*/testutil.rs) continue ;; esac
    # The tests start at the first `#[cfg(test)]` that opens a module; one on
    # a function (lifecycle.rs has one) does not end the code under test.
    lim=$(awk '/^#\[cfg\(test\)\]/ { t = NR; next } t && /^#\[/ { next } t && /^(pub(\([a-z]+\))? )?mod [a-z_]+ \{/ { print t; exit } { t = 0 }' "$f")
    lim=${lim:-999999}
    if [ "$_mode" = frees ]; then
      candidates=$(grep -nE '^[[:space:]]*(unsafe \{ .*\};|[a-z_.]+\.end\(\);)$' "$f" | grep -E "$FREE_PAT" | grep -v 'fn ' || true)
    else
      candidates=$(grep -nE '^[[:space:]]*(let [^=]+ = unsafe \{ .*\}(\.cast::<[^>]*>\(\))?;|unsafe \{ .*\})$' "$f" | grep -E "$ALLOC_PAT" | grep -vE 'fn |fresh_slot|fresh_block' || true)
    fi
    printf '%s\n' "$candidates" | grep -v '^$' |
      while IFS=: read -r n _; do
        if [ "$n" -lt "$lim" ]; then
          echo "$f:$n" >>"$2"
        fi
      done
  done
}

# site_key FILE LINE: the key of a site in the accepted lists: the file, which occurrence of the statement in the file it is, and the statement.
site_key() {
  _text=$(sed -n "${2}p" "$1" | tr -s ' ' | sed 's/^ //')
  _nth=$(sed -n "1,${2}p" "$1" | grep -cF -- "$_text" || true)
  echo "${1#"$SRC"/} #$_nth $_text"
}

if [ -n "$print_keys" ]; then
  select_sites "$mode" "$work/keys.txt"
  while IFS=: read -r f n; do
    site_key "$f" "$n"
  done <"$work/keys.txt"
  exit 0
fi

if [ -n "$count_sites" ]; then
  for m in frees allocs; do
    select_sites "$m" "$work/count.txt"
    echo "$m $(wc -l <"$work/count.txt" | tr -d ' ')"
  done
  exit 0
fi

sites=$work/sites.txt
select_sites "$mode" "$sites"
[ -z "$only" ] || cp "$only" "$sites"

echo "=== Mode $mode: one site mutated at a time ($(wc -l <"$sites" | tr -d ' ') sites) ==="
[ -s "$sites" ] || { fail "no sites to switch off: the pattern or the list is wrong"; finish; exit 1; }
cargo test --locked --lib -p "$FFI_CRATE" --no-run >"$work/warm.log" 2>&1 ||
  { fail "the unmutated tests do not build (see cargo test)"; finish; exit 1; }
cargo test --locked --lib -p "$FFI_CRATE" >"$work/base.log" 2>&1 ||
  { fail "the unmutated tests fail"; finish; exit 1; }

survivors=$work/survivors.txt
: >"$survivors"
while IFS=: read -r f n; do
  key=$(site_key "$f" "$n")
  cp "$f" "$f.orig"
  if [ "$mode" = frees ]; then
    awk -v L="$n" 'NR==L { print "if false { " $0 " }"; next } { print }' "$f.orig" >"$f"
  else
    # A statement runs twice; a block's value runs once as a statement first.
    awk -v L="$n" 'NR==L && /;[[:space:]]*$/ { print "{ " $0 " }" } NR==L && !/;[[:space:]]*$/ { print "{ let _ = " $0 "; }" } { print }' "$f.orig" >"$f"
  fi
  out=$(cargo test --locked --lib -p "$FFI_CRATE" 2>&1 || true)
  cp "$f.orig" "$f"
  rm "$f.orig"
  if printf '%s\n' "$out" | grep -qE '^error(\[E[0-9]+\])?: (could not compile|aborting)|^error\[E'; then
    fail "$key: the mutant does not compile"
  elif printf '%s\n' "$out" | grep -qE '^test .* FAILED|panicked|SIGSEGV|SIGABRT|signal:'; then
    pass "$key"
  elif printf '%s\n' "$out" | grep -q 'test result: ok'; then
    echo "$key" >>"$survivors"
  else
    fail "$key: no verdict"
  fi
done <"$sites"

echo "=== Survivors ==="
if [ -z "$only" ]; then
  while IFS= read -r key; do
    [ -n "$key" ] || continue
    if grep -qxF -- "$key" "$accepted" 2>/dev/null; then
      pass "$key (accepted)"
    else
      fail "$key survives and is not in ci/mutate-$mode.accepted"
    fi
  done <"$survivors"
  # An accepted entry that no longer survives is stale.
  grep -v '^[[:space:]]*#' "$accepted" 2>/dev/null | grep -v '^[[:space:]]*$' |
    while IFS= read -r key; do
      grep -qxF -- "$key" "$survivors" || echo "$key"
    done >"$work/stale.txt" || true
  if [ -s "$work/stale.txt" ]; then
    while IFS= read -r key; do
      fail "$key is accepted but no longer survives: remove it from ci/mutate-$mode.accepted"
    done <"$work/stale.txt"
  fi
else
  while IFS= read -r key; do
    [ -n "$key" ] && echo "survivor: $key"
  done <"$survivors"
fi

finish
