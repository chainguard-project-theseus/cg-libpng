#!/bin/sh
# ci/challoc-matrix.sh MODE [FUZZ_SECONDS] — the allocator-sensitive checks in
# one allocator configuration, every step run whether or not an earlier one
# failed, with the status and the time of each in a summary.
#
#   plain      glibc's malloc: the baseline
#   challoc    LD_PRELOAD=$CHALLOC_LIB
#   hardened   challoc with MALLOC_CONF=double_free_scan:true,exact_sized_free:true,
#              and a probe that a double free aborts, so the setting is known
#              to be in effect
#
# Steps: cargo test, ci/abi.sh, ci/conformance.sh, ci/conformance.sh
# --reference (Wolfi's libpng under the same allocator: a failure here is
# not cg-libpng's), ci/fuzz.sh replay and, when FUZZ_SECONDS is given,
# ci/fuzz.sh run chunks FUZZ_SECONDS. The build runs first, without the
# preload. In the challoc modes ci/challoc.sh shows the preload took effect
# before any step runs.
#
#   sh ci/challoc-matrix.sh compare DIR_A DIR_B
#
# compares the decode and encode outputs two runs kept: they must be identical.
#
# Logs and kept outputs go to $MATRIX_OUT/MODE (default target/challoc-matrix).
# CHALLOC_LIB is as in ci/challoc.sh.
set -eu

. "$(dirname "$0")/lib.sh"

if [ "${1:-}" = compare ]; then
  [ $# -eq 3 ] || { echo "usage: $0 compare DIR_A DIR_B" >&2; exit 2; }
  for f in decode-ours.out encode-ours.out; do
    if cmp -s "$2/$f" "$3/$f"; then
      pass "$f is identical in $2 and $3"
    else
      fail "$f differs between $2 and $3"
    fi
  done
  finish
  exit
fi

mode=${1:-}
fuzz_seconds=${2:-}
case $mode in
  plain | challoc | hardened) ;;
  *) echo "usage: $0 plain|challoc|hardened [FUZZ_SECONDS] | compare DIR_A DIR_B" >&2; exit 2 ;;
esac

out=${MATRIX_OUT:-$REPO_ROOT/target/challoc-matrix}/$mode
rm -rf "$out"
mkdir -p "$out"
lib=${CHALLOC_LIB:-/usr/lib/libchalloc.so.0}

echo "=== challoc matrix: $mode ==="
sh "$REPO_ROOT/scripts/build.sh" >"$out/build.log" 2>&1 || {
  fail "scripts/build.sh (see $out/build.log)"
  exit 1
}
pass "scripts/build.sh"

case $mode in
  plain) ;;
  challoc | hardened)
    CHALLOC_LIB=$lib CHALLOC_PROOF_ONLY=1 sh "$REPO_ROOT/ci/challoc.sh" || exit 1
    LD_PRELOAD=$lib
    export LD_PRELOAD
    ;;
esac
if [ "$mode" = hardened ]; then
  MALLOC_CONF=double_free_scan:true,exact_sized_free:true
  export MALLOC_CONF
fi

summary="$out/summary.txt"
: >"$summary"

# step NAME COMMAND...: run it, log it, and record status and seconds.
step() {
  name=$1
  shift
  start=$(date +%s)
  rc=0
  "$@" >"$out/$name.log" 2>&1 || rc=$?
  secs=$(($(date +%s) - start))
  note=
  # A step that printed SKIP checked nothing: say so, do not call it a pass.
  if [ "$rc" -eq 0 ] && grep -aq '^SKIP' "$out/$name.log"; then note=" SKIPPED"; fi
  printf '%-22s rc=%-3s %5ss%s\n' "$name" "$rc" "$secs" "$note" | tee -a "$summary"
  if [ "$rc" -ne 0 ]; then
    fail "$name (rc $rc, $out/$name.log)"
  elif [ -n "$note" ]; then
    skip "$name" "printed SKIP, see $out/$name.log"
  else
    pass "$name"
  fi
}

# The hardened settings must be in effect: a block freed twice back to back
# aborts at the second call with double_free_scan (docs/tuning.md of challoc),
# where challoc's defaults let it pass until a flush. volatile and -O0 keep the
# compiler from removing the frees, which it does at its default level.
probe_double_free() {
  cat >"$out/dfree.c" <<'C'
#include <stdlib.h>
int main(void) { void *volatile p = malloc(48); free(p); free(p); return 0; }
C
  cc -O0 -o "$out/dfree" "$out/dfree.c" || return 1
  probe_rc=0
  "$out/dfree" >"$out/dfree.out" 2>&1 || probe_rc=$?
  [ "$probe_rc" -eq 134 ] && grep -q 'double free' "$out/dfree.out"
}
if [ "$mode" = hardened ]; then
  step hardened-probe probe_double_free
fi

step cargo-test cargo test --locked --workspace
step abi sh "$REPO_ROOT/ci/abi.sh"
for f in decode-ours.out encode-ours.out decode-ref.out encode-ref.out; do
  [ -f "$RELEASE_DIR/$f" ] && cp "$RELEASE_DIR/$f" "$out/$f"
done
step conformance sh "$REPO_ROOT/ci/conformance.sh"
step conformance-reference sh "$REPO_ROOT/ci/conformance.sh" --reference
step fuzz-replay sh "$REPO_ROOT/ci/fuzz.sh" replay
if [ -n "$fuzz_seconds" ]; then
  step fuzz-run sh "$REPO_ROOT/ci/fuzz.sh" run chunks "$fuzz_seconds"
fi

# An allocator abort is a finding even in a step that went on to pass.
aborts=$(grep -aEl 'Aborted|core dumped|SIGABRT|signal: 6|double free|invalid free' "$out"/*.log 2>/dev/null | wc -l | tr -d ' ')
printf 'logs with an abort    %s\n' "$aborts" | tee -a "$summary"
[ "$aborts" -eq 0 ] || fail "$aborts logs mention an abort"

echo "=== summary ($mode) ==="
cat "$summary"
finish
