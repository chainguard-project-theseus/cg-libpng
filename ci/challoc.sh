#!/bin/sh
# ci/challoc.sh: run the C ABI checks (ci/abi.sh) and the upstream conformance
# ratchet (ci/conformance.sh) with challoc preloaded, as
# LD_PRELOAD=/usr/lib/libchalloc.so.0 does for a consumer, and check that the
# preload took effect: the library is libchalloc.so.0, and libpng16.so.16
# binds malloc, calloc, realloc and free to it. A run that cannot show that
# fails; it is not skipped, because the checks would pass on glibc's malloc.
#
#   sh ci/challoc.sh
#
# CHALLOC_PROOF_ONLY=1 stops after the proof. CHALLOC_LIB is the path of libchalloc.so.0 (default /usr/lib/libchalloc.so.0,
# where Wolfi's challoc package puts it). libpng16.so.16 must be built
# (scripts/build.sh).
set -eu

. "$(dirname "$0")/lib.sh"

lib=${CHALLOC_LIB:-/usr/lib/libchalloc.so.0}
ours="$RELEASE_DIR/$SONAME"

echo "=== challoc ==="
if [ ! -f "$lib" ]; then
  fail "$lib not found: install challoc or set CHALLOC_LIB to libchalloc.so.0"
  exit 1
fi
if ! readelf -d "$lib" | grep -q 'SONAME.*\[libchalloc\.so\.0\]'; then
  fail "$lib does not have the soname libchalloc.so.0"
  exit 1
fi
if [ ! -f "$ours" ]; then
  fail "$ours not built: run scripts/build.sh first"
  exit 1
fi
pass "$lib is libchalloc.so.0"

# A program linked against cg-libpng, run with the preload and
# LD_DEBUG=bindings: each allocator function libpng16.so.16 calls must bind
# to challoc.
probe="$RELEASE_DIR/challoc-probe"
if ! cc -o "$probe" "$REPO_ROOT/tests/abi/smoke.c" \
    -I "$REPO_ROOT/include/" \
    -L "$RELEASE_DIR" -Wl,-rpath,"$RELEASE_DIR" \
    -Wl,--no-as-needed -l:"$SONAME"; then
  fail "tests/abi/smoke.c does not compile and link against $SONAME"
  exit 1
fi
bindings=$(LD_PRELOAD="$lib" LD_DEBUG=bindings "$probe" 2>&1 >/dev/null || true)
for symbol in malloc calloc realloc free; do
  if printf '%s\n' "$bindings" |
      grep -q "binding file .*$SONAME \[0\] to $lib \[0\]: normal symbol \`$symbol'"; then
    pass "$SONAME binds $symbol to challoc"
  else
    fail "$SONAME does not bind $symbol to $lib"
  fi
done

# CHALLOC_PROOF_ONLY=1 stops here, for ci/challoc-matrix.sh, which runs the
# checks itself.
if [ -n "${CHALLOC_PROOF_ONLY:-}" ]; then
  finish
  exit
fi

for check in abi conformance; do
  echo "=== $check with challoc preloaded ==="
  if LD_PRELOAD="$lib" sh "$REPO_ROOT/ci/$check.sh"; then
    pass "$check passes with challoc preloaded"
  else
    fail "$check fails with challoc preloaded"
  fi
done

finish
