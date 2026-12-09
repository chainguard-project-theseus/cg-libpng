#!/bin/sh
# ci/on-request-test.sh: fixture tests for the on-request and scheduled
# checks' scripts, ci/bench.sh, `ci/fuzz.sh diff` and `ci/fuzz.sh nightly`.
#
# Neither check runs on a pull request, and while cg-libpng has no
# bench/run.sh and no differential target both print SKIP, so their own
# runs prove nothing about the path a runner or a target takes. This
# script copies them into a planted tree and holds:
#   - ci/bench.sh prints SKIP with no bench/run.sh; with one, it runs it
#     with its own arguments and returns its status; `--suite SUITE` refuses
#     an unknown or malformed name, runs a --selftest without a build, and
#     otherwise builds and gives the suite a directory of only the library;
#   - `ci/fuzz.sh diff SECONDS` prints SKIP while fuzz/fuzz_targets/ has
#     no differential target (another target does not count); with one, it
#     builds it and runs its libFuzzer binary for SECONDS (a fake cargo
#     on PATH records the build and writes a binary that records its
#     run), fails when that run fails, and refuses a missing or
#     non-numeric SECONDS;
#   - `ci/fuzz.sh nightly SECONDS` prints SKIP with no target; with
#     several, it builds them all first, runs each for its share of what
#     the builds leave of SECONDS, fails when a run fails or the builds
#     take the whole budget, and refuses a missing or non-numeric SECONDS
#     (a fake clock on PATH answers `date +%s`, so the build time is
#     fixed: none, 30 s, or the whole budget);
#   - `ci/fuzz.sh replay`, with a target and no regression inputs, runs
#     the fuzz crate's rustfmt and clippy gate first: it fails when
#     rustfmt or clippy fails, and passes when both pass;
#   - ci/conformance-latest.sh (with a fake apk and a planted
#     ci/conformance.sh) refreshes Wolfi's index first, upgrades libpng
#     and libpng-dev from it and runs `ci/conformance.sh --reference`, and
#     a refresh that fails exits 1 with no upgrade and no run;
#   - ci/conformance.sh's shrink check, in a planted git repository (SKIP
#     without git): no change, a removed deviation line, and a new ABI
#     entry with a test citing it pass; a new test with no new entry, a
#     renamed entry, a deleted highest entry (also when the base has no
#     deviations.txt yet), a base blob git cannot read and a partial
#     clone that cannot fetch the base fail.
# The planted fuzz.sh is this one, with planted fuzz/fuzz_targets/.
# The lint check on-request-tests and `make lint` run it.
set -eu

. "$(dirname "$0")/lib.sh"

plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
mkdir -p "$plant/ci" "$plant/bin" "$plant/fuzz"
cp "$REPO_ROOT/ci/bench.sh" "$REPO_ROOT/ci/fuzz.sh" "$REPO_ROOT/ci/lib.sh" "$plant/ci/"
# ci/fuzz.sh's seed directories, empty.
for d in pngsuite testpngs testpngs/crashers testpngs/png-3 testpngs/badpal; do
  mkdir -p "$plant/tests/upstream/src/contrib/$d"
done

# plant_targets LIST: the planted fuzz/fuzz_targets/, one empty <name>.rs
# for each name of LIST.
plant_targets() {
  rm -rf "$plant/fuzz/fuzz_targets"
  mkdir -p "$plant/fuzz/fuzz_targets"
  for _t in $1; do
    : >"$plant/fuzz/fuzz_targets/$_t.rs"
  done
}

# A fake rustc that names the host, and a fake cargo: each call goes to
# $FAKE_LOG, and `cargo build ... --target HOST --bin NAME` writes
# $CARGO_TARGET_DIR/HOST/release/NAME, a binary that logs "run NAME ARGS"
# and exits FAKE_RC (0 by default); `cargo fmt` exits FAKE_FMT_RC and
# `cargo clippy` FAKE_CLIPPY_RC (0 by default).
cat > "$plant/bin/rustc" <<'EOF'
#!/bin/sh
echo "host: fake-host"
EOF
cat > "$plant/bin/cargo" <<'EOF'
#!/bin/sh
printf 'cargo %s\n' "$*" >> "$FAKE_LOG"
case $1 in
  fmt) exit "${FAKE_FMT_RC:-0}" ;;
  clippy) exit "${FAKE_CLIPPY_RC:-0}" ;;
esac
host= bin=
while [ $# -gt 0 ]; do
  case $1 in
    --target) host=$2; shift ;;
    --bin) bin=$2; shift ;;
  esac
  shift
done
[ -n "$bin" ] || exit 0
mkdir -p "$CARGO_TARGET_DIR/$host/release"
cat > "$CARGO_TARGET_DIR/$host/release/$bin" <<BIN
#!/bin/sh
printf 'run $bin %s\n' "\$*" >> "\$FAKE_LOG"
exit "\${FAKE_RC:-0}"
BIN
chmod +x "$CARGO_TARGET_DIR/$host/release/$bin"
EOF
chmod +x "$plant/bin/rustc" "$plant/bin/cargo"

# A fake clock: `date +%s` prints the next of FAKE_CLOCK's values (seconds,
# separated by spaces; 1000 when unset), then repeats the last; clock()
# starts the sequence again. Any other date call goes to the real one.
real_date=$(command -v date)
cat > "$plant/bin/date" <<EOF
#!/bin/sh
[ "\$*" = +%s ] || exec "$real_date" "\$@"
n_file=\$(dirname "\$FAKE_LOG")/clock.n
n=\$(cat "\$n_file" 2>/dev/null || echo 0)
n=\$((n + 1))
echo "\$n" > "\$n_file"
i=0
for v in \${FAKE_CLOCK:-1000}; do
  i=\$((i + 1))
  [ "\$i" -lt "\$n" ] || break
done
echo "\$v"
EOF
chmod +x "$plant/bin/date"
clock() { rm -f "$plant/clock.n"; }

# expect NAME WANT-STATUS WANT-TEXT COMMAND...: COMMAND, run in the planted
# tree, exits WANT-STATUS (a number, or "nonzero") and prints WANT-TEXT
# (a fixed string; empty matches anything).
expect() {
  _name=$1 _status=$2 _text=$3
  shift 3
  _rc=0
  _out=$(cd "$plant" && FAKE_LOG="$plant/fake.log" PATH="$plant/bin:$PATH" "$@" 2>&1) || _rc=$?
  case $_status,$_rc in
    nonzero,0) _ok= ;;
    nonzero,*) _ok=yes ;;
    *) if [ "$_rc" = "$_status" ]; then _ok=yes; else _ok=; fi ;;
  esac
  if [ -n "$_ok" ] && [ -n "$_text" ] && ! printf '%s\n' "$_out" | grep -qF -- "$_text"; then
    _ok=
  fi
  if [ -n "$_ok" ]; then
    pass "$_name"
  else
    fail "$_name: got = exit $_rc, want = exit $_status printing '$_text'"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

echo "=== ci/bench.sh ==="
expect "bench: no bench/run.sh prints SKIP" 0 "SKIP bench" sh ci/bench.sh
mkdir -p "$plant/bench"
cat > "$plant/bench/run.sh" <<'EOF'
#!/bin/sh
printf '%s|' "$@" > "$(dirname "$0")/args"
exit 3
EOF
expect "bench: runs bench/run.sh and returns its status" 3 "" sh ci/bench.sh a "b c"
if [ "$(cat "$plant/bench/args" 2>/dev/null)" = "a|b c|" ]; then
  pass "bench: passes its arguments to bench/run.sh"
else
  fail "bench: arguments: got = '$(cat "$plant/bench/args" 2>/dev/null)', want = 'a|b c|'"
fi
expect "bench: an unknown suite fails" 1 "unknown suite 'nope'" sh ci/bench.sh --suite nope
expect "bench: a suite name is one word" 1 "bad suite name '../x'" sh ci/bench.sh --suite ../x
# A suite that records its arguments and the library directory it was given;
# a fake build that writes the library it links.
mkdir -p "$plant/bench/demo" "$plant/scripts"
cat > "$plant/bench/demo/run.sh" <<'EOF'
#!/bin/sh
printf '%s|' "$@" > "$(dirname "$0")/args"
ls "${PORT_LIB:-/nonexistent}" > "$(dirname "$0")/lib" 2>/dev/null || :
EOF
cat > "$plant/scripts/build.sh" <<'EOF'
#!/bin/sh
. "$(dirname "$0")/../ci/lib.sh"
mkdir -p "$RELEASE_DIR" && : > "$RELEASE_DIR/$SONAME_FULL"
EOF
expect "bench: --suite --selftest runs without a build" 0 "" sh ci/bench.sh --suite demo --selftest x
if [ "$(cat "$plant/bench/demo/args")" = "--selftest|x|" ] && [ ! -s "$plant/bench/demo/lib" ]; then
  pass "bench: --selftest reaches the suite with its arguments and no library"
else
  fail "bench: --selftest: args '$(cat "$plant/bench/demo/args")', library '$(cat "$plant/bench/demo/lib")'"
fi
expect "bench: --suite builds and runs the suite" 0 "" sh ci/bench.sh --suite demo --reps 2
_want_lib=$(. "$plant/ci/lib.sh" && { echo "$SONAME_FULL"; echo "$LINK_NAMES"; } | sort -u | tr '\n' ' ')
if [ "$(cat "$plant/bench/demo/args")" = "--reps|2|" ] &&
  [ "$(sort -u "$plant/bench/demo/lib" | tr '\n' ' ')" = "$_want_lib" ]; then
  pass "bench: --suite gives the suite its arguments and a directory of only the library"
else
  fail "bench: --suite: args '$(cat "$plant/bench/demo/args")', library '$(tr '\n' ' ' < "$plant/bench/demo/lib")', want '$_want_lib'"
fi

echo "=== ci/fuzz.sh diff ==="
plant_targets ""
expect "fuzz-diff: no fuzz target prints SKIP" 0 "SKIP fuzz-diff" sh ci/fuzz.sh diff 600
plant_targets "chunks"
expect "fuzz-diff: another target is not the differential one" 0 "SKIP fuzz-diff" sh ci/fuzz.sh diff 600
plant_targets "chunks differential"
: > "$plant/fake.log"
expect "fuzz-diff: runs the differential target" 0 "PASS fuzz differential, no findings in 600s" sh ci/fuzz.sh diff 600
if grep -q -- '^cargo build .* --bin differential' "$plant/fake.log" &&
   grep -q -- '^run differential -max_total_time=600 ' "$plant/fake.log"; then
  pass "fuzz-diff: builds the differential target and runs it for SECONDS"
else
  fail "fuzz-diff: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = cargo build ... --bin differential, then run differential -max_total_time=600"
fi
if grep -q -- 'chunks' "$plant/fake.log"; then
  fail "fuzz-diff: built or ran chunks, which is not the differential target"
else
  pass "fuzz-diff: runs no other target"
fi
expect "fuzz-diff: a crash fails" nonzero "FAIL fuzz differential" env FAKE_RC=77 sh ci/fuzz.sh diff 600
expect "fuzz-diff: no SECONDS is a usage error" 2 "Usage:" sh ci/fuzz.sh diff
expect "fuzz-diff: SECONDS must be a number" nonzero "must be a number" sh ci/fuzz.sh diff soon

echo "=== ci/fuzz.sh nightly ==="
plant_targets ""
expect "fuzz-nightly: no fuzz target prints SKIP" 0 "SKIP fuzz-nightly" sh ci/fuzz.sh nightly 2400
plant_targets "chunks differential other"
: > "$plant/fake.log"
clock
expect "fuzz-nightly: runs every target" 0 "PASS fuzz other, no findings in 800s" env FAKE_CLOCK="1000 1000" sh ci/fuzz.sh nightly 2400
for t in chunks differential other; do
  if grep -q -- "^run $t -max_total_time=800 " "$plant/fake.log"; then
    pass "fuzz-nightly: runs $t for its share, 2400/3 seconds"
  else
    fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = run $t -max_total_time=800"
  fi
done
if [ "$(grep -n '^cargo build .* --bin other$' "$plant/fake.log" | cut -d: -f1 | head -n 1)" -lt "$(grep -n '^run chunks ' "$plant/fake.log" | cut -d: -f1)" ] 2>/dev/null; then
  pass "fuzz-nightly: builds every target before the first run"
else
  fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = every cargo build before the first run"
fi
# Builds that take 30 s leave 2370 s: 790 for each of the three.
: > "$plant/fake.log"
clock
expect "fuzz-nightly: the build time comes off the budget" 0 "built in 30s; 3 target(s), 790s each of the 2370s left" env FAKE_CLOCK="1000 1030" sh ci/fuzz.sh nightly 2400
for t in chunks differential other; do
  if grep -q -- "^run $t -max_total_time=790 " "$plant/fake.log"; then
    pass "fuzz-nightly: runs $t for its share of what the builds leave"
  else
    fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = run $t -max_total_time=790"
  fi
done
clock
expect "fuzz-nightly: a budget the builds use up fails" nonzero "took 2400s of the 2400s budget" env FAKE_CLOCK="1000 3400" sh ci/fuzz.sh nightly 2400
clock
expect "fuzz-nightly: a crash fails" nonzero "FAIL fuzz chunks" env FAKE_RC=77 sh ci/fuzz.sh nightly 2400
expect "fuzz-nightly: no SECONDS is a usage error" 2 "Usage:" sh ci/fuzz.sh nightly
expect "fuzz-nightly: SECONDS must be a number" nonzero "must be a number" sh ci/fuzz.sh nightly soon

# The fuzz crate's rustfmt and clippy gate, which replay runs first: the
# planted tree has a target and no fuzz/regressions/, so the gate alone
# decides the status.
echo "=== ci/fuzz.sh replay ==="
plant_targets "chunks"
expect "fuzz-replay: a rustfmt failure fails replay" nonzero "FAIL fuzz rustfmt" env FAKE_FMT_RC=1 sh ci/fuzz.sh replay
expect "fuzz-replay: a clippy failure fails replay" nonzero "FAIL fuzz clippy" env FAKE_CLIPPY_RC=101 sh ci/fuzz.sh replay
: > "$plant/fake.log"
expect "fuzz-replay: with rustfmt and clippy passing and no inputs, replay passes" 0 "SKIP fuzz-replay" sh ci/fuzz.sh replay
if grep -q -- '^cargo fmt .*--check' "$plant/fake.log" \
    && grep -q -- '^cargo clippy --locked .* -D warnings' "$plant/fake.log"; then
  pass "fuzz-replay: runs cargo fmt --check and cargo clippy --locked -D warnings"
else
  fail "fuzz-replay: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = cargo fmt ... --check, cargo clippy --locked ... -D warnings"
fi

echo "=== ci/conformance-latest.sh ==="
# A planted ci/conformance.sh that logs its arguments, and a fake apk that
# logs its calls; `apk update` exits FAKE_UPDATE_RC (0 by default), as a
# failed index fetch does.
cp "$REPO_ROOT/ci/conformance-latest.sh" "$plant/ci/"
cat > "$plant/ci/conformance.sh" <<'EOF'
#!/bin/sh
printf 'conformance %s\n' "$*" >> "$FAKE_LOG"
EOF
cat > "$plant/bin/apk" <<'EOF'
#!/bin/sh
printf 'apk %s\n' "$*" >> "$FAKE_LOG"
case $1 in update) exit "${FAKE_UPDATE_RC:-0}" ;; esac
EOF
chmod +x "$plant/bin/apk"
wolfi_repo='--repositories-file /dev/null --repository https://packages.wolfi.dev/os'
: > "$plant/fake.log"
expect "conformance-latest: refreshes, upgrades and runs the reference" 0 "" sh ci/conformance-latest.sh
if [ "$(sed -n 1p "$plant/fake.log")" = "apk update $wolfi_repo" ] \
    && grep -qx "apk add --upgrade $wolfi_repo libpng libpng-dev" "$plant/fake.log" \
    && [ "$(tail -n 1 "$plant/fake.log")" = "conformance --reference" ]; then
  pass "conformance-latest: refreshes Wolfi's index first, upgrades libpng and libpng-dev from it, then runs --reference"
else
  fail "conformance-latest: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = apk update $wolfi_repo, apk add --upgrade $wolfi_repo libpng libpng-dev, ..., conformance --reference"
fi
: > "$plant/fake.log"
expect "conformance-latest: an index it cannot fetch fails" 1 "could not fetch Wolfi's index" env FAKE_UPDATE_RC=2 sh ci/conformance-latest.sh
if grep -qE '^(apk add|conformance)' "$plant/fake.log"; then
  fail "conformance-latest: upgraded or ran after a failed refresh: $(paste -sd ';' - < "$plant/fake.log")"
else
  pass "conformance-latest: no upgrade and no run after a failed refresh"
fi
# A fake cc and apk for the shrink cases, which run where neither may be
# installed: the zlib and version probes print what a good image's would,
# apk names an owner for any path, and any other program fails to build,
# as with no compiler. For the probe cases, FAKE_CC_FAIL names a probe
# that fails to build, FAKE_ZLIB_RC is the zlib probe's status, an empty
# FAKE_ZLIB_OWNER makes apk find no owner, and FAKE_LIBRARY_VERSION is
# the version the library reports.
cat > "$plant/bin/cc" <<'EOF'
#!/bin/sh
out=
while [ $# -gt 0 ]; do
  case $1 in -o) out=$2; shift ;; esac
  shift
done
[ "${out##*/}" != "${FAKE_CC_FAIL:-}" ] || exit 1
case ${out##*/} in
  zlib) cat > "$out" <<'PROBE' ;;
#!/bin/sh
[ "${FAKE_ZLIB_RC:-0}" = 0 ] || exit "$FAKE_ZLIB_RC"
echo /usr/lib/libz.so.1 1.4 1.4
PROBE
  version) cat > "$out" <<'PROBE' ;;
#!/bin/sh
echo "headers 1.6.59, library ${FAKE_LIBRARY_VERSION:-1.6.59}"
[ "${FAKE_LIBRARY_VERSION:-1.6.59}" = 1.6.59 ]
PROBE
  *) exit 1 ;;
esac
chmod +x "$out"
EOF
cat > "$plant/bin/apk" <<'EOF'
#!/bin/sh
[ "$1 $2" = "info --who-owns" ] || exit 0
owner=${FAKE_ZLIB_OWNER-zlib-1.4-r0}
if [ -z "$owner" ]; then
  echo "ERROR: $3: Could not find owner package" >&2
  exit 1
fi
echo "$3 is owned by $owner"
EOF
chmod +x "$plant/bin/cc" "$plant/bin/apk"

echo "=== ci/conformance.sh shrink check ==="
# A git repository, $plant/shrink, whose base commit held ABI-001 to
# ABI-003 and listed two tests; the work tree runs the real
# ci/conformance.sh against that base. Its scripts/build.sh builds
# nothing, and each listed test is an upstream test script that fails
# (shrink_tests), so the ratchet holds and the shrink check alone decides
# the status.
sgit() { git -c user.name=fixture -c user.email=fixture@invalid -c commit.gpgsign=false "$@"; }
# shrink_tests DIR: DIR's tests/upstream/src/tests, a script that passes
# and one that fails for each test DIR's deviations.txt lists.
shrink_tests() {
  rm -rf "$1/tests/upstream/src/tests"
  mkdir -p "$1/tests/upstream/src/tests"
  printf 'exit 0\n' > "$1/tests/upstream/src/tests/t-pass"
  awk 'NF && $1 !~ /^#/ { print $1 }' "$1/tests/upstream/deviations.txt" | while read -r _t; do
    printf 'exit 1\n' > "$1/tests/upstream/src/tests/$_t"
  done
}
# shrink_tree: a fresh $plant/shrink; its base commit's sha in shrink_base.
shrink_tree() {
  _s=$plant/shrink
  rm -rf "$_s" "$_s-clone"
  mkdir -p "$_s/ci" "$_s/scripts" "$_s/docs/abi" "$_s/tests/upstream"
  cp "$REPO_ROOT/ci/lib.sh" "$REPO_ROOT/ci/conformance.sh" "$_s/ci/"
  printf 'exit 0\n' > "$_s/scripts/build.sh"
  for _n in 1 2 3; do
    printf '### ABI-00%s: entry %s\n\n- **Status:** active\n' "$_n" "$_n" > "$_s/docs/abi/ABI-00$_n.md"
  done
  printf 't-one ABI-001: one\nt-two TODO(#9): two\n' > "$_s/tests/upstream/deviations.txt"
  sgit -C "$_s" init -q
  sgit -C "$_s" add -A
  sgit -C "$_s" commit -qm base
  shrink_base=$(git -C "$_s" rev-parse HEAD)
}
# shrink NAME WANT-STATUS WANT-TEXT [DIR]: the check in DIR (default
# shrink), against shrink_base.
shrink() {
  shrink_tests "$plant/${4:-shrink}"
  expect "conformance-shrink: $1" "$2" "$3" env CHAINGUARD_BASE_REVISION="$shrink_base" \
    RATCHET_BASE_REQUIRED=1 sh "${4:-shrink}/ci/conformance.sh"
}
shrink_ok="PASS no test was added to deviations.txt"
if ! command -v git >/dev/null 2>&1; then
  skip conformance-shrink "git is not installed"
else
  shrink_tree
  shrink "no change passes" 0 "$shrink_ok"

  shrink_tree
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a removed deviation line passes" 0 "$shrink_ok"

  shrink_tree
  printf '### ABI-004: entry 4\n\n- **Status:** active\n' > "$plant/shrink/docs/abi/ABI-004.md"
  printf 't-new ABI-004: new\n' >> "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a new entry and a test citing it pass" 0 "$shrink_ok"

  shrink_tree
  printf 't-new TODO(#9): new\n' >> "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a new test with no new entry fails" 1 "tests added to deviations.txt since the base revision"

  # The rename: ABI-001's file becomes ABI-007's, its test cites the new
  # ID, and a new test cites it too, so ABI-007 reads as added here.
  shrink_tree
  mv "$plant/shrink/docs/abi/ABI-001.md" "$plant/shrink/docs/abi/ABI-007.md"
  printf '### ABI-007: entry 1\n\n- **Status:** active\n' > "$plant/shrink/docs/abi/ABI-007.md"
  printf 't-one ABI-007: one\nt-two TODO(#9): two\nt-new ABI-007: renamed\n' > "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a renamed entry fails" 1 "have no docs/abi/ABI-nnn.md here"

  shrink_tree
  rm "$plant/shrink/docs/abi/ABI-003.md"
  shrink "a deleted highest entry fails" 1 "have no docs/abi/ABI-nnn.md here"

  # A base with no deviations.txt yet: the lost-entry check runs before
  # that SKIP, so a deleted highest entry cannot hand its ID out again
  # through scripts/abi-ledger.sh --next.
  shrink_tree
  sgit -C "$plant/shrink" rm -q tests/upstream/deviations.txt
  sgit -C "$plant/shrink" commit -qm "no list"
  shrink_base=$(git -C "$plant/shrink" rev-parse HEAD)
  mkdir -p "$plant/shrink/tests/upstream"
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  rm "$plant/shrink/docs/abi/ABI-003.md"
  shrink "a deleted highest entry fails with no deviations.txt at the base" 1 "have no docs/abi/ABI-nnn.md here"

  # A damaged object store: the base's deviations.txt blob is gone.
  shrink_tree
  _blob=$(git -C "$plant/shrink" rev-parse "$shrink_base:tests/upstream/deviations.txt")
  rm "$plant/shrink/.git/objects/$(printf '%s' "$_blob" | cut -c1-2)/$(printf '%s' "$_blob" | cut -c3-)"
  shrink "an unreadable base blob fails" 1 "git cannot read tests/upstream/deviations.txt at the base revision"

  # A blob:none partial clone that never fetched the base's blobs, whose
  # promisor is gone. The head's deviations.txt differs from the base's,
  # so the clone's checkout does not fetch the base's.
  shrink_tree
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  sgit -C "$plant/shrink" add -A
  sgit -C "$plant/shrink" commit -qm head
  sgit -C "$plant/shrink" config uploadpack.allowFilter true
  sgit clone -q --no-local --filter=blob:none "file://$plant/shrink" "$plant/shrink-clone"
  rm -rf "$plant/shrink"
  shrink "a partial clone that cannot fetch the base fails" 1 "git cannot read" shrink-clone
fi

echo "=== ci/conformance.sh zlib and version probes ==="
# probe NAME WANT-STATUS WANT-TEXT [VAR=VALUE...]: the real
# ci/conformance.sh in a fresh shrink tree, with the fake cc's and apk's
# switches set.
probe() {
  _name=$1 _want=$2 _text=$3
  shift 3
  shrink_tree
  shrink_tests "$plant/shrink"
  expect "conformance-probes: $_name" "$_want" "$_text" env \
    CHAINGUARD_BASE_REVISION="$shrink_base" RATCHET_BASE_REQUIRED=1 "$@" \
    sh shrink/ci/conformance.sh
}
if ! command -v git >/dev/null 2>&1; then
  skip conformance-probes "git is not installed"
else
  probe "an owned zlib is named with its package" 0 \
    "PASS libz.so.1 is /usr/lib/libz.so.1, zlib 1.4 (headers 1.4), from zlib-1.4-r0"
  probe "the version probe passes" 0 "PASS headers 1.6.59, library 1.6.59"
  probe "a zlib no package owns fails" 1 \
    "FAIL libz.so.1 is /usr/lib/libz.so.1, zlib 1.4 (headers 1.4), which no installed package owns" \
    FAKE_ZLIB_OWNER=
  probe "no zlib to link fails" 1 "FAIL no zlib to link the tests against" \
    FAKE_CC_FAIL=zlib
  probe "no libz.so.1 at run time fails" 1 \
    "FAIL the loader finds no libz.so.1" FAKE_ZLIB_RC=127
  probe "a version probe that does not build fails" 1 \
    "FAIL could not build the header/library version probe" \
    FAKE_CC_FAIL=version
  probe "headers and library that differ fail" 1 "FAIL the headers in" \
    FAKE_LIBRARY_VERSION=9.9.9
fi

finish
