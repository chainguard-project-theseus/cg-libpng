#!/bin/sh
# ci/fuzz.sh — fuzz orchestration for cg-libpng.
#
# Usage:
#   ci/fuzz.sh list                    — list available fuzz targets
#   ci/fuzz.sh check                   — rustfmt and clippy over fuzz/
#   ci/fuzz.sh build                   — build all fuzz targets with libFuzzer
#   ci/fuzz.sh run TARGET|all SECONDS  — run one target, or each, for SECONDS
#   ci/fuzz.sh replay                  — check, then replay all regression
#                                        files
#   ci/fuzz.sh smoke                   — replay + 20s per target
#   ci/fuzz.sh diff SECONDS            — check the differential crate,
#                                        replay its regression files, then
#                                        run its target for SECONDS
#   ci/fuzz.sh nightly SECONDS         — run every target, SECONDS shared
#                                        among them (fuzz-nightly)
#
# The targets are the files fuzz/fuzz_targets/<name>.rs (cargo-fuzz's
# layout), each a [[bin]] <name> of fuzz/Cargo.toml, so there is no list to
# keep here. The differential target is the one exception: it is a crate of
# its own at fuzz/diff/ (fuzz/diff/fuzz_targets/differential.rs, a [[bin]]
# of fuzz/diff/Cargo.toml, inputs in fuzz/diff/regressions/differential/).
# What it finds can describe libpng bugs that upstream has not been told
# about, so the public export leaves out all of fuzz/diff/. A differential
# target in fuzz/ would be published, and leaving only its file out would
# make fuzz/Cargo.toml name a file the copy does not have. So replay fails a
# differential target or input in fuzz/. `run all` gives each target the whole of SECONDS; `nightly`
# divides it, so the scheduled run fits its timeout however many targets
# there are.
#
# With no fuzz targets, list says so, check, build, run, smoke and nightly
# print SKIP, and replay prints SKIP while fuzz/regressions/ is empty, and
# diff while fuzz/diff/ has no target named DIFF_TARGET. A regression input with
# no target to replay it fails, so it cannot pass unchecked.
#
# Build, run and replay use libFuzzer on the stable toolchain, with no
# cargo-fuzz and no nightly. cargo-fuzz needs nightly only for its sanitizer flags. This passes the SanitizerCoverage
# flags cargo-fuzz uses, which are all stable `-C` options, and no sanitizer:
# the core is safe Rust, so a finding is a panic (overflow checks and debug
# assertions are on), a timeout or an out-of-memory. Linux only. Needs cargo
# and a C++ compiler (libFuzzer), which the dev environment provides.
#
# The binaries and the working corpus live under target/fuzz, and the
# differential crate's under target/fuzz-diff.
set -eu

. "$(dirname "$0")/lib.sh"


# Read-only seed inputs: upstream's PNG files, which tests/upstream/src holds.
SEEDS="$REPO_ROOT/tests/upstream/src/contrib/pngsuite $REPO_ROOT/tests/upstream/src/contrib/testpngs $REPO_ROOT/tests/upstream/src/contrib/testpngs/crashers $REPO_ROOT/tests/upstream/src/contrib/testpngs/png-3 $REPO_ROOT/tests/upstream/src/contrib/testpngs/badpal"

# The differential target, which compares cg-libpng with libpng
# (fuzz/diff/README.md), and its crate.
DIFF_TARGET=differential
DIFF_CRATE=fuzz/diff

# use_crate REL WORK: the fuzz crate at REPO_ROOT/REL is the one the commands
# below work on, built under REPO_ROOT/target/WORK. TARGETS is one name per
# REL/fuzz_targets/<name>.rs, on one line.
use_crate() {
  FUZZ_REL=$1
  FUZZ_DIR=$REPO_ROOT/$1
  REGRESSIONS=$FUZZ_DIR/regressions
  CORPUS=$FUZZ_DIR/corpus
  WORK=$REPO_ROOT/target/$2
  TARGETS=$(for f in "$FUZZ_DIR"/fuzz_targets/*.rs; do
    [ -f "$f" ] || continue
    basename "$f" .rs
  done | paste -sd ' ' -)
}
use_crate fuzz fuzz

cmd="${1:-help}"
[ $# -eq 0 ] || shift

usage() {
  echo "Usage: $0 {list|check|build|run TARGET|all SECONDS|replay|smoke|diff SECONDS|nightly SECONDS}"
}

has_target() {
  for t in $TARGETS; do
    [ "$t" = "$1" ] && return 0
  done
  return 1
}

list_targets() {
  if [ -z "$TARGETS" ]; then
    info "no fuzz targets in $FUZZ_REL/fuzz_targets/"
    return 0
  fi
  for t in $TARGETS; do
    echo "$t"
  done
}

# check_targets: rustfmt and clippy -D warnings over the fuzz crate, its
# own workspace, which the lint check does not see.
check_targets() {
  if [ -z "$TARGETS" ]; then
    skip fuzz-check "no fuzz targets in $FUZZ_REL/fuzz_targets/"
    return 0
  fi
  echo "=== Checking the fuzz crate $FUZZ_REL ==="
  if cargo fmt --manifest-path "$FUZZ_DIR/Cargo.toml" --all --check; then
    pass "fuzz rustfmt"
  else
    fail "fuzz rustfmt (cargo fmt --manifest-path $FUZZ_REL/Cargo.toml --all)"
  fi
  if CARGO_TARGET_DIR="$WORK" cargo clippy --locked \
    --manifest-path "$FUZZ_DIR/Cargo.toml" --all-targets -- -D warnings; then
    pass "fuzz clippy"
  else
    fail "fuzz clippy"
  fi
  finish
}

# build_target TARGET: build the instrumented binary. --target keeps the flags
# off build scripts and puts the build under target/fuzz/<host>.
build_target() {
  host=$(rustc -vV | sed -n 's/^host: //p')
  CARGO_TARGET_DIR="$WORK" \
    RUSTFLAGS="-Cpasses=sancov-module \
      -Cllvm-args=-sanitizer-coverage-level=4 \
      -Cllvm-args=-sanitizer-coverage-inline-8bit-counters \
      -Cllvm-args=-sanitizer-coverage-pc-table \
      -Cllvm-args=-sanitizer-coverage-trace-compares \
      -Cllvm-args=-sanitizer-coverage-stack-depth \
      --cfg fuzzing -Cdebug-assertions -Coverflow-checks" \
    cargo build --locked --release --manifest-path "$FUZZ_DIR/Cargo.toml" \
    --target "$host" --bin "$1"
}

# target_bin TARGET: the path build_target leaves the binary at.
target_bin() {
  echo "$WORK/$(rustc -vV | sed -n 's/^host: //p')/release/$1"
}

build_targets() {
  if [ -z "$TARGETS" ]; then
    skip fuzz-build "no fuzz targets in $FUZZ_REL/fuzz_targets/"
    return 0
  fi
  echo "=== Building fuzz targets ==="
  for t in $TARGETS; do
    build_target "$t" || return 1
  done
}

run_target() {
  target="$1"
  seconds="$2"

  if [ "$target" = "all" ]; then
    if [ -z "$TARGETS" ]; then
      skip fuzz-run "no fuzz targets in $FUZZ_REL/fuzz_targets/"
      return 0
    fi
    for t in $TARGETS; do
      run_target "$t" "$seconds" || return 1
    done
    return 0
  fi

  if ! has_target "$target"; then
    fail "unknown fuzz target '$target' ($FUZZ_REL/fuzz_targets/: ${TARGETS:-none})"
    return 1
  fi
  case $seconds in
    ''|*[!0-9]*) fail "SECONDS must be a number, got '$seconds'"; return 1 ;;
  esac
  [ "$seconds" -ge 1 ] || seconds=1 # libFuzzer reads 0 as no time limit
  for d in $SEEDS; do
    [ -d "$d" ] || { fail "seed directory $d not found"; return 1; }
  done
  echo "=== Fuzzing $target for ${seconds}s ==="
  build_target "$target" || return 1
  bin=$(target_bin "$target")
  artifacts="$WORK/artifacts/$target"
  mkdir -p "$CORPUS/$target" "$artifacts"
  rm -f "${artifacts:?}"/*
  status=0
  # The first directory is the writable corpus; libFuzzer only reads the rest.
  # shellcheck disable=SC2086 # SEEDS is a list of directories
  "$bin" -max_total_time="$seconds" -max_len=65536 -timeout=10 \
    -rss_limit_mb=2048 -print_final_stats=1 -artifact_prefix="$artifacts/" \
    "$CORPUS/$target" $SEEDS || status=$?
  found=0
  for f in "$artifacts"/*; do
    [ -f "$f" ] || continue
    found=1
    echo "FINDING ${f##*/} (base64; replay with: base64 -d > input && $bin input):"
    base64 "$f"
  done
  if [ "$status" -ne 0 ] || [ "$found" -ne 0 ]; then
    fail "fuzz $target (libFuzzer exit $status)"
    return 1
  fi
  pass "fuzz $target, no findings in ${seconds}s"
}

replay_regressions() {
  # A failure is counted, and reported by finish below.
  check_targets || true
  echo "=== Replaying regression files in $FUZZ_REL ==="
  replayed=0
  built=
  # The differential target and its inputs belong in DIFF_CRATE, which the
  # public copy leaves out (the header).
  if [ "$FUZZ_REL" != "$DIFF_CRATE" ]; then
    if [ -e "$FUZZ_DIR/fuzz_targets/$DIFF_TARGET.rs" ]; then
      fail "$FUZZ_REL/fuzz_targets/$DIFF_TARGET.rs would be published: move it to $DIFF_CRATE/fuzz_targets/ (fuzz/diff/README.md)"
    fi
    if [ -e "$REGRESSIONS/$DIFF_TARGET" ]; then
      fail "$FUZZ_REL/regressions/$DIFF_TARGET/ would be published: move it to $DIFF_CRATE/regressions/ (fuzz/diff/README.md)"
    fi
  fi
  # An input anywhere but <crate>/regressions/<target>/<file> would never
  # replay.
  if [ -d "$REGRESSIONS" ]; then
    misplaced=$(cd "$REGRESSIONS" && find . -type f ! -name .gitkeep ! -name 'README*' | sed 's|^\./||' | grep -v '^[^./][^/]*/[^/]*$' || true)
    for path in $misplaced; do
      fail "regression input $path is not in $FUZZ_REL/regressions/<target>/"
    done
  fi
  for target_dir in "$REGRESSIONS"/*/; do
    [ -d "$target_dir" ] || continue
    target=$(basename "$target_dir")
    inputs=$(find "$target_dir" -maxdepth 1 -type f ! -name .gitkeep ! -name 'README*' | sort)
    for input in $inputs; do
      name=$(basename "$input")
      if ! has_target "$target"; then
        fail "replay $target/$name: no fuzz target '$target'"
        continue
      fi
      case " $built " in
        *" $target "*) ;;
        *) build_target "$target" || return 1; built="$built $target" ;;
      esac
      replayed=$((replayed + 1))
      # libFuzzer runs a file argument once and exits.
      if "$(target_bin "$target")" "$input"; then
        pass "replay $target/$name"
      else
        fail "replay $target/$name"
      fi
    done
  done
  if [ "$replayed" -eq 0 ] && finish; then
    skip fuzz-replay "no regression inputs in $FUZZ_REL/regressions/"
  fi
  finish
}

smoke() {
  replay_regressions
  run_target all 20
}

# nightly SECONDS: build every target, then run each in turn for an equal
# share of what is left of SECONDS (at least 1).
nightly() {
  case $1 in
    ''|*[!0-9]*) fail "SECONDS must be a number, got '$1'"; return 1 ;;
  esac
  if [ -z "$TARGETS" ]; then
    skip fuzz-nightly "no fuzz targets in $FUZZ_REL/fuzz_targets/"
    return 0
  fi
  # SECONDS is the whole run's budget, builds included: build every target
  # first, then share what is left, so the check's timeout holds however
  # many targets there are and however long they take to build.
  start=$(date +%s)
  build_targets || return 1
  spent=$(($(date +%s) - start))
  left=$(($1 - spent))
  if [ "$left" -lt 1 ]; then
    fail "building the fuzz targets took ${spent}s of the ${1}s budget"
    return 1
  fi
  n=0
  for t in $TARGETS; do
    n=$((n + 1))
  done
  each=$((left / n))
  info "fuzz-nightly: built in ${spent}s; $n target(s), ${each}s each of the ${left}s left"
  run_target all "$each"
}

case "$cmd" in
  list)    list_targets ;;
  check)   check_targets ;;
  build)   build_targets ;;
  run)
    if [ $# -ne 2 ]; then usage >&2; exit 2; fi
    run_target "$1" "$2"
    ;;
  replay)  replay_regressions ;;
  smoke)   smoke ;;
  diff)
    if [ $# -ne 1 ]; then usage >&2; exit 2; fi
    use_crate "$DIFF_CRATE" fuzz-diff
    if ! has_target "$DIFF_TARGET"; then
      skip fuzz-diff "no differential target $DIFF_CRATE/fuzz_targets/$DIFF_TARGET.rs (fuzz/diff/README.md)"
      exit 0
    fi
    # A failed replay is counted: the run goes on, and finish reports it.
    replay_regressions || true
    run_target "$DIFF_TARGET" "$1"
    finish
    ;;
  nightly)
    if [ $# -ne 1 ]; then usage >&2; exit 2; fi
    nightly "$1"
    ;;
  help)    usage ;;
  *)       usage >&2; exit 2 ;;
esac
