#!/bin/sh
# ci/sanitize.sh: the C ABI smoke test (tests/abi/smoke.c), and any program
# SANITIZE_PROGRAMS names, under AddressSanitizer and
# UndefinedBehaviorSanitizer.
#
# Each program is compiled with $CC (default clang) and SANITIZE_FLAGS and
# linked against target/release/libpng16.so.16 (scripts/build.sh), as ci/abi.sh
# links the smoke test. The point is to catch a C caller reading or writing
# past what the library hands back (a returned buffer and its length, a
# string after the call that frees it, an out-parameter's size), and
# undefined behaviour in the C program doing so. The Rust side is not
# instrumented (Rust's sanitizers are nightly-only), but ASan replaces
# malloc for the whole process, so the blocks the library allocates through
# the system allocator are tracked, and a read past one is reported where
# the block ends. A read past `len` into a larger buffer of the library's
# stays inside that block, unseen.
#
# Reports go to per-process files (log_path) under
# $TARGET_DIR/sanitize/logs, so one from a child process is seen even when
# the parent only sees an exit status. Any report fails the program,
# LeakSanitizer's at exit included. A program that exits 77 has no checks
# yet and prints SKIP, as in ci/abi.sh.
#
# ci/sanitize-test.sh holds this script to planted programs
# that must pass and ones that must fail. The sanitize check
# (.chainguard/ci/sanitize.yaml) and `make sanitize` run both.
#
# Linux only. Needs clang and its compiler-rt (the ASan and UBSan
# runtimes); CC names another compiler that takes the same flags.
set -eu

. "$(dirname "$0")/lib.sh"

CC=${CC:-clang}
# Wolfi's clang configuration (/etc/clang-NN/*.cfg) hardens every build
# with -fwrapv, -fwrapv-pointer and -D_FORTIFY_SOURCE=3. The first two
# define signed and pointer overflow, which drops their checks from
# -fsanitize=undefined, and the fortified libc wrappers check some
# accesses themselves, before ASan sees them. The flags here, which come
# after the configuration's, turn all three back off, so that the C
# programs are checked as standard C (ci/sanitize-test.sh holds the
# signed-overflow case to a report).
SANITIZE_FLAGS="-fsanitize=address,undefined -fno-sanitize-recover=all -fno-wrapv -fno-wrapv-pointer -U_FORTIFY_SOURCE -fno-omit-frame-pointer -g -O1"

# More C programs to run the same way, separated by spaces, relative to the
# repository. Each is compiled with -I include/ and linked against
# libpng16.so.16; PROGRAM.c:MORE.c compiles MORE.c, as its own unit, into
# the same program. tests/abi/api.c calls the API in many configurations
# and needs no arguments (ci/abi.sh runs it the same way);
# tests/abi/callback_types.c calls each callback through csrc/call_out.c,
# so UBSan's function check reports a call through a type other than
# png.h's (#211); tests/abi/encode.c reads the corpus files its arguments
# name, so a run with none checks nothing, and is not listed.
SANITIZE_PROGRAMS="tests/abi/api.c tests/abi/callback_types.c:crates/cg-libpng-capi/csrc/call_out.c"

lib="$RELEASE_DIR/$SONAME"
if [ ! -f "$lib" ]; then
  fail "$lib not found: run make build (scripts/build.sh)"
  exit 1
fi

# Beside cargo's output (ci/lib.sh), fresh for each run so that no old
# report counts.
out="$TARGET_DIR/sanitize"
logs="$out/logs"
rm -rf "$out"
mkdir -p "$logs"

# sanitize SOURCE NAME [MORE]: compile SOURCE (relative to the repository),
# and MORE as a unit of its own, as $out/NAME, run it, and fail on a
# sanitizer report or an exit status but 0 or 77.
sanitize() {
  _src=$1 _name=$2 _more=${3:-}
  _exe="$out/$_name"
  # shellcheck disable=SC2086 # SANITIZE_FLAGS is a list of flags
  if ! "$CC" $SANITIZE_FLAGS -o "$_exe" "$REPO_ROOT/$_src" \
      ${_more:+"$REPO_ROOT/$_more"} \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" -Wl,-rpath,"$RELEASE_DIR" \
      -l:"$SONAME"; then
    fail "$_src does not compile and link against $SONAME with $CC $SANITIZE_FLAGS"
    return 0
  fi
  _rc=0
  ASAN_OPTIONS="log_path=$logs/$_name:detect_leaks=1" \
    UBSAN_OPTIONS="log_path=$logs/$_name:print_stacktrace=1:halt_on_error=1" \
    "$_exe" || _rc=$?
  _reports=$(find "$logs" -type f -name "$_name.*" | sort)
  if [ -n "$_reports" ]; then
    fail "$_src: sanitizer report (exit $_rc)"
    printf '%s\n' "$_reports" | while IFS= read -r _r; do
      info "${_r#"$TARGET_DIR"/}:"
      sed 's/^/       /' "$_r"
    done
    return 0
  fi
  case $_rc in
    0) pass "$_src under ASan and UBSan" ;;
    77) skip "$_name" "$_src has no checks yet" ;;
    *) fail "$_src exits $_rc under ASan and UBSan, with no report" ;;
  esac
}

echo "=== C programs under ASan and UBSan ==="
sanitize tests/abi/smoke.c abi-smoke
# shellcheck disable=SC2086 # SANITIZE_PROGRAMS is a list of paths
for entry in $SANITIZE_PROGRAMS; do
  src=${entry%%:*} more=
  [ "$src" = "$entry" ] || more=${entry#*:}
  sanitize "$src" "$(basename "$src" .c)" "$more"
done

finish
