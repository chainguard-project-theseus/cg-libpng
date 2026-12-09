#!/bin/sh
# ci/lint-guard.sh: every export in ci/expected-exports.txt is an
# `extern "C"` function in cg-libpng-capi whose body runs its logic under
# guard() (crates/cg-libpng-capi/src/guard.rs), directly or through
# util::with, which runs its closure under guard. AGENTS.md: "Nothing unwinds
# across the FFI boundary. Each `extern "C"` body runs under `guard()` /
# `catch_unwind`." The application's callbacks are called from
# csrc/call_out.c (crates/cg-libpng-capi/src/call_out.rs), whose frames have no
# unwind tables, so no unwind out of a callback reaches a Rust frame (design 5.2).
#
# png_error is the one exemption: it raises by contract and has no logic of
# its own to guard. guard() must not enclose a raise (design 4.3), so a body
# that raises keeps the raise outside the guard.
#
# A guard whose closure is only a path, a call with no arguments, `()` or a
# literal (`guard(|| png_ptr)`, `guard(|| std::ptr::null())`) guards nothing.
# An export whose only guard is one of those delegates its logic to a callee
# that runs under guard() or with(); DELEGATES names them, so a no-op guard
# added to an export is a failure until someone says where its logic is
# guarded. png_access_version_number is listed too: it returns a constant and
# has no logic. A callback has no such list: its only guard must not be a no-op.
#
# Comments are removed before a body is read, so a guard( in a comment counts
# for nothing. The items under #[cfg(test)] are skipped. A callback defined
# inside another function is found at any indentation, and its body ends at
# the closing brace at its own indentation.
#
# The functions the library hands to C as callbacks (zlib's allocator, the
# shim's jobs) and stores in its own callback slots (the simplified API's
# warning function) are not in the export list. Each must run its logic under guard() or with() as well, unless
# CALLBACK_EXEMPT names it: png_zalloc and png_zfree must let the application's
# hook run without a catch frame, safe_error jumps to the simplified API's
# setjmp, and safe_job and catch_job run a step whose errors jump over them
# (the simplified API's, and error::catch_raise's for a creator and a jump
# buffer's free), with no catch frame (design 4.3, 5.3).
#
# fail() in error.rs is the one caller of png_error in the crate: it takes the
# simplified API's internal struct (unwind_errors) to raise_safe first, which
# records the message and jumps to the setjmp of csrc/safe_execute.c.
#
# The self-test at the end runs the scan on planted sources, those it must
# read as guarded, as only a no-op guard and as unguarded.
set -eu

. "$(dirname "$0")/lib.sh"

SRC="$REPO_ROOT/crates/$FFI_CRATE/src"
EXEMPT="png_error"
CALLBACK_EXEMPT="png_zalloc png_zfree safe_error safe_job catch_job"
DELEGATES="png_malloc png_calloc png_set_background_fixed png_set_background
png_set_alpha_mode_fixed png_set_rgb_to_gray_fixed png_set_rgb_to_gray png_warning
png_longjmp png_get_eXIf png_process_data_skip png_progressive_combine_row
png_set_quantize png_set_cHRM_XYZ png_set_cHRM png_read_update_info png_read_row
png_set_expand png_set_expand_16 png_set_palette_to_rgb png_set_tRNS_to_alpha
png_set_expand_gray_1_2_4_to_8 png_set_gray_to_rgb png_set_scale_16
png_set_strip_16 png_set_strip_alpha png_set_cLLI png_set_mDCV png_set_eXIf
png_set_filter_heuristics png_set_filter_heuristics_fixed png_access_version_number
png_image_begin_read_from_memory png_image_begin_read_from_stdio
png_image_write_to_file png_image_write_to_memory png_image_write_to_stdio"

delegates=$(printf '%s' "$DELEGATES" | tr '\n' ' ')

# The scan, for the exports (MODE=export) and the callbacks (MODE=callback):
# one "name guarded" line per function, where guarded is 1 when the body
# calls guard( or with( other than in a no-op form, 2 when the only calls are
# no-ops, and 0 when there are none.
SCAN='
  function strip(l) { sub(/\/\/.*$/, "", l); return l }
  function leading(l) { match(l, /^ */); return RLENGTH }
  skip == 2 { if ($0 ~ /^}/) skip = 0; next }
  skip == 1 { if ($0 !~ /^[a-z]/) next; skip = ($0 ~ /\{[[:space:]]*$/) ? 2 : 0; next }
  /^#\[cfg\(test\)\]/ { skip = 1; next }
  /^#\[unsafe\(no_mangle\)\]/ { exported = 1; next }
  {
    code = strip($0)
    is_fn = 0
    if (mode == "export" && code ~ /^pub (unsafe )?extern "C(-unwind)?" fn /) is_fn = 1
    if (mode == "callback" && code ~ /^ *(pub(\([a-z]+\))? )?(unsafe )?extern "C(-unwind)?" fn / && !exported) is_fn = 1
    if (code !~ /^#\[/ && code !~ /^[[:space:]]*$/) exported = 0
    if (is_fn) {
      name = code
      sub(/^ *(pub(\([a-z]+\))? )?(unsafe )?extern "C(-unwind)?" fn /, "", name)
      sub(/[^A-Za-z0-9_].*$/, "", name)
      d++; nm[d] = name; gd[d] = 0; ind[d] = leading(code)
    }
    if (d > 0) {
      rest = code
      while (match(rest, /(^|[^A-Za-z0-9_])(guard|with)\(/)) {
        call = substr(rest, RSTART)
        if (call ~ /^[^A-Za-z0-9_]?guard\(\|\| *([A-Za-z_][A-Za-z0-9_:]*(::<[^>]*>)?(\(\))?|\(\)|-?[0-9][A-Za-z0-9_.]*|true|false) *\)/) {
          if (gd[d] == 0) gd[d] = 2
        } else gd[d] = 1
        rest = substr(rest, RSTART + RLENGTH)
      }
      if (code ~ /^ *}/ && leading(code) == ind[d]) { print nm[d], gd[d]; d-- }
    }
  }
'

found=$(for f in "$SRC"/*.rs; do
  awk -v mode=export "$SCAN" "$f"
done)

echo "=== Exports run under guard ==="
total=0
while IFS= read -r name; do
  case $name in '' | '#'*) continue ;; esac
  total=$((total + 1))
  line=$(printf '%s\n' "$found" | grep "^$name " || true)
  if [ -z "$line" ]; then
    fail "$name is in ci/expected-exports.txt but no extern \"C\" fn of that name is in $FFI_CRATE"
    continue
  fi
  case " $EXEMPT " in
    *" $name "*) pass "$name (exempt: raises by contract)"; continue ;;
  esac
  state=${line#"$name "}
  case " $delegates " in *" $name "*) listed_delegate=1 ;; *) listed_delegate=0 ;; esac
  if [ "$state" = 1 ] && [ "$listed_delegate" = 0 ]; then
    pass "$name"
  elif [ "$state" = 2 ] && [ "$listed_delegate" = 1 ]; then
    pass "$name (delegates: the guard is a no-op, its logic is guarded in a callee)"
  elif [ "$state" = 2 ]; then
    fail "$name has only a no-op guard(); run its logic under guard() or with(), or add it to DELEGATES"
  elif [ "$listed_delegate" = 1 ]; then
    fail "$name is in DELEGATES but no longer has only a no-op guard(); remove it from DELEGATES"
  else
    fail "$name does not run under guard() or with()"
  fi
done <"$REPO_ROOT/ci/expected-exports.txt"

# An export the list does not name would escape the check above.
listed=$(grep -c '^[A-Za-z_]' "$REPO_ROOT/ci/expected-exports.txt" || true)
seen=$(printf '%s\n' "$found" | grep -c . || true)
if [ "$listed" -eq "$seen" ]; then
  pass "$seen extern \"C\" functions found, $listed listed"
else
  fail "$seen extern \"C\" functions found in $FFI_CRATE, $listed listed in ci/expected-exports.txt"
fi

echo "=== Callbacks run under guard ==="
# The files declared `#[cfg(test)] mod x;` in lib.rs are test code.
testmods=$(awk '/^#\[cfg\(test\)\]/ { t = 1; next } t && /^mod [a-z_]+;/ { sub(/;.*/, "", $2); print $2 } { t = 0 }' "$SRC/lib.rs" | tr '\n' ' ')
callback_list=$(mktemp)
for f in "$SRC"/*.rs; do
  base=$(basename "$f" .rs)
  case " $testmods " in *" $base "*) continue ;; esac
  awk -v mode=callback "$SCAN" "$f" >>"$callback_list"
done
callback_names=0
while IFS= read -r line; do
  [ -n "$line" ] || continue
  callback_names=$((callback_names + 1))
  name=${line% *}
  case " $CALLBACK_EXEMPT " in
    *" $name "*) pass "$name (exempt: see the header of ci/lint-guard.sh)"; continue ;;
  esac
  state=${line#"$name "}
  if [ "$state" = 1 ]; then
    pass "$name"
  elif [ "$state" = 2 ]; then
    fail "$name is an extern \"C\" callback whose only guard() is a no-op; run its logic under guard() or with()"
  else
    fail "$name is an extern \"C\" callback whose body does not run under guard() or with(); add the guard, or name it in CALLBACK_EXEMPT with the reason"
  fi
done <"$callback_list"
rm -f "$callback_list"
[ "$callback_names" -gt 0 ] || fail "no extern \"C\" callback found: the awk pattern is wrong"

echo "=== Nothing the crate defines for C is extern \"C-unwind\" ==="
# Every export, and every function C calls directly (the shim's jobs, zlib's
# allocator), is `extern "C"`: a Rust panic out of it aborts, so nothing
# unwinds across the FFI boundary (AGENTS.md, CONTRIBUTING S3). The one use
# of "C-unwind" for a definition is a function the library stores in one of
# its own callback slots, whose type is "C-unwind" (SLOT_FNS); the fence calls
# it only through call_out, as it calls the application's. Test modules are
# skipped: their callbacks stand in for the application's.
SLOT_FNS="safe_warning safe_error push_fill_buffer"
unwinding=$(for f in "$SRC"/*.rs; do
  base=$(basename "$f" .rs)
  if printf ' %s ' "$testmods" | grep -qF " $base "; then
    continue
  fi
  awk -v f="$f" -v ok=" $SLOT_FNS " '
    /^#\[cfg\(test\)\]/ { skip = 1; next }
    skip == 1 { if ($0 ~ /^[a-z]/) skip = ($0 ~ /\{[[:space:]]*$/) ? 2 : 0; next }
    skip == 2 { if ($0 ~ /^}/) skip = 0; next }
    /^[[:space:]]*\/\// { next }
    match($0, /extern "C-unwind" fn [A-Za-z_0-9]+/) {
      name = substr($0, RSTART, RLENGTH); sub(/.* fn /, "", name)
      if (index(ok, " " name " ") == 0) print f ":" NR ": " name
    }
  ' "$f"
done)
if [ -z "$unwinding" ]; then
  pass "every function the crate defines for C is extern \"C\", but the callback-slot functions ($SLOT_FNS)"
else
  printf '%s\n' "$unwinding" | sed 's/^/  /'
  fail "a function the crate defines for C is extern \"C-unwind\": an unwind could leave the library (CONTRIBUTING S3); make it extern \"C\", or name it in SLOT_FNS if it is stored in a callback slot"
fi

echo "=== Callback types are \"C-unwind\"; imports run no application code ==="
# A function-pointer type the application's code runs through is
# "C-unwind" (the unit tests call it directly, and their callbacks raise by
# panicking); the library calls it only from csrc/call_out.c (call_out.rs,
# design 5.2). A plain `extern "C"` fn type is a failure, but for the types
# of the functions the crate defines for C to call (zalloc, zfree, the
# shim's job). A plain `extern "C" {` block may declare only functions that
# run no application code and are not cancellation points (IMPORT_OK): C
# library functions, zlib, the fence's shims.
IMPORT_OK="malloc calloc free gmtime_r ferror strerror c_atof
pngrs_combine pngrs_jump pngrs_safe_execute pngrs_safe_longjmp
pngrs_call_msg pngrs_call_malloc pngrs_call_free pngrs_call_longjmp pngrs_call_user_chunk
pngrs_call_row_status pngrs_call_user_transform pngrs_call_info pngrs_call_row pngrs_call_rw
pngrs_call_flush pngrs_fread pngrs_fwrite pngrs_fflush pngrs_fopen pngrs_fclose pngrs_remove
pngrs_console
zlibVersion inflateInit2_ inflateReset inflateReset2 inflate inflateEnd deflateInit2_ deflate deflateEnd"
ok_imports=$(printf '%s' "$IMPORT_OK" | tr '\n' ' ')
types=$(grep -nE 'extern( "C")? fn ?\(' "$SRC"/*.rs | grep -v '^[^:]*:[0-9]*: *//' |
  grep -vE '^[^:]*:[0-9]*: *(zalloc|zfree|job): ' || true)
imports=$(for f in "$SRC"/*.rs; do
  awk -v f="$f" -v ok=" $ok_imports " '
    /^[[:space:]]*\/\// { next }
    /extern( "C"| "C-unwind")? \{[[:space:]]*$/ { inblock = 1; next }
    inblock && /^[[:space:]]*}/ { inblock = 0; next }
    inblock && match($0, /fn [A-Za-z_0-9]+/) {
      name = substr($0, RSTART + 3, RLENGTH - 3)
      if (index(ok, " " name " ") == 0) print f ":" NR ": " name
    }
  ' "$f"
done)
if [ -z "$types$imports" ]; then
  pass "every callback type is \"C-unwind\", and every import runs no application code"
else
  printf '%s\n' "$types" "$imports" | grep -v '^$' | sed 's/^/  /'
  fail "a callback type is extern \"C\", or an import may run application code or be a cancellation point: call it from csrc/call_out.c (design 5.2), or name it in IMPORT_OK if it is neither"
fi

echo "=== No Rust I/O outside the tests ==="
# A write to stderr or stdout is a cancellation point: the fence writes from
# csrc/call_out.c (pngrs_console). Test modules are skipped.
io=$(for f in "$SRC"/*.rs; do
  base=$(basename "$f" .rs)
  if printf ' %s ' "$testmods" | grep -qF " $base "; then
    continue
  fi
  awk -v f="$f" '
    /^#\[cfg\(test\)\]/ { skip = 1; next }
    skip == 1 { if ($0 ~ /^[a-z]/) skip = ($0 ~ /\{[[:space:]]*$/) ? 2 : 0; next }
    skip == 2 { if ($0 ~ /^}/) skip = 0; next }
    /^[[:space:]]*\/\// { next }
    /std::io::(stderr|stdout|Write)|eprint(ln)?!|[^e]print(ln)?!/ { print f ":" NR ": " $0 }
  ' "$f"
done)
if [ -z "$io" ]; then
  pass "the fence makes no Rust I/O outside the tests"
else
  printf '%s\n' "$io" | sed 's/^/  /'
  fail "Rust I/O in the fence: a write is a cancellation point; write from csrc/call_out.c (design 5.2)"
fi

echo "=== png_error is raised through fail() only ==="
# The test modules call png_error as an application's hook does.
direct=$(for f in "$SRC"/*.rs; do
  base=$(basename "$f" .rs)
  if [ "$base" = error ] || printf ' %s ' "$testmods" | grep -qF " $base "; then
    continue
  fi
  grep -n 'png_error(' "$f" /dev/null | grep -v '^[^:]*:[0-9]*: *//' || true
done)
if [ -z "$direct" ]; then
  pass "no png_error call outside error.rs"
else
  printf '%s\n' "$direct" | while IFS= read -r l; do
    echo "  $l"
  done
  fail "png_error is called outside error.rs; use fail() (it routes the simplified API's struct to raise_safe)"
fi

echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
# scan_case NAME MODE WANT LINE...: the scan in MODE (export or callback)
# over LINE... prints WANT, its "name state" lines joined by ";" (state 1
# guarded, 2 only a no-op guard, 0 none; empty for no function).
scan_case() {
  _name=$1 _mode=$2 _want=$3
  shift 3
  printf '%s\n' "$@" > "$plant/lib.rs"
  _got=$(awk -v mode="$_mode" "$SCAN" "$plant/lib.rs" | paste -sd ';' -)
  if [ "$_got" = "$_want" ]; then
    pass "self-test: $_name"
  else
    fail "self-test: $_name: got = '$_got', want = '$_want'"
  fi
}
scan_case "a guarded export" export "f 1" \
  '#[unsafe(no_mangle)]' \
  'pub extern "C" fn f(x: c_int) -> c_int {' \
  '    guard(|| x + 1)' \
  '}'
scan_case "an export through util::with" export "f 1" \
  'pub unsafe extern "C" fn f(png_ptr: *mut c_void) {' \
  '    unsafe { with(png_ptr.cast(), |p| p.flags = 0) }' \
  '}'
scan_case "an unguarded export" export "f 0" \
  'pub extern "C" fn f() -> c_int {' \
  '    0' \
  '}'
scan_case "a guard in a comment is no guard" export "f 0" \
  'pub extern "C" fn f() -> c_int {' \
  '    // guard(|| 0)' \
  '    0' \
  '}'
scan_case "a guard of a path is a no-op" export "f 2" \
  'pub extern "C" fn f(png_ptr: *mut c_void) -> *mut c_void {' \
  '    guard(|| png_ptr)' \
  '}'
scan_case "a guard of a literal is a no-op" export "f 2" \
  'pub extern "C" fn f() -> c_int {' \
  '    guard(|| 0)' \
  '}'
scan_case "a guard of () is a no-op" export "f 2" \
  'pub extern "C" fn f() {' \
  '    guard(|| ())' \
  '}'
scan_case "a no-op guard and a real one is guarded" export "f 1" \
  'pub extern "C" fn f(png_ptr: *mut c_void) {' \
  '    let p = guard(|| png_ptr);' \
  '    guard(|| run(p))' \
  '}'
scan_case "a longer name ending in guard is no guard" export "f 0" \
  'pub extern "C" fn f() -> c_int {' \
  '    not_guard(|| 0)' \
  '}'
scan_case "two exports, each its own verdict" export "f 1;g 0" \
  'pub extern "C" fn f(x: c_int) -> c_int {' \
  '    guard(|| x + 1)' \
  '}' \
  'pub extern "C" fn g() -> c_int {' \
  '    0' \
  '}'
scan_case "a test module is skipped" export "" \
  '#[cfg(test)]' \
  'mod tests {' \
  '    pub extern "C" fn t() {}' \
  '}'
scan_case "a nested callback is found, its own verdict" callback "inner 0" \
  'fn outer() {' \
  '    extern "C" fn inner(data: *mut c_void) {' \
  '        run(data);' \
  '    }' \
  '    register(inner);' \
  '}'
scan_case "an export is not a callback" callback "" \
  '#[unsafe(no_mangle)]' \
  'pub extern "C" fn f() {' \
  '    guard(|| run())' \
  '}'
scan_case "a guarded callback" callback "cb 1" \
  'unsafe extern "C" fn cb(opaque: *mut c_void) -> c_int {' \
  '    guard(|| work(opaque))' \
  '}'

finish
