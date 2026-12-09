#!/bin/sh
# ci/lint-ffi-guard.sh: every `extern "C"` function cg-libpng-capi defines
# runs its whole body under the guard (CONTRIBUTING.md, S3; design 5), so
# that a panic in an entry point or a callback trampoline becomes an abort
# (crates/cg-libpng-capi/src/guard.rs) and never unwinds into C.
#
# The rule: the body of each `extern "C" fn` item in crates/cg-libpng-capi/src
# is one call of a guard function (GUARD_FN, below: guard(), or a with()
# that runs its closure under guard(), called by its name or a path ending
# in it) and nothing else. Read as tokens, not lines: after the body's `{`
# comes `guard(`, then the call's arguments up to the `)` that balances
# that `(` (counting `(`, `[` and `{` against `)`, `]` and `}`), then the
# body's `}`. So code before the call, a tail after it (`guard(|| x) + 1`,
# `guard(..).max(0)`, `guard(..);`) and an empty body all fail. Every item
# is read from its own signature, so an `extern "C" fn` defined inside
# another's body, a trampoline inside a guarded entry point say, is held to
# the rule as well.
#
# An item starts a line with `extern "C" fn`, after `pub`, `pub(..)` and
# `unsafe`. Its signature ends at the first `{` or `;` outside brackets: a
# `;` makes it a declaration, with no body. `extern "C" { ... }` import
# blocks and function pointer types (`Option<unsafe extern "C" fn(..)>`,
# `type F = extern "C" fn(..)`) are not items and are not matched.
#
# The reader drops `//` comments, `/* */` comments on one line, escapes,
# and the contents of string and char literals on one line, so brackets
# in them do not count. A literal or a block comment spread over lines,
# and raw strings (r"..", r#".."#), are not followed; inside a guarded
# body they may move the count either way, so keep such literals out of
# extern "C" bodies (a const outside them does).
#
# What the guard's closure returns is review's to judge, not this check's.
# `extern "C-unwind"` is not matched: a port that needs one says why in an
# ABI entry (docs/abi/README.md).
#
# The exemptions. libpng reports an error by png_error, which longjmps to
# the application's setjmp, and a warning through the application's
# warning function, which may do the same; so may the application's I/O
# functions, its memory hooks and its other callbacks. guard() must not
# enclose a jump (design 4.3): it would skip guard's catch_unwind frame. So
# a body that raises, or calls what may raise or call the application,
# does so after its guard returns, and cannot be one guard() call. Those
# bodies are EXEMPT_RAISES; the callbacks that run a step whose errors
# jump over them, or let the application's hook run with no catch frame
# (ci/lint-guard.sh's CALLBACK_EXEMPT), EXEMPT_CALLBACKS; png_error, which
# raises by contract, EXEMPT_ERROR; and the test-only callback that
# longjmps, EXEMPT_TESTS. ci/lint-guard.sh holds each export, these
# included, to running its logic under guard() or with(). Every listed
# name must be an extern "C" fn this check refuses: a listed fn that now
# follows the rule, or that no longer exists, fails until it is removed
# from its list, so the lists only shrink as bodies move under one guard.
#
# The self-test at the end runs the rule, with each GUARD_FN name and with
# another name, on planted files, those it must accept and those it must
# refuse, and the exemption lists on planted ones.
set -eu

. "$(dirname "$0")/lib.sh"

# The guard functions: guard() (crates/cg-libpng-capi/src/guard.rs), and
# with(), util::with and each module's own, which run their closure under
# guard().
GUARD_FN="guard with"
EXEMPT_CALLBACKS="catch_job png_zalloc png_zfree safe_job"
EXEMPT_ERROR="png_error"
EXEMPT_TESTS="jump_job"
EXEMPT_RAISES="
png_benign_error
png_calloc
png_chunk_benign_error
png_chunk_error
png_chunk_warning
png_convert_to_rfc1123
png_create_info_struct
png_create_read_struct
png_create_read_struct_2
png_create_write_struct
png_create_write_struct_2
png_data_freer
png_destroy_info_struct
png_destroy_read_struct
png_destroy_write_struct
png_free
png_free_data
png_get_IHDR
png_get_eXIf
png_get_sCAL_fixed
png_get_uint_31
png_get_x_offset_inches_fixed
png_get_y_offset_inches_fixed
png_image_begin_read_from_file
png_image_begin_read_from_memory
png_image_begin_read_from_stdio
png_image_finish_read
png_image_free
png_image_write_to_file
png_image_write_to_memory
png_image_write_to_stdio
png_longjmp
png_malloc
png_malloc_default
png_malloc_warn
png_process_data
png_process_data_pause
png_process_data_skip
png_progressive_combine_row
png_read_end
png_read_image
png_read_info
png_read_png
png_read_row
png_read_rows
png_read_update_info
png_set_IHDR
png_set_PLTE
png_set_add_alpha
png_set_alpha_mode
png_set_alpha_mode_fixed
png_set_background
png_set_background_fixed
png_set_cHRM
png_set_cHRM_XYZ
png_set_cHRM_XYZ_fixed
png_set_cICP
png_set_cLLI
png_set_cLLI_fixed
png_set_compression_buffer_size
png_set_compression_method
png_set_compression_window_bits
png_set_crc_action
png_set_eXIf
png_set_eXIf_1
png_set_expand
png_set_expand_16
png_set_expand_gray_1_2_4_to_8
png_set_filler
png_set_filter
png_set_gAMA
png_set_gamma
png_set_gamma_fixed
png_set_gray_to_rgb
png_set_hIST
png_set_iCCP
png_set_keep_unknown_chunks
png_set_longjmp_fn
png_set_mDCV
png_set_mDCV_fixed
png_set_pCAL
png_set_packing
png_set_palette_to_rgb
png_set_progressive_read_fn
png_set_quantize
png_set_read_fn
png_set_rgb_to_gray
png_set_rgb_to_gray_fixed
png_set_rows
png_set_sCAL
png_set_sCAL_fixed
png_set_sCAL_s
png_set_sPLT
png_set_scale_16
png_set_shift
png_set_sig_bytes
png_set_strip_16
png_set_strip_alpha
png_set_tIME
png_set_tRNS
png_set_tRNS_to_alpha
png_set_text
png_set_text_compression_method
png_set_text_compression_window_bits
png_set_unknown_chunk_location
png_set_unknown_chunks
png_set_user_transform_info
png_set_write_fn
png_start_read_image
png_warning
png_write_chunk
png_write_chunk_data
png_write_chunk_end
png_write_chunk_start
png_write_end
png_write_flush
png_write_image
png_write_info
png_write_info_before_PLTE
png_write_png
png_write_row
png_write_rows
png_write_sig
"
EXEMPT="$EXEMPT_CALLBACKS $EXEMPT_ERROR $EXEMPT_TESTS $EXEMPT_RAISES"

# alt NAMES: NAMES, blank-separated, as an awk alternation.
alt() { printf '(%s)' "$(printf '%s' "$1" | tr -s ' \n' '||' | sed 's/^|//; s/|$//')"; }

# scan DIR [NAMES]: run the rule, with NAMES as the guards (default
# GUARD_FN), over every .rs file under DIR. Prints `fn NAME` for each
# extern "C" fn with a body, and `bad FILE:LINE: MESSAGE` for each that
# breaks the rule.
scan() {
  _names=${2:-$GUARD_FN}
  find "$1" -type f -name '*.rs' -exec awk -v g="$(alt "$_names")" -v gn="$(printf '%s' "$_names" | sed 's/ /() or /g')" '
    function strip(s) {
      gsub(/\\./, "", s)
      gsub(/"[^"]*"/, "\"\"", s)
      gsub(/'\''[^'\'']'\''/, "'\'' '\''", s)
      gsub(/\/\*([^*]|\*+[^*\/])*\*+\//, " ", s)
      sub(/\/\/.*$/, "", s)
      return s
    }
    function report(at, msg) {
      printf "bad %s:%d: extern \"C\" fn %s %s\n", file, at, fname, msg
    }
    # check(S): read the item whose signature starts on line S.
    function check(s,    i, j, l, c, d, phase, rest) {
      fname = L[s]
      sub(/.*extern[ \t]+"C"[ \t]+fn[ \t]+/, "", fname)
      sub(/[^A-Za-z0-9_].*/, "", fname)
      # The signature, up to its { or ; outside brackets.
      d = 0
      phase = ""
      for (i = s; i <= n && phase == ""; i++) {
        l = strip(L[i])
        for (j = 1; j <= length(l); j++) {
          c = substr(l, j, 1)
          if (c == "(" || c == "[") d++
          else if (c == ")" || c == "]") d--
          else if (d == 0 && c == ";") return
          else if (d == 0 && c == "{") { phase = "call"; rest = substr(l, j + 1); break }
        }
      }
      if (phase == "") { report(s, "has no body this check can find"); return }
      print "fn " fname
      i--
      # The body: the call, its arguments, then the closing brace.
      while (i <= n) {
        l = rest
        while (l != "") {
          sub(/^[ \t]+/, "", l)
          if (l == "") break
          if (phase == "call") {
            if (l ~ /^\}/) { report(s, "has an empty body"); return }
            if (!match(l, call)) { report(i, "has a body that does not start with " gn "("); return }
            l = substr(l, RLENGTH + 1)
            d = 1
            phase = "args"
            continue
          }
          if (phase == "args") {
            for (j = 1; j <= length(l); j++) {
              c = substr(l, j, 1)
              if (c == "(" || c == "[" || c == "{") d++
              else if (c == ")" || c == "]" || c == "}") d--
              if (d == 0) break
            }
            if (d == 0) { l = substr(l, j + 1); phase = "tail"; continue }
            l = ""
            continue
          }
          # tail: only the body closing brace may follow the call.
          if (l ~ /^\}/) return
          report(i, "has code outside its " gn "() call")
          return
        }
        i++
        rest = (i <= n) ? strip(L[i]) : ""
      }
      report(s, "has no end this check can find")
    }
    function flush(    k) {
      for (k = 1; k <= n; k++)
        if (L[k] ~ /^[ \t]*(pub([(][^)]*[)])?[ \t]+)?(unsafe[ \t]+)?extern[ \t]+"C"[ \t]+fn[ \t]/) check(k)
      n = 0
    }
    BEGIN { call = "^([A-Za-z_][A-Za-z0-9_]*::)*" g "\\(" }
    FNR == 1 { if (n) flush(); file = FILENAME }
    { L[++n] = $0 }
    END { if (n) flush() }
  ' {} +
}

# verdict DIR [NAME]: ok (some fn, all guarded), refuse (some fn breaks the
# rule) or none (no extern "C" fn), from scan's output.
verdict() {
  _out=$(scan "$@")
  if printf '%s\n' "$_out" | grep -q '^bad '; then
    echo refuse
  elif printf '%s\n' "$_out" | grep -q '^fn '; then
    echo ok
  else
    echo none
  fi
}

# listed NAME LIST: NAME is one of LIST's blank-separated names.
listed() {
  for _x in $2; do
    [ "$_x" = "$1" ] && return 0
  done
  return 1
}

# judge DIR EXEMPT: the rule over DIR, with the extern "C" fns EXEMPT names
# let break it. Prints `fns N`, then `exempt NAME` for each listed fn that
# breaks the rule, and `fail MESSAGE` for each unlisted one that does and
# for each listed name that is no fn under DIR or follows the rule.
judge() {
  _out=$(scan "$1")
  printf 'fns %s\n' "$(printf '%s\n' "$_out" | grep -c '^fn ' || true)"
  _fns=$(printf '%s\n' "$_out" | sed -n 's/^fn //p' | sort -u)
  _bad=$(printf '%s\n' "$_out" | sed -n 's/^bad .*: extern "C" fn \([A-Za-z0-9_]*\) .*/\1/p' | sort -u)
  printf '%s\n' "$_out" | grep '^bad ' | while IFS= read -r _l; do
    _n=$(printf '%s\n' "$_l" | sed 's/^bad .*: extern "C" fn \([A-Za-z0-9_]*\) .*/\1/')
    if listed "$_n" "$2"; then
      echo "exempt $_n"
    else
      echo "fail ${_l#bad }"
    fi
  done
  for _n in $2; do
    if ! printf '%s\n' "$_fns" | grep -qx "$_n"; then
      echo "fail $_n is exempt, and is no extern \"C\" fn here: remove it from its EXEMPT_ list"
    elif ! printf '%s\n' "$_bad" | grep -qx "$_n"; then
      echo "fail $_n is exempt, and its body is one guard call: remove it from its EXEMPT_ list"
    fi
  done
}

# --------------------------------------------------------------- the crate
echo "=== Guard check ==="
src="$REPO_ROOT/crates/$FFI_CRATE/src"
if [ "$TEMPLATE_MODE" -eq 1 ]; then
  skip "guard check" "(template mode: $FFI_CRATE defines no entry points)"
elif [ ! -d "$src" ]; then
  fail "crates/$FFI_CRATE/src not found"
else
  out=$(judge "$src" "$EXEMPT")
  fns=$(printf '%s\n' "$out" | sed -n 's/^fns //p')
  exempt=$(printf '%s\n' "$out" | grep -c '^exempt ' || true)
  bad=$(printf '%s\n' "$out" | grep -c '^fail ' || true)
  printf '%s\n' "$out" | sed -n 's/^fail //p' | while IFS= read -r line; do
    fail "${line#"$REPO_ROOT"/}"
  done
  # The loop above runs in a subshell, so its fails are counted here.
  fail_count=$((fail_count + bad))
  if [ "$bad" -gt 0 ]; then
    info "$bad failures over $fns extern \"C\" fns ($exempt exempt)"
  elif [ "$fns" -eq 0 ]; then
    skip "guard check" "(crates/$FFI_CRATE/src defines no extern \"C\" fn yet)"
  else
    pass "$((fns - exempt)) of the $fns extern \"C\" fns in crates/$FFI_CRATE/src run their body as one guard() or with() call; the $exempt others are the EXEMPT_ lists'"
  fi
fi

# --------------------------------------------------------------- self-test
echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
# expect NAME VERDICT LINE...: plant LINE... as a source file, with each
# GUARD( spelled $_g( (the guard name under test), and check that the rule
# with that name gives VERDICT (ok, refuse or none).
expect() {
  _name=$1 _want=$2
  shift 2
  rm -rf "$plant/src"
  mkdir "$plant/src"
  printf '%s\n' "$@" | sed "s/GUARD(/$_g(/g" > "$plant/src/lib.rs"
  _got=$(verdict "$plant/src" "$_g")
  if [ "$_got" = "$_want" ]; then
    pass "self-test ($_g): $_name: $_want"
  else
    fail "self-test ($_g): $_name: got = $_got, want = $_want"
  fi
}
# cases: the cases, for the guard name _g.
cases() {
  expect "guarded body" ok \
    '#[unsafe(no_mangle)]' \
    'pub extern "C" fn f(x: c_int) -> c_int {' \
    '    GUARD(-1, || {' \
    '        let y = x + 1;' \
    '        y' \
    '    })' \
    '}'
  expect "guarded one-line body" ok \
    'pub extern "C" fn f() -> c_int { GUARD(-1, || 0) }'
  expect "guard by path" ok \
    'pub extern "C" fn f() -> c_int {' \
    '    crate::guard::GUARD(-1, || 0)' \
    '}'
  expect "unsafe extern, pub(crate), multi-line signature" ok \
    'pub(crate) unsafe extern "C" fn f(' \
    '    a: *const u8,' \
    '    n: [u8; 4],' \
    '    cb: Option<unsafe extern "C" fn(c_int) -> c_int>,' \
    ') -> c_int {' \
    '    // SAFETY: a comment before the call is not code.' \
    '' \
    '    GUARD(-1, || unsafe { g(a, n, cb) })' \
    '}'
  expect "brackets in literals and comments" ok \
    'pub extern "C" fn f() -> c_int {' \
    '    GUARD(-1, || {' \
    '        let s = ")}\")"; // ) }' \
    '        let c = '"'"')'"'"'; /* ( */' \
    '        s.len() as c_int' \
    '    })' \
    '}'
  expect "guard call wrapped by rustfmt" ok \
    '    extern "C" fn trampoline(data: *mut c_void) {' \
    '        GUARD(' \
    '            (),' \
    '            || run(data),' \
    '        )' \
    '    }'
  expect "a guarded trampoline inside a guarded body" ok \
    'pub extern "C" fn outer() {' \
    '    GUARD((), || {' \
    '        extern "C" fn trampoline() {' \
    '            GUARD((), || run_callback())' \
    '        }' \
    '        register(trampoline);' \
    '    })' \
    '}'
  expect "an unguarded trampoline inside a guarded body" refuse \
    'pub extern "C" fn outer() {' \
    '    GUARD((), || {' \
    '        extern "C" fn trampoline() {' \
    '            run_callback();' \
    '        }' \
    '        register(trampoline);' \
    '    })' \
    '}'
  expect "a second fn, unguarded" refuse \
    'pub extern "C" fn f() -> c_int {' \
    '    GUARD(-1, || 0)' \
    '}' \
    'pub extern "C" fn g() -> c_int {' \
    '    0' \
    '}'
  expect "unguarded one-line body" refuse \
    'pub extern "C" fn f() -> c_int { 0 }'
  expect "code before the call" refuse \
    'pub extern "C" fn f(p: *const u8) -> c_int {' \
    '    let n = unsafe { *p };' \
    '    GUARD(-1, || n as c_int)' \
    '}'
  expect "code after the call" refuse \
    'pub extern "C" fn f() {' \
    '    GUARD((), || ());' \
    '    cleanup();' \
    '}'
  expect "an operator after the call" refuse \
    'pub extern "C" fn f(x: i32) -> i32 {' \
    '    GUARD(0, || x) + 1' \
    '}'
  expect "a method chained on the call" refuse \
    'pub extern "C" fn f(x: i32) -> i32 {' \
    '    GUARD(0, || {' \
    '        x' \
    '    })' \
    '    .max(0)' \
    '}'
  expect "a tail after a one-line call" refuse \
    'pub extern "C" fn f(x: i32) -> i32 { GUARD(0, || x) + 1 }'
  expect "another function of a longer name" refuse \
    'pub extern "C" fn f() -> c_int {' \
    '    not_GUARD(-1, || 0)' \
    '}'
  expect "empty body" refuse \
    'pub extern "C" fn f() {' \
    '}'
  expect "unterminated item" refuse \
    'pub extern "C" fn f() {' \
    '    GUARD((), || ())'
  expect "declarations, import blocks and pointer types" none \
    'extern "C" {' \
    '    fn malloc(n: usize) -> *mut c_void;' \
    '}' \
    'unsafe extern "C" {' \
    '    pub fn free(p: *mut c_void);' \
    '}' \
    'type Cb = unsafe extern "C" fn(c_int) -> c_int;' \
    'pub struct S {' \
    '    pub cb: Option<extern "C" fn(c_int)>,' \
    '}' \
    '/// pub extern "C" fn documented() {}'
}
for _g in $GUARD_FN; do
  cases
done
# Another name, as a port that sets GUARD_FN has: the cases hold with it,
# and a call of the default name is then refused.
_g=ffi_guard_alt
cases
_g=ffi_guard_alt
printf '%s\n' 'pub extern "C" fn f() -> c_int {' '    guard(-1, || 0)' '}' > "$plant/src/lib.rs"
if [ "$(verdict "$plant/src" ffi_guard_alt)" = refuse ]; then
  pass "self-test (ffi_guard_alt): a call of guard is refused"
else
  fail "self-test (ffi_guard_alt): a call of guard is accepted"
fi

# The two names together: a with() body and a guard() body are each one
# guard call, and a call of another function is refused.
printf '%s\n' 'pub extern "C" fn f(p: *mut S) -> c_int {' '    with(p, |s| s.n)' '}' \
  'pub extern "C" fn g() -> c_int {' '    crate::guard::guard(|| 0)' '}' > "$plant/src/lib.rs"
if [ "$(verdict "$plant/src")" = ok ]; then
  pass "self-test ($GUARD_FN): a with() body and a guard() body are each one guard call"
else
  fail "self-test ($GUARD_FN): a with() body or a guard() body is refused"
fi
printf '%s\n' 'pub extern "C" fn f() -> c_int {' '    without(|| 0)' '}' > "$plant/src/lib.rs"
if [ "$(verdict "$plant/src")" = refuse ]; then
  pass "self-test ($GUARD_FN): a call of without is refused"
else
  fail "self-test ($GUARD_FN): a call of without is accepted"
fi

echo "=== Self-test: the exemption lists ==="
# f breaks the rule, g follows it.
printf '%s\n' 'pub extern "C" fn f(p: *mut S) {' '    let n = guard(|| 1);' '    raise(p, n);' '}' \
  'pub extern "C" fn g() -> c_int {' '    guard(|| 0)' '}' > "$plant/src/lib.rs"
# exempt NAME LIST TEXT: judge with LIST prints a line holding TEXT, and
# fails (fail lines) only where TEXT is one.
exempt() {
  _got=$(judge "$plant/src" "$2")
  if printf '%s\n' "$_got" | grep -qF -- "$3" &&
    { case $3 in fail*) true ;; *) ! printf '%s\n' "$_got" | grep -q '^fail ' ;; esac; }; then
    pass "self-test: exemption: $1"
  else
    fail "self-test: exemption: $1: got = $(printf '%s' "$_got" | tr '\n' '|')"
  fi
}
exempt "a listed fn that breaks the rule is exempt" "f" "exempt f"
exempt "an unlisted fn that breaks it fails" "" "fail $plant/src/lib.rs:2: extern \"C\" fn f has a body that does not start with"
exempt "a listed fn that follows it fails as stale" "f g" "fail g is exempt, and its body is one guard call"
exempt "a listed name that is no fn fails as stale" "f h" "fail h is exempt, and is no extern \"C\" fn here"

finish
