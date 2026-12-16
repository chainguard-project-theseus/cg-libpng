#!/bin/sh
# ci/abi.sh — verify ABI compatibility of cg-libpng's shared library.
#
# Checks, against target/release/libpng16.so.16 (scripts/build.sh):
#   1. the SONAME is libpng16.so.16;
#   2. the library defines the version nodes Wolfi's libpng defines, and
#      each name both export has the same versions in both, compatibility
#      (name@NODE) versions included, or none where it has none (SKIP
#      without /usr/lib/libpng16.so.16);
#   3. the exported symbols are exactly ci/expected-exports.txt (SKIP while
#      both are empty);
#   4. every expected export is one Wolfi's libpng exports (SKIP
#      without /usr/lib/libpng16.so.16);
#   5. the library needs libz.so.1 and the C runtime and nothing else, and
#      defines no zlib symbol of its own (docs/design.md 5.4);
#   6. tests/abi/smoke.c links against the library and passes (it exits 77,
#      printed as SKIP, while it has no checks);
#   7. tests/abi/decode.c, run over the PNG files of tests/upstream, prints
#      the same for this library as for Wolfi's libpng (SKIP without
#      /usr/lib/libpng16.so.16);
#   8. tests/abi/encode.c writes each of those files again in many ways
#      and prints the length and checksum of the output: the same for this
#      library as for Wolfi's libpng (SKIP without it);
#   9. tests/abi/order.c, which calls png_start_read_image and
#      png_read_update_info before png_read_info, prints what ABI-006
#      says for this library and for Wolfi's libpng (SKIP without it);
#  10. tests/abi/create.c, which makes a creator's malloc_fn raise: both
#      libraries return NULL (SKIP without libpng);
#  11. tests/abi/hooks.c, which creates structs with and without memory
#      hooks, round-trips an image through hooks that count their blocks, and
#      destroys a struct with a free hook that raises: the same output for
#      this library as for Wolfi's libpng, with every block returned and the
#      error reaching the application (SKIP without it);
#  12. tests/abi/api.c, which calls the API in many configurations (the
#      progressive reader, the simplified API, the transforms, every
#      ancillary chunk written and read, the memory hooks) and prints what
#      each returned: the same lines for this library as for Wolfi's libpng
#      (SKIP without it);
#  13. tests/abi/throw.cpp, which throws a C++ exception from each of the
#      application's callbacks, from a stdio stream's read function, from
#      the stdio streams of the simplified API, from the default warning's
#      write to stderr, and cancels a thread inside a
#      stream and inside fread: Wolfi's libpng lets each reach the
#      application's catch; with this library each exception aborts at
#      csrc/call_out.c, and each cancellation cancels the thread without its
#      frames' destructors (ABI-018; SKIP without Wolfi's libpng);
#  14. tests/abi/late.c, which calls png_set_filler, png_set_add_alpha and
#      png_set_packing after png_read_update_info and after
#      png_start_read_image, and reads no row, then again with benign
#      errors: Wolfi's libpng returns from each, this library raises, or
#      warns with benign errors, but for packing at 8 bits (ABI-020; SKIP
#      without it);
#  15. tests/abi/stale_input.c, which jumps out of png_read_info in the
#      middle of an iCCP chunk and calls png_read_end before any row: this
#      library's outcome does not depend on the stack the chunk's handler
#      left, and is the one ABI-021 says; Wolfi's lines are printed (SKIP
#      without it).
set -eu

. "$(dirname "$0")/lib.sh"

# Run a test program with its output to a file, then the line "exit status
# N": a program that crashes after its last line of output then differs
# from one that returns, in every comparison below. A program that does not
# exit with 0 fails here too, so the two libraries cannot pass by failing
# alike.
run_to() {
  run_out=$1
  shift
  run_rc=0
  "$@" >"$run_out" 2>&1 || run_rc=$?
  printf 'exit status %s\n' "$run_rc" >>"$run_out"
  if [ "$run_rc" -ne 0 ]; then
    fail "$(basename "$run_out" .out) exited with status $run_rc (see $run_out)"
  fi
}

# Run a program over the corpus from inside it.
in_corpus() {
  (cd "$corpus" && "$@")
}

lib="$RELEASE_DIR/$SONAME"
exports_file="$REPO_ROOT/ci/expected-exports.txt"
sys_lib="/usr/lib/$SONAME"

# words LIST: a newline-separated list on one line, or "none" if empty.
words() { if [ -n "$1" ]; then printf '%s\n' "$1" | paste -sd ' ' -; else echo none; fi; }

# ------------------------------------------------------------------ SONAME
echo "=== SONAME check ==="
if [ ! -f "$lib" ]; then
  fail "$lib not found: run make build (scripts/build.sh)"
  exit 1
fi
soname=$(soname_of "$lib")
if [ "$soname" = "$SONAME" ]; then
  pass "SONAME is $soname"
else
  fail "SONAME is '$soname', expected '$SONAME'"
fi

# ------------------------------------------------------------ dependencies
echo "=== Dependency check ==="
needed=$(needed_of "$lib")
info "needed: $(words "$needed")"
# libz, libc, libm and the loader. Wolfi's libpng16.so.16 needs the first
# three on x86_64; ours also needs the loader there, for __tls_get_addr
# (the Rust standard library's thread-locals). On aarch64 the loader is
# needed for __stack_chk_guard, which glibc exports from it there. Every
# dynamic process has the loader (#133). libgcc_s.so.1 is not among them:
# the unwinder is linked statically (scripts/link-shared.sh, #118), since
# loading libgcc_s.so.1 changes errno on aarch64.
allowed=$(printf '%s\n' libz.so.1 libc.so.6 libm.so.6 \
  ld-linux-x86-64.so.2 ld-linux-aarch64.so.1 | sort -u)
unexpected=$(only_in "$needed" "$allowed")
if [ -n "$unexpected" ]; then
  fail "the library needs libraries beyond libz.so.1, libc, libm and the loader:"
  printf '%s\n' "$unexpected" | sed 's/^/  /'
else
  pass "the library needs only libz.so.1, libc, libm and the loader"
fi
own_zlib=$(versioned_exports_of "$lib" | grep -E '^(inflate|deflate|crc32|adler32|zlib)' || true)
if [ -n "$own_zlib" ]; then
  fail "the library defines zlib symbols itself (a static copy):"
  printf '%s\n' "$own_zlib" | sed 's/^/  /'
else
  pass "the library defines no zlib symbol"
fi

# ---------------------------------------------------------- symbol version
echo "=== Symbol version check ==="
lib_nodes=$(version_nodes_of "$lib")
versioned=$(versioned_exports_of "$lib")
info "version nodes defined: $(words "$lib_nodes")"
if [ -f "$sys_lib" ]; then
  sys_nodes=$(version_nodes_of "$sys_lib")
  if [ "$lib_nodes" = "$sys_nodes" ]; then
    pass "version nodes match Wolfi's libpng ($(words "$sys_nodes"))"
  else
    fail "version nodes are '$(words "$lib_nodes")', Wolfi's libpng defines '$(words "$sys_nodes")' (scripts/symbols.map, or a stale target/release: run make build)"
  fi
  # Every version (foo@@NODE, a compatibility foo@NODE, or a bare foo) of each
  # name both libraries export, compared both ways.
  sys_versioned=$(versioned_exports_of "$sys_lib")
  shared=$(with_list "$(exports_of "$sys_lib")" 'NF && ($0 in s)' "$(exports_of "$lib")")
  of_shared='NF { name = $0; sub(/@.*/, "", name); if (name in s) print }'
  ours_v=$(with_list "$shared" "$of_shared" "$versioned")
  sys_v=$(with_list "$shared" "$of_shared" "$sys_versioned")
  extra_v=$(only_in "$ours_v" "$sys_v")
  missing_v=$(only_in "$sys_v" "$ours_v")
  if [ -n "$extra_v" ]; then
    fail "export versions here that Wolfi's libpng lacks:"
    printf '%s\n' "$extra_v" | sed 's/^/  /'
  fi
  if [ -n "$missing_v" ]; then
    fail "export versions Wolfi's libpng has that are missing here:"
    printf '%s\n' "$missing_v" | sed 's/^/  /'
  fi
  if [ -n "$extra_v$missing_v" ]; then :
  elif [ -z "$shared" ]; then
    skip version-comparison "no export is shared with Wolfi's libpng yet"
  else
    pass "every export Wolfi's libpng shares has its versions"
  fi
else
  skip version-comparison "$sys_lib not installed (libpng)"
fi

# ----------------------------------------------------------------- exports
echo "=== Export check ==="
if [ ! -f "$exports_file" ]; then
  fail "$exports_file not found"
  exit 1
fi
actual=$(exports_of "$lib")
expected=$(grep -v '^[[:space:]]*#' "$exports_file" | grep -v '^[[:space:]]*$' | sort || true)

missing=$(only_in "$expected" "$actual")
extra=$(only_in "$actual" "$expected")

if [ -n "$missing" ]; then
  fail "exports listed in ci/expected-exports.txt but not exported:"
  printf '%s\n' "$missing" | sed 's/^/  /'
fi
if [ -n "$extra" ]; then
  fail "exports not listed in ci/expected-exports.txt:"
  printf '%s\n' "$extra" | sed 's/^/  /'
fi
if [ -n "$missing$extra" ]; then :
elif [ -z "$expected" ]; then
  skip exports "ci/expected-exports.txt lists no exports yet"
else
  pass "exports match ci/expected-exports.txt ($(printf '%s\n' "$expected" | grep -c .) symbols)"
fi

# ---------------------------------------- comparison with system library
echo "=== System library comparison ==="
if [ -f "$sys_lib" ]; then
  upstream=$(exports_of "$sys_lib")
  unknown=$(only_in "$expected" "$upstream")
  if [ -n "$unknown" ]; then
    fail "expected exports that Wolfi's libpng does not export:"
    printf '%s\n' "$unknown" | sed 's/^/  /'
  elif [ -z "$expected" ]; then
    skip system-comparison "ci/expected-exports.txt lists no exports yet"
  else
    pass "every expected export is one of the $(printf '%s\n' "$upstream" | grep -c .) Wolfi's libpng exports"
  fi
else
  skip system-comparison "$sys_lib not installed (libpng)"
fi

# --------------------------------------------------------------- C ABI tests
echo "=== C ABI smoke tests ==="
smoke="$RELEASE_DIR/abi-smoke"
# Every program built here finds the library from its own place: its search
# path is $ORIGIN, where the loader puts the program's own directory. The
# release directory's name is not written there, since not every name can
# be: a comma in it ends the -Wl option that carries it, and a colon ends
# the search path's entry.
# shellcheck disable=SC2016 # $ORIGIN is the loader's
origin_rpath='-Wl,-rpath,$ORIGIN'
# A file or a link at the program's place is removed first, so that the
# program is a file of this release directory and no link to another place:
# the linker writes through a link to a missing or an empty file, and the
# program would look for the library from there. A directory at that place
# is not removed: the link step fails on it.
fresh_program() {
  if [ -L "$1" ] || [ ! -d "$1" ]; then
    rm -f "$1"
  fi
}
fresh_program "$smoke"
if ! cc -o "$smoke" "$REPO_ROOT/tests/abi/smoke.c" \
    -I "$REPO_ROOT/include/" \
    -L "$RELEASE_DIR" "$origin_rpath" \
    -Wl,--no-as-needed -l:"$SONAME"; then
  fail "tests/abi/smoke.c does not compile and link against $SONAME"
else
  # env -i: the program's environment is PATH, the caller's LD_PRELOAD
  # without the entries that are a build of $SONAME, and the caller's
  # MALLOC_CONF, and nothing else of the caller's. A build of the library
  # in LD_PRELOAD would have the program run on another library than the
  # one it was just linked against, and so would LD_LIBRARY_PATH where the
  # linker writes the search path above as RUNPATH, which the loader reads
  # after that variable: the verdict would be the other library's. Another
  # entry stays, since ci/challoc.sh and ci/challoc-matrix.sh preload the
  # allocator into this script on purpose, and MALLOC_CONF is the setting
  # of the matrix's hardened mode. env starts a shell that becomes the
  # program, and not the program itself: env reads its arguments up to the
  # command's name as NAME=VALUE wherever they have a =, so a program whose
  # path has one would be taken for one more variable, and env would start
  # nothing and exit 0.
  preload=
  if [ -n "${LD_PRELOAD:-}" ]; then
    # The loader splits LD_PRELOAD at a space or a colon.
    set -f
    _ifs=$IFS
    IFS=': '
    for _entry in $LD_PRELOAD; do
      if readelf -d "$_entry" 2>/dev/null | grep -qF "Library soname: [$SONAME]"; then
        continue
      fi
      preload=${preload:+$preload:}$_entry
    done
    IFS=$_ifs
    set +f
  fi
  set -- env -i PATH="$PATH"
  [ -z "$preload" ] || set -- "$@" LD_PRELOAD="$preload"
  [ -z "${MALLOC_CONF+set}" ] || set -- "$@" MALLOC_CONF="$MALLOC_CONF"
  rc=0
  "$@" /bin/sh -c 'exec "$0"' "$smoke" || rc=$?
  case $rc in
    0) pass "C ABI smoke tests" ;;
    77) skip abi-smoke "tests/abi/smoke.c has no checks yet" ;;
    *) fail "C ABI smoke tests (exit $rc)" ;;
  esac
fi
# The same checks hold for Wolfi's libpng (tests/abi/smoke.c), which checks
# the test itself. The reference build defines SMOKE_REFERENCE, which prints the checks that compare two fills of a popped frame instead of asserting them (ABI-021).
smoke_ref="$RELEASE_DIR/abi-smoke-ref"
if [ ! -f "$sys_lib" ]; then
  skip abi-smoke-reference "$sys_lib not installed (libpng)"
elif ! cc -o "$smoke_ref" "$REPO_ROOT/tests/abi/smoke.c" \
    -DSMOKE_REFERENCE \
    -I "$REPO_ROOT/include/" "$sys_lib"; then
  fail "tests/abi/smoke.c does not compile and link against Wolfi's libpng"
else
  rc=0
  "$smoke_ref" || rc=$?
  case $rc in
    0) pass "C ABI smoke tests hold for Wolfi's libpng" ;;
    77) skip abi-smoke-reference "tests/abi/smoke.c has no checks yet" ;;
    *) fail "C ABI smoke tests fail against Wolfi's libpng (exit $rc): the test is wrong" ;;
  esac
fi

# ------------------------------------------------------- decode comparison
echo "=== Decode comparison ==="
corpus="$REPO_ROOT/tests/upstream/src/contrib"
if [ ! -f "$sys_lib" ]; then
  skip decode-comparison "$sys_lib not installed (libpng)"
elif [ ! -d "$corpus/pngsuite" ]; then
  skip decode-comparison "$corpus/pngsuite not found"
else
  decode_ours="$RELEASE_DIR/decode-ours"
  fresh_program "$decode_ours"
  decode_ref="$RELEASE_DIR/decode-ref"
  files=$(cd "$corpus" && find pngsuite testpngs -name '*.png' | sort)
  if ! cc -o "$decode_ours" "$REPO_ROOT/tests/abi/decode.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$decode_ref" "$REPO_ROOT/tests/abi/decode.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/decode.c does not compile and link"
  else
    # Word splitting is wanted: one argument per file.
    # shellcheck disable=SC2086
    run_to "$RELEASE_DIR/decode-ref.out" in_corpus "$decode_ref" $files
    # shellcheck disable=SC2086
    run_to "$RELEASE_DIR/decode-ours.out" in_corpus "$decode_ours" $files
    decoded=$(grep -ac '^  ihdr' "$RELEASE_DIR/decode-ref.out" || true)
    if [ "${decoded:-0}" -lt 100 ]; then
      fail "the reference decoded only ${decoded:-0} files: the comparison proves nothing"
    elif cmp -s "$RELEASE_DIR/decode-ref.out" "$RELEASE_DIR/decode-ours.out"; then
      pass "$decoded files decode as Wolfi's libpng decodes them"
    else
      fail "decoding differs from Wolfi's libpng (diff $RELEASE_DIR/decode-ref.out $RELEASE_DIR/decode-ours.out):"
      diff "$RELEASE_DIR/decode-ref.out" "$RELEASE_DIR/decode-ours.out" | head -20 | sed 's/^/  /'
    fi
  fi
fi

# ------------------------------------------------------- encode comparison
echo "=== Encode comparison ==="
if [ ! -f "$sys_lib" ]; then
  skip encode-comparison "$sys_lib not installed (libpng)"
elif [ ! -d "$corpus/pngsuite" ]; then
  skip encode-comparison "$corpus/pngsuite not found"
else
  encode_ours="$RELEASE_DIR/encode-ours"
  fresh_program "$encode_ours"
  encode_ref="$RELEASE_DIR/encode-ref"
  files=$(cd "$corpus" && find pngsuite testpngs -name '*.png' | sort)
  if ! cc -o "$encode_ours" "$REPO_ROOT/tests/abi/encode.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$encode_ref" "$REPO_ROOT/tests/abi/encode.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/encode.c does not compile and link"
  else
    # shellcheck disable=SC2086
    run_to "$RELEASE_DIR/encode-ref.out" in_corpus "$encode_ref" $files
    # shellcheck disable=SC2086
    run_to "$RELEASE_DIR/encode-ours.out" in_corpus "$encode_ours" $files
    written=$(grep -ac ': length ' "$RELEASE_DIR/encode-ref.out" || true)
    if [ "${written:-0}" -lt 1000 ]; then
      fail "the reference wrote only ${written:-0} files: the comparison proves nothing"
    elif cmp -s "$RELEASE_DIR/encode-ref.out" "$RELEASE_DIR/encode-ours.out"; then
      pass "$written written files are the bytes Wolfi's libpng writes"
    else
      fail "writing differs from Wolfi's libpng (diff $RELEASE_DIR/encode-ref.out $RELEASE_DIR/encode-ours.out):"
      diff "$RELEASE_DIR/encode-ref.out" "$RELEASE_DIR/encode-ours.out" | head -20 | sed 's/^/  /'
    fi
  fi
fi

# -------------------------------------------------------- call order (ABI-006)
echo "=== Call order ==="
if [ ! -f "$sys_lib" ]; then
  skip call-order "$sys_lib not installed (libpng)"
else
  order_ours="$RELEASE_DIR/order-ours"
  fresh_program "$order_ours"
  order_ref="$RELEASE_DIR/order-ref"
  if ! cc -o "$order_ours" "$REPO_ROOT/tests/abi/order.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$order_ref" "$REPO_ROOT/tests/abi/order.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/order.c does not compile and link"
  else
    # ABI-006: cg-libpng refuses at the call, libpng 1.6.59 at the first row.
    printf '%s\n' \
      'normal order: rows read' \
      'png_start_read_image before png_read_info: error in png_start_read_image: Invalid attempt to read row data' \
      'png_read_update_info before png_read_info: error in png_read_update_info: Invalid attempt to read row data' \
      'exit status 0' \
      >"$RELEASE_DIR/order-ours.want"
    printf '%s\n' \
      'normal order: rows read' \
      'png_start_read_image before png_read_info: error in png_read_row: sequential row overflow' \
      'png_read_update_info before png_read_info: error in png_read_row: sequential row overflow' \
      'exit status 0' \
      >"$RELEASE_DIR/order-ref.want"
    run_to "$RELEASE_DIR/order-ours.out" "$order_ours"
    run_to "$RELEASE_DIR/order-ref.out" "$order_ref"
    for who in ref ours; do
      if cmp -s "$RELEASE_DIR/order-$who.want" "$RELEASE_DIR/order-$who.out"; then
        pass "call order, $who: as ABI-006 says"
      else
        fail "call order, $who, differs from ABI-006 (diff $RELEASE_DIR/order-$who.want $RELEASE_DIR/order-$who.out):"
        diff "$RELEASE_DIR/order-$who.want" "$RELEASE_DIR/order-$who.out" | head -20 | sed 's/^/  /'
      fi
    done
  fi
fi

# ------------------------------------------------- setters after the start
echo "=== Setters after the start ==="
if [ ! -f "$sys_lib" ]; then
  skip late-setters "$sys_lib not installed (libpng)"
else
  late_ours="$RELEASE_DIR/late-ours"
  fresh_program "$late_ours"
  late_ref="$RELEASE_DIR/late-ref"
  if ! cc -o "$late_ours" "$REPO_ROOT/tests/abi/late.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$late_ref" "$REPO_ROOT/tests/abi/late.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/late.c does not compile and link"
  else
    # ABI-020: libpng 1.6.59 takes each call; cg-libpng refuses each but the
    # 8-bit packing, which sets nothing in either.
    # With benign errors on, cg-libpng warns with the same message and
    # returns.
    late_msg="invalid after png_start_read_image or png_read_update_info"
    : >"$RELEASE_DIR/late-ours.want"
    : >"$RELEASE_DIR/late-ref.want"
    for benign in "" ", benign errors"; do
      for start in png_read_update_info png_start_read_image; do
        for call in "png_set_filler on 8-bit RGB" "png_set_add_alpha on 8-bit RGB" \
            "png_set_packing on 2-bit gray" "png_set_packing on 8-bit gray"; do
          setter=${call%% on *}
          line="$call after $start$benign"
          if [ "$call" = "png_set_packing on 8-bit gray" ]; then
            echo "$line: returned" >>"$RELEASE_DIR/late-ours.want"
          elif [ -n "$benign" ]; then
            echo "$line: warning: $late_msg; returned" >>"$RELEASE_DIR/late-ours.want"
          else
            echo "$line: error in $setter: $late_msg" >>"$RELEASE_DIR/late-ours.want"
          fi
          echo "$line: returned" >>"$RELEASE_DIR/late-ref.want"
        done
      done
    done
    echo 'exit status 0' >>"$RELEASE_DIR/late-ours.want"
    echo 'exit status 0' >>"$RELEASE_DIR/late-ref.want"
    run_to "$RELEASE_DIR/late-ours.out" "$late_ours"
    run_to "$RELEASE_DIR/late-ref.out" "$late_ref"
    for who in ref ours; do
      if cmp -s "$RELEASE_DIR/late-$who.want" "$RELEASE_DIR/late-$who.out"; then
        pass "setters after the start, $who: as ABI-020 says"
      else
        fail "setters after the start, $who, differ from ABI-020 (diff $RELEASE_DIR/late-$who.want $RELEASE_DIR/late-$who.out):"
        diff "$RELEASE_DIR/late-$who.want" "$RELEASE_DIR/late-$who.out" | head -20 | sed 's/^/  /'
      fi
    done
  fi
fi

# ------------------------------------------- png_read_end after a jump out
echo "=== png_read_end after a jump out of an iCCP chunk ==="
if [ ! -f "$sys_lib" ]; then
  skip stale-input "$sys_lib not installed (libpng)"
else
  stale_ours="$RELEASE_DIR/stale-input-ours"
  fresh_program "$stale_ours"
  stale_ref="$RELEASE_DIR/stale-input-ref"
  if ! cc -o "$stale_ours" "$REPO_ROOT/tests/abi/stale_input.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$stale_ref" "$REPO_ROOT/tests/abi/stale_input.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/stale_input.c does not compile and link"
  else
    # ABI-021: cg-libpng detaches zlib's input before png_read_end inflates,
    # so the outcome is the same for every fill of the stack. Wolfi's libpng
    # inflates the input the handler left; its lines are printed, not held.
    : >"$RELEASE_DIR/stale-input-ours.want"
    for fill in 00 ff; do
      echo "fill $fill: png_read_info error \"iCCP: profile 'k': 0h: invalid signature\", png_read_end raised \"IDAT: incorrect data check\"" >>"$RELEASE_DIR/stale-input-ours.want"
    done
    echo 'exit status 0' >>"$RELEASE_DIR/stale-input-ours.want"
    run_to "$RELEASE_DIR/stale-input-ours.out" "$stale_ours"
    run_to "$RELEASE_DIR/stale-input-ref.out" "$stale_ref"
    if cmp -s "$RELEASE_DIR/stale-input-ours.want" "$RELEASE_DIR/stale-input-ours.out"; then
      pass "png_read_end after a jump out of an iCCP chunk, ours: as ABI-021 says"
    else
      fail "png_read_end after a jump out of an iCCP chunk, ours, differs from ABI-021 (diff $RELEASE_DIR/stale-input-ours.want $RELEASE_DIR/stale-input-ours.out):"
      diff "$RELEASE_DIR/stale-input-ours.want" "$RELEASE_DIR/stale-input-ours.out" | head -20 | sed 's/^/  /'
    fi
    sed 's/^/  Wolfi: /' "$RELEASE_DIR/stale-input-ref.out"
  fi
fi

# ------------------------------------------------- error during creation
echo "=== Error during creation ==="
if [ ! -f "$sys_lib" ]; then
  skip creation-error "$sys_lib not installed (libpng)"
else
  create_ours="$RELEASE_DIR/create-ours"
  fresh_program "$create_ours"
  create_ref="$RELEASE_DIR/create-ref"
  if ! cc -o "$create_ours" "$REPO_ROOT/tests/abi/create.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$create_ref" "$REPO_ROOT/tests/abi/create.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/create.c does not compile and link"
  else
    # Both libraries catch the error and the creator returns NULL.
    printf '%s\n' 'creator returned NULL' 'exit status 0' >"$RELEASE_DIR/create-ref.want"
    printf '%s\n' 'creator returned NULL' 'exit status 0' >"$RELEASE_DIR/create-ours.want"
    run_to "$RELEASE_DIR/create-ours.out" "$create_ours"
    run_to "$RELEASE_DIR/create-ref.out" "$create_ref"
    for who in ref ours; do
      if cmp -s "$RELEASE_DIR/create-$who.want" "$RELEASE_DIR/create-$who.out"; then
        pass "error during creation, $who: the creator returns NULL"
      else
        fail "error during creation, $who: the creator does not return NULL (diff $RELEASE_DIR/create-$who.want $RELEASE_DIR/create-$who.out):"
        diff "$RELEASE_DIR/create-$who.want" "$RELEASE_DIR/create-$who.out" | head -20 | sed 's/^/  /'
      fi
    done
  fi
fi

# ------------------------------------------------------------ memory hooks
echo "=== Memory hooks ==="
if [ ! -f "$sys_lib" ]; then
  skip memory-hooks "$sys_lib not installed (libpng)"
else
  hooks_ours="$RELEASE_DIR/hooks-ours"
  fresh_program "$hooks_ours"
  hooks_ref="$RELEASE_DIR/hooks-ref"
  if ! cc -o "$hooks_ours" "$REPO_ROOT/tests/abi/hooks.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$hooks_ref" "$REPO_ROOT/tests/abi/hooks.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/hooks.c does not compile and link"
  else
    run_to "$RELEASE_DIR/hooks-ours.out" "$hooks_ours"
    run_to "$RELEASE_DIR/hooks-ref.out" "$hooks_ref"
    # Both libraries serve the hooks, so they print the same. The reference's
    # output must also say what a working library says, so that two wrong
    # outputs cannot agree.
    if cmp -s "$RELEASE_DIR/hooks-ref.out" "$RELEASE_DIR/hooks-ours.out"; then
      pass "memory hooks: cg-libpng prints what Wolfi's libpng prints"
    else
      fail "memory hooks differ from Wolfi's libpng (diff $RELEASE_DIR/hooks-ref.out $RELEASE_DIR/hooks-ours.out):"
      diff "$RELEASE_DIR/hooks-ref.out" "$RELEASE_DIR/hooks-ours.out" | head -20 | sed 's/^/  /'
    fi
    for who in ref ours; do
      out="$RELEASE_DIR/hooks-$who.out"
      if grep -q '^png_set_mem_fn with functions: accepted$' "$out" &&
         grep -q '^read creator with hooks: struct, no warning, hook malloc called: yes$' "$out" &&
         grep -q '^write creator with only free_fn: struct, no warning, hook malloc called: no$' "$out" &&
         grep -q '^round trip: rows match, 2 text chunks' "$out" &&
         grep -q '^round trip: hooks used: yes, live blocks after the read: 0, bad frees: 0$' "$out" &&
         grep -q '^round trip: wrote [0-9]* bytes, hooks used: yes, live blocks after the write: 0$' "$out" &&
         grep -q "^destroy with free call 1 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy with free call 2 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy with free call 3 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy with free call 5 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy of a writer with free call 1 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy of a writer with free call 2 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy of a writer with free call 3 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy of a writer with free call 5 raising: the error reached the application's handler: free hook gives up$" "$out" &&
         grep -q "^destroy with the large jump buffer's free raising: the destroy returned, the error was raised$" "$out" &&
         [ "$(grep -c "^re-entrant compressed chunk at call [0-9]*: re-entered, [0-9]* bytes, live blocks after the destroy: 0, bad frees: 0$" "$out")" -eq 3 ]; then
        pass "memory hooks, $who: served, and every block came back"
      else
        fail "memory hooks, $who: not served, or a block was left ($out):"
        sed 's/^/  /' "$out" | head -20
      fi
    done
  fi
fi

# ---------------------------------------------------------- API comparison
echo "=== API comparison ==="
if [ ! -f "$sys_lib" ]; then
  skip api-comparison "$sys_lib not installed (libpng)"
else
  api_ours="$RELEASE_DIR/api-ours"
  fresh_program "$api_ours"
  api_ref="$RELEASE_DIR/api-ref"
  if ! cc -o "$api_ours" "$REPO_ROOT/tests/abi/api.c" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! cc -o "$api_ref" "$REPO_ROOT/tests/abi/api.c" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/api.c does not compile and link"
  else
    run_to "$RELEASE_DIR/api-ref.out" "$api_ref"
    run_to "$RELEASE_DIR/api-ours.out" "$api_ours"
    lines=$(grep -c . "$RELEASE_DIR/api-ref.out" || true)
    if [ "${lines:-0}" -lt 100 ]; then
      fail "the reference printed only ${lines:-0} lines: the comparison proves nothing"
    elif cmp -s "$RELEASE_DIR/api-ref.out" "$RELEASE_DIR/api-ours.out"; then
      pass "$lines lines of API results as Wolfi's libpng prints them"
    else
      fail "the API results differ from Wolfi's libpng (diff $RELEASE_DIR/api-ref.out $RELEASE_DIR/api-ours.out):"
      diff "$RELEASE_DIR/api-ref.out" "$RELEASE_DIR/api-ours.out" | head -30 | sed 's/^/  /'
    fi
    # A section whose valid fixture did not read to the end says so; matching
    # failures in both libraries would otherwise pass.
    if grep -q '^BROKEN-FIXTURE ' "$RELEASE_DIR/api-ref.out"; then
      fail "a fixture failed against Wolfi's libpng: $(grep '^BROKEN-FIXTURE ' "$RELEASE_DIR/api-ref.out" | head -3 | tr '\n' ';')"
    fi
    # A section that could not check its claim says so (CONTRIBUTING, Tests).
    grep '^SKIP ' "$RELEASE_DIR/api-ours.out" | while read -r _ name reason; do
      skip "$name" "$reason"
    done
    # The development environment installs glibc-locale-de, so the sCAL
    # locale section is the regression test of C's atof there.
    if grep -q '^SKIP scal-locale' "$RELEASE_DIR/api-ours.out"; then
      fail "the sCAL locale section skipped: .chainguard/ci/env/dev.yaml installs glibc-locale-de"
    fi
  fi
fi

# ------------------------------------------------- exceptions from callbacks
echo "=== Exceptions from callbacks ==="
if [ ! -f "$sys_lib" ]; then
  skip exception-comparison "$sys_lib not installed (libpng)"
else
  cxx=${CXX:-c++}
  throw_ours="$RELEASE_DIR/throw-ours"
  fresh_program "$throw_ours"
  throw_ref="$RELEASE_DIR/throw-ref"
  if ! "$cxx" -o "$throw_ours" "$REPO_ROOT/tests/abi/throw.cpp" \
      -I "$REPO_ROOT/include/" \
      -L "$RELEASE_DIR" "$origin_rpath" \
      -Wl,--no-as-needed -l:"$SONAME" ||
    ! "$cxx" -o "$throw_ref" "$REPO_ROOT/tests/abi/throw.cpp" \
      -I "$REPO_ROOT/include/" "$sys_lib"; then
    fail "tests/abi/throw.cpp does not compile and link"
  else
    run_to "$RELEASE_DIR/throw-ref.out" "$throw_ref"
    run_to "$RELEASE_DIR/throw-ours.out" "$throw_ours"
    caught=$(grep -c '^  caught' "$RELEASE_DIR/throw-ref.out" || true)
    # Per case (an unindented line ending in ":", throw.cpp's main): with
    # Wolfi's libpng each is caught. With ours an exception ends in
    # std::terminate at csrc/call_out.c, before any Rust frame, and the child
    # dies of SIGABRT; a cancellation cancels the thread as with Wolfi's, but
    # the destructors of the thread's frames above the library do not run
    # (ABI-018).
    verdicts=$(awk '
      FNR == 1 { file++ }
      /^[^ ].*:$/ { name = $0; if (file == 1) order[++n] = name; next }
      name == "" { next }
      file == 1 { ref[name] = ref[name] $0 "|" }
      file == 2 { ours[name] = ours[name] $0 "|" }
      END {
        for (k = 1; k <= n; k++) {
          c = order[k]; r = ref[c]; o = ours[c]
          if (c ~ /thread cancelled/) {
            want = r; gsub(/  a destructor in the cancelled thread.s frame ran\|/, "", want)
            if (r == want) print "FAIL " c ": the reference ran no destructor, so the difference proves nothing"
            else if (o == want) print "ok " c
            else print "FAIL " c ": ours printed " o
          } else if (o ~ /terminate called after throwing/ && o ~ /killed by signal 6\|/ && o !~ /caught/) {
            print "ok " c
          } else {
            print "FAIL " c ": ours printed " o
          }
        }
      }' "$RELEASE_DIR/throw-ref.out" "$RELEASE_DIR/throw-ours.out")
    cases=$(printf '%s\n' "$verdicts" | grep -c . || true)
    bad=$(printf '%s\n' "$verdicts" | grep '^FAIL' || true)
    if [ "${caught:-0}" -lt 25 ]; then
      fail "the reference caught only ${caught:-0} of 25 cases: the comparison proves nothing"
    elif [ "$cases" -ne "$caught" ]; then
      fail "the reference ran $cases cases and caught $caught (see $RELEASE_DIR/throw-ref.out)"
    elif [ -n "$bad" ]; then
      fail "a case of tests/abi/throw.cpp is not as ABI-018 says:"
      printf '%s\n' "$bad" | sed 's/^/  /'
    else
      pass "$caught cases reach the application's catch with Wolfi's libpng; with ours each exception aborts at csrc/call_out.c and each cancellation cancels the thread without its destructors (ABI-018)"
    fi
  fi
fi

finish
