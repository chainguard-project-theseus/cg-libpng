#!/bin/sh
# scripts/link-shared.sh: link target/release/libpng16.so.16.59.0 from the
# cg-libpng-capi staticlib, with upstream's SONAME (libpng16.so.16), and the
# libpng16.so.16, development and compatibility links upstream's packages
# ship (LINK_NAMES, ci/lib.sh). scripts/build.sh runs it after building the
# staticlib.
#
# scripts/symbols.map is the version script: it exports the C API, under
# upstream's version nodes if it has any, and hides the rest of the
# staticlib. A cdylib cannot carry a named node: rustc passes ld an
# anonymous version script of its own, and ld refuses to combine the two.
set -eu

. "$(dirname "$0")/../ci/lib.sh"

archive="$RELEASE_DIR/$FFI_ARCHIVE"
if [ ! -f "$archive" ]; then
  fail "$archive not found: run sh scripts/build.sh"
  exit 1
fi

map="$REPO_ROOT/scripts/symbols.map"
if [ ! -f "$map" ]; then
  fail "$map not found: the version script that limits the exports"
  exit 1
fi

# The libraries the Rust standard library needs when linked from a staticlib;
# zlib (docs/design.md 5.4) is the one system library cg-libpng adds. --no-undefined makes a missing
# one a link error rather than a dlopen failure, and --as-needed drops the
# ones nothing references (on glibc 2.34 and later libpthread, libdl, libutil
# and librt define nothing but a version placeholder).
#
# --whole-archive pulls in every member, so --gc-sections then drops each
# function no export reaches: the rest of the standard library, and the
# executable stubs of vstd (verus/README.md), which the proved crates link.
# The version script, not the archive, decides what is kept as a root.
#
# -static-libgcc links the unwinder the standard library's panics use from
# libgcc_eh.a, hidden by the version script, instead of NEEDing
# libgcc_s.so.1, which Wolfi's libpng16.so.16 does not load. On aarch64,
# libgcc_s.so.1's __init_cpu_features constructor leaves errno at ENOENT,
# so loading it would change errno before the program's main (#118).
#
# The version script's path holds the checkout's, so it reaches the linker
# as -Xlinker's one argument: the compiler splits a -Wl option at each
# comma, and a comma in that path would end the option there. The -Wl
# options carry the SONAME or a fixed word, and no path (#928).
cc -shared -o "$RELEASE_DIR/$SONAME_FULL" \
  -Wl,-soname,"$SONAME" -Xlinker "--version-script=$map" -Wl,--no-undefined \
  -Wl,--gc-sections -static-libgcc \
  -Wl,--whole-archive "$archive" -Wl,--no-whole-archive \
  -Wl,--as-needed -lz -lutil -lrt -lpthread -lm -ldl
for name in $LINK_NAMES; do
  ln -sf "$SONAME_FULL" "$RELEASE_DIR/$name"
done
pass "linked $RELEASE_DIR/$SONAME_FULL"
