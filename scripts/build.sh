#!/bin/sh
# scripts/build.sh: build the cg-libpng-capi release staticlib, then link
# target/release/libpng16.so.16.59.0 from it (scripts/link-shared.sh). The one
# build recipe: the Makefile, the checks and the ci/ scripts all run this.
# CARGO names the cargo to run (default cargo).
#
# The staticlib is built with `cargo rustc --crate-type staticlib`, not
# listed in the crate's manifest beside the rlib that its tests and the fuzz
# targets use: cargo runs LTO for a target only when every one of its crate
# types supports it, and an rlib does not, so a staticlib built together
# with one gets no LTO. Built on its own, the archive gets the release
# profile's lto = "fat".
set -eu

. "$(dirname "$0")/../ci/lib.sh"

echo "=== Building cg-libpng ==="
# shellcheck disable=SC2086 # CARGO may be several words (cargo +1.85)
(cd "$REPO_ROOT" && ${CARGO:-cargo} rustc --locked --release -p "$FFI_CRATE" --lib --crate-type staticlib)
sh "$REPO_ROOT/scripts/link-shared.sh"
