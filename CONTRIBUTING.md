# Contributing to cg-libpng

cg-libpng does not accept pull requests from external contributors (see the README). These are the rules a change follows. Read `README.md`, then `docs/design.md` (architecture, numbered sections cited by code), this file and `SECURITY.md` (threat model and trust boundaries).

## Support scope

cg-libpng targets Wolfi and Chainguard OS on x86_64 and aarch64 (glibc).
libpng 1.6.59.

## Architecture

- Cargo workspace with two crates (design 4.2).
- **Zone S** (safe Rust: `#![forbid(unsafe_code)]`, or, in a crate Verus verifies, the pair of S1 below): all crates except `cg-libpng-capi` forbid `unsafe`.
- **Zone F** (fence): `cg-libpng-capi` builds a staticlib, and `scripts/link-shared.sh` links libpng16.so.16 from it with upstream's SONAME, exporting the C API only (`scripts/symbols.map`).
- Release profile: `overflow-checks = true`, `panic = "unwind"`.

| Path | What it holds |
|---|---|
| `crates/cg-libpng-core` | Zone S: the pure logic: chunk framing, the IHDR checks, the `png_info` model, row filters and interlacing, the read transforms, and the write side's filters, chunks and zlib choices |
| `crates/cg-libpng-capi` | Zone F: the C API, every export of `ci/expected-exports.txt` |
| `fuzz/` | libFuzzer targets, a workspace of its own |
| `include/` | upstream's headers, unchanged |
| `docs/abi/` | Every deliberate ABI difference, one file per entry (ABI-nnn) |
| `tests/upstream/` | libpng's test programs, scripts and inputs, vendored by `scripts/vendor-upstream.sh` |

## Development environment

The targets run natively on Linux, with the Rust toolchain below, a C compiler, and the tools each script names.

```sh
make build        # release staticlib + link shared library
make test         # cargo test --workspace + C ABI checks
make lint         # the lint checks; `make help` lists what it runs
make smoke        # quick C ABI check only
make conformance  # upstream conformance test suite
make consumers    # downstream consumer tests
make fuzz         # fuzzing targets
make install      # install under DESTDIR + PREFIX
make doc          # cargo doc with -D warnings
```

Toolchain: the Wolfi `rust-1.NN` stream that `RUST_VER` in `ci/lib.sh` names. `rust-version` in `Cargo.toml` is the minimum supported Rust version; it does not move with the stream.

## Hard rules

- **ABI.** cg-libpng matches libpng 1.6.59: the header constants, exported names, sonames, error codes and texts, and the public struct layouts. Any deliberate difference gets an entry in the same PR, a file of its own, `docs/abi/ABI-<nnn>.md`, in the format and with the ID rule of `docs/abi/README.md`.
- **Exports.** Every exported function is a `pub extern "C"` function with `#[unsafe(no_mangle)]`. CI fails if the export set doesn't match `ci/expected-exports.txt`.
- **Headers.** Upstream's, unchanged: `include/` holds the files Wolfi's libpng-dev ships, with the same contents.
- **zlib.** `libz.so.1`, linked dynamically through the fence. No zlib crate and no static copy (design 5.4).
- **Stable Rust only.**
- **No `.unwrap()` in library code.** Use `?` with proper error types.
- **No `static mut`.** Use `AtomicT`, `Mutex<T>` or `OnceLock<T>`.
- **Generated files** are regenerated with their generator, never edited by hand.

## Security rules

- **S1: Zones.** `unsafe` exists only in `cg-libpng-capi` (Zone F). Every other crate root says `#![forbid(unsafe_code)]`, or, in a crate Verus verifies, the pair `#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]` and `#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]`, both lines. `ci/lint-unsafe.sh` enforces this.
- **S2: SAFETY comments.** Each `unsafe` block has a `SAFETY:` comment naming the invariant it relies on. Keep one unsafe operation per block.
- **S3: No unwinding into C.** Every `extern "C"` body runs under `guard()` / `catch_unwind`. An error comes back from the core as a `Result`; the entry point returns an error code, or, where libpng's contract says the function does not return (`png_error`), raises the application's `longjmp` after the core has returned (design 5.3). The simplified API's internal struct raises the same way, to the `setjmp` of `csrc/safe_execute.c`, so the Rust frames between a raise and that `setjmp` hold nothing with a destructor (design 5.3). The fence calls application code (a callback, or stdio that may run one), and the C library calls that are cancellation points, only from `csrc/call_out.c`, whose frames have no unwind tables, so no C++ exception or cancellation reaches a Rust frame (design 5.2, ABI-018, `ci/lint-guard.sh`).
- **S4: No unbounded recursion.** Use explicit stacks and written limits. No recursion on input-controlled depth, no infinite loops without budget.
- **S5: Checked arithmetic.** Size arithmetic uses `checked_*` or `try_from`. Release builds keep `overflow-checks = true`.
- **S6: New unsafe dependencies.** Any new dependency with `unsafe` inside needs a reason in the PR.
- **S7: Nothing to skip.** No Rust frame with a pending destructor is on the stack when the fence calls an application callback or raises an error. The core never calls a callback (design 4.3).

## Code style

- Run `cargo fmt` before committing. Clippy runs with `-D warnings` and the workspace lints in `Cargo.toml`.
- Comments describe the code as it is. History goes in commit messages. Cite design sections ("design 3.2") rather than repeating them.

## Tests

- Every behaviour change comes with a test.
- **Security-relevant behaviour gets negative tests.** Examples: NULL arguments, truncated buffers, bad magic, invalid input, limits that must trip, overflowing sizes, unknown option bits. Show that the bad input is refused with the right code and that nothing was written.
- A test that cannot check its claim prints a `SKIP <name> <reason>` line. It never passes silently.
- C ABI behaviour is tested from C as well (`tests/abi/`).
- **Fuzz crashes become regression files.** Land the regression file with the fix, not before.
- **Conformance deviations only shrink.** A new failure of libpng's own tests is a regression to fix.
- **No check is weakened to get to green.** Do not lower a lint level, or delete, ignore or skip a test so that a change passes. A deliberate difference is recorded as an `ABI-nnn` entry in `docs/abi/` instead.

## Code review

Every change is reviewed before it merges. Some paths, among them the ABI ledger, `docs/abi/`, and `SECURITY.md`, need a maintainer's approval.

## Sending a change

- One logical change per PR, merged on green CI.
- By contributing you agree that your contribution is licensed under the project's license.
