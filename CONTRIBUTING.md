# Contributing to cg-libpng

Read `README.md`, then `docs/design.md`.

## Support scope

cg-libpng targets Wolfi and Chainguard OS on x86_64 and aarch64 (glibc).
libpng 1.6.59.

## Development environment

The targets run natively on Linux, with the Rust toolchain below, a C
compiler, and the tools each script names.

```sh
make build        # release staticlib + link shared library
make test         # cargo test --workspace + C ABI checks
make lint         # fmt, clippy -D warnings, rustdoc, zone, guard and core
                  # allocation checks, shellcheck
make smoke        # quick C ABI check only
make conformance  # upstream conformance test suite
make challoc      # abi and conformance with challoc preloaded (CHALLOC_LIB)
```

Toolchain: the Wolfi stream `rust-1.99` (`RUST_VER` in `ci/lib.sh`)
is used in every check file but the msrv check, and in the development
environment; bump them together. It is the Verus stream: the Wolfi
`rust-1.NN` that the pinned verus and kani depend on, which the
development environment installs beside it (Wolfi's streams conflict),
so the toolchain moves with Verus, through the deps agent's `toolchain`
entry. `rust-version` in `Cargo.toml` is the
floor the msrv check builds with (its `rust-1.NN` package in the test
checks' definition). It starts at the template's release (1.98,
one older than the template's Verus stream) or the port's own, never
newer than `rust-1.99`, and does not move with the stream: it and the
msrv check's toolchain move
together, only through the deps agent's `msrv` entry, never higher than
`rust-1.99`.

## Hard rules

- **ABI.** cg-libpng matches libpng 1.6.59: the header constants,
  exported names, sonames, error codes and texts, and the public struct
  layouts. Any deliberate difference gets an entry in the same PR,
  a file of its own, `docs/abi/ABI-<nnn>.md`, in the format and with the
  ID rule of `docs/abi/README.md`.
- **Exports.** Every exported function is a `pub extern "C"` function
  with `#[unsafe(no_mangle)]`. CI fails if the export set doesn't match
  `ci/expected-exports.txt` (`ci/abi.sh`, in the test check).
- **Headers.** Upstream's, unchanged: `include/` holds the files Wolfi's
  libpng-dev ships, with the same contents. `ci/header-check.sh` must
  pass, and its check blocks a merge from the first header on (see "Checks
  that start advisory" below).
- **zlib.** `libz.so.1`, linked dynamically through the fence. No zlib
  crate and no static copy (design 5.4).
- **Stable Rust only.**
- **Generated files** are regenerated with their generator, never edited
  by hand.

## Security rules

- **S1: Zones.** `unsafe` exists only in `cg-libpng-capi` (Zone F).
  Every other crate root says `#![forbid(unsafe_code)]`, or, in a crate
  Verus verifies, the pair
  `#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]` and
  `#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]`, both lines.
  `ci/lint-unsafe.sh` enforces this. Inside `cg-libpng-capi`, each file's
  production `unsafe` blocks are budgeted in `ci/unsafe-budget.txt`
  (`ci/unsafe-budget.sh`): a count that falls is lowered in the same PR,
  and a count that rises carries a `# reason` of its own on its line.
- **S2: SAFETY comments.** Each `unsafe` block has a `SAFETY:` comment
  naming the invariant it relies on. Keep one unsafe operation per
  block. A block added to the fence also raises its file's line in the
  unsafe budget (S1).
- **S3: No unwinding into C.** Every `extern "C"` body runs under
  `guard()` / `catch_unwind`. An error comes back from the core as a
  `Result`; the entry point returns an error code, or, where libpng's
  contract says the function does not return (`png_error`), raises the
  application's `longjmp` after the core has returned (design 5.3).
  The simplified API's internal struct raises the same way, to the
  `setjmp` of `csrc/safe_execute.c`, so the Rust frames between a raise
  and that `setjmp` hold nothing with a destructor (design 5.3). The fence calls application code (a callback, or stdio that may run one), and the C library calls that are cancellation points, only from `csrc/call_out.c`, whose frames have no unwind tables, so no C++ exception or cancellation reaches a Rust frame (design 5.2, ABI-018, `ci/lint-guard.sh`). `ci/lint-ffi-guard.sh` checks that each body is one `guard()` call, but for the bodies its lists name, which raise after their guard returns.
- **S4: No unbounded recursion.** Use explicit stacks and written
  limits. No recursion on input-controlled depth, no infinite loops
  without budget.
- **S5: Checked arithmetic.** Size arithmetic uses `checked_*` or
  `try_from`. Release builds keep `overflow-checks = true`.
- **S6: New unsafe dependencies.** Any new dependency with `unsafe`
  inside needs a reason in the PR.
- **S7: Nothing to skip.** No Rust frame with a pending destructor is on
  the stack when the fence calls an application callback or raises an
  error. The core never calls a callback (design 4.3).

## Code style

- Run `cargo fmt` before committing. Clippy runs with `-D warnings` and
  the workspace lints in `Cargo.toml`.
- Comments describe the code as it is. History goes in commit messages.
  Cite design sections ("design 3.2") rather than repeating them.

## Tests

- Every behaviour change comes with a test.
- **Security-relevant behaviour gets negative tests.** Examples: NULL
  arguments, truncated buffers, bad magic, invalid input, limits that
  must trip, overflowing sizes, unknown option bits. Show that the bad
  input is refused with the right code and that nothing was written.
- A test that cannot check its claim prints a `SKIP <name> <reason>`
  line. It never passes silently.
- C ABI behaviour is tested from C as well (`tests/abi/`, run by CI).
- **Fuzz crashes become regression files and issues.** Land the
  regression file with the fix, not before.
- **Conformance deviations only shrink.** A new failure is a regression
  to fix.
  `ci/conformance.sh` compares `tests/upstream/deviations.txt` with the base
  revision's and fails on an added test, unless its reason cites an `ABI-nnn`
  entry that the same PR adds.
- **No check is weakened to get to green.** Do not make a check advisory,
  lower a lint level, or delete, ignore or skip a test so that a change
  passes. A deliberate difference is recorded as an `ABI-nnn` entry in
  `docs/abi/` instead.
- **Proofs come with the code.** New executable code in a shipped crate
  is written inside `verus!` and verifies. The `verus` check fails when a
  proof fails, when the shipped crates' verified shares of functions and
  lines fall below their recorded floor, or when a proof uses more than
  its recorded share of its resource limit. A floor raise leaves room below
  main's share for 25 unverified functions and 250 unverified lines, so a
  change made mostly of C-boundary glue may lower main's share by up to
  the room without proofs of other code. The room never takes a figure
  below the recorded floor.
- **Scheduled checks are read the day they go red.** `fuzz-nightly` and
  `conformance-latest` (advisory by design) run on main with no pull
  request. A red one gets an issue that day; it is not left for the next
  run to clear.

## Checks that start advisory

The conformance, fuzz-replay, header-check, consumers and install-check
checks may carry `advisory: true` in their definitions only while the port
has nothing for them to check: once a check has content (a conformance
runner or deviation entry, a fuzz target or regression input, a header, a
consumer, an export), it blocks. cg-libpng has content for all five, so all
five block. No other check may be advisory, but the scheduled
`conformance-latest`, which is advisory by design.

## Code review

- Every PR gets a pass from the CI's code reviewer: the `cg-libpng`
  reviewer, with focus areas of its own.
- Draft PRs get no review until marked ready.
- Some paths need a maintainer's approval; the reviewer's does not count for
  them (a code owners list holds them):
  - the reviewer's own definitions and the code owners list;
  - the threat model: `SECURITY.md`;
  - the files that define the gates: the check definitions, `ci/` (the
    scripts and `ci/expected-exports.txt`), `Cargo.toml`, `clippy.toml`,
    `scripts/symbols.map`, the ABI ledger `docs/abi/`;
  - the lockfile `Cargo.lock`, the FFI crate's manifest
    `crates/cg-libpng-capi/Cargo.toml` (its features and dependencies) and
    its `src/` (Zone F, the unsafe zone);
  - the public export's lockfile, which sets what it publishes;
  - the rest of the repository's GitHub configuration.

## Sending a change

- One logical change per PR: an issue, a branch, `Fixes #n` in the PR
  body, and a merge on green CI.
- By contributing you agree that your contribution is licensed under the
  project's license.
