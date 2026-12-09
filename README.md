# cg-libpng

cg-libpng is a memory-safe Rust reimplementation of libpng
1.6.59, providing a drop-in C ABI replacement (libpng16.so.16).

## Reading Order

1. This file (project context)
2. `docs/design.md` (architecture, numbered sections cited by code)
3. `CONTRIBUTING.md` (rules every change follows)
4. `SECURITY.md` (threat model and trust boundaries)

## Build & Test

```sh
make build          # release staticlib + link shared library (scripts/build.sh)
make test           # cargo test --workspace + C ABI checks
make lint           # fmt, clippy, rustdoc, zone check, guard check, core allocation check, the handoff, bootstrap and graduation checks where the files they read are present, shellcheck
make smoke          # quick C ABI verification
make conformance    # upstream conformance test suite
make challoc        # abi and conformance with challoc preloaded (CHALLOC_LIB)
make consumers      # downstream consumer tests
make fuzz           # fuzzing targets
make install        # install under DESTDIR + PREFIX
make doc            # cargo doc with -D warnings
make kani           # Kani harnesses
```

## Architecture

- Cargo workspace with two crates (design 4.2)
- **Zone S** (safe Rust): all crates except `cg-libpng-capi` forbid
  `unsafe`
- **Zone F** (fence): `cg-libpng-capi` builds a staticlib, and
  `scripts/link-shared.sh` links libpng16.so.16 from it with upstream's
  SONAME, exporting the C API only (`scripts/symbols.map`)
- Release profile: `overflow-checks = true`, `panic = "unwind"`

### Layout

| Path | What it holds |
|---|---|
| `crates/cg-libpng-core` | Zone S: the pure logic: chunk framing, the IHDR checks, the `png_info` model, row filters and interlacing, the read transforms, and the write side's filters, chunks and zlib choices |
| `crates/cg-libpng-capi` | Zone F: the C API, every export of `ci/expected-exports.txt` |
| `fuzz/` | libFuzzer targets, a workspace of its own |
| `include/` | upstream's headers, unchanged (`ci/header-check.sh`) |
| `pkgconfig/` | libpng's `libpng.pc.in` and `libpng-config.in`, unchanged, vendored by `scripts/vendor-upstream.sh`; `scripts/install.sh` fills them in as `libpng16.pc` and `libpng16-config` |
| `tests/upstream/src/` | libpng's test programs, scripts and inputs, vendored by `scripts/vendor-upstream.sh` |

## Key Files

| File | Purpose |
|---|---|
| `CONTRIBUTING.md` | Hard rules, security rules S1-Sn, code review |
| `SECURITY.md` | Threat model and trust boundaries |
| `docs/design.md` | Architecture; code cites "design N.M" |
| `docs/abi/` | Every deliberate ABI difference, one file per entry (ABI-nnn) |
| `bench/consumers/` | Consumer workloads on their critical paths, and the consumer benchmark scorecard (`scorecard.sh`) |
| `tests/upstream/deviations.txt` | Conformance deviations (can only shrink) |
| `ci/lint-unsafe.sh` | Zone enforcement check |
| `ci/lint-ffi-guard.sh` | Every `extern "C"` body is one `guard()` call, but for the listed ones that raise after it |
| `ci/unsafe-budget.sh`, `ci/unsafe-budget.txt`, `ci/unsafe-budget-test.sh` | The unsafe blocks per file of the FFI crate, held to a per-file budget |
| `ci/expected-exports.txt` | Exported symbols, checked by `ci/abi.sh` |
| `scripts/build.sh` | The build: the `cg-libpng-capi` release staticlib, then `scripts/link-shared.sh` |
| `scripts/link-shared.sh` | Links libpng16.so.16 from the `cg-libpng-capi` staticlib |
| `scripts/symbols.map` | Version script: the exported prefixes and upstream's version nodes |
| `ci/conformance.sh` | Upstream conformance runner |
| `ci/conformance-latest.sh` | The conformance tests against the newest libpng Wolfi ships (the scheduled `conformance-latest`) |
| `ci/sanitize.sh` | The C ABI smoke test, `tests/abi/api.c` and `tests/abi/callback_types.c` under ASan and UBSan (the sanitize check) |
| `ci/challoc.sh` | `ci/abi.sh` and `ci/conformance.sh` with challoc preloaded, and a check that it took effect |
| `ci/challoc-check.sh` | The optional challoc checks (on the `ci/run:challoc` label, and weekly): installs the newest challoc, then `ci/challoc.sh` |

## Conventions

- One issue, one branch, one PR — `Fixes #<n>` in the body
- Cite design sections in comments: `// design 3.2`
- Every `unsafe` block has a `SAFETY:` comment
- No `.unwrap()` in library code — use `?` with proper error types
- No `static mut` — use `AtomicT`, `Mutex<T>`, `OnceLock<T>`
