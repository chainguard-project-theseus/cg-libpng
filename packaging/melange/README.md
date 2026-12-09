# Melange Packaging

Draft Wolfi package for cg-libpng, built from the tree it sits in. The
shipping path is the `memory-safe/` directory of the Chainguard package
repository, as for zlib-rs: opt-in first, then the catalog default once the
gates pass.

## Subpackages

Wolfi's libpng recipe splits into `libpng16-16` (the shared library),
`libpng-dev`, `libpng-utils`, `libpng-doc` and `libpng-static`, and a
`libpng` package that depends on `libpng16-16`. cg-libpng replaces the first
two:

| Subpackage | Contents | Replaces |
|-----------|----------|----------|
| cg-libpng | `usr/lib/libpng16.so.16.59.0`, link `libpng16.so.16` | `libpng16-16` |
| cg-libpng-dev | `usr/include/libpng16/` (`png.h`, `pngconf.h`, `pnglibconf.h`, and the `LICENSE` text) and the links `usr/include/*.h`, `usr/lib/libpng16.so`, `usr/lib/libpng.so`, `usr/lib/pkgconfig/libpng16.pc` and `libpng.pc`, `usr/bin/libpng16-config` and `libpng-config` | `libpng-dev` |

Not replaced: `libpng`, `libpng-utils`, `libpng-doc` and `libpng-static`
(`libpng.a`, which cg-libpng does not provide through M3: `docs/design.md`).

The library package provides `so:libpng16.so.16=16` and `libpng16-16=1.6.59`.
The development package provides `libpng-dev=1.6.59`, and `pc:libpng`,
`pc:libpng16=1.6.59` and `cmd:libpng16-config=1.6.59`, which melange's
automatic provides gave Wolfi's `libpng-dev` and `no-provides` takes away.
Both have `provider-priority` 200 and `replaces`.

## Build process

The package is built by `scripts/install.sh`, which runs `scripts/build.sh`
(the `cg-libpng-capi` release staticlib, then `scripts/link-shared.sh`) and
installs the library, its links, the headers, and `libpng16.pc` and
`libpng16-config` with their links into DESTDIR. The recipe adds the
libpng-2.0 licence text from `png.h` beside the headers.

## Running

The draft is built, tested and checked by the on-request `melange` CI
check, which runs `ci/melange.sh` on x86_64 and aarch64 with packages of
its own. To run it elsewhere, run `sh ci/melange.sh` as root in a VM or a
privileged container with melange, bubblewrap, git, GNU tar, curl and
readelf installed, and apk repositories that melange can read without
credentials. There is no `make` target for it.

`ci/melange.sh` builds the draft, `cg-libpng.yaml`, from a copy of this tree
with melange's bubblewrap runner, runs its test pipelines (the exports of
`ci/expected-exports.txt`, the SONAME and version node, a program built
against `cg-libpng-dev` with `libpng16.pc`'s flags, and Wolfi's `pkgconf`
test), and checks the two APKs: `provides`, `replaces`,
`provider_priority`, dependencies, the SONAME, and the file set against
Wolfi's `libpng16-16` and `libpng-dev`. The outputs stay under
`target/melange/`. `ci/melange-test.sh` holds the script's helpers to
fixtures (the `melange-tests` lint check).

## From draft to real package

The package repository's recipe starts as a copy of `cg-libpng.yaml`.
Steps 2 to 6 are what only the recipe there can do; the draft's header has
their detail, in the same order:

1. **Gate**: All CI checks pass, consumer tests pass, install-check and the
   `melange` check pass.
2. **Source**: Replace the local tree with `git-checkout` of this
   repository at the release tag (the commented block in the draft).
3. **Names**: `cg-libpng` and `cg-libpng-dev` here; the package repository
   sets the final Wolfi names.
4. **Provides**: The draft follows zlib-rs's conventions in the package
   repository (`no-provides`, explicit `so:libpng16.so.16=16`,
   `provider-priority`, `replaces`), with the package at cg-libpng's own
   version.
5. **Pipelines**: Use Wolfi's standard build conventions and auto-update,
   with the supply-chain items of the draft's header.
6. **Tests**: Add the package repository's `memsafe-lib-check`.
7. **Submit**: Open a PR to the package repository's `memory-safe/`
   directory.

## Open questions

- Version scheme: the draft's `package.version` is cg-libpng's own
  (0.1.1), and the packages provide the names they replace at libpng's
  1.6.59. Wolfi's `libpng` depends on
  `libpng16-16=1.6.59-rN`, which a provide at `1.6.59` does not satisfy, so
  installing `libpng` by name brings Wolfi's library.
- Provides or replaces: both, as above.
- Priority: 200, so that these packages win the choice of provider.
- Coexistence: both libraries install `libpng16.so.16`, so one replaces the
  other; no side-by-side.
