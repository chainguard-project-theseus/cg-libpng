# Melange Packaging

Wolfi package recipe for cg-libpng, built from the tree it sits in.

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
(`libpng.a`, which cg-libpng does not provide: `docs/design.md`).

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

## Version scheme and provides

- Version scheme: the draft's `package.version` is cg-libpng's own,
  and the packages provide the names they replace at libpng's
  1.6.59. Wolfi's `libpng` depends on
  `libpng16-16=1.6.59-rN`, which a provide at `1.6.59` does not satisfy, so
  installing `libpng` by name brings Wolfi's library.
- Provides and replaces: both, as above.
- Priority: 200, so that these packages win the choice of provider.
- Coexistence: both libraries install `libpng16.so.16`, so one replaces the
  other; no side-by-side.
