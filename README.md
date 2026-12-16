# cg-libpng

A memory-safe Rust reimplementation of [libpng](http://www.libpng.org/pub/png/libpng.html), built for [Wolfi](https://wolfi.dev). It is a drop-in replacement for `libpng16.so.16`, with the same `png.h`, soname, symbol version (`PNG16_0`), exported names, error codes and texts, and public struct layouts as libpng 1.6.59. Programs built against libpng run on it unmodified.

Underneath is a Rust core with `unsafe` forbidden: `unsafe` lives only in the C ABI layer, `cg-libpng-capi`, which holds each use in a budget a check enforces. The library links zlib's `libz.so.1` dynamically and has no other dependency but the C runtime. [SECURITY.md](SECURITY.md) describes the threat model.

## About Chainguard Project Theseus

cg-libpng is part of [Chainguard Project Theseus](https://github.com/chainguard-project-theseus), an effort to rebuild the core components of open source and eliminate entire classes of bugs. Each Guarded Component replaces a core open source component and is designed so a whole class of bugs can't occur in its safe Rust core.

**Status:** experimental. Try it in a test environment, and file an issue in [chainguard-project-theseus/feedback](https://github.com/chainguard-project-theseus/feedback/issues) if something breaks or behaves differently from libpng.

cg-libpng is provided under the Apache License 2.0, without warranty of any kind, and is not covered by Chainguard support, MSLAs, or SLOs. Customers who use cg-libpng in Chainguard `-theseus` images are covered by the [Chainguard Containers (Theseus)](https://www.chainguard.dev/legal/theseus-builds) terms.

## Where it stands

**cg-libpng 0.1.2** is the first release. It ships `libpng16.so.16` and the development files of Wolfi's `libpng-dev` (headers, `libpng16.so` and `libpng.so`, the pkg-config files and `libpng16-config`). The melange recipe in [`packaging/melange/`](packaging/melange/README.md) builds the packages `cg-libpng` and `cg-libpng-dev`, which stand in for Wolfi's `libpng16-16` and `libpng-dev`.

What works today:

- All 256 function symbols Wolfi's `libpng16.so.16` exports, the simplified API (`png_image_*`) and the memory hooks among them. No export is a stub.
- **Conformance:** libpng 1.6.59's own tests (36 test ids, `sh ci/conformance.sh`) all pass, and the list of tolerated failures, [`tests/upstream/deviations.txt`](tests/upstream/deviations.txt), is empty.
- **Consumers:** the workloads of 19 Wolfi programs that link `libpng16.so.16` write the same bytes with cg-libpng swapped in as with Wolfi's libpng: libavif, Cairo, libgd, Ghostscript, GraphicsMagick, GStreamer, libheif, ImageMagick, jp2a, OpenJPEG, PHP's gd extension, pngcrush, pngfix, poppler, qrencode, rrdtool, Tesseract, libvips and libwebp ([`tests/consumers/`](tests/consumers/README.md)).
- **Fuzzing:** libFuzzer targets ([`fuzz/`](fuzz/README.md)). A 4-hour run of the `chunks` target on each of x86_64 and aarch64 found nothing, in about 9.4e9 and 9.5e9 executions.

Known gaps:

- On aarch64 28 and 29 of the 64 consumer benchmark cases measured below 1.00x against libpng in the two full runs, most within the 5% noise band; the lowest, at 0.94x, are decodes, because the aarch64 reader has no SIMD unfilter or CRC yet; on x86_64 the lowest is 0.96x, libvips rgb16 ([`bench/consumers/`](bench/consumers/README.md)). Some cases use more memory than libpng, by at most 1.05x its median peak resident memory on aarch64 and 1.06x on x86_64, except jp2a rgb and rgba on aarch64, which measured 1.03x to 1.25x and 0.88x to 1.25x between runs.
- Every deliberate difference from libpng is an entry in [`docs/abi/`](docs/abi/README.md): 23 entries.

Supported platforms: Linux with glibc on x86_64 and aarch64.

## Build and test

cg-libpng builds a Linux shared library. You need Rust 1.99 or later, a C compiler and binutils; the C ABI tests also use libpng 1.6.59 and its headers as the reference, zlib's headers, GNU grep, `make`, `git` and a `de_DE` locale. On Wolfi, or in a `cgr.dev/chainguard/wolfi-base` container:

```sh
apk add rust-1.99 build-base binutils grep glibc-locale-de make git libpng~1.6.59 libpng-dev~1.6.59 zlib zlib-dev

sh scripts/build.sh                 # target/release/libpng16.so.16*
cargo test --locked --workspace     # the Rust tests
sh ci/abi.sh                        # the C ABI tests
sh ci/conformance.sh                # libpng's own tests
```

The `Makefile` wraps these; [CONTRIBUTING.md](CONTRIBUTING.md) has the targets and the other checks (lint, fuzzing, consumers).

## Use it in place of libpng

Try it with an existing program by putting the built library first on the loader's path. This example uses `pngfix`, which Wolfi's `libpng-utils` package ships and cg-libpng does not (`apk add libpng-utils`):

```sh
LD_LIBRARY_PATH=$PWD/target/release pngfix --out=/tmp/out.png tests/upstream/src/contrib/pngsuite/basn2c08.png
```

To install the full file set at Wolfi's paths (the library, headers, pkg-config files and `libpng16-config`, with the same output as `libpng-dev`):

```sh
make install PREFIX=/usr DESTDIR=/tmp/cg-libpng-root
```

Applications compile against `png.h` and link `-lpng16` (or use `pkg-config libpng16`) exactly as they do with libpng.

## Documents

- [CONTRIBUTING.md](CONTRIBUTING.md): the build targets and the rules every change follows.
- [SECURITY.md](SECURITY.md): the threat model, and how to report a security issue.
- [docs/design.md](docs/design.md): the design as built, and the decisions that bind.
- [docs/abi/](docs/abi/README.md): every deliberate difference from libpng, one file per entry.
- [bench/](bench/README.md): the benchmarks, and the consumer scorecard.

## Status and contributing

We're building cg-libpng in the open at Chainguard. We don't publish it to any package registry; it ships only from Chainguard's own repositories.

We don't accept pull requests from external contributors. If you and your organization would seriously like to get involved, email theseus@chainguard.dev.

## Trademark

Chainguard, Wolfi and cg-libpng are trademarks of Chainguard, Inc., governed by Chainguard's Trademark Use Policy. libpng, Rust, Linux, GNU, glibc, Git, zlib, libavif, Cairo, libgd, Ghostscript, GraphicsMagick, GStreamer, libheif, ImageMagick, jp2a, OpenJPEG, PHP, pngcrush, poppler, qrencode, rrdtool, Tesseract, libvips, libwebp and all other names used here belong to their owners; no affiliation or endorsement is implied.

## License

cg-libpng is licensed under Apache-2.0 ([LICENSE](LICENSE)). The headers, pkg-config templates and test programs come from libpng under the libpng license ([NOTICE](NOTICE)).
