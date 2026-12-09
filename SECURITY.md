# cg-libpng Security Model

cg-libpng is a memory-safe Rust reimplementation of libpng 1.6.59. This
document describes the trust boundaries and what the reimplementation
defends against. It rests on a review of libpng's CVE history, a survey
of which functions consumers call, and a study of how libpng works.

To report a security issue, email security@chainguard.dev. Where the
repository's GitHub Security tab offers private reporting, you may report
it there instead. Please do not open a public issue for one.

## Trust boundaries

### Trusted (caller responsibilities)

- Application calls through the C API, in the order libpng's contract
  gives: create a struct, install the error and I/O handlers, read or
  write, destroy.
- One thread per `png_struct` and `png_info` pair. libpng has no locks,
  and neither does cg-libpng (`libpng-manual.txt`: "Libpng does not
  protect itself against two threads using the same instance of a
  structure").
- Pointers and lengths passed to API functions: row buffers, the arrays
  given to the setters, the `png_image` structure and its buffer, and
  the stride of the simplified API describe readable and writable memory
  of the sizes the call implies.
- The `jmp_buf` the application gives `png_set_longjmp_fn`, its stated
  size, and the `longjmp` function: they are valid whenever a libpng
  call can fail.
- Callbacks the application installs (read, write, flush, progress, user
  chunk, error, warning): they follow libpng's contract. An error
  function does not return, and a read callback delivers the bytes asked
  for or reports an error.
- Memory hooks set with `png_set_mem_fn`: they return memory of the
  requested size or NULL, and free only what they allocated. A free
  hook may call `png_error`, as upstream's own tests do (design 5.5).
- `FILE*` handles and file names given to the stdio functions.
- `libz.so.1`, the zlib the library links dynamically (design 5.4). It
  inflates and deflates the data cg-libpng hands it; a bug in it is not
  a cg-libpng bug.
- The limits the application sets (`png_set_user_limits`,
  `png_set_chunk_cache_max`, `png_set_chunk_malloc_max`): they are what
  the application wants.

### Untrusted (defended by cg-libpng)

- **PNG data**, from a file, memory, a `FILE*`, a read callback or the
  progressive reader. Every byte of it, in every form libpng accepts:
  - the signature, and every chunk's length, type and CRC;
  - the IHDR fields (width, height, bit depth, color type, interlace,
    compression and filter methods) and their combinations;
  - the PLTE, tRNS, bKGD, hIST, sBIT, sPLT, cHRM, gAMA, sRGB, iCCP,
    pCAL, sCAL, tIME and other chunk bodies, including counts and
    lengths that disagree with the color type;
  - text chunks (tEXt, zTXt, iTXt): keywords, lengths, language tags and
    the compressed text;
  - unknown chunks, and chunks in the wrong order or repeated;
  - the zlib stream of IDAT and of the compressed chunks: any malformed
    stream, and any expansion ratio (cg-libpng bounds what it asks zlib
    to produce; zlib itself is trusted, above);
  - the filter byte and the filtered data of every row, in every
    interlace pass.
- **Arrival pattern**: any split of the data into the sizes a callback
  or `png_process_data` delivers, a read callback that returns short,
  and truncation at any byte.
- **Chunk data an application forwards** from a read to a write through
  `png_info` (the getters, then the setters), such as keywords and text.
  The write side checks them too (CVE-2015-8540 was in
  `png_check_keyword` on the write path).
- **The simplified API's input**: the same PNG data, through
  `png_image_begin_read_from_*` and `png_image_finish_read`.

## Bug classes removed by design

A review of libpng's CVE history finds that 53 of the 69 library CVEs
from 2002 to 2026 (77%) are bounds, lifetime, integer or NULL-pointer
errors that safe Rust removes. The decoder, the chunk handlers, the row
filters and the transforms belong in Zone S (`#![forbid(unsafe_code)]`,
or the Verus pair that forbids it outside Verus's build, S1), so these
hold by construction there. The table describes that safe core
(`cg-libpng-core`). The C API (`cg-libpng-capi`) holds the library's
`unsafe` code, including the chunk handlers' C side (`handlers.rs`,
upstream's `png_handle_*`), which reads each chunk and stores what the
core parses from it; these classes are not removed there by
construction, and "Residual unsafe" below covers it.

| Bug class | How removed | Upstream CVE examples |
|-----------|-------------|----------------------|
| Out-of-bounds read or write, heap overflow | Safe Rust bounds checking; counts and lengths checked before use | CVE-2025-65018 (`png_image_finish_read`), CVE-2015-0973 (`png_read_IDAT_data`), CVE-2007-5266 (`png_set_iCCP`) |
| Integer overflow, signedness, truncation | `overflow-checks = true` in release; `checked_*` and `try_from` for size arithmetic (S5) | CVE-2026-22801 (simplified write, stride truncation), CVE-2011-3045 (`png_inflate`) |
| NULL dereference, divide by zero | Explicit checks, `Option` in safe code | CVE-2013-6954 (`png_do_expand_palette`), CVE-2011-3328 (`png_handle_cHRM`) |
| Use after free, double free | Ownership | CVE-2019-7317 (`png_image_free`), CVE-2026-46675 (zlib input in `png_read_end`) |
| Uninitialized memory | Safe Rust has none. The padding of `png_color_16`, `png_time`, `png_unknown_chunk`, `png_row_info`, `png_image`, `png_text` and `png_sPLT_t` is explicit fields that hold 0 in the values the library builds, so a caller that reads those structs as bytes sees zeros, as it does with upstream, whose structs are zeroed when made. A struct the application sets (`png_set_tRNS`, `png_set_bKGD`, `png_set_background`, `png_set_tIME`) is stored as given, as upstream stores it. | CVE-2008-1382 (zero-length unknown chunk), CVE-2009-0040 (free of an uninitialized pointer) |
| Information disclosure by over-read | Bounds checking | CVE-2015-7981 (`png_convert_to_rfc1123`) |
| Data races | No shared mutable state; one struct per thread | none recorded |

### Not removed by the language

| Threat | Why Rust does not remove it | Where it is handled |
|--------|-----------------------------|---------------------|
| Pointer aliasing between `png_struct` and `png_info` | The C API hands out pointers (`png_get_PLTE`, `png_get_tRNS`, `png_get_hIST`) that callers pass back to the setters; the ownership rules are API design (CVE-2026-33416, CVE-2026-34757) | `docs/design.md` 4.4: `png_info` owns its data, setters copy; 21 of 53 measured consumers call these functions |
| SIMD code | Intrinsics are `unsafe` (CVE-2026-33636, the Neon palette expansion) | None through M3 (design 2). If added at M4, it lives in the fence crate under S1 and S2 |
| The `longjmp` error path | Jumping over Rust frames is not something safe Rust expresses (CVE-2018-14048 is a crash in the C error path) | `docs/design.md` 4.3 and 5.3, S3 and S7: the core returns before the fence jumps; 42 of 53 measured consumers use the contract |
| Leaks | Ownership prevents most, not all | Tests (the 5 leak CVEs are memory growth, not corruption) |
| Unbounded work, missing limits | A loop can be written in safe Rust | The rules below |

## Defended by rules (CONTRIBUTING.md)

| Threat | Defense | Rule |
|--------|---------|------|
| Stack overflow from input | Explicit stacks, written limits | S4 |
| Panic unwinding into C | `guard()` on every entry point | S3 |
| Skipped destructors at a jump or callback | No core frame on the stack when the fence calls out | S7 |
| Unsafe code creep | Zone enforcement, CI check | S1 |
| Undocumented unsafe | A `SAFETY:` comment per block | S2 |
| Unchecked size arithmetic | `checked_*`, `try_from`, `overflow-checks = true` | S5 |
| Unsafe in a dependency | A reason in the PR | S6 |
| Decompression bombs (CVE-2010-0205), missing chunk length checks (CVE-2017-12652) | The limits libpng 1.6.59 has by default: width and height 1,000,000, 1,000 cached chunks, 8,000,000 bytes per chunk, all changeable by the application | S4, `docs/abi/` for any difference |
| Infinite loops on valid or crafted input (CVE-2014-0333, CVE-2026-25646) | Every loop over input has a progress or budget argument | S4 |

## Residual unsafe

All `unsafe` is in `cg-libpng-capi` (the fence): reading and writing
caller memory through the pointers the C API passes, the C structs of
the ABI, the `extern "C"` entry points, the callback trampolines, the
calls into `libz.so.1`, and the call of the application's `longjmp`.
Each milestone reports what it added.

## Out of scope

- Callers breaking the C API contract (passing freed pointers, wrong
  lengths, violating callback rules)
- Applications that do not install an error handler (CVE-2026-64612,
  CVE-2026-121386 are of this kind)
- CPU or memory consumption within the limits the application sets
- libpng's utilities (`pngfix`, `png-fix-itxt`, `pngimage`, `pnm2png`),
  which are not the library
- Bugs in the Rust standard library or system allocator
- Platforms outside Wolfi / Chainguard OS on x86_64 and aarch64
