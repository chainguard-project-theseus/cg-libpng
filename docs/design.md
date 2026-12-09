# cg-libpng design

cg-libpng is a memory-safe Rust reimplementation of libpng that can be
shipped as a drop-in replacement for libpng16.so.16, behind the same
header, sonames, error codes and public API.

This document describes the design **as built**, plus the decisions that
bind future work. Section numbers are stable, and code comments cite
them ("design 3.2"). If this document and the code disagree, fix one of
them in your PR.

---

## 1. Goals

1. **ABI-compatible replacement** for libpng 1.6.59
   for unmodified consumers: the same header, exported names, sonames,
   constants, error codes and message texts, and the same observable
   behaviour.
2. **Memory safety by construction.** No memory corruption,
   out-of-bounds read or use-after-free is reachable from any input,
   provided the caller honours the C ABI contract.
3. **Bounded resource use.** All operations are bounded by configurable
   limits, enforced in one place.
4. **Keep the contracts consumers use.** Of the 53 consumers measured,
   42 use the `setjmp`/`longjmp` error contract, 41 use custom I/O
   callbacks, and 21 use the palette, tRNS and hIST getters and setters.
   These work as upstream's do.

## 2. Non-goals and dropped legacy

- Platforms: Intel (x86_64) and Arm (aarch64) only. The LoongArch,
  MIPS, PowerPC and RISC-V filter code is not ported.
- SIMD: none through M3. Wolfi's `libpng16-16` 1.6.59-r1 contains the
  Neon filter on aarch64 and does not contain the SSE2 filter on
  x86_64. M4 decides on a benchmark against upstream.
- Static library (`libpng.a`): not provided through M3. M4 decides, and
  records the outcome in an ABI entry (`docs/abi/`) if it is "no".

## 3. Compatibility target and ABI policy

### 3.1 Tracked release

The tracked release is libpng 1.6.59. When cg-libpng follows a newer
upstream release, it adds that release's changes and keeps backward
compatibility.

### 3.2 Version identity

cg-libpng reports libpng 1.6.59 and nothing else. The headers are
upstream's, unchanged, so `PNG_LIBPNG_VER_STRING` and the other version
macros are upstream's; `png_access_version_number`, `png_get_libpng_ver`
and `png_get_header_ver` return upstream's values. No call tells a
consumer which implementation it runs on. The packaging identifies it
(`packaging/melange/README.md`).

### 3.3 What must match exactly

- **SONAME and file names:** `libpng16.so.16`, installed as
  `libpng16.so.16.59.0` with the links `libpng16.so.16`, `libpng16.so`
  and `libpng.so` (`ci/install-check.sh`).
- **Symbol version:** the single node `PNG16_0` that Wolfi's
  `libpng16.so.16` defines (`readelf -V`), checked by `ci/abi.sh`.
- **Exports:** the 256 function symbols Wolfi's library exports, all of
  them since M2. It has no data objects (`nm -D --defined-only`: 256
  function symbols and the version marker). `ci/expected-exports.txt`
  lists the 256, and `ci/abi.sh` checks that the library exports exactly
  that list and that each name is one Wolfi's library exports.
- **Headers:** upstream's `png.h` and `pngconf.h`, and the
  `pnglibconf.h` of Wolfi's `libpng-dev` (175 `PNG_*_SUPPORTED`
  features), in `include/`, unchanged (`ci/header-check.sh`).
- **pkg-config file and config script:** `libpng16.pc` with the link
  `libpng.pc`, and `libpng16-config` with the link `libpng-config`,
  byte-identical to Wolfi's `libpng-dev`'s: libpng's templates in
  `pkgconfig/`, filled in by `scripts/install.sh` (`ci/install-check.sh`).
- **Struct layouts:** the public structs of `png.h` that callers
  allocate or read, byte for byte: `png_color`, `png_color_16`,
  `png_color_8`, `png_sPLT_entry`, `png_sPLT_t`, `png_text`, `png_time`,
  `png_unknown_chunk`, `png_row_info` and `png_image`. `png_struct` and
  `png_info` are opaque and ours (4.4). The padding of `png_color_16`, `png_time`, `png_unknown_chunk`, `png_row_info`, `png_image`, `png_text` and `png_sPLT_t` is explicit fields that hold 0 in the values the library builds, as it is in upstream, whose structs are zeroed when made; a struct the application sets is stored as given.
- **Error and warning texts:** upstream's. The conformance suite matches
  them (`pngtest-all` requires "IDAT: Read palette index exceeding
  num_palette" on a file with a bad palette).
- **Callback contracts:** the error function does not return, I/O
  callbacks deliver what was asked for or report an error, and the
  threading model is one `png_struct` and `png_info` pair per thread, as
  in upstream.

### 3.4 Deliberate differences

Every deliberate difference is recorded in the ABI ledger, `docs/abi/`
(one file per entry, `docs/abi/ABI-<nnn>.md`), with a detection recipe
and a downstream patch recipe. `docs/abi/README.md` gives the entry
format.

## 4. Architecture

### 4.1 Zones

Two zones:

- **Zone S** (safe Rust, `#![forbid(unsafe_code)]`, or in a crate Verus
  verifies the pair that forbids unsafe code outside Verus's build, as
  CONTRIBUTING.md S1 states): all logic, and all processing of untrusted
  input.
- **Zone F** (the fence, `cg-libpng-capi`): the C structs, the
  `extern "C"` entry points, the callback trampolines, the raising of
  errors, and the calls into zlib.

There is no quirks zone. An upstream behaviour kept only because
consumers depend on it gets an ABI entry (`docs/abi/`) first.

### 4.2 Crate layout

- `cg-libpng-core` (Zone S): chunk parsing and validation, the
  `png_info` model, the read and write state machines, the row filters
  and the transforms.
- `cg-libpng-capi` (Zone F): everything in 4.1 for Zone F.

A crate is split off only when the code shows where.

### 4.3 Data flow

The core does no I/O and calls no application callback. A read or a
write is a state machine that the fence feeds. Each call takes input
and returns an effect: more input needed, a row ready, a chunk
available, done, or an error. The fence performs the effect: it calls
the application's read callback, hands the row to the caller, or raises
the error (5.3). The progressive reader (`png_process_data`) is the same
machine fed in the sizes the application chooses.

Between two core calls no core frame is on the stack. This is what lets
the fence jump over its own frames safely (5.3).

The core reaches zlib through a trait the fence implements (5.4). zlib
calls back into the fence only for memory (5.5). An allocation never
raises. A free can, because a memory hook's free may, and zlib frees
only when a stream ends, is reset or fails to start; those calls run
outside the guard, with nothing droppable live, so the jump has no Rust
frame to skip.

### 4.4 Ownership of `png_struct` and `png_info`

- `png_info` owns every item it exposes, in blocks the fence allocates
  through the memory hooks (5.5, stage 3). The core's `Info` holds only
  handles to them (`stored::Raw` for a block of items, `stored::Table`
  for the text, sPLT and unknown-chunk tables) and never reads or writes
  through them; the fence allocates, copies, writes and frees.
- Setters copy. A setter copies the new value before it releases the old
  one, so `png_set_PLTE(info, png_get_PLTE(info))` is safe.
- `png_struct` holds no alias into `png_info`. The decoder's working
  palette and transparency are its own copies. Upstream decoupled the
  two the same way for CVE-2026-33416 (`pngset.c`, `png_set_PLTE`).
- A getter returns a pointer into `png_info`'s storage. It stays valid
  until the next setter on that field, `png_free_data` or destroy.
- `free_me`, `png_free_data` and `png_data_freer` are emulated as flags
  over those fields.
- `png_set_rows` is the exception: upstream stores the caller's
  `row_pointers` without copying (`pngset.c`, line 1789). That pointer
  stays raw and lives in the fence only.

## 5. FFI layer

<!-- Describe the C ABI surface: how extern "C" functions are structured,
     error handling (guard/catch_unwind), memory management, etc. -->

### 5.1 Shared library

The Rust code builds as a `staticlib`, and `scripts/link-shared.sh`
links it into `libpng16.so.16.59.0` with `-Wl,-soname,libpng16.so.16`. A
`cdylib` cannot carry the named version node, because rustc passes ld an
anonymous version script of its own. `scripts/symbols.map` is the
version script: node `PNG16_0` exports `png_*` and hides everything else
in the staticlib, the Rust standard library included. The link uses
`--no-undefined`. At run time the library needs `libz.so.1` (5.4),
libc, libm and the loader. Wolfi's libpng needs the first three on
x86_64; ours also needs the loader there, for `__tls_get_addr` (the Rust
standard library's thread-locals). On aarch64 the loader is needed for
`__stack_chk_guard`, which glibc exports from it there. The loader is in
every dynamic process, so the entry loads nothing new. The unwinder
comes from `libgcc_eh.a` (`-static-libgcc`), hidden by the version
script, not from `libgcc_s.so.1`: on aarch64 that library's constructor
leaves `errno` at `ENOENT` before the program's `main`, and
`tests/abi/smoke.c` checks `errno` is 0 there. The release profile has `panic = "unwind"` and
`overflow-checks = true` (S3, S5).

### 5.2 Callbacks

The fence calls the application's callbacks (read, write, flush, row,
progress, user transform, user chunk, error, warning, memory) only
between core calls (4.3). The callbacks that upstream lets call
`png_error` can therefore jump without a core frame beneath them.

A callback may also throw a C++ exception, or be where a thread is cancelled, which libpng lets unwind through its C frames to the application. cg-libpng keeps both out of its Rust frames: the Rust reference leaves a C++ exception at an `extern "C"` boundary undefined, and RFC 2945 any forced unwind across a frame that is not a plain old frame, and `catch_unwind` cannot be used because an error function `longjmp`s over its frame. So every call into application code is made from C: `csrc/call_out.c` has one function per callback type, which calls the application's pointer, and the C library calls that may run application code or are cancellation points (stdio, `fopen`, `fclose`, `remove`, the default warning's write to stderr). `build.rs` compiles it without unwind tables and without sibling calls, so each of those functions has a frame the unwinder cannot pass: a C++ exception ends in `std::terminate` there, and a cancellation in glibc's `longjmp` to the thread's start, over the library's Rust frames, which hold nothing to drop while application code runs, as for a `longjmp` out of an error function (4.3). The callback pointers are wrapped in `call_out::App`, whose pointer is private, so the compiler finds every call; `ci/lint-guard.sh` fails a Rust import of a stdio call and Rust I/O in the fence. The exports, and the functions C calls directly (`png_zalloc`, `png_zfree`, the jobs of `csrc/safe_execute.c`), are `extern "C"`, so a Rust panic outside `guard()` aborts at the boundary. The unit tests call the pointers directly, as their callbacks raise by panicking. `tests/abi/throw.cpp` throws from each kind of callback and from the default warning's write to stderr, and cancels a thread inside a stream and inside `fread` (`ci/abi.sh`, check 13; ABI-018). Decision of 2026-11-20, from review, replacing that of 2026-11-13 under which the exception reached the application, and a first trampoline in Rust that relied on rustc aborting at an `extern "C"` frame.

### 5.3 Errors

The core returns `Result`. For an error the fence does what upstream
does: it calls the application's `error_fn`, or `png_default_error`,
which calls `png_longjmp` into the `jmp_buf` the application gave
`png_set_longjmp_fn`, with upstream's handling of the `jmp_buf` size,
decided by the core's `report::jmp_plan` (verified, JB1). If no handler
was installed, it aborts as upstream does.

The simplified API (`png_image_*`) makes its own `png_struct` and
catches its errors, which upstream does with a `setjmp` in
`png_safe_execute`. Rust cannot call `setjmp` soundly, so a small C
function does (`csrc/safe_execute.c`, built by `build.rs`): it points the control block's `error_buf` at a jump
buffer in its frame and runs the Rust step. That struct is flagged, and
`fail` records the message and `longjmp`s there, as `png_safe_error`
does. The frames jumped over hold nothing with a destructor: the row
buffer is a `LocalRow` (a block freed by its owner), palette copies are
fixed arrays, and `safe_execute` asserts that the step's closure needs no
drop. A C++ exception from the application's stdio stream stops at `csrc/call_out.c` (5.2). Decision of 2026-11-13, replacing the `SafeError` unwind of 2026-11-10.

The same C function catches the two errors upstream catches with a local
`jmp_buf`: one raised while a creator allocates the struct
(`png_create_png_struct`, the creator returns NULL) and one raised while
the application's large jump buffer is freed (`png_free_jmpbuf`, the error
is ignored). `error::catch_raise` points the struct's jump target at the
`setjmp`'s buffer, with a C `longjmp`, for the step, and puts the fields
back after it (ABI-010 and ABI-011, removed).

A replacement `error_fn` does not return (upstream contract). All state
lives in the heap-owned `png_struct`, so it stays valid for
`png_destroy_*` after a jump. CONTRIBUTING S3 and S7 state the rules.

### 5.4 zlib

cg-libpng links `libz.so.1` dynamically and calls it through
`extern "C"` declarations in the fence. There is no zlib crate and no
static copy, so whichever package provides `libz.so.1` serves it.
`ci/abi.sh` checks that the `NEEDED` entries are `libz.so.1` and the C
runtime and that the library defines no zlib symbol.

This puts the inflation of untrusted data in the zlib package, not in
Zone S. `SECURITY.md` lists it as a trusted dependency.

### 5.5 Memory hooks

Upstream serves every allocation of a `png_struct` from the
application's `malloc_fn` and `free_fn` when `png_set_mem_fn` or
`png_create_read_struct_2` / `png_create_write_struct_2` installed them.
Six measured packages call the read creator and seven the write
creator; which of them pass non-NULL hooks is not measured.

**Decision (2026-11-06).** cg-libpng honours the hooks with upstream's
observable contract, or it refuses them. It never honours them in part.
A hybrid, where the hooks serve only `png_malloc` and the library's own
state stays on the Rust heap, would let a hook that counts or caps
memory stop seeing what the library allocates, without an error.
Another port took that trade for its parser, citing the cost of the
alternative. Here parity with upstream is required, so the
cost is paid.

**What parity requires.** Upstream's `pngmem.c`, `png.c`, the manual and
`pngvalid` set seven requirements:

| # | Requirement |
|---|-------------|
| R1 | Every block is freed with the exact pointer the hook returned |
| R2 | `free_fn` may call `png_error` and jump to the application |
| R3 | `malloc_fn` returns NULL and never raises; `png_malloc` raises "Out of memory", `png_malloc_warn` warns, the creators return NULL |
| R4 | The `png_struct` and `png_info` are hook-served; creation and destruction pass the hooks a temporary `png_struct`, good for `png_get_mem_ptr` |
| R5 | Nothing hook-served is left after destroy |
| R6 | Memory the application may free is hook-served: rows, their table, `png_malloc` blocks |
| R7 | zlib's allocations go through the hooks |

**Why not a global allocator or allocator-aware containers.** R2 rules
them out. They call `free_fn` from `Drop`, inside Rust frames, and a
hook that raises would jump over live destructors; 4.3 forbids that.
They also abort on a NULL where R3 needs an error, and making every
collection fallible is the multi-week refactor another port rejected.

**Design.** The rule of 4.3 extends to memory: the core never allocates.
It computes what it needs and fills memory the fence gives it.

- The fence allocates through the hooks and frees through them,
  outside `guard` and `util::with`, with nothing droppable live. A hook
  may therefore raise. `png_get_mem_ptr` and `png_set_mem_fn`, and the
  fence's own reads of `malloc_fn` and `free_fn`, touch only the three hook
  fields, through the pointer and with no reference to the `png_struct`, so
  no Rust borrow of another field conflicts with them.
- A free that may raise strands only the block it was given. Blocks are
  taken out of the struct or info one at a time, just before their own
  free, and a value under construction or being replaced lives in a spare
  slot of the info (`spare_exif`, `spare_iccp`, `spare_pcal`,
  `spare_scal`), never only in a local, so destroy finds the rest. A
  warning that may jump comes before any block is detached.
- zlib is the one place a hook runs under a borrow. `inflate` allocates its
  window on first use (`inflate.c`, `updatewindow`), so the read stream is
  borrowed, as a field, across that call, and a hook must not touch it; no
  call holds the whole `png_struct`. `deflate` allocates only in
  `deflateInit2` and `deflateCopy` (`deflate.c`), which `claim` calls
  outside `util::with`. A hook raising inside `inflate` is outside R3: a
  hook returns NULL when it cannot serve.
- Hook-served storage is plain data: a pointer and a length, with no
  `Drop`. The fence frees it explicitly, in the order upstream does,
  clearing the caller's pointer first as `png_destroy_info_struct` does.
- A setter becomes two steps. The fence allocates the final block and
  copies into it; the core only records the block. No `Vec` temporary
  stands in between.
- `png_info` and `png_struct` live in hook-served blocks, and their
  variable data is separate blocks, so `png_free_data` frees
  selectively.
- zlib gets `zalloc` and `zfree` trampolines into the fence (5.4). They
  serve it from the hooks of the `png_struct` the stream belongs to.
  The warning `png_malloc_warn` would raise is kept and raised when zlib
  returns, not from inside it.
- Creation and destruction use a temporary `png_struct`, as upstream
  does (R4).

**Stages.** Each stage keeps every invariant it has reached.

| Stage | Scope | Hooks |
|-------|-------|-------|
| 0 | Export `png_create_read_struct_2`, `png_create_write_struct_2`, `png_get_mem_ptr` and `png_set_mem_fn`; store `mem_ptr` | refused (ABI-007) |
| 1 | The hook context in the fence; `png_malloc`, `png_calloc`, `png_malloc_warn`, `png_free` and the `_default` forms; zlib trampolines; hook-served `png_struct` and `png_info` with the temporary struct | refused |
| 2 | Rows and their table, `png_set_rows` and `png_data_freer` ownership, `png_free_data` of rows (2a, done for the rows `png_read_png` makes); the read row and chunk buffers (2b); the write row, filter and compression buffers (2c) | refused |
| 3 | The `png_info` stores: text, sPLT, unknown chunks, iCCP, eXIf, pCAL, sCAL, the palette, hIST and tRNS arrays | refused |
| 4 | The rest of the state; the core allocates nothing; the refusal goes (done 2026-11-12) | honoured |

**Stage 4 landed on 2026-11-12.** The creators and `png_set_mem_fn`
honour the hooks, and ABI-007 is removed. Until then a non-NULL hook was
refused.

**Exit criteria for stage 4.**

- `pngvalid` runs with its hooks and passes (`ci/conformance.sh`: 36 of
  36, with an empty deviations list).
- A tracking-hook test, run against cg-libpng and Wolfi's libpng, holds
  R1, R2, R4 and R5: no block freed that the hook did not return, none
  left at destroy, a raising `free_fn` tolerated, and a NULL from
  `malloc_fn` handled as R3 says. Call counts, sizes and order may
  differ.
- A forced mutation per stage turns the test red.
- `cg-libpng-core` names no `Vec`, `Box` or `String` outside its tests,
  and calls no allocating method, checked in CI (`clippy.toml` in the
  core crate and `ci/lint-core-alloc.sh`).

**What will differ.** The sequence of hook calls: their number, sizes
and order. The warnings of zlib's allocator ("Out of memory", "Potential
overflow in png_zalloc()") come after zlib returns, not from inside it.
The write side fills a chunk's uncompressed data into one block from the hooks (ABI-016), or writes bytes it already holds, and hands it to the write callback in one call; compressed data goes out one hook-served piece per call (ABI-002).
The internal png_struct of the simplified API has no application hooks,
so its own memory is not hook-served. A hook swapped by
`png_set_mem_fn` after allocation has upstream's hazard. A hook that corrupts its own memory corrupts ours.

## 6. Security model

See `SECURITY.md` for the full threat model.

1. `unsafe` only in `cg-libpng-capi`, verified by `ci/lint-unsafe.sh`;
   its blocks per file held to `ci/unsafe-budget.txt` by
   `ci/unsafe-budget.sh`.
2. No panic unwinds into C — `guard()` on every entry point, verified by
   `ci/lint-guard.sh` and `ci/lint-ffi-guard.sh`.
3. No unbounded recursion or fixed buffers — explicit stacks with
   limits.
4. Checked arithmetic everywhere — `overflow-checks = true` in release.
5. All resource consumption is bounded by written limits.

## 7. Limits

The defaults are upstream's, and the application changes them with the
functions in the third column.

| Limit | Default | Set with | Why |
|-------|---------|----------|-----|
| Image width and height | 1,000,000 each (maximum 0x7fffffff) | `png_set_user_limits` | Allocation size from an IHDR field |
| Cached chunks | 1,000 (no maximum) | `png_set_chunk_cache_max` | Memory held by chunks kept for `png_info` |
| Memory for one chunk | 8,000,000 bytes (no maximum) | `png_set_chunk_malloc_max` | Decompression bombs (CVE-2010-0205) |
| Chunk length | 2^31 - 1 | none: the PNG specification | CVE-2017-12652 was a missing chunk length check; `chunk::MAX_CHUNK_LEN` |

## 8. Testing strategy

- **Unit tests:** `cargo test --locked --workspace`. The core's chunk
  framing has tests for the signature, CRC values, truncation at every
  byte, and lengths past the specification and past the input.
- **ABI:** `ci/abi.sh` checks the SONAME, the version node and the
  export set against Wolfi's library. `tests/abi/smoke.c` holds the C
  behaviour checks; with none it reports SKIP, never a pass. It runs
  again, with `tests/abi/api.c`, under ASan and UBSan
  (`ci/sanitize.sh`), where a C caller's read or write past what the
  library hands back is reported, and so does
  `tests/abi/callback_types.c`, where a call from `csrc/call_out.c`
  through a type other than `png.h`'s is. The Rust side is not
  instrumented.
- **Conformance:** libpng's own 36 tests (`tests/upstream/src`,
  vendored by `scripts/vendor-upstream.sh` from the tag Wolfi builds)
  run with upstream's test programs built against our `.so`
  (`ci/conformance.sh`). A test that fails must be in
  `tests/upstream/deviations.txt`, which can only shrink
  (`tests/upstream/README.md`). `ci/conformance.sh --reference` runs the
  same tests against Wolfi's libpng and requires all 36 to pass, which
  checks the runner. `pngtest` compares the file it writes with the one
  it read, so its result depends on the `libz.so.1` present (5.4).
  `ci/conformance.sh` uses the one the image provides, in both modes: it
  names the file the loader serves, its zlib version and the package
  that owns it, and fails when there is none or no installed package
  owns it; no version is pinned.
- **Memory hooks:** `pngvalid` and a tracking-hook test are the oracle
  for 5.5; the exit criteria are listed there.
- **Fuzzing:** the `chunks` target (`fuzz/`) feeds arbitrary bytes to
  the core's chunk framing, seeded with upstream's PNG files. Regression
  inputs replay on every PR.
- **Consumers:** the consumers' own tests do not catch a wrong decode,
  so behaviour is held by the conformance suite. `ci/consumers.sh` runs
  Wolfi consumers (pngfix, pngcrush, libgd, GraphicsMagick, ImageMagick,
  and the M3 consumers) over the PNG corpus instead, or, for the
  consumers that write PNG and do not read it (cairo, ghostscript,
  poppler, qrencode, rrdtool), over inputs of their own, and compares what they write, byte for byte, with what they
  write on Wolfi's libpng, so a wrong decode or encode shows. A consumer's
  cg-libpng run starts once every function it imports is exported
  (`tests/consumers/README.md`). The consumers' own PNG tests run too, in
  `tests/consumer-suites/` (libgd's `tests/png/`, PHP's `ext/gd` PNG
  tests, cairo's PNG tests): each is built from the pinned release Wolfi
  ships and run on both libraries, and every test must pass on Wolfi's
  libpng and give the same result on cg-libpng
  (`tests/consumer-suites/README.md`). They need
  network access and build time, so they run in `consumers-upstream`, on
  request, and in `consumers-upstream-nightly`, daily, not in the
  `consumers` check.

## 9. Milestones

| Milestone | Scope | Status |
|-----------|-------|--------|
| M0 | Skeleton: workspace, CI, conformance deviations list, install | done |
| M1 | The 107 exports that upstream's `pngtest`, `pnggetset`, `pngunknown` and `pngimage` call; more are added if a test needs them | done |
| M2 | Full API parity: every export M1 did not add, including the simplified API (`png_image_*`) and `png_set_quantize`; memory-hook stages 0 to 4 (5.5), with `pngvalid` passing with its hooks | done |
| M3 | Conformance testing: the `pngtest` run against the `libz.so.1` the image provides, and the consumer suites in `ci/consumers.sh` | first scope done; continues below |
| M4 | Hardening | open |

M3 continues with a consumer test library and the consumer benchmarks:

- Conformance: more real programs run against both libraries in
  `tests/consumers/<name>/`, with the same output required.
- The consumers' own PNG tests, for libgd, PHP gd, libvips and cairo.
- Benchmarks: a workload for each consumer in `bench/consumers/`, the
  first reportable scorecard, the variance study of the bench VMs that
  sets the scorecard's noise band, and the causes the exploration found
  where cg-libpng was slower than libpng: the write path (done) and the
  aarch64 read path (open).
- Enablers: the consumer list, the consumers' packages, the pkg-config
  files, the melange recipe and peak memory per case (all done).
- The image harness: catalog images on cg-libpng, compared in an image
  harness (open).
