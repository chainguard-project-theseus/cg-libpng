//! The progressive (push) reader: `png_process_data` and its companions.
//! Upstream: pngpread.c.
//!
//! The application pushes bytes in pieces of its own choosing. The reader
//! keeps what it cannot use yet in a save buffer, and runs the chunk
//! handlers of the sequential reader (which read through `read_fn`, here
//! `push_fill_buffer`) only once a whole chunk is buffered, as upstream does.
//! The image data is fed to zlib as it arrives, and each finished row goes to
//! the application's row callback.

use std::ffi::c_int;

use cg_libpng_core::dispatch::{self, IdatGate};
use cg_libpng_core::getval::{self, SavePlan, SigVerdict};
use cg_libpng_core::interlace;
use cg_libpng_core::push::{self, CHUNK_MODE, IDAT_MODE, PushStep, PushView};
use cg_libpng_core::stored::Raw;
use cg_libpng_core::zlib::{self, PushIdat, Z_STREAM_END};

use crate::arrays::RawExt;
use crate::call_out::App;
use crate::error::{app_warning, benign_error, fail, raise_warning};
use crate::handlers::{handle_chunk, handle_unknown};
use crate::keep::for_chunk;
use crate::read::{calculate_crc, crc_finish, crc_read, read_chunk_header};
use crate::rows::{apply_transforms, combine};
use crate::state::{Hook, InfoFn, PngInfo, PngStruct, PushState, RowFn, mode};
use crate::util::with as with_png;

/// `PNG_READ_DONE_MODE`; the others are the core's (`push`).
const DONE_MODE: u8 = 6;

const IDAT: u32 = u32::from_be_bytes(*b"IDAT");
const IHDR: u32 = u32::from_be_bytes(*b"IHDR");
const IEND: u32 = u32::from_be_bytes(*b"IEND");
const PLTE: u32 = u32::from_be_bytes(*b"PLTE");

/// Run `f` on the struct; the reference lives only for the call.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live struct, and `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// The unconsumed part of the application's buffer, as a slice.
///
/// # Safety
/// `current` and `current_len` describe the buffer of the
/// `png_process_data` call running now.
unsafe fn current_slice(p: &PngStruct) -> &[u8] {
    if p.push.current.is_null() || p.push.current_len == 0 {
        return &[];
    }
    // SAFETY: `current` and `current_len` describe what is left of the buffer
    // the application passed to `png_process_data`, valid until it returns.
    unsafe { std::slice::from_raw_parts(p.push.current, p.push.current_len) }
}

/// Raise "png_process_data: NULL buffer" when reading `wanted` bytes would
/// go past the saved ones into an application buffer given as NULL with a
/// length. Upstream copies from the NULL and crashes (ABI-003).
fn refuse_null_buffer(png_ptr: *mut PngStruct, wanted: usize) {
    let refused = with(png_ptr, |p| {
        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
        let in_save = unsafe { saved(&p.push) }.len();
        p.push.current.is_null() && p.push.current_len != 0 && wanted > in_save
    });
    if refused {
        fail(png_ptr, c"png_process_data: NULL buffer");
    }
}

/// The saved bytes not yet used.
///
/// # Safety
/// The save block is live (the fence frees it only outside the borrow) and
/// no `&mut` to its bytes is live.
unsafe fn saved(push: &PushState) -> &[u8] {
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    unsafe { push.save.as_slice() }
        .get(push.save_pos..push.save_len)
        .unwrap_or(&[])
}

/// `png_push_fill_buffer`: the read function of a progressive reader. It
/// copies from the saved bytes and then from the application's buffer; what
/// is not there (upstream leaves it as it was) reads as zeros.
///
/// # Safety
/// `png_ptr` is live and `buffer` is valid for `length` bytes of writes.
pub(crate) unsafe extern "C-unwind" fn push_fill_buffer(
    png_ptr: *mut PngStruct,
    buffer: *mut u8,
    length: usize,
) {
    if png_ptr.is_null() || buffer.is_null() {
        return;
    }
    refuse_null_buffer(png_ptr, length);
    with(png_ptr, |p| {
        // SAFETY: the caller's contract.
        let out = unsafe { std::slice::from_raw_parts_mut(buffer, length) };
        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
        let in_save = unsafe { saved(&p.push) }.len();
        // From the save buffer, then the application's (theorem PF1):
        // `n <= in_save`, `m <= current_len` and `n + m <= length`.
        let (n, m) = getval::fill_split(length, in_save, p.push.current_len);
        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
        out[..n].copy_from_slice(&unsafe { saved(&p.push) }[..n]);
        if n > 0 {
            p.push.save_pos = getval::save_advance(p.push.save_pos, p.push.save_len, n);
            p.push.buffer_size = p.push.buffer_size.saturating_sub(n);
        }
        if m > 0 {
            // SAFETY: `current` describes the buffer of the running `png_process_data` call.
            out[n..n + m].copy_from_slice(&unsafe { current_slice(p) }[..m]);
            let (advance, left) = getval::current_advance(p.push.current_len, m);
            // SAFETY: `advance <= current_len`, so the pointer stays in the buffer.
            p.push.current = unsafe { p.push.current.add(advance) };
            p.push.current_len = left;
            p.push.buffer_size = p.push.buffer_size.saturating_sub(m);
        }
        out[n + m..].fill(0);
    });
}

/// `png_push_save_buffer`: keep the bytes not yet used. The block grows
/// from the hooks to what is needed and 256 more, only when it is too small;
/// a size that would overflow is the error "Potential overflow of
/// save_buffer", and a refused allocation warns "Out of memory", frees the
/// old block and raises "Insufficient memory for save_buffer" (all as
/// pngpread.c of 1.6.59 does).
///
/// One difference, for memory safety: upstream moves and frees the block
/// while `png_process_IDAT_data` still has zlib reading from it, when a row
/// callback pauses with `save`. Here the block being read is pinned
/// (`pin_save`): the bytes stay where they are, and a block that has to be
/// replaced is freed once the reading is over (`unpin_save`).
pub(crate) fn save_buffer(png_ptr: *mut PngStruct) {
    refuse_null_buffer(png_ptr, usize::MAX);
    let (have, extra, cap, pinned, tail_room) = with(png_ptr, |p| {
        (
            // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
            unsafe { saved(&p.push) }.len(),
            p.push.current_len,
            p.push.save.len,
            !p.push.pinned.is_null(),
            p.push.save.len.saturating_sub(p.push.save_len),
        )
    });
    // Pinned bytes cannot slide to the front, so only the room after them
    // counts.
    let fresh = match getval::save_plan(have, extra, cap, pinned, tail_room) {
        SavePlan::Overflow => fail(png_ptr, c"Potential overflow of save_buffer"),
        SavePlan::Fits => None,
        SavePlan::Grow(size) => Some(size),
    };
    let fresh = if let Some(size) = fresh {
        // SAFETY: `png_ptr` is live and nothing droppable is live.
        let block = unsafe { crate::hookmem::try_alloc::<u8>(png_ptr, size) };
        if block.is_null() {
            // `png_malloc_warn` warns first; then the old block goes, as
            // upstream's does; one that zlib may still read waits for
            // `unpin_save`.
            raise_warning(png_ptr, c"Out of memory");
            let old = with(png_ptr, |p| {
                let old = std::mem::take(&mut p.push.save);
                p.push.save_len = 0;
                p.push.save_pos = 0;
                keep_if_pinned(&mut p.push, old)
            });
            // SAFETY: `old` is NONE or the block just taken.
            unsafe { crate::hookmem::free(png_ptr, old) };
            fail(png_ptr, c"Insufficient memory for save_buffer");
        }
        Some(block)
    } else {
        None
    };
    let old = with(png_ptr, |p| {
        let pos = p.push.save_pos;
        let len = p.push.save_len;
        let cur: &[u8] = if p.push.current.is_null() || p.push.current_len == 0 {
            &[]
        } else {
            // SAFETY: `current` and `current_len` describe what is left of
            // the application's buffer, valid until `png_process_data`
            // returns; it is not part of the struct.
            unsafe { std::slice::from_raw_parts(p.push.current, p.push.current_len) }
        };
        let (old, at) = match fresh {
            Some(mut block) => {
                // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                if let Some(dst) = unsafe { block.as_mut_slice() }.get_mut(..have) {
                    // SAFETY: `p.push.save` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                    dst.copy_from_slice(
                        unsafe { p.push.save.as_slice() }
                            .get(pos..len)
                            .unwrap_or(&[]),
                    );
                }
                let old = std::mem::replace(&mut p.push.save, block);
                p.push.save_pos = 0;
                (keep_if_pinned(&mut p.push, old), have)
            }
            None if pinned => (Raw::NONE, len),
            None => {
                // SAFETY: `p.push.save` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.push.save.as_mut_slice() }.copy_within(pos..len, 0);
                p.push.save_pos = 0;
                (Raw::NONE, have)
            }
        };
        // The tail is written through the block's pointer: zlib may still be
        // reading the pinned bytes before it, so no slice of the whole block
        // is made here.
        // `save_plan` left room for them, so the tail always fits; were it
        // not to, nothing is copied and the save length stays at `at`.
        let end = getval::save_tail(at, cur.len(), p.push.save.len);
        if end.is_some() {
            let dst = p.push.save.ptr.wrapping_add(at);
            // SAFETY: `save` holds `save.len` bytes and `at + cur.len()` is
            // within them (`save_tail`); `cur` is the application's buffer,
            // another block.
            unsafe { std::ptr::copy_nonoverlapping(cur.as_ptr(), dst, cur.len()) };
        }
        p.push.save_len = end.unwrap_or(at);
        p.push.current_len = 0;
        p.push.buffer_size = 0;
        old
    });
    // The old block goes back through the hook, which may raise; the new one
    // is already in place.
    // SAFETY: `old` is NONE or the block this function replaced.
    unsafe { crate::hookmem::free(png_ptr, old) };
}

/// A block that has been replaced: the pinned one is kept for `unpin_save`
/// (NONE comes back), any other is for the caller to free.
fn keep_if_pinned(push: &mut PushState, old: Raw<u8>) -> Raw<u8> {
    if !old.is_null() && std::ptr::eq(old.ptr, push.pinned) {
        push.retired = old;
        Raw::NONE
    } else {
        old
    }
}

/// Zlib is about to read from the save buffer's block.
pub(crate) fn pin_save(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| p.push.pinned = p.push.save.ptr);
}

/// Zlib has finished with the block `pin_save` pinned: free it if it was
/// replaced meanwhile.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn unpin_save(png_ptr: *mut PngStruct) {
    let retired = with(png_ptr, |p| {
        p.push.pinned = std::ptr::null();
        std::mem::take(&mut p.push.retired)
    });
    // SAFETY: `retired` is NONE or a block `keep_if_pinned` kept.
    unsafe { crate::hookmem::free(png_ptr, retired) };
}

/// Free the save buffer, through the hooks.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn free_save(png_ptr: *mut PngStruct) {
    // One at a time, each taken out of the struct just before its free, so a free hook that raises strands that block alone (design 5.5, R2).
    let block = with(png_ptr, |p| {
        p.push.save_len = 0;
        p.push.save_pos = 0;
        p.push.pinned = std::ptr::null();
        std::mem::take(&mut p.push.save)
    });
    // SAFETY: `block` is NONE or the save buffer.
    unsafe { crate::hookmem::free(png_ptr, block) };
    let retired = with(png_ptr, |p| std::mem::take(&mut p.push.retired));
    // SAFETY: `retired` is NONE or a block `keep_if_pinned` kept.
    unsafe { crate::hookmem::free(png_ptr, retired) };
}

/// `PNG_PUSH_SAVE_BUFFER_IF_LT`: true (after saving) when fewer than `n`
/// bytes are buffered.
fn save_if_less_than(png_ptr: *mut PngStruct, n: usize) -> bool {
    if with(png_ptr, |p| p.push.buffer_size < n) {
        save_buffer(png_ptr);
        return true;
    }
    false
}

/// `PNG_PUSH_SAVE_BUFFER_IF_FULL`: true (after saving) when the chunk, with
/// its CRC, is not all buffered: `decided` when the step decided it (PD1),
/// else the test now.
fn save_if_chunk_incomplete(png_ptr: *mut PngStruct, decided: Option<bool>) -> bool {
    let incomplete = match decided {
        Some(incomplete) => incomplete,
        None => with(png_ptr, |p| {
            getval::chunk_incomplete(p.push.length, p.push.buffer_size)
        }),
    };
    if incomplete {
        save_buffer(png_ptr);
    }
    incomplete
}

/// `png_process_data`: feed `buffer_size` bytes to the reader.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live (a read struct and its info);
/// `buffer` is valid for `buffer_size` bytes of reads.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_process_data(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    buffer: *mut u8,
    buffer_size: usize,
) {
    if png_ptr.is_null() || info_ptr.is_null() {
        return;
    }
    // A NULL `buffer` with a length is refused where its bytes would be read (`refuse_null_buffer`); IDAT data has libpng's own check (`read_idat`).
    with(png_ptr, |p| {
        p.push.current = buffer;
        p.push.current_len = buffer_size;
        // As upstream's size_t sum, which wraps where an overflow check would abort.
        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
        p.push.buffer_size = buffer_size.wrapping_add(unsafe { saved(&p.push) }.len());
    });
    while with(png_ptr, |p| p.push.buffer_size) != 0 {
        // SAFETY: both are live, as the caller promised.
        unsafe { process_some_data(png_ptr, info_ptr) };
    }
    // What is left of the buffer is not the reader's after the call.
    with(png_ptr, |p| {
        p.push.current = std::ptr::null();
        p.push.current_len = 0;
    });
}

/// `png_process_data_pause`: stop at the next opportunity. With `save` the
/// reader keeps the unused bytes itself; without it returns how many of the
/// caller's bytes are unused, for the caller to supply again.
///
/// # Safety
/// `png_ptr` is NULL or a live read struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_process_data_pause(png_ptr: *mut PngStruct, save: c_int) -> usize {
    if png_ptr.is_null() {
        return 0;
    }
    if save != 0 {
        save_buffer(png_ptr);
        return 0;
    }
    with(png_ptr, |p| {
        // This includes any pending saved bytes.
        let remaining = p.push.buffer_size;
        p.push.buffer_size = 0;
        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
        let held = unsafe { saved(&p.push) }.len();
        remaining.saturating_sub(held)
    })
}

/// `png_process_data_skip`: not implemented in any libpng version.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_process_data_skip(png_ptr: *mut PngStruct) -> u32 {
    let png_ptr = crate::guard::guard(|| png_ptr);
    if !png_ptr.is_null() {
        app_warning(
            png_ptr,
            c"png_process_data_skip is not implemented in any current version of libpng",
        );
    }
    0
}

/// `png_process_some_data`.
///
/// # Safety
/// `png_ptr` and `info` are live.
unsafe fn process_some_data(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    // Verified (PD1): what the step reads first. With bytes buffered it
    // takes one or more, saves them all, or moves to a later mode, so
    // `png_process_data`'s loop ends.
    let step = with(png_ptr, |p| {
        push::push_step(PushView {
            mode: p.push.mode,
            header: p.mode & HAVE_CHUNK_HEADER != 0,
            idat: p.chunk_name == IDAT,
            sig_bytes: p.read.sig_bytes,
            length: p.push.length,
            idat_size: p.read.idat_size,
            // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
            saved: unsafe { saved(&p.push) }.len(),
            current: p.push.current_len,
            buffer_size: p.push.buffer_size,
        })
    });
    match step {
        PushStep::Sig {
            n,
            after,
            chunk_mode,
        } => {
            // SAFETY: the caller's contract.
            unsafe { read_sig(png_ptr, info, n, after, chunk_mode) };
        }
        PushStep::Save => save_buffer(png_ptr),
        PushStep::ChunkHeader | PushStep::Body { .. } => {
            // SAFETY: the caller's contract.
            unsafe { read_chunk(png_ptr, info, step) };
        }
        PushStep::IdatHeader | PushStep::Data { .. } | PushStep::Crc => {
            // SAFETY: the caller's contract.
            unsafe { read_idat(png_ptr, step) };
        }
        PushStep::Stop => with(png_ptr, |p| p.push.buffer_size = 0),
    }
}

/// `png_push_read_sig`: check `num_to_check` more signature bytes, `after`
/// in all, and move to chunk mode when `chunk_mode` (the step, PD1, from
/// SI2's `push_sig_step`).
///
/// # Safety
/// `png_ptr` and `info` are live.
unsafe fn read_sig(
    png_ptr: *mut PngStruct,
    info: *mut PngInfo,
    num_to_check: usize,
    after: u8,
    chunk_mode: bool,
) {
    let checked = usize::from(with(png_ptr, |p| p.read.sig_bytes));
    let mut got = [0u8; 8];
    // SAFETY: `got` holds 8 bytes and `num_to_check <= 8`.
    unsafe { push_fill_buffer(png_ptr, got.as_mut_ptr(), num_to_check) };
    crate::guard::guard(|| {
        // SAFETY: `info` is live and nothing else borrows it.
        let sig = &mut unsafe { &mut *info }.signature;
        sig[checked..checked + num_to_check].copy_from_slice(&got[..num_to_check]);
    });
    with(png_ptr, |p| p.read.sig_bytes = after);
    let sig = crate::guard::guard(|| {
        // SAFETY: `info` is live.
        unsafe { &*info }.signature
    });
    // Verified (SI1): `png_sig_cmp` over all but the last 4 bytes
    // (`num_to_check - 4` wrapped, as upstream's) tells a file that is not
    // a PNG from one damaged by a text-mode transfer.
    match getval::sig_verdict(&sig, checked, num_to_check) {
        SigVerdict::Match => {}
        SigVerdict::NotPng => fail(png_ptr, c"Not a PNG file"),
        SigVerdict::Corrupted => fail(png_ptr, c"PNG file corrupted by ASCII conversion"),
    }
    if chunk_mode {
        with(png_ptr, |p| p.push.mode = CHUNK_MODE);
    }
}

/// `PNG_HAVE_CHUNK_HEADER`.
const HAVE_CHUNK_HEADER: u32 = 0x100;

/// `png_push_read_chunk`, for the step `ChunkHeader` (read the header
/// first) or `Body` (a header held).
///
/// # Safety
/// `png_ptr` and `info` are live.
unsafe fn read_chunk(png_ptr: *mut PngStruct, info: *mut PngInfo, step: PushStep) {
    // A chunk other than IDAT whose header was held: no callback runs before
    // its save test, so the step's is the test (PD1).
    let mut decided = None;
    match step {
        PushStep::ChunkHeader => {
            // SAFETY: the caller's contract.
            let length = unsafe { read_chunk_header(png_ptr) };
            with(png_ptr, |p| {
                p.push.length = length;
                p.mode |= HAVE_CHUNK_HEADER;
            });
        }
        PushStep::Body {
            idat: false,
            incomplete,
        } => decided = Some(incomplete),
        _ => {}
    }
    let (name, length) = with(png_ptr, |p| (p.chunk_name, p.push.length));
    if name == IDAT {
        with(png_ptr, |p| {
            if p.mode & mode::AFTER_IDAT != 0 {
                p.mode |= mode::HAVE_CHUNK_AFTER_IDAT;
            }
        });
        // The first IDAT means every header chunk has been read.
        let (mode_bits, color_type) = with(png_ptr, |p| {
            (p.mode, p.read.image.map_or(0, |i| i.color_type))
        });
        // Verified (PG1): the gate, and the empty IDAT passed over.
        let gate = dispatch::idat_gate(mode_bits, color_type);
        match gate {
            IdatGate::MissingIhdr => fail(png_ptr, c"Missing IHDR before IDAT"),
            IdatGate::MissingPlte => fail(png_ptr, c"Missing PLTE before IDAT"),
            IdatGate::TooMany | IdatGate::Start => {}
        }
        with(png_ptr, |p| p.push.mode = IDAT_MODE);
        if dispatch::push_idat_continues(mode_bits, length) {
            return;
        }
        with(png_ptr, |p| p.mode |= mode::HAVE_IDAT);
        if gate == IdatGate::TooMany {
            benign_error(png_ptr, c"Too many IDATs found");
        }
    } else if with(png_ptr, |p| p.mode & mode::HAVE_IDAT != 0) {
        // These flags are set consistently for every chunk but IDAT.
        with(png_ptr, |p| {
            p.mode |= mode::HAVE_CHUNK_AFTER_IDAT | mode::AFTER_IDAT
        });
    }
    if name == IHDR {
        if length != 13 {
            fail(png_ptr, c"Invalid IHDR length");
        }
        if save_if_chunk_incomplete(png_ptr, decided) {
            return;
        }
        // SAFETY: the caller's contract.
        unsafe { handle_chunk(png_ptr, info, length) };
    } else if name == IEND {
        if save_if_chunk_incomplete(png_ptr, decided) {
            return;
        }
        // SAFETY: the caller's contract.
        unsafe { handle_chunk(png_ptr, info, length) };
        with(png_ptr, |p| p.push.mode = DONE_MODE);
        have_end(png_ptr, info);
    } else if let keep @ 1.. = with(png_ptr, |p| for_chunk(p, name.to_be_bytes()).unwrap_or(0)) {
        if save_if_chunk_incomplete(png_ptr, decided) {
            return;
        }
        handle_unknown(png_ptr, info, length, i32::from(keep));
        if name == PLTE {
            with(png_ptr, |p| p.mode |= mode::HAVE_PLTE);
        }
    } else if name == IDAT {
        with(png_ptr, |p| {
            p.read.idat_size = length;
            p.push.mode = IDAT_MODE;
        });
        have_info(png_ptr, info);
        // The rows need not be started yet: the application may start them
        // before it feeds the image data (process_idat_data).
        with(png_ptr, |p| p.push.row_have = 0);
        return;
    } else {
        if save_if_chunk_incomplete(png_ptr, decided) {
            return;
        }
        // SAFETY: the caller's contract.
        unsafe { handle_chunk(png_ptr, info, length) };
    }
    with(png_ptr, |p| p.mode &= !HAVE_CHUNK_HEADER);
}

/// `png_push_read_IDAT`, for the step `IdatHeader` (read the header first),
/// `Data` (its first piece of image data) or `Crc` (the chunk's CRC).
///
/// # Safety
/// `png_ptr` is live.
unsafe fn read_idat(png_ptr: *mut PngStruct, step: PushStep) {
    // The step's piece (PD1), from the save buffer or the application's.
    let mut first = None;
    if let PushStep::Data { from_save, n } = step {
        first = Some((from_save, n));
    }
    if step == PushStep::IdatHeader {
        let mut length = [0u8; 4];
        // SAFETY: `length` holds 4 bytes.
        unsafe { push_fill_buffer(png_ptr, length.as_mut_ptr(), 4) };
        let size = u32::from_be_bytes(length);
        if size > 0x7fff_ffff {
            fail(png_ptr, c"PNG unsigned integer out of range");
        }
        let mut tag = [0u8; 4];
        with(png_ptr, |p| {
            p.push.length = size;
            p.read.crc = 0;
        });
        // SAFETY: `tag` holds 4 bytes.
        unsafe { crc_read(png_ptr, tag.as_mut_ptr(), 4) };
        let name = u32::from_be_bytes(tag);
        with(png_ptr, |p| {
            p.chunk_name = name;
            p.mode |= HAVE_CHUNK_HEADER;
        });
        if name != IDAT {
            with(png_ptr, |p| p.push.mode = CHUNK_MODE);
            if !with(png_ptr, |p| p.read.zstream_ended) {
                fail(png_ptr, c"Not enough compressed data");
            }
            return;
        }
        with(png_ptr, |p| p.read.idat_size = size);
    }
    // The saved bytes first, then the application's. A range, not an array iterator: no value with a drop is live where a callback can jump (guard.rs).
    for pass in 0..2u8 {
        let from_save = pass == 0;
        let take = with(png_ptr, |p| {
            let n = match first {
                Some((source, n)) if source == from_save => n,
                // The step's piece is the application's: nothing is saved.
                Some((false, _)) => return None,
                _ => {
                    let have = if from_save {
                        // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
                        unsafe { saved(&p.push) }.len()
                    } else {
                        p.push.current_len
                    };
                    // A pause (`buffer_size` 0) stops here: the application was told the rest of its buffer is unused.
                    getval::idat_piece(have, p.read.idat_size, p.push.buffer_size)?
                }
            };
            let ptr = if from_save {
                // SAFETY: the save block is live (the fence frees it only outside this call), and no `&mut` to its bytes is live.
                unsafe { saved(&p.push) }.as_ptr()
            } else {
                p.push.current
            };
            Some((ptr, n))
        });
        let Some((ptr, n)) = take else { continue };
        if ptr.is_null() {
            // The application passed NULL with a length: libpng's check in
            // png_process_IDAT_data, before any slice of it is made.
            fail(png_ptr, c"No IDAT data (internal error)");
        }
        // SAFETY: `ptr` is valid for `n` bytes (the save buffer or the
        // application's), and stays so through the call: the save buffer is
        // pinned, and the application's belongs to `png_process_data`.
        let bytes = unsafe { std::slice::from_raw_parts(ptr, n) };
        with(png_ptr, |p| calculate_crc(p, bytes));
        if from_save {
            pin_save(png_ptr);
        }
        // SAFETY: as above.
        unsafe { process_idat_data(png_ptr, ptr, n) };
        if from_save {
            // SAFETY: `png_ptr` is live and nothing droppable is live.
            unsafe { unpin_save(png_ptr) };
        }
        with(png_ptr, |p| {
            p.read.idat_size = p
                .read
                .idat_size
                .saturating_sub(u32::try_from(n).unwrap_or(0));
            p.push.buffer_size = p.push.buffer_size.saturating_sub(n);
            if from_save {
                // A pause inside a callback may have moved the saved bytes.
                p.push.save_pos = getval::save_advance(p.push.save_pos, p.push.save_len, n);
            } else {
                let (advance, left) = getval::current_advance(p.push.current_len, n);
                // SAFETY: `advance` is at most `current_len`, which a pause
                // in the callback only shrinks.
                p.push.current = unsafe { p.push.current.add(advance) };
                p.push.current_len = left;
            }
        });
    }
    // The step `Crc` found the CRC buffered; once the step's pieces used the
    // chunk up, it is tested now.
    let crc = step == PushStep::Crc
        || (with(png_ptr, |p| p.read.idat_size) == 0 && !save_if_less_than(png_ptr, 4));
    if crc {
        // SAFETY: `png_ptr` is live.
        unsafe { crc_finish(png_ptr, 0) };
        with(png_ptr, |p| {
            p.mode &= !HAVE_CHUNK_HEADER;
            p.mode |= mode::AFTER_IDAT;
            if p.read.zstream_claimed {
                if let Some(z) = p.read.inflater.as_mut() {
                    z.detach();
                }
                p.read.zstream_claimed = false;
            }
        });
    }
}

/// `png_process_IDAT_data`: give zlib `len` bytes of IDAT data and deliver
/// the rows it completes.
///
/// # Safety
/// `ptr` is valid for reads of `len` bytes through the call; `png_ptr` is a
/// live read struct.
unsafe fn process_idat_data(png_ptr: *mut PngStruct, ptr: *const u8, len: usize) {
    // Rows not started have no row buffer: libpng hands zlib a NULL output
    // pointer, which zlib refuses with Z_STREAM_ERROR, and as no row is
    // expected that ends the image data with a warning.
    let unstarted = with(png_ptr, |p| p.read.rows.is_none() && !p.read.zstream_ended);
    if unstarted {
        with(png_ptr, |p| {
            p.read.zstream_ended = true;
            p.read.zstream_claimed = false;
        });
        raise_warning(png_ptr, c"Truncated compressed data in IDAT");
        return;
    }
    with(png_ptr, |p| {
        if let Some(z) = p.read.inflater.as_mut() {
            // SAFETY: the caller's contract.
            unsafe { z.input_from(ptr, len) };
        }
    });
    loop {
        let (more, ended) = with(png_ptr, |p| {
            (
                p.read.inflater.as_ref().is_some_and(|z| z.unconsumed() > 0),
                p.read.zstream_ended,
            )
        });
        if !more || ended {
            break;
        }
        // Somewhere for zlib to put its output, even when none is expected:
        // the rest of the row, always inside the row buffer (theorem IW1).
        let (out, room) = with(png_ptr, |p| {
            let need = p.read.rows.as_ref().map_or(0, |r| r.row_bytes() + 1);
            // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            let (row_buf, _) = unsafe { p.read.bufs.slices() };
            let (at, room) = zlib::push_idat_window(row_buf.len(), need, p.push.row_have);
            let tail = row_buf.get_mut(at..).unwrap_or_default();
            (tail.as_mut_ptr(), room)
        });
        // zlib may call the application's allocator inside `inflate`, so the
        // call holds a borrow of the stream alone, as `read.rs` does, and not
        // of the whole struct.
        // SAFETY: `png_ptr` is live, and the borrow ends with the call.
        let inflater = unsafe { (*png_ptr).read.inflater.as_mut() };
        let (ret, written) = match inflater {
            // SAFETY: `out` is the row buffer's tail, `room` bytes, unused by
            // anything else during the call.
            Some(z) => unsafe { z.inflate_flush(out, room, crate::zlib::Z_SYNC_FLUSH) },
            None => (cg_libpng_core::zlib::Z_STREAM_ERROR, 0),
        };
        // SAFETY: `png_ptr` is live and nothing droppable is live.
        unsafe { crate::zlib::raise_inflater_note(png_ptr) };
        // The count clamped to the window, which zlib's contract says it
        // never exceeds (theorem IA1).
        with(png_ptr, |p| {
            p.push.row_have = zlib::push_idat_have(p.push.row_have, written, room);
        });
        // Verified (PI1): upstream's test for the end of the image; with no
        // rows started no row is expected.
        let (past_image, have, need) = with(png_ptr, |p| {
            let rows = p.read.rows.as_ref();
            (
                rows.is_none_or(|r| interlace::push_past_image(r.row_number, r.num_rows, r.pass)),
                p.push.row_have,
                rows.map_or(0, |r| r.row_bytes() + 1),
            )
        });
        let outcome = zlib::push_idat_outcome(ret, past_image, have, need);
        let end_stream = |p: &mut PngStruct| {
            p.read.zstream_ended = true;
            p.read.zstream_claimed = false;
        };
        match outcome {
            PushIdat::Truncated => {
                with(png_ptr, end_stream);
                raise_warning(png_ptr, c"Truncated compressed data in IDAT");
                return;
            }
            PushIdat::Checksum => {
                with(png_ptr, end_stream);
                benign_error(png_ptr, c"IDAT: ADLER32 checksum mismatch");
                return;
            }
            PushIdat::Failed => {
                with(png_ptr, end_stream);
                fail(png_ptr, c"Decompression error in IDAT");
            }
            PushIdat::Extra => {
                raise_warning(png_ptr, c"Extra compressed data in IDAT");
                with(png_ptr, end_stream);
                return;
            }
            PushIdat::Row => {
                // SAFETY: `png_ptr` is live.
                unsafe { process_row(png_ptr) };
                // The next row starts at the top of the buffer, whatever
                // width the pass change gives it.
                with(png_ptr, |p| p.push.row_have = 0);
            }
            PushIdat::More => {}
        }
        if ret == Z_STREAM_END {
            with(png_ptr, |p| p.read.zstream_ended = true);
        }
    }
    // What zlib was not given or did not take. With no stream at all (the
    // rows were never started, and no compressed chunk made one), none of
    // the `len` bytes went anywhere: libpng sets `avail_in` either way and
    // warns on what is left.
    let left = with(png_ptr, |p| {
        p.read.inflater.as_ref().map_or(len, |z| z.unconsumed())
    });
    if left > 0 {
        raise_warning(png_ptr, c"Extra compression data in IDAT");
    }
}

/// `png_push_process_row`: unfilter and transform the row zlib completed
/// and hand the rows it makes to the application.
///
/// # Safety
/// `png_ptr` is a live read struct with its rows started.
unsafe fn process_row(png_ptr: *mut PngStruct) {
    let unfiltered = with(png_ptr, |p| {
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (row_buf, prev_row) = unsafe { p.read.bufs.slices() };
        p.read.rows.as_ref().map(|r| r.unfilter(row_buf, prev_row))
    });
    if matches!(unfiltered, Some(Err(_))) {
        fail(png_ptr, cg_libpng_core::read::BadFilter::MESSAGE);
    }
    let any = with(png_ptr, |p| p.pending.transformations != 0);
    if let Err(message) = apply_transforms(png_ptr, any) {
        fail(png_ptr, message);
    }
    let (interlaced, handling, pass, iwidth, depth, packswap, height) = with(png_ptr, |p| {
        let r = p.read.rows.as_ref();
        (
            p.pending.interlaced,
            p.pending.transformations & cg_libpng_core::rtran::flag::INTERLACE != 0,
            r.map_or(0, |r| r.pass),
            r.map_or(0, |r| r.iwidth),
            r.map_or(0, |r| r.transformed_pixel_depth),
            p.pending.transformations & cg_libpng_core::rtran::flag::PACKSWAP != 0,
            r.map_or(0, |r| r.height),
        )
    });
    // Verified (PR1): the spread gate and the runs of upstream's `switch`:
    // for each pass, the rows that hold new data, then those generated from
    // them, and the empty passes that follow.
    let (spread, runs) = interlace::push_row_runs(interlaced && handling, pass, height);
    // Expand interlaced rows to full size.
    if spread {
        with(png_ptr, |p| {
            // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            let (row_buf, _) = unsafe { p.read.bufs.slices() };
            if let Some(row) = row_buf.get_mut(1..) {
                interlace::spread_pass_row(row, iwidth, depth, pass, packswap);
            }
        });
    }
    // Each run hands rows on while the reader is still in its pass, as
    // upstream's loops test `png_ptr->pass`.
    for (pass_is, count, real) in runs {
        for _ in 0..count {
            if cur_pass(png_ptr) != pass_is {
                break;
            }
            have_row(png_ptr, real);
            finish_row(png_ptr);
        }
    }
}

fn cur_pass(png_ptr: *mut PngStruct) -> usize {
    with(png_ptr, |p| p.read.rows.as_ref().map_or(0, |r| r.pass))
}

/// `png_read_push_finish_row`. It differs from the sequential reader's in
/// skipping the passes a narrow image lacks even when the application asked
/// for interlace handling, where the sequential reader walks their rows.
fn finish_row(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        let handling = p.pending.transformations & cg_libpng_core::rtran::flag::INTERLACE != 0;
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (_, prev_row) = unsafe { p.read.bufs.slices() };
        let Some(r) = p.read.rows.as_mut() else {
            return;
        };
        r.row_number += 1;
        if r.row_number < r.num_rows || !r.interlaced {
            return;
        }
        r.row_number = 0;
        let n = interlace::rowbytes(r.pixel_depth, r.width) + 1;
        let n = n.min(prev_row.len());
        prev_row[..n].fill(0);
        // Verified (PN1): the pass walk.
        (r.pass, r.iwidth, r.num_rows) =
            interlace::push_next_pass(r.width, r.height, r.pass, r.iwidth, r.num_rows, handling);
    });
}

/// `png_push_have_info`.
fn have_info(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    if let Some(callback) = with(png_ptr, |p| p.push.info_fn) {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { callback.call(png_ptr, info) };
    }
}

/// `png_push_have_end`.
fn have_end(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    if let Some(callback) = with(png_ptr, |p| p.push.end_fn) {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { callback.call(png_ptr, info) };
    }
}

/// `png_push_have_row`: the row callback gets the row, or NULL for a row the
/// interlace expansion generates from earlier ones.
fn have_row(png_ptr: *mut PngStruct, real: bool) {
    let call = with(png_ptr, |p| {
        let row = if real {
            p.read.bufs.row_ptr()
        } else {
            std::ptr::null_mut()
        };
        let (number, pass) = p
            .read
            .rows
            .as_ref()
            .map_or((0, 0), |r| (r.row_number, r.pass));
        p.push.row_fn.map(|f| (f, row, number, pass))
    });
    if let Some((callback, row, number, pass)) = call {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { callback.call(png_ptr, row, number, c_int::try_from(pass).unwrap_or(0)) };
    }
}

/// `png_progressive_combine_row`: merge the new row into the application's
/// `old_row`, the blocky way. `new_row` is only a flag: NULL for a row the
/// callback got empty.
///
/// # Safety
/// `png_ptr` is NULL or a live read struct; `old_row` is valid for a row.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_progressive_combine_row(
    png_ptr: *const PngStruct,
    old_row: *mut u8,
    new_row: *const u8,
) {
    let png_ptr = crate::guard::guard(|| png_ptr);
    if png_ptr.is_null() || new_row.is_null() || old_row.is_null() {
        return;
    }
    combine(png_ptr.cast_mut(), old_row, true);
}

/// `png_set_progressive_read_fn`: the pointer the callbacks get back
/// (`png_get_progressive_ptr`), and the callbacks for the header, each row
/// and the end.
///
/// # Safety
/// `png_ptr` is NULL or a live read struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_progressive_read_fn(
    png_ptr: *mut PngStruct,
    progressive_ptr: *mut std::ffi::c_void,
    info_fn: Option<InfoFn>,
    row_fn: Option<RowFn>,
    end_fn: Option<InfoFn>,
) {
    if png_ptr.is_null() {
        return;
    }
    let had_writer = with(png_ptr, |p| {
        p.push.info_fn = info_fn.map(App::new);
        p.push.row_fn = row_fn.map(App::new);
        p.push.end_fn = end_fn.map(App::new);
        p.push.active = true;
        // `png_set_read_fn` with the push function.
        p.io_ptr = progressive_ptr;
        p.read_fn = Hook::User(App::<crate::state::RwFn>::new(push_fill_buffer));
        let had_writer = p.write_fn.is_set();
        p.write_fn = Hook::Unset;
        p.flush_fn = Hook::Unset;
        had_writer
    });
    if had_writer {
        raise_warning(png_ptr, crate::io::BOTH_FNS);
    }
}

/// `png_get_progressive_ptr`: the pointer `png_set_progressive_read_fn` was
/// given.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_progressive_ptr(
    png_ptr: *const PngStruct,
) -> *mut std::ffi::c_void {
    crate::guard::guard(|| {
        if png_ptr.is_null() {
            return std::ptr::null_mut();
        }
        // One field through the pointer, as png_get_io_ptr.
        // SAFETY: `png_ptr` is a live png_struct; one field.
        unsafe { (*png_ptr).io_ptr }
    })
}

#[cfg(test)]
mod tests {
    //! PD1 end to end: streams with empty IDATs, fed whole and one byte at a
    //! time, end each call and give the same rows.

    use std::cell::RefCell;
    use std::ptr::null_mut;

    use super::*;
    use crate::lifecycle::{
        png_create_info_struct, png_create_read_struct, png_destroy_read_struct,
    };
    use crate::rows::png_start_read_image;
    use crate::testutil::{chunk, jumping, zlib_stored};
    use crate::version::VER;

    /// The rows the callback got: number, pass and bytes.
    type Rows = Vec<(u32, c_int, Vec<u8>)>;

    thread_local! {
        /// The rows the callback got and whether the end callback ran.
        static SEEN: RefCell<(Rows, bool)> = const { RefCell::new((Vec::new(), false)) };
    }

    /// # Safety
    /// `png` is the live struct reading progressively.
    unsafe extern "C-unwind" fn start(png: *mut PngStruct, _info: *mut PngInfo) {
        // SAFETY: the library gives the callback its live struct.
        unsafe { png_start_read_image(png) };
    }

    /// # Safety
    /// `row` is NULL or holds the 3 bytes of a row of the test image.
    unsafe extern "C-unwind" fn row(_png: *mut PngStruct, row: *mut u8, n: u32, pass: c_int) {
        let bytes = if row.is_null() {
            Vec::new()
        } else {
            // SAFETY: the test image's rows are 3 bytes.
            unsafe { std::slice::from_raw_parts(row, 3) }.to_vec()
        };
        SEEN.with(|s| s.borrow_mut().0.push((n, pass, bytes)));
    }

    extern "C-unwind" fn end(_png: *mut PngStruct, _info: *mut PngInfo) {
        SEEN.with(|s| s.borrow_mut().1 = true);
    }

    /// A 3 x 2 gray image whose zlib stream is cut into IDATs at `cuts`
    /// (an empty IDAT where two cuts meet), with `empty_after` empty IDATs
    /// after the data.
    fn image(cuts: &[usize], empty_after: usize) -> Vec<u8> {
        let stream = zlib_stored(&[0, 1, 2, 3, 0, 4, 5, 6]);
        let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
        png.extend(chunk(b"IHDR", &[0, 0, 0, 3, 0, 0, 0, 2, 8, 0, 0, 0, 0]));
        let mut at = 0;
        for &cut in cuts {
            png.extend(chunk(b"IDAT", &stream[at..cut]));
            at = cut;
        }
        png.extend(chunk(b"IDAT", &stream[at..]));
        for _ in 0..empty_after {
            png.extend(chunk(b"IDAT", &[]));
        }
        png.extend(chunk(b"IEND", &[]));
        png
    }

    /// Feed `file` in pieces of `step` bytes; the rows, whether the end was
    /// reached, and the error raised, if any.
    fn feed(file: &[u8], step: usize) -> (Rows, bool, Result<(), String>) {
        SEEN.with(|s| *s.borrow_mut() = (Vec::new(), false));
        // SAFETY: `VER` is NUL-terminated and there are no handlers.
        let png = unsafe { png_create_read_struct(VER.as_ptr(), null_mut(), None, None) };
        // SAFETY: `png` is live.
        let info = unsafe { png_create_info_struct(png) };
        // SAFETY: `png` is live; the callbacks are ours.
        unsafe { png_set_progressive_read_fn(png, null_mut(), Some(start), Some(row), Some(end)) };
        let pieces = file.chunks(step);
        let outcome = jumping(png, || {
            for piece in pieces {
                // SAFETY: both are live; the piece is valid for its length and only read.
                unsafe { png_process_data(png, info, piece.as_ptr().cast_mut(), piece.len()) };
            }
        });
        // SAFETY: both were made above and are freed once.
        unsafe { png_destroy_read_struct(&mut { png }, &mut { info }, null_mut()) };
        let (rows, ended) = SEEN.with(|s| std::mem::take(&mut *s.borrow_mut()));
        (rows, ended, outcome)
    }

    fn want() -> Rows {
        vec![(0, 0, vec![1, 2, 3]), (1, 0, vec![4, 5, 6])]
    }

    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn one_idat_whole_and_one_byte_at_a_time() {
        let file = image(&[], 0);
        for step in [1, 2, 3, 7, 8, 12, file.len()] {
            assert_eq!(feed(&file, step), (want(), true, Ok(())), "step {step}");
        }
    }

    /// CVE-2014-0333: an empty IDAT after the image data, two of them, and
    /// one between two pieces of the data, each read past to the end.
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn an_empty_idat_is_read_past_whole_and_one_byte_at_a_time() {
        for (cuts, empty_after) in [(&[][..], 1), (&[][..], 2), (&[5, 5][..], 0), (&[0][..], 0)] {
            let file = image(cuts, empty_after);
            for step in [1, 4, 5, 12, 13, file.len()] {
                assert_eq!(
                    feed(&file, step),
                    (want(), true, Ok(())),
                    "cuts {cuts:?}, {empty_after} after, step {step}"
                );
            }
        }
    }

    /// Bytes after IEND end the call: the reader is done, and drops them.
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn bytes_after_the_end_end_the_call() {
        let mut file = image(&[], 1);
        file.extend_from_slice(&[0x55; 9]);
        for step in [1, 3, 9, file.len()] {
            assert_eq!(feed(&file, step), (want(), true, Ok(())), "step {step}");
        }
    }

    /// A stream cut short ends every call, one byte at a time, with the rows
    /// so far and no end.
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn a_stream_cut_short_ends_every_call() {
        let file = image(&[5, 5], 1);
        for cut in 0..file.len() {
            let (rows, ended, outcome) = feed(&file[..cut], 1);
            assert_eq!(outcome, Ok(()), "cut at {cut}");
            assert!(!ended, "cut at {cut}");
            assert!(rows.len() <= 2, "cut at {cut}");
        }
    }
}
