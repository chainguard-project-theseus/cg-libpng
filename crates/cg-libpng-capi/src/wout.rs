//! Writing the stream: the application's write callback, chunk framing, the
//! zlib streams of the image data and of compressed text.
//!
//! Upstream: pngwio.c and, in pngwutil.c, `png_write_chunk_*`,
//! `png_deflate_claim`, `png_text_compress` and `png_compress_IDAT`.
//!
//! Every function here may end in `png_error`, which jumps over the frames
//! beneath it. They hold no value that needs dropping when they call a
//! callback or raise an error: what they build lives in the png_struct and
//! is reached through raw pointers.

use std::ffi::{CStr, c_int, c_uint, c_void};

use cg_libpng_core::chunk::crc32_update;
use cg_libpng_core::crc;
use cg_libpng_core::ihdr::UINT_31_MAX;
use cg_libpng_core::wzlib::{self, Settings};
use cg_libpng_core::zlib::{Z_MEM_ERROR, Z_OK, Z_STREAM_END, Z_STREAM_ERROR};

use crate::call_out::stdio;
use crate::error::{fail, raise_warning};
use crate::read::IDAT;
use crate::state::{Hook, PngStruct, io, mode};
use crate::util::with;
use crate::wbuf_mem::{Piece, Slot, free_pieces, fresh_block, push_piece};
use crate::zlib::{Deflater, Z_FINISH, Z_NO_FLUSH};

/// `png_write_data`: `len` bytes to the stream, through the application's
/// callback, else stdio.
///
/// # Safety
/// `png_ptr` is a live write struct, and `data` is valid for `len` bytes of
/// reads.
pub(crate) unsafe fn write_data(png_ptr: *mut PngStruct, data: *const u8, len: usize) {
    // SAFETY: the caller's contract; the copy ends before the callback.
    let (hook, io_ptr) = unsafe { with(png_ptr, |p| (p.write_fn, p.io_ptr)) };
    match hook {
        Hook::User(write) => {
            // SAFETY: the application's callback, called as the C API
            // defines. It takes the buffer non-const but must not write it.
            unsafe { write.call(png_ptr, data.cast_mut(), len) };
        }
        Hook::Default => {
            // SAFETY: `io_ptr` is the `FILE *` the application gave
            // png_init_io, as the C API requires, and `data` holds `len`
            // bytes.
            let put = unsafe { stdio::pngrs_fwrite(data.cast::<c_void>(), 1, len, io_ptr) };
            if put != len {
                fail(png_ptr, c"Write Error");
            }
        }
        Hook::Memory => {
            // SAFETY: the caller's contract; the io pointer is the display.
            unsafe { crate::simplified_write::memory_write(png_ptr, data, len) };
        }
        Hook::Unset => fail(png_ptr, c"Call to NULL write function"),
    }
}

/// `png_calculate_crc`: run `bytes` through the chunk's CRC, unless the
/// application asked for that CRC to be ignored.
fn calculate_crc(p: &mut PngStruct, bytes: &[u8]) {
    // Verified (CR1): upstream's test.
    let compute = crc::calculates(p.chunk_name, p.crc_critical, p.crc_ancillary);
    if compute && !bytes.is_empty() {
        p.write.crc = crc32_update(p.write.crc, bytes);
    }
}

/// `png_write_sig`: the signature bytes not yet written.
///
/// # Safety
/// `png_ptr` is a live write struct.
pub(crate) unsafe fn write_sig(png_ptr: *mut PngStruct) {
    // SAFETY: the callback has not run; nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::WRITING | io::SIGNATURE) };
    const SIGNATURE: [u8; 8] = [137, 80, 78, 71, 13, 10, 26, 10];
    // SAFETY: the caller's contract.
    let skip = unsafe { with(png_ptr, |p| usize::from(p.read.sig_bytes).min(8)) };
    // SAFETY: the skipped bytes are inside the 8-byte array.
    let rest = unsafe { SIGNATURE.as_ptr().add(skip) };
    // SAFETY: `rest` is valid for the `8 - skip` bytes that follow it.
    unsafe { write_data(png_ptr, rest, 8 - skip) };
    // SAFETY: the callback has returned.
    unsafe {
        with(png_ptr, |p| {
            if p.read.sig_bytes < 3 {
                p.mode |= mode::HAVE_SIGNATURE;
            }
        })
    };
}

/// `png_write_chunk_header`: the length and the name, and the CRC started
/// over the name.
///
/// # Safety
/// `png_ptr` is a live write struct.
pub(crate) unsafe fn write_chunk_header(png_ptr: *mut PngStruct, name: u32, length: u32) {
    let mut buf = [0u8; 8];
    // SAFETY: nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::WRITING | io::CHUNK_HDR) };
    buf[..4].copy_from_slice(&length.to_be_bytes());
    buf[4..].copy_from_slice(&name.to_be_bytes());
    // SAFETY: `buf` is valid for 8 bytes of reads.
    unsafe { write_data(png_ptr, buf.as_ptr(), 8) };
    // SAFETY: the callback has returned.
    unsafe {
        with(png_ptr, |p| {
            p.chunk_name = name;
            p.write.crc = 0;
            calculate_crc(p, &name.to_be_bytes());
            p.io_state = io::WRITING | io::CHUNK_DATA;
        })
    };
}

/// `png_write_chunk_data`: the data of the chunk, and the CRC over it,
/// after the callback has seen it.
///
/// # Safety
/// `png_ptr` is a live write struct, and `data` is valid for `len` bytes of
/// reads.
pub(crate) unsafe fn write_chunk_data(png_ptr: *mut PngStruct, data: *const u8, len: usize) {
    if data.is_null() || len == 0 {
        return;
    }
    // SAFETY: the caller's contract.
    unsafe { write_data(png_ptr, data, len) };
    // SAFETY: `data` holds `len` bytes; the callback has returned.
    let bytes = unsafe { std::slice::from_raw_parts(data, len) };
    // SAFETY: the callback has returned.
    unsafe { with(png_ptr, |p| calculate_crc(p, bytes)) };
}

/// `png_write_chunk_end`: the CRC.
///
/// # Safety
/// `png_ptr` is a live write struct.
pub(crate) unsafe fn write_chunk_end(png_ptr: *mut PngStruct) {
    // SAFETY: nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::WRITING | io::CHUNK_CRC) };
    // SAFETY: the caller's contract.
    let crc = unsafe { with(png_ptr, |p| p.write.crc) }.to_be_bytes();
    // SAFETY: `crc` is valid for 4 bytes of reads.
    unsafe { write_data(png_ptr, crc.as_ptr(), 4) };
}

/// `png_write_complete_chunk`: a whole chunk from `data`.
///
/// # Safety
/// `png_ptr` is a live write struct, and `data` is valid for `len` bytes of
/// reads (or NULL when `len` is 0).
pub(crate) unsafe fn write_complete_chunk(
    png_ptr: *mut PngStruct,
    name: u32,
    data: *const u8,
    len: usize,
) {
    let length = match u32::try_from(len) {
        Ok(n) if n <= UINT_31_MAX => n,
        _ => fail(png_ptr, c"length exceeds PNG maximum"),
    };
    // SAFETY: the caller's contract.
    unsafe { write_chunk_header(png_ptr, name, length) };
    // SAFETY: the caller's contract.
    unsafe { write_chunk_data(png_ptr, data, len) };
    // SAFETY: the caller's contract.
    unsafe { write_chunk_end(png_ptr) };
}

/// `png_deflate_claim`: take the compressor for `owner`, which will deflate
/// `data_size` bytes. Returns the zlib code; on failure the stream's message
/// says why.
///
/// # Safety
/// `png_ptr` is a live write struct.
pub(crate) unsafe fn deflate_claim(png_ptr: *mut PngStruct, owner: u32, data_size: u64) -> c_int {
    // SAFETY: the caller's contract.
    let busy = unsafe { with(png_ptr, |p| p.write.zowner) };
    if busy != 0 {
        // A release build warns and, unless IDAT holds the stream, takes it.
        let mut msg = [0u8; 64];
        let text = format_busy(owner, busy, &mut msg);
        raise_warning(png_ptr, text);
        if busy == IDAT {
            // SAFETY: the callback has returned.
            unsafe {
                with(png_ptr, |p| {
                    p.write
                        .deflater
                        .get_or_insert_with(|| Deflater::new(png_ptr))
                        .set_message(c"in use by IDAT");
                })
            };
            return Z_STREAM_ERROR;
        }
        // SAFETY: the callback has returned.
        unsafe { with(png_ptr, |p| p.write.zowner = 0) };
    }
    // SAFETY: the callback has returned.
    let (params, d) = unsafe {
        with(png_ptr, |p| {
            // `claim_params` (verified, DC1): the owner's settings, the
            // window for the data and the strategy.
            let w = &p.write;
            let params = wzlib::claim_params(
                owner == IDAT,
                Settings {
                    level: w.level,
                    method: w.method,
                    window_bits: w.window_bits,
                    mem_level: w.mem_level,
                },
                Settings {
                    level: w.text_level,
                    method: w.text_method,
                    window_bits: w.text_window_bits,
                    mem_level: w.text_mem_level,
                },
                w.strategy,
                // `png_ptr->do_filter != PNG_FILTER_NONE`
                w.do_filter != 0x08,
                p.pending.zlib_text_strategy,
                data_size,
            );
            let d = std::ptr::from_mut(
                p.write
                    .deflater
                    .get_or_insert_with(|| Deflater::new(png_ptr)),
            );
            (params, d)
        })
    };
    // Claiming ends the earlier stream and makes a new one, both through the
    // application's hooks, so it runs outside `with`.
    // SAFETY: `d` points into the live struct, which nothing borrows now.
    let ret = unsafe { (*d).claim(&params) };
    // SAFETY: as above; nothing droppable is live.
    unsafe { crate::zlib::raise_deflater_note(png_ptr) };
    // SAFETY: as above.
    unsafe {
        with(png_ptr, |p| {
            if ret == Z_OK {
                p.write.zowner = owner;
            } else if let Some(d) = p.write.deflater.as_mut() {
                d.error_message(ret);
            }
        })
    };
    ret
}

/// "XXXX: YYYY using zstream", the message of a claim made while another
/// chunk holds the stream.
fn format_busy(owner: u32, holder: u32, buf: &mut [u8; 64]) -> &CStr {
    buf[..4].copy_from_slice(&owner.to_be_bytes());
    buf[4] = b':';
    buf[5] = b' ';
    buf[6..10].copy_from_slice(&holder.to_be_bytes());
    let tail = b" using zstream";
    buf[10..10 + tail.len()].copy_from_slice(tail);
    buf[10 + tail.len()] = 0;
    CStr::from_bytes_until_nul(&buf[..]).unwrap_or(c"")
}

/// The size of the first block of compressed text, upstream's
/// `compression_state::output`, which is on the caller's stack.
pub(crate) const FIRST_OUT: usize = 1024;

/// `png_text_compress`: deflate `len` bytes at `input`, for a chunk that has
/// `prefix_len` bytes before the compressed data. The output fills `first`
/// (the caller's stack, as upstream's `output[1024]`), then pieces from the
/// hooks linked from `write.pieces_head`, each taken only when the one before
/// is full; `write.compressed_len` is the total, of which the first
/// `min(total, FIRST_OUT)` bytes are in `first`. Returns the zlib code,
/// `Z_OK` for success.
///
/// # Safety
/// `png_ptr` is a live write struct, and `input` is valid for `len` bytes of
/// reads (or NULL when `len` is 0).
pub(crate) unsafe fn text_compress(
    png_ptr: *mut PngStruct,
    chunk_name: u32,
    input: *const u8,
    len: usize,
    prefix_len: u32,
    first: &mut [u8; FIRST_OUT],
) -> c_int {
    // SAFETY: the caller's contract.
    let ret = unsafe { deflate_claim(png_ptr, chunk_name, len as u64) };
    if ret != Z_OK {
        return ret;
    }
    let slice: &[u8] = if len == 0 || input.is_null() {
        &[]
    } else {
        // SAFETY: the caller's contract.
        unsafe { std::slice::from_raw_parts(input, len) }
    };
    // SAFETY: the caller's contract; the reference ends with the closure.
    let zbuf = unsafe { with(png_ptr, |p| p.write.zbuffer_size.max(1)) };
    // An earlier chunk's pieces are freed first.
    // SAFETY: the caller's contract; nothing droppable is live.
    unsafe { free_pieces(png_ptr) };
    let mut rest = slice;
    let mut total: u64 = 0;
    let mut first_used = 0;
    // The piece being filled and the bytes of it used.
    let mut piece: Option<(Piece, usize)> = None;
    let mut ret;
    loop {
        // A new piece only when the output so far is full, as upstream
        // allocates only at `avail_out == 0`.
        let full = match piece {
            None => first_used == FIRST_OUT,
            Some((_, used)) => used == zbuf,
        };
        if full {
            // SAFETY: as above.
            let Some(p) = (unsafe { push_piece(png_ptr, zbuf) }) else {
                ret = Z_MEM_ERROR;
                break;
            };
            piece = Some((p, 0));
        }
        // Z_FINISH once `deflate` is given all the input, as upstream's
        // `input_len > 0 ? Z_NO_FLUSH : Z_FINISH`.
        let flush = if rest.len() > c_uint::MAX as usize {
            Z_NO_FLUSH
        } else {
            Z_FINISH
        };
        let mut deflate_once = |p: &mut PngStruct| {
            let Some(d) = p.write.deflater.as_mut() else {
                return (Z_STREAM_ERROR, 0);
            };
            let step = match piece {
                None => d.step(rest, &mut first[first_used..], flush),
                Some((pc, used)) => {
                    let mut window = pc.room(zbuf);
                    // SAFETY: the piece was made by `push_piece` and nothing
                    // else names its bytes; it stays until `free_pieces`.
                    let room = unsafe { window.as_mut_slice() };
                    d.step(rest, &mut room[used..], flush)
                }
            };
            rest = rest.get(step.consumed..).unwrap_or(&[]);
            (step.ret, step.produced)
        };
        // SAFETY: as above; the reference ends with the closure.
        let (r, produced) = unsafe { with(png_ptr, &mut deflate_once) };
        match &mut piece {
            None => first_used += produced,
            Some((pc, used)) => {
                *used += produced;
                pc.set_used(*used);
            }
        }
        ret = r;
        total += produced as u64;
        if wzlib::compressed_over(prefix_len, total) {
            ret = Z_MEM_ERROR;
            break;
        }
        if ret != Z_OK {
            break;
        }
    }
    let finish_chunk = |p: &mut PngStruct| {
        p.write.compressed_len = usize::try_from(total).unwrap_or(usize::MAX);
        let Some(d) = p.write.deflater.as_mut() else {
            return Z_STREAM_ERROR;
        };
        if !wzlib::compressed_fits(prefix_len, total) {
            d.set_message(c"compressed data too long");
            ret = Z_MEM_ERROR;
        } else {
            d.error_message(ret);
        }
        // Free the stream for the next chunk or the image data.
        p.write.zowner = 0;
        if ret == Z_STREAM_END && rest.is_empty() {
            wzlib::optimize_cmf(&mut first[..first_used], len as u64);
            Z_OK
        } else {
            ret
        }
    };
    // SAFETY: as above.
    unsafe { with(png_ptr, finish_chunk) }
}

/// The message of the compressor, as `png_zstream_error` left it.
///
/// # Safety
/// `png_ptr` is a live write struct.
pub(crate) unsafe fn zstream_message(png_ptr: *mut PngStruct) -> &'static CStr {
    // SAFETY: the caller's contract.
    unsafe {
        with(png_ptr, |p| {
            p.write
                .deflater
                .as_mut()
                .map_or(c"", |d| d.error_message(Z_STREAM_ERROR))
        })
    }
}

/// `png_compress_IDAT`: deflate `len` bytes at `input` into the stream of
/// IDAT chunks, with `flush` as `deflate` takes it.
///
/// # Safety
/// `png_ptr` is a live write struct, and `input` is valid for `len` bytes of
/// reads (or NULL when `len` is 0).
pub(crate) unsafe fn compress_idat(
    png_ptr: *mut PngStruct,
    input: *const u8,
    len: usize,
    flush: c_int,
) {
    // SAFETY: the caller's contract.
    let first = unsafe { with(png_ptr, |p| p.write.zowner != IDAT) };
    if first {
        // SAFETY: the callback has returned.
        let size = unsafe { image_size(png_ptr) };
        // The buffer is one chunk of output, from the hooks.
        // SAFETY: the callback has returned; nothing droppable is live.
        let want = unsafe { with(png_ptr, |p| p.write.zbuffer_size) };
        // SAFETY: as above.
        unsafe { fresh_block(png_ptr, Slot::Z, want) };
        // SAFETY: the callback has returned.
        unsafe { with(png_ptr, |p| p.write.zfill = 0) };
        // SAFETY: as above.
        if unsafe { deflate_claim(png_ptr, IDAT, size) } != Z_OK {
            // SAFETY: as above.
            fail(png_ptr, unsafe { zstream_message(png_ptr) });
        }
    }
    let all: &[u8] = if len == 0 || input.is_null() {
        &[]
    } else {
        // SAFETY: the caller's contract; the callbacks below do not touch
        // the application's row.
        unsafe { std::slice::from_raw_parts(input, len) }
    };
    let mut offset = 0usize;
    loop {
        // One call of `deflate`; the input is what is left of the row.
        let (ret, finished_chunk) = {
            let deflate_once = |p: &mut PngStruct| {
                let rest = all.get(offset..).unwrap_or(&[]);
                let fill = p.write.zfill;
                let Some(d) = p.write.deflater.as_mut() else {
                    return (Z_STREAM_ERROR, false);
                };
                // SAFETY: `zbuffer` is the struct's own block, freed only by
                // `free_write_bufs`, and nothing else borrows its bytes here.
                let buffer = unsafe { p.write.zbuffer.as_mut_slice() };
                let out = buffer.get_mut(fill..).unwrap_or(&mut []);
                let step = d.step(rest, out, flush);
                offset += step.consumed;
                p.write.zfill += step.produced;
                let full = p.write.zfill == p.write.zbuffer_size;
                (step.ret, full)
            };
            // SAFETY: the callback has returned and nothing else holds the
            // struct; `input` is valid for `len` bytes.
            unsafe { with(png_ptr, deflate_once) }
        };
        let all_input = offset >= len;
        if finished_chunk {
            // A full buffer is one IDAT chunk; the first needs its zlib
            // header optimised.
            // SAFETY: the callback has returned.
            unsafe { emit_idat(png_ptr, false) };
            // For a flush or the end, zlib must be called again with the
            // same flush until it has no more output.
            if ret == Z_OK && flush != Z_NO_FLUSH {
                continue;
            }
        }
        if ret == Z_OK {
            if all_input {
                if flush == Z_FINISH {
                    fail(png_ptr, c"Z_OK on Z_FINISH with output space");
                }
                return;
            }
        } else if ret == Z_STREAM_END && flush == Z_FINISH {
            // SAFETY: the callback has returned.
            unsafe { emit_idat(png_ptr, true) };
            return;
        } else {
            // SAFETY: the callback has returned.
            let msg = unsafe {
                with(png_ptr, |p| {
                    p.write
                        .deflater
                        .as_mut()
                        .map_or(c"", |d| d.error_message(ret))
                })
            };
            fail(png_ptr, msg);
        }
    }
}

/// Write the filled part of `zbuffer` as an IDAT chunk and empty it. At the
/// end of the stream (`last`) the chunk may be short, or empty, and the
/// stream is released; otherwise the buffer was full.
///
/// # Safety
/// `png_ptr` is a live write struct.
unsafe fn emit_idat(png_ptr: *mut PngStruct, last: bool) {
    let take_buffer = |p: &mut PngStruct| {
        let len = p.write.zfill.min(p.write.zbuffer.len());
        let first_idat = p.mode & mode::HAVE_IDAT == 0;
        if first_idat && p.write.image.is_some_and(|i| i.compression_type == 0) {
            let size =
                wzlib::written_image_size(p.write.image, p.write.rowbytes, p.write.pixel_depth);
            // SAFETY: `zbuffer` is the struct's own block, freed only by
            // `free_write_bufs`, and nothing else borrows its bytes here.
            let buffer = unsafe { p.write.zbuffer.as_mut_slice() };
            wzlib::optimize_cmf(buffer.get_mut(..len).unwrap_or(&mut []), size);
        }
        (p.write.zbuffer.as_ptr(), len)
    };
    // SAFETY: the caller's contract.
    let (ptr, len) = unsafe { with(png_ptr, take_buffer) };
    if len > 0 {
        // SAFETY: `ptr` is valid for `len` bytes of the struct's buffer.
        unsafe { write_complete_chunk(png_ptr, IDAT, ptr, len) };
    }
    // SAFETY: the callback has returned.
    unsafe {
        with(png_ptr, |p| {
            p.mode |= mode::HAVE_IDAT;
            p.write.zfill = 0;
            if last {
                p.mode |= mode::AFTER_IDAT;
                p.write.zowner = 0;
            }
        })
    };
}

/// `png_image_size` of the image being written (`written_image_size`,
/// verified, DC1).
///
/// # Safety
/// `png_ptr` is a live write struct.
unsafe fn image_size(png_ptr: *mut PngStruct) -> u64 {
    // SAFETY: the caller's contract.
    unsafe {
        with(png_ptr, |p| {
            wzlib::written_image_size(p.write.image, p.write.rowbytes, p.write.pixel_depth)
        })
    }
}
