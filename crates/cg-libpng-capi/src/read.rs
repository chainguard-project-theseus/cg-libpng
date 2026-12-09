//! Reading the stream: the application's read callback, chunk headers, the
//! CRC, and the IDAT data through zlib into rows.
//!
//! Upstream: pngrio.c, `png_read_chunk_header`, `png_crc_*`,
//! `png_read_IDAT_data` and `png_read_finish_IDAT` in pngrutil.c.
//!
//! Every function here may end in `png_error`, which jumps over the frames
//! beneath it. They hold no value that needs dropping when they call a
//! callback or raise an error: the buffers they use are raw pointers into
//! storage the png_struct owns.

use std::ffi::{CStr, c_void};

use cg_libpng_core::chunk::{crc32_update, is_valid_type};
use cg_libpng_core::chunkdata;
use cg_libpng_core::crc;
use cg_libpng_core::ihdr::UINT_31_MAX;
use cg_libpng_core::zlib::{self, IdatPump, IdatTail};

use crate::call_out::stdio;
use crate::error::{chunk_benign_error, chunk_error, chunk_warning, fail};
use crate::state::{Hook, PngStruct, io, mode};
use crate::util::with;

/// `png_IDAT`.
pub(crate) const IDAT: u32 = u32::from_be_bytes(*b"IDAT");

/// `PNG_INFLATE_BUF_SIZE`: the local buffer for data that is read and
/// dropped.
const INFLATE_BUF_SIZE: usize = 1024;

/// `png_read_data`: `len` bytes from the stream, through the application's
/// callback, else stdio.
///
/// # Safety
/// `png_ptr` is a live read struct, and `buf` is valid for `len` bytes of
/// writes.
pub(crate) unsafe fn read_data(png_ptr: *mut PngStruct, buf: *mut u8, len: usize) {
    // SAFETY: the caller's contract; the copy ends before the callback.
    let (hook, io_ptr) = unsafe { with(png_ptr, |p| (p.read_fn, p.io_ptr)) };
    match hook {
        Hook::User(read) => {
            // SAFETY: the application's callback, called as the C API
            // defines.
            unsafe { read.call(png_ptr, buf, len) };
        }
        Hook::Default => {
            // SAFETY: `io_ptr` is the `FILE *` the application gave
            // png_init_io, as the C API requires, and `buf` holds `len`
            // bytes.
            let got = unsafe { stdio::pngrs_fread(buf.cast::<c_void>(), 1, len, io_ptr) };
            if got != len {
                fail(png_ptr, c"Read Error");
            }
        }
        Hook::Memory => {
            // SAFETY: the caller's contract.
            unsafe { crate::simplified::memory_read(png_ptr, buf, len) };
        }
        Hook::Unset => fail(png_ptr, c"Call to NULL read function"),
    }
}

/// `png_calculate_crc`: run `bytes` through the chunk's CRC, unless the
/// application asked for that CRC to be ignored.
pub(crate) fn calculate_crc(p: &mut PngStruct, bytes: &[u8]) {
    // Verified (CR1): upstream's test.
    let compute = crc::calculates(p.chunk_name, p.crc_critical, p.crc_ancillary);
    if compute && !bytes.is_empty() {
        p.read.crc = crc32_update(p.read.crc, bytes);
    }
}

/// `png_crc_read`: read `len` bytes and run them through the CRC.
///
/// # Safety
/// As `read_data`.
pub(crate) unsafe fn crc_read(png_ptr: *mut PngStruct, buf: *mut u8, len: usize) {
    // SAFETY: the caller's contract.
    unsafe { read_data(png_ptr, buf, len) };
    // SAFETY: `buf` holds the `len` bytes just read.
    let bytes = unsafe { std::slice::from_raw_parts(buf, len) };
    // SAFETY: `png_ptr` is live and the callback has returned.
    unsafe { with(png_ptr, |p| calculate_crc(p, bytes)) };
}

/// `png_read_chunk_header`: the length of the next chunk, with its name in
/// `chunk_name` and the CRC started over the name.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn read_chunk_header(png_ptr: *mut PngStruct) -> u32 {
    let mut buf = [0u8; 8];
    // SAFETY: the callback has not run; nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::READING | io::CHUNK_HDR) };
    // SAFETY: `buf` is valid for 8 bytes of writes.
    unsafe { read_data(png_ptr, buf.as_mut_ptr(), buf.len()) };
    let length = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]);
    if length > UINT_31_MAX {
        fail(png_ptr, c"PNG unsigned integer out of range");
    }
    let name = [buf[4], buf[5], buf[6], buf[7]];
    // SAFETY: `png_ptr` is live and the callback has returned.
    unsafe {
        with(png_ptr, |p| {
            p.chunk_name = u32::from_be_bytes(name);
            p.read.crc = 0;
            calculate_crc(p, &name);
        });
    }
    if !is_valid_type(name) {
        chunk_error(png_ptr, c"bad header (invalid type)");
    }
    // SAFETY: the callback has returned; nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::READING | io::CHUNK_DATA) };
    length
}

/// `png_crc_error`: read the CRC the stream holds and compare it with the
/// one calculated, when `checked`. False when the CRC is not being checked.
///
/// # Safety
/// `png_ptr` is a live read struct.
unsafe fn crc_error(png_ptr: *mut PngStruct, checked: bool) -> bool {
    let mut bytes = [0u8; 4];
    // SAFETY: nothing borrows the struct.
    unsafe { with(png_ptr, |p| p.io_state = io::READING | io::CHUNK_CRC) };
    // SAFETY: `bytes` is valid for 4 bytes of writes.
    unsafe { read_data(png_ptr, bytes.as_mut_ptr(), bytes.len()) };
    // SAFETY: `png_ptr` is live and the callback has returned.
    checked && unsafe { with(png_ptr, |p| u32::from_be_bytes(bytes) != p.read.crc) }
}

/// `png_crc_finish_critical`: skip `skip` bytes of the chunk, then check its
/// CRC, by the ancillary rules when `as_ancillary` is set (for a critical
/// chunk the image can do without). A bad CRC is a warning or an error by
/// the application's policy; true when there was one.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn crc_finish_critical(
    png_ptr: *mut PngStruct,
    mut skip: u32,
    as_ancillary: bool,
) -> bool {
    let mut tmp = [0u8; INFLATE_BUF_SIZE];
    while skip > 0 {
        // Verified (IN1): the bytes read next and the bytes then left.
        let len;
        (len, skip) = cg_libpng_core::zlib::take_input(skip, tmp.len());
        // SAFETY: `tmp` is valid for `len` bytes of writes.
        unsafe { crc_read(png_ptr, tmp.as_mut_ptr(), len) };
    }
    // Verified (CR1): `as_ancillary` dropped for a critical chunk whose CRC
    // was not calculated, and whether the stored CRC is compared, both
    // decided before the CRC is read, as upstream's.
    // SAFETY: `png_ptr` is live.
    let (as_ancillary, checked) = unsafe {
        with(png_ptr, |p| {
            crc::check_rules(p.chunk_name, as_ancillary, p.crc_critical, p.crc_ancillary)
        })
    };
    // SAFETY: the caller's contract.
    if !unsafe { crc_error(png_ptr, checked) } {
        return false;
    }
    // Verified (CR1): a warning or an error, by the settings after the read.
    // SAFETY: `png_ptr` is live.
    let warn = unsafe {
        with(png_ptr, |p| {
            crc::warns(p.chunk_name, as_ancillary, p.crc_critical, p.crc_ancillary)
        })
    };
    if warn {
        chunk_warning(png_ptr, c"CRC error");
    } else {
        chunk_error(png_ptr, c"CRC error");
    }
    true
}

/// `png_crc_finish`: `crc_finish_critical` with the chunk's own kind.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn crc_finish(png_ptr: *mut PngStruct, skip: u32) -> bool {
    // SAFETY: the caller's contract.
    unsafe { crc_finish_critical(png_ptr, skip, false) }
}

/// `png_inflate_claim` for the IDAT data: start the zlib stream.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn claim_idat_stream(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract.
    unsafe {
        with(png_ptr, |p| {
            p.read
                .inflater
                .get_or_insert_with(|| crate::zlib::Inflater::new(png_ptr));
        });
    }
    // The stream, derived from `png_ptr` at each use: the note below
    // borrows the stream again, which a kept pointer would not survive.
    let z = || crate::zlib::inflater_ptr(png_ptr);
    // Claiming may free what zlib held, through the application's hook, so
    // it runs outside `with`.
    // SAFETY: `z()` points into the live struct, which nothing borrows now.
    let ret = unsafe { (*z()).claim() };
    // SAFETY: as above; nothing droppable is live.
    unsafe { crate::zlib::raise_inflater_note(png_ptr) };
    if ret == zlib::Z_OK {
        // SAFETY: the caller's contract.
        unsafe {
            with(png_ptr, |p| {
                p.read.zstream_claimed = true;
                p.read.zstream_ended = false;
            });
        }
        return;
    }
    // SAFETY: as above.
    let message = unsafe { (*z()).message(ret) };
    fail(png_ptr, message);
}

/// What one pass of the IDAT loop found.
enum Pump {
    /// Keep going.
    Continue,
    /// The zlib stream ended.
    Ended,
}

/// `png_read_IDAT_data`: inflate IDAT data into `output`, reading further
/// IDAT chunks as zlib needs them. With no output (`None`) it checks that
/// the compressed stream ends where the image does, swallowing what is left.
///
/// # Safety
/// `png_ptr` is a live read struct whose IDAT stream is claimed, and
/// `output` is valid for writes of its length and not otherwise used.
pub(crate) unsafe fn read_idat_data(png_ptr: *mut PngStruct, output: Option<(*mut u8, usize)>) {
    let (mut next_out, mut avail_out) = output.unwrap_or((std::ptr::null_mut(), 0));
    // The scratch zlib writes into when there is no output (checking the
    // image data's end): made only then, so a row read clears no 1 KB of
    // stack (#627).
    let mut tmp_space;
    let tmp = if output.is_some() {
        (std::ptr::null_mut(), 0)
    } else {
        tmp_space = [0u8; INFLATE_BUF_SIZE];
        (tmp_space.as_mut_ptr(), INFLATE_BUF_SIZE)
    };
    loop {
        // SAFETY: the caller's contract.
        unsafe { refill_input(png_ptr) };
        let (out, room) = if output.is_some() {
            (next_out, avail_out)
        } else {
            tmp
        };
        // SAFETY: `png_ptr` is live, and the borrow ends with the call.
        let inflater = unsafe { (*png_ptr).read.inflater.as_mut() };
        let (ret, written) = match inflater {
            // SAFETY: `out` is valid for `room` bytes and nothing else
            // touches them during the call.
            Some(z) => unsafe { z.inflate_into(out, room) },
            None => (cg_libpng_core::zlib::Z_STREAM_ERROR, 0),
        };
        // SAFETY: `png_ptr` is live, and nothing droppable is live here.
        unsafe { crate::zlib::raise_inflater_note(png_ptr) };
        // Reading, `advance` is the count clamped to `avail_out`; checking,
        // `avail_out` counts the bytes beyond the image (theorem IA1).
        let (advance, left) = zlib::idat_step(output.is_some(), written, avail_out);
        // SAFETY: `advance <= avail_out`, the output's bytes left past
        // `next_out` (0 with no output), so it stays inside the output.
        next_out = unsafe { next_out.add(advance) };
        avail_out = left;
        match pump_status(png_ptr, ret, output.is_some()) {
            None => return,
            Some(Pump::Ended) => break,
            Some(Pump::Continue) => {}
        }
        if avail_out == 0 {
            break;
        }
    }
    match zlib::idat_tail(avail_out, output.is_some()) {
        IdatTail::Done => {}
        IdatTail::NotEnough => fail(png_ptr, c"Not enough image data"),
        IdatTail::TooMuch => chunk_benign_error(png_ptr, c"Too much image data"),
    }
}

/// Give zlib more IDAT data when it has used what it had.
///
/// # Safety
/// `png_ptr` is a live read struct whose IDAT stream is claimed.
unsafe fn refill_input(png_ptr: *mut PngStruct) {
    // SAFETY: `png_ptr` is live.
    let needs = unsafe {
        with(png_ptr, |p| {
            p.read.inflater.as_ref().is_none_or(|z| z.needs_input())
        })
    };
    if !needs {
        return;
    }
    loop {
        // SAFETY: `png_ptr` is live.
        if unsafe { with(png_ptr, |p| p.read.idat_size) } != 0 {
            break;
        }
        // SAFETY: the caller's contract.
        unsafe { crc_finish(png_ptr, 0) };
        // SAFETY: as above.
        let size = unsafe { read_chunk_header(png_ptr) };
        // SAFETY: `png_ptr` is live and the callback has returned.
        unsafe { with(png_ptr, |p| p.read.idat_size = size) };
        // SAFETY: as above.
        if unsafe { with(png_ptr, |p| p.chunk_name) } != IDAT {
            // An error even when checking: the header of a non-IDAT chunk
            // was just consumed.
            fail(png_ptr, c"Not enough image data");
        }
    }
    // Verified (ML1): the read size, within the application's limit and
    // the chunk.
    // SAFETY: `png_ptr` is live.
    let n = unsafe {
        with(png_ptr, |p| {
            chunkdata::idat_read_size(p.read.idat_read_size, p.chunk_malloc_max, p.read.idat_size)
        })
    };
    // SAFETY: `png_ptr` is live, nothing droppable is live, and the stream
    // has used its input.
    let buf = unsafe { crate::zlib::read_input_space(png_ptr, n) };
    if buf.is_null() {
        chunk_error(png_ptr, c"out of memory");
    }
    // SAFETY: `buf` holds room for `n` bytes, which stay put until the next
    // `read_input_space`.
    unsafe { crc_read(png_ptr, buf, n) };
    // SAFETY: `png_ptr` is live and the callback has returned.
    unsafe {
        with(png_ptr, |p| {
            p.read.idat_size -= u32::try_from(n).unwrap_or(0);
            if let Some(z) = p.read.inflater.as_mut() {
                z.input_ready(n);
            }
        });
    }
}

/// What to do after one `inflate`. `None` ends `read_idat_data`.
fn pump_status(png_ptr: *mut PngStruct, ret: i32, reading: bool) -> Option<Pump> {
    match zlib::idat_pump(ret) {
        IdatPump::Ended => {
            // SAFETY: `png_ptr` is live.
            let extra = unsafe {
                with(png_ptr, |p| {
                    p.mode |= mode::AFTER_IDAT;
                    p.read.zstream_ended = true;
                    let unread = p.read.inflater.as_ref().map_or(0, |z| z.unconsumed());
                    unread > 0 || p.read.idat_size > 0
                })
            };
            if extra {
                chunk_benign_error(png_ptr, c"Extra compressed data");
            }
            Some(Pump::Ended)
        }
        IdatPump::Failed => {
            // SAFETY: `png_ptr` is live.
            let message: &'static CStr = unsafe {
                with(png_ptr, |p| match p.read.inflater.as_ref() {
                    Some(z) => z.message(ret),
                    None => zlib::message(ret),
                })
            };
            if reading {
                chunk_error(png_ptr, message);
            }
            chunk_benign_error(png_ptr, message);
            None
        }
        IdatPump::Going => Some(Pump::Continue),
    }
}

/// `png_read_finish_IDAT`: after the last row, make sure the zlib stream
/// has ended and read the rest of the final IDAT chunk and its CRC.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn read_finish_idat(png_ptr: *mut PngStruct) {
    // SAFETY: `png_ptr` is live.
    let ended = unsafe {
        with(png_ptr, |p| {
            // Zlib's input is the stream's own block only while a sequential
            // read claims the stream. Before the first row it is what an
            // earlier chunk's handler left, and under the progressive reader
            // it is the application's buffer or the save buffer. A jump out
            // of the handler or of the row loop skips the detach, and leaves
            // the pointer in a frame or a buffer that is gone.
            let claimed = p.read.zstream_claimed;
            if let Some(z) = p.read.inflater.as_mut()
                && (!claimed || !z.input_is_own())
            {
                z.detach();
            }
            p.read.zstream_ended
        })
    };
    if !ended {
        // SAFETY: the caller's contract.
        unsafe { read_idat_data(png_ptr, None) };
        // SAFETY: `png_ptr` is live.
        unsafe {
            with(png_ptr, |p| {
                if !p.read.zstream_ended {
                    p.mode |= mode::AFTER_IDAT;
                    p.read.zstream_ended = true;
                }
            });
        }
    }
    // SAFETY: `png_ptr` is live.
    let (claimed, rest) = unsafe {
        with(png_ptr, |p| {
            let claimed = p.read.zstream_claimed;
            if claimed {
                if let Some(z) = p.read.inflater.as_mut() {
                    z.detach();
                }
                p.read.zstream_claimed = false;
            }
            (claimed, p.read.idat_size)
        })
    };
    if claimed {
        // The final IDAT chunk may hold spurious bytes after the stream.
        // SAFETY: the caller's contract.
        unsafe { crc_finish(png_ptr, rest) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{chunk, read_struct, warnings, zlib_stored};
    use cg_libpng_core::chunk::is_ancillary;
    use cg_libpng_core::crc::{Ancillary, Critical};

    /// Read the first chunk header, as png_read_info leaves IDAT.
    fn at_idat(p: &mut PngStruct) {
        // SAFETY: `p` is a live read struct.
        let size = unsafe { read_chunk_header(p) };
        assert_eq!(p.chunk_name, IDAT);
        p.read.idat_size = size;
    }

    #[test]
    fn reads_rows_across_idat_chunks() {
        let raw = [0, 1, 2, 3, 0, 4, 5, 6];
        let z = zlib_stored(&raw);
        let mut stream = Vec::new();
        // Split the stream over IDAT chunks, with an empty one between.
        stream.extend(chunk(b"IDAT", &z[..5]));
        stream.extend(chunk(b"IDAT", &[]));
        stream.extend(chunk(b"IDAT", &z[5..13]));
        stream.extend(chunk(b"IDAT", &z[13..]));
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, src) = read_struct(stream);
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        let mut row = [0xffu8; 4];
        for want in [[0, 1, 2, 3], [0, 4, 5, 6]] {
            // SAFETY: `row` is valid for 4 bytes of writes.
            unsafe { read_idat_data(png, Some((row.as_mut_ptr(), 4))) };
            assert_eq!(row, want);
        }
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        assert!(p.read.zstream_ended && !p.read.zstream_claimed);
        assert_ne!(p.mode & mode::AFTER_IDAT, 0);
        // The reader stopped at the end of the last IDAT chunk.
        assert_eq!(src.data.len() - src.pos, 12, "IEND is next");
        assert!(warnings().is_empty());
    }

    /// `png_read_end` before any row: the stream is not claimed for IDAT, and
    /// its input is what an earlier chunk's handler left, here a buffer of
    /// bytes that are no zlib data. A jump out of that handler skips its
    /// detach, as a jump out of `handle_iccp` does. `read_finish_idat` must not
    /// inflate from it.
    #[test]
    fn finishing_an_unclaimed_stream_does_not_read_the_input_a_chunk_left() {
        let raw = [0, 1, 2, 3];
        let z = zlib_stored(&raw);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, _src) = read_struct(stream);
        p.benign_errors_warn = true;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        // The stream as a chunk's handler leaves it: started, not claimed
        // for IDAT, and pointed at the handler's buffer.
        p.read.zstream_claimed = false;
        let stale = [0xffu8; 8];
        let z = p.read.inflater.as_mut().expect("claimed above");
        // SAFETY: `stale` outlives the call below, and zlib is not asked to
        // read it when the detach works.
        unsafe { z.input_from(stale.as_ptr(), stale.len()) };
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        assert!(p.read.zstream_ended);
        // The image data was never read as rows, so what the stream holds is
        // more than the (absent) image: the one complaint of a finish that
        // inflated the IDAT bytes. Stale input would give zlib's own.
        assert_eq!(warnings(), ["IDAT: Too much image data"]);
        let z = p.read.inflater.as_ref().expect("claimed above");
        assert_ne!(z.next_in_ptr(), stale.as_ptr());
    }

    /// Under the progressive reader the stream is claimed and zlib's input is
    /// the application's buffer. A jump out of the row loop leaves it there,
    /// and the application may have reused the buffer by the time
    /// `png_read_end` runs. `read_finish_idat` must not inflate from it.
    #[test]
    fn finishing_a_claimed_stream_does_not_read_the_input_the_application_owns() {
        let raw: Vec<u8> = (0..40).collect();
        let z = zlib_stored(&raw);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, _src) = read_struct(stream);
        p.benign_errors_warn = true;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        assert!(p.read.zstream_claimed);
        let app = [0xffu8; 8];
        let z = p.read.inflater.as_mut().expect("claimed above");
        // SAFETY: `app` outlives the call below, and zlib is not asked to
        // read it when the detach works.
        unsafe { z.input_from(app.as_ptr(), app.len()) };
        assert!(!z.input_is_own());
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        assert!(p.read.zstream_ended);
        let z = p.read.inflater.as_ref().expect("claimed above");
        assert_ne!(z.next_in_ptr(), app.as_ptr());
        assert_eq!(warnings(), ["IDAT: Too much image data"]);
    }

    /// A sequential read stopped between rows keeps its input: the block the
    /// stream owns is not a stale pointer, and `png_read_end` goes on from it.
    #[test]
    fn finishing_a_claimed_stream_keeps_the_input_block_it_owns() {
        let raw: Vec<u8> = (0..40).collect();
        let z = zlib_stored(&raw);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, _src) = read_struct(stream);
        p.benign_errors_warn = true;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        let mut out = [0u8; 10];
        // SAFETY: `out` is valid for 10 bytes of writes.
        unsafe { read_idat_data(png, Some((out.as_mut_ptr(), 10))) };
        let z = p.read.inflater.as_ref().expect("claimed above");
        assert!(z.input_is_own());
        assert!(z.unconsumed() > 0);
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        // The 30 bytes the stream held were inflated from the block, not
        // dropped for a fresh read of the chunk, which has none left.
        assert!(p.read.zstream_ended);
        assert_eq!(warnings(), ["IDAT: Too much image data"]);
    }

    #[test]
    fn reads_with_a_small_read_size() {
        let raw: Vec<u8> = (0..40).collect();
        let z = zlib_stored(&raw);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, src) = read_struct(stream);
        p.read.idat_read_size = 3;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        let mut out = [0u8; 40];
        // SAFETY: `out` is valid for 40 bytes of writes.
        unsafe { read_idat_data(png, Some((out.as_mut_ptr(), 40))) };
        assert_eq!(&out[..], &raw[..]);
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        assert_eq!(src.data.len() - src.pos, 12);
        assert!(warnings().is_empty());
    }

    #[test]
    fn the_idat_input_block_is_within_the_memory_limit() {
        let raw: Vec<u8> = (0..40).collect();
        let z = zlib_stored(&raw);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let (mut p, src) = read_struct(stream);
        // The read size and the chunk are both above the limit.
        p.read.idat_read_size = 8192;
        p.chunk_malloc_max = 3;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        let mut out = [0u8; 40];
        // SAFETY: `out` is valid for 40 bytes of writes.
        unsafe { read_idat_data(png, Some((out.as_mut_ptr(), 40))) };
        assert_eq!(&out[..], &raw[..]);
        let cap = p.read.inflater.as_ref().map(|z| z.input_block().1);
        assert_eq!(cap, Some(3), "every read was of the limit's 3 bytes");
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        assert_eq!(src.data.len() - src.pos, 12);
        assert!(warnings().is_empty());
    }

    /// Read the rows of `raw` (rows of 4 bytes) out of the stream, then
    /// finish the IDAT data.
    fn read_all_then_finish(stream: Vec<u8>, rows: usize, read_size: u32) -> Vec<String> {
        let (mut p, _src) = read_struct(stream);
        p.read.idat_read_size = read_size;
        p.benign_errors_warn = true;
        at_idat(&mut p);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { claim_idat_stream(png) };
        let mut row = [0u8; 4];
        for _ in 0..rows {
            // SAFETY: `row` is valid for 4 bytes of writes.
            unsafe { read_idat_data(png, Some((row.as_mut_ptr(), 4))) };
        }
        // SAFETY: `png` is a live read struct.
        unsafe { read_finish_idat(png) };
        warnings()
    }

    #[test]
    fn data_after_the_zlib_stream_is_extra() {
        let mut z = zlib_stored(&[0, 1, 2, 3]);
        z.extend_from_slice(&[0xde, 0xad]);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let w = read_all_then_finish(stream, 1, 8192);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].ends_with("Extra compressed data"), "{w:?}");
    }

    #[test]
    fn data_left_in_the_chunk_is_extra_too() {
        // The stream ends exactly where the first read ends, with two bytes
        // of the chunk still unread.
        let z = zlib_stored(&[0, 1, 2, 3]);
        let size = u32::try_from(z.len()).unwrap();
        let mut padded = z;
        padded.extend_from_slice(&[0xde, 0xad]);
        let mut stream = chunk(b"IDAT", &padded);
        stream.extend(chunk(b"IEND", &[]));
        let w = read_all_then_finish(stream, 1, size);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].ends_with("Extra compressed data"), "{w:?}");
    }

    #[test]
    fn rows_beyond_the_image_are_too_much_data() {
        let z = zlib_stored(&[0, 1, 2, 3, 0, 4, 5, 6, 0, 7, 8, 9]);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        let w = read_all_then_finish(stream, 2, 8192);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].ends_with("Too much image data"), "{w:?}");
    }

    #[test]
    fn a_stream_of_exactly_the_image_has_no_warnings() {
        let z = zlib_stored(&[0, 1, 2, 3, 0, 4, 5, 6]);
        let mut stream = chunk(b"IDAT", &z);
        stream.extend(chunk(b"IEND", &[]));
        assert!(read_all_then_finish(stream, 2, 8192).is_empty());
    }

    #[test]
    fn the_chunk_header_sets_the_name_and_starts_the_crc() {
        let (mut p, _src) = read_struct(chunk(b"tEXt", b"k\0v"));
        // SAFETY: `p` is a live read struct.
        let len = unsafe { read_chunk_header(&mut *p) };
        assert_eq!(len, 3);
        assert_eq!(p.chunk_name, u32::from_be_bytes(*b"tEXt"));
        assert_eq!(p.read.crc, crc32_update(0, b"tEXt"));
    }

    #[test]
    fn a_good_crc_is_not_an_error() {
        let (mut p, _src) = read_struct(chunk(b"tEXt", b"k\0v"));
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        let len = unsafe { read_chunk_header(png) };
        let mut skip = [0u8; 3];
        // SAFETY: `skip` is valid for 3 bytes of writes.
        unsafe { crc_read(png, skip.as_mut_ptr(), 3) };
        assert_eq!(&skip, b"k\0v");
        assert_eq!(len, 3);
        // SAFETY: `png` is a live read struct.
        assert!(!unsafe { crc_finish(png, 0) });
        assert!(warnings().is_empty());
    }

    /// A chunk named `name` whose CRC is wrong.
    fn bad_crc(name: &[u8; 4]) -> Vec<u8> {
        let mut c = chunk(name, b"abc");
        let n = c.len();
        c[n - 1] ^= 0xff;
        c
    }

    fn finish_bad(name: &[u8; 4], critical: Critical, ancillary: Ancillary) -> (bool, Vec<String>) {
        let (mut p, _src) = read_struct(bad_crc(name));
        p.crc_critical = critical;
        p.crc_ancillary = ancillary;
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { read_chunk_header(png) };
        warnings();
        // SAFETY: `png` is a live read struct.
        let bad = unsafe { crc_finish(png, 3) };
        (bad, warnings())
    }

    #[test]
    fn a_bad_ancillary_crc_follows_the_policy() {
        let (bad, w) = finish_bad(b"tEXt", Critical::Error, Ancillary::WarnDiscard);
        assert!(bad);
        assert_eq!(w.len(), 1);
        assert!(w[0].ends_with("CRC error"), "{w:?}");
        let (bad, w) = finish_bad(b"tEXt", Critical::Error, Ancillary::WarnUse);
        assert!(bad && w.len() == 1);
        // QuietUse does not even calculate the CRC.
        let (bad, w) = finish_bad(b"tEXt", Critical::Error, Ancillary::QuietUse);
        assert!(!bad && w.is_empty());
    }

    #[test]
    fn a_bad_critical_crc_follows_the_policy() {
        let (bad, w) = finish_bad(b"PLTE", Critical::WarnUse, Ancillary::ErrorQuit);
        assert!(bad && w.len() == 1, "{w:?}");
        let (bad, w) = finish_bad(b"PLTE", Critical::QuietUse, Ancillary::ErrorQuit);
        assert!(!bad && w.is_empty());
    }

    /// `crc_finish_critical` over a bad CRC in `name`, handled as ancillary
    /// when `as_ancillary`: "unchecked", "warn" or "error", with the message.
    fn outcome(
        name: &[u8; 4],
        as_ancillary: bool,
        critical: Critical,
        ancillary: Ancillary,
    ) -> (&'static str, Vec<String>) {
        let (mut p, _src) = read_struct(bad_crc(name));
        p.crc_critical = critical;
        p.crc_ancillary = ancillary;
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        unsafe { read_chunk_header(png) };
        warnings();
        // SAFETY: `png` is a live read struct; the error is caught.
        match crate::testutil::raising(|| unsafe { crc_finish_critical(png, 3, as_ancillary) }) {
            Ok(false) => ("unchecked", warnings()),
            Ok(true) => ("warn", warnings()),
            Err(m) => ("error", vec![m]),
        }
    }

    #[test]
    fn a_bad_crc_follows_upstreams_policy_in_every_setting() {
        let criticals = [Critical::Error, Critical::WarnUse, Critical::QuietUse];
        let ancillaries = [
            Ancillary::WarnDiscard,
            Ancillary::WarnUse,
            Ancillary::QuietUse,
            Ancillary::ErrorQuit,
        ];
        for c in criticals {
            for a in ancillaries {
                // The ancillary setting, for an ancillary chunk and for a
                // critical one handled as ancillary whose CRC was calculated.
                let by_ancillary = match a {
                    Ancillary::QuietUse => "unchecked",
                    Ancillary::ErrorQuit => "error",
                    _ => "warn",
                };
                let by_critical = match c {
                    Critical::QuietUse => "unchecked",
                    Critical::WarnUse => "warn",
                    Critical::Error => "error",
                };
                let cases = [
                    (b"tEXt", false, by_ancillary),
                    (b"tEXt", true, by_ancillary),
                    (b"PLTE", false, by_critical),
                    (
                        b"PLTE",
                        true,
                        if c == Critical::QuietUse {
                            by_critical
                        } else {
                            by_ancillary
                        },
                    ),
                    (
                        b"IEND",
                        true,
                        if c == Critical::QuietUse {
                            by_critical
                        } else {
                            by_ancillary
                        },
                    ),
                ];
                for (name, h, want) in cases {
                    let (got, messages) = outcome(name, h, c, a);
                    assert_eq!(got, want, "{name:?} {h} {c:?} {a:?}");
                    let chunk = std::str::from_utf8(name).unwrap();
                    if got == "unchecked" {
                        assert!(messages.is_empty(), "{messages:?}");
                    } else {
                        assert_eq!(messages, [format!("{chunk}: CRC error")]);
                    }
                }
            }
        }
    }

    #[test]
    fn the_crc_of_the_ignored_kind_is_not_calculated() {
        let (mut p, _src) = read_struct(chunk(b"tEXt", b"abc"));
        p.crc_ancillary = Ancillary::QuietUse;
        // SAFETY: `p` is a live read struct.
        unsafe { read_chunk_header(&mut *p) };
        assert_eq!(p.read.crc, 0);
    }

    #[test]
    fn ancillary_is_bit_5_of_the_first_byte() {
        assert!(is_ancillary(u32::from_be_bytes(*b"tEXt")));
        assert!(!is_ancillary(u32::from_be_bytes(*b"IDAT")));
        assert!(!is_ancillary(u32::from_be_bytes(*b"PLTE")));
    }
}
