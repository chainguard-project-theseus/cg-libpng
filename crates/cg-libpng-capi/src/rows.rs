//! Reading the image: `png_read_info`, `png_read_update_info`,
//! `png_start_read_image`, `png_read_row`, `png_read_rows` and
//! `png_read_end`.
//!
//! Upstream: pngread.c and `png_read_start_row` in pngrutil.c.

use std::ffi::c_int;

use cg_libpng_core::compose::Tables;
use cg_libpng_core::ihdr::{INTRAPIXEL_DIFFERENCING, MNG_FILTER_64};
use cg_libpng_core::info::{FREE_ROWS, INFO_IDAT, INFO_SBIT};
// The pieces handed to `pngrs_combine` (CB1, CB2).
use cg_libpng_core::interlace::{self, Combine, Piece};
use cg_libpng_core::rcheck::{self, NongrayAction, nongray_action, row_steps_idle};
use cg_libpng_core::read::{Advance, RowPlan, RowReader, row_size_check};
use cg_libpng_core::rsteps::{RowSteps, read_row_steps, user_row_info};
use cg_libpng_core::rtran::{self, flag};
use cg_libpng_core::transform::{self, RowInfo};

use crate::arrays::RawExt;
use crate::callbacks::png_set_interlace_handling;
use crate::chunk_mem::free_chunk_buf;
use crate::error::{app_error, fail, raise_warning};
use crate::guard::guard;
use crate::handlers::{read_end, read_info};
use crate::info_mem::{alloc_rows, free_info_data};
use crate::read::{claim_idat_stream, read_finish_idat, read_idat_data};
use crate::row_mem::alloc_read_bufs;
use crate::state::{PngInfo, PngStruct, mode};
use crate::transforms;
use crate::util::with as with_png;

/// `PNG_PACKSWAP`.
const PACKSWAP: u32 = 0x1_0000;

/// The `PNG_TRANSFORM_*` flags of `png_read_png`.
mod png_transform {
    pub(super) const STRIP_16: u32 = 0x0001;
    pub(super) const STRIP_ALPHA: u32 = 0x0002;
    pub(super) const PACKING: u32 = 0x0004;
    pub(super) const PACKSWAP: u32 = 0x0008;
    pub(super) const EXPAND: u32 = 0x0010;
    pub(super) const INVERT_MONO: u32 = 0x0020;
    pub(super) const SHIFT: u32 = 0x0040;
    pub(super) const BGR: u32 = 0x0080;
    pub(super) const SWAP_ALPHA: u32 = 0x0100;
    pub(super) const SWAP_ENDIAN: u32 = 0x0200;
    pub(super) const INVERT_ALPHA: u32 = 0x0400;
    pub(super) const GRAY_TO_RGB: u32 = 0x2000;
    pub(super) const EXPAND_16: u32 = 0x4000;
    pub(super) const SCALE_16: u32 = 0x8000;
}

/// Run `f` on the png_struct. The reference lives only for the call.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the exports check `png_ptr` is not NULL and the application
    // promises it is a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// `png_read_start_row`: set up the row buffers and take the zlib stream for
/// the image data.
fn start_row(png_ptr: *mut PngStruct) {
    transforms::init_read_transformations(png_ptr);
    let setup = with(png_ptr, |p| {
        let image = p.read.image?;
        let pixel_depth = u32::from(image.pixel_depth());
        // Expanding to 16 bits needs the expansion.
        if p.pending.transformations & flag::EXPAND_16 != 0
            && p.pending.transformations & flag::EXPAND == 0
        {
            p.pending.transformations &= !flag::EXPAND_16;
        }
        let flags = p.pending.transformations;
        let handling = flags & flag::INTERLACE != 0;
        // The widest pixel the transforms will make sizes the buffers.
        let max_pixel_depth = rtran::max_pixel_depth(
            flags,
            image.color_type,
            image.bit_depth,
            image.pixel_depth(),
            p.working.num_trans,
            u32::from(p.pending.user_transform_depth)
                * u32::from(p.pending.user_transform_channels),
        );
        let progressive = p.push.active;
        Some(
            RowReader::new(
                image.width,
                image.height,
                pixel_depth,
                p.pending.interlaced,
                handling,
                max_pixel_depth,
            )
            .map(|mut r| {
                r.progressive = progressive;
                r
            }),
        )
    });
    // A buffer size past `usize` is the allocator refusing it, as main's
    // reader reported it.
    let reader = match setup {
        None => fail(png_ptr, c"Invalid attempt to read row data"),
        Some(Err(_)) => fail(png_ptr, c"Out of memory"),
        Some(Ok(reader)) => reader,
    };
    // The reader holds no allocation, so the raise has nothing to leak.
    // SAFETY: `png_ptr` is a live read struct and nothing droppable is live.
    unsafe { alloc_read_bufs(png_ptr, reader.buffer_len) };
    // The row buffers replace the chunk buffer.
    // SAFETY: `png_ptr` is a live read struct and nothing droppable is live.
    unsafe { free_chunk_buf(png_ptr) };
    with(png_ptr, |p| p.read.rows = Some(reader));
    // SAFETY: `png_ptr` is a live read struct.
    unsafe { claim_idat_stream(png_ptr) };
    with(png_ptr, |p| p.pending.row_init = true);
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `png_ptr` is a read struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_info(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    if !guard(|| !(png_ptr.is_null() || info_ptr.is_null())) {
        return;
    }
    // SAFETY: the pointers are live.
    unsafe { read_info(png_ptr, info_ptr) };
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `png_ptr` is a read struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_update_info(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: the caller's contract.
    unsafe { read_update_info(png_ptr, info_ptr) };
}

/// `png_read_update_info` for the simplified API, whose errors jump
/// over Rust frames only, to the setjmp of `csrc/safe_execute.c`.
///
/// # Safety
/// As `png_read_update_info`.
pub(crate) unsafe fn read_update_info(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    if png_ptr.is_null() {
        return;
    }
    if with(png_ptr, |p| p.pending.row_init) {
        app_error(
            png_ptr,
            c"png_read_update_info/png_start_read_image: duplicate call",
        );
        return;
    }
    start_row(png_ptr);
    // The transforms change what the info says, and so the size of the rows
    // the application will be given.
    if !info_ptr.is_null() {
        // SAFETY: `info_ptr` is live, and nothing else borrows it.
        unsafe { transforms::read_transform_info(png_ptr, info_ptr) };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live read struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_start_read_image(png_ptr: *mut PngStruct) {
    if png_ptr.is_null() {
        return;
    }
    if with(png_ptr, |p| p.pending.row_init) {
        app_error(
            png_ptr,
            c"png_start_read_image/png_read_update_info: duplicate call",
        );
        return;
    }
    start_row(png_ptr);
}

// `Piece` is read by C as `struct pngrs_piece` (csrc/safe_execute.c): `size_t at`, `size_t len`, `unsigned int mask`. The same formulas are `_Static_assert`s there; `size_t` is `usize` on every target this crate builds for, and `mask` is padded to a whole word.
const _: () = assert!(std::mem::offset_of!(Piece, at) == 0);
const _: () = assert!(std::mem::offset_of!(Piece, len) == size_of::<usize>());
const _: () = assert!(std::mem::offset_of!(Piece, mask) == 2 * size_of::<usize>());
const _: () = assert!(size_of::<Piece>() == 3 * size_of::<usize>());
const _: () = assert!(align_of::<Piece>() == align_of::<usize>());

unsafe extern "C" {
    /// `csrc/safe_execute.c`: apply `count` pieces of a row combine to `dst`, from `src`. Runs no application code.
    fn pngrs_combine(dst: *mut u8, src: *const u8, pieces: *const Piece, count: usize);
}

/// Combine the current row into `dst`, the application's row.
pub(crate) fn combine(png_ptr: *mut PngStruct, dst: *mut u8, display: bool) {
    let failure = with(png_ptr, |p| {
        let width = p.read.image.map_or(0, |i| i.width);
        let handling = p.pending.interlaced && p.pending.transformations & flag::INTERLACE != 0;
        let packswap = p.pending.transformations & PACKSWAP != 0;
        let info_rowbytes = p.read.info_rowbytes;
        let Some(rows) = p.read.rows.as_ref() else {
            return Some(c"internal row logic error");
        };
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (row_buf, _) = unsafe { p.read.bufs.slices() };
        let depth = rows.transformed_pixel_depth;
        let n = interlace::rowbytes(depth, width);
        // `row_size_check` (verified, RS1), with upstream's texts.
        if let Some(e) = row_size_check(depth, n, rows.maximum_pixel_depth, info_rowbytes) {
            return Some(e.message());
        }
        let params = Combine {
            pixel_depth: depth,
            width,
            pass: rows.pass,
            display,
            interlace_handling: handling,
            packswap,
            info_rowbytes,
        };
        let src = &row_buf[1..];
        // The row may be uninitialised, so no Rust reference to it is made: the core plans the combine and C applies it, reading the row as libpng does (csrc/safe_execute.c, pngrs_combine). The plan refuses what `check_combine` refuses, first (CB1 item 6), so it is not asked twice (#627).
        let plan = match interlace::combine_plan(&params, src.len()) {
            Ok(plan) => plan,
            Err(e) => return Some(e.message()),
        };
        // An application may hand back the row the row callback gave it,
        // which is this buffer's: libpng's copy then puts each byte where it
        // was, so nothing changes, and no slice of it is made here.
        let inside = src.as_ptr_range();
        // The overlap test on addresses, with no wrap: verified (CB2).
        if interlace::rows_overlap(dst.addr(), n, inside.start.addr(), inside.end.addr()) {
            return None;
        }
        // A whole row of whole bytes is one copy: Rust writes it, as it
        // reads no byte of the application's row (#627).
        if let interlace::Plan::Whole {
            copy, end: None, ..
        } = plan
        {
            // SAFETY: `dst` holds the row's `n` bytes and is not the row buffer (both checked above); `copy` is `n` (`Plan::wf`, CB1 item 6), which `src` holds; the copy only writes `dst`, so an uninitialised row is never read.
            unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), dst, copy) };
            return None;
        }
        // The struct's batch, so that no call clears a new one (#622).
        let batch = &mut p.read.combine_batch;
        let mut k = 0;
        loop {
            // The next pieces, `min(PIECES, count - k)` of them, each inside
            // the plan's row: verified (CB2).
            let filled = plan.fill(k, batch);
            if filled == 0 {
                break;
            }
            // SAFETY: `dst` is the application's row. The C API requires it to hold the transformed row: `info_rowbytes` bytes once the info was updated, which `n` equals (checked above), and otherwise the row of the depth the transforms produce, at most the planned maximum (checked above). Each piece is inside the plan's row of `n` bytes (`Plan::fill`, CB2), which `src` holds (`combine_plan`, CB1 item 6); `dst` is not the row buffer (checked above).
            unsafe { pngrs_combine(dst, src.as_ptr(), batch.as_ptr(), filled) };
            k += filled;
        }
        None
    });
    if let Some(message) = failure {
        fail(png_ptr, message);
    }
}

/// # Safety
/// `png_ptr` is NULL or a live read struct; `row` and `dsp_row` are NULL or
/// valid for a row of the size `png_read_update_info` reported.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_row(png_ptr: *mut PngStruct, row: *mut u8, dsp_row: *mut u8) {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: the caller's contract.
    unsafe { read_row(png_ptr, row, dsp_row) };
}

/// `png_read_row` for the simplified API, whose errors jump over Rust
/// frames only, to the setjmp of `csrc/safe_execute.c`.
///
/// # Safety
/// As `png_read_row`.
#[allow(clippy::too_many_lines)]
pub(crate) unsafe fn read_row(png_ptr: *mut PngStruct, row: *mut u8, dsp_row: *mut u8) {
    if png_ptr.is_null() {
        return;
    }
    if !with(png_ptr, |p| p.pending.row_init) {
        start_row(png_ptr);
    }
    let handling = with(png_ptr, |p| {
        p.pending.interlaced && p.pending.transformations & flag::INTERLACE != 0
    });
    if handling {
        // A row that is not in the pass: the display row may still change.
        let plan = with(png_ptr, |p| p.read.rows.as_ref().map(RowReader::plan));
        if let Some(RowPlan::Skip { display }) = plan {
            if display && !dsp_row.is_null() {
                combine(png_ptr, dsp_row, true);
            }
            finish_row(png_ptr);
            return;
        }
    }
    if with(png_ptr, |p| p.mode & mode::HAVE_IDAT == 0) {
        fail(png_ptr, c"Invalid attempt to read row data");
    }
    // Fill the row with IDAT data; 255 forces an error if there is none.
    let (ptr, len) = with(png_ptr, |p| {
        let Some((depth, iwidth)) = p.read.rows.as_ref().map(|r| (r.pixel_depth, r.iwidth)) else {
            return (std::ptr::null_mut(), 0);
        };
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (row_buf, _) = unsafe { p.read.bufs.slices() };
        // The filter byte and a row of the pass, never more than the buffer.
        let n = cg_libpng_core::read::fill_len(depth, iwidth, row_buf.len());
        match row_buf.first_mut() {
            Some(first) => {
                *first = 255;
                (row_buf.as_mut_ptr(), n)
            }
            None => (std::ptr::null_mut(), 0),
        }
    });
    // SAFETY: `ptr` is the row buffer and `len` is at most its length
    // (`fill_len`, verus/theorems/RD1.md).
    unsafe { read_idat_data(png_ptr, Some((ptr, len))) };
    let unfiltered = with(png_ptr, |p| {
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (row_buf, prev_row) = unsafe { p.read.bufs.slices() };
        p.read.rows.as_ref().map(|r| r.unfilter(row_buf, prev_row))
    });
    if matches!(unfiltered, Some(Err(_))) {
        fail(png_ptr, cg_libpng_core::read::BadFilter::MESSAGE);
    }
    // MNG's intrapixel differencing is undone after the row is unfiltered
    // and kept as the previous row, before the transforms (sequential reader
    // only, as upstream).
    with(png_ptr, |p| {
        let Some(image) = p.read.image else { return };
        if p.mng_features_permitted & MNG_FILTER_64 != 0
            && image.filter_type == INTRAPIXEL_DIFFERENCING
        {
            let width = p.read.rows.as_ref().map_or(0, |r| r.iwidth);
            // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            let (row_buf, _) = unsafe { p.read.bufs.slices() };
            if let Some(row) = row_buf.get_mut(1..) {
                transform::intrapixel(row, image.color_type, image.bit_depth, width, true);
            }
        }
    });
    // The transforms, in upstream's order, then the depth check.
    let depth_check = apply_transforms(png_ptr, true);
    if let Err(e) = depth_check {
        fail(png_ptr, e);
    }
    if handling {
        let (pass, iwidth, depth, packswap) = with(png_ptr, |p| {
            let r = p.read.rows.as_ref();
            (
                r.map_or(0, |r| r.pass),
                r.map_or(0, |r| r.iwidth),
                r.map_or(0, |r| r.transformed_pixel_depth),
                p.pending.transformations & PACKSWAP != 0,
            )
        });
        if pass < 6 {
            with(png_ptr, |p| {
                // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                let (row_buf, _) = unsafe { p.read.bufs.slices() };
                if let Some(row) = row_buf.get_mut(1..) {
                    interlace::spread_pass_row(row, iwidth, depth, pass, packswap);
                }
            });
        }
        if !dsp_row.is_null() {
            combine(png_ptr, dsp_row, true);
        }
        if !row.is_null() {
            combine(png_ptr, row, false);
        }
    } else {
        if !row.is_null() {
            combine(png_ptr, row, false);
        }
        if !dsp_row.is_null() {
            combine(png_ptr, dsp_row, false);
        }
    }
    finish_row(png_ptr);
    let status = with(png_ptr, |p| {
        let (number, pass) = p
            .read
            .rows
            .as_ref()
            .map_or((0, 0), |r| (r.row_number, r.pass));
        (p.pending.read_row_fn, number, pass)
    });
    if let (Some(callback), number, pass) = status {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { callback.call(png_ptr, number, c_int::try_from(pass).unwrap_or(0)) };
    }
}

/// `png_read_finish_row`, and the end of the image data after the last row.
fn finish_row(png_ptr: *mut PngStruct) {
    let advance = with(png_ptr, |p| {
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (_, prev_row) = unsafe { p.read.bufs.slices() };
        p.read.rows.as_mut().map(|r| r.finish_row(prev_row))
    });
    if advance == Some(Advance::EndOfImage) {
        // SAFETY: `png_ptr` is a live read struct.
        unsafe { read_finish_idat(png_ptr) };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live read struct; `row` and `display_row` are NULL
/// or arrays of `num_rows` row pointers, each valid for a row.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_rows(
    png_ptr: *mut PngStruct,
    row: *mut *mut u8,
    display_row: *mut *mut u8,
    num_rows: u32,
) {
    if !guard(|| !(png_ptr.is_null() || (row.is_null() && display_row.is_null()))) {
        return;
    }
    for i in 0..num_rows as usize {
        let (r, d) = guard(|| {
            let at = |base: *mut *mut u8| -> *mut u8 {
                if base.is_null() {
                    std::ptr::null_mut()
                } else {
                    let slot = base.wrapping_add(i);
                    // SAFETY: the application's array holds `num_rows` pointers.
                    unsafe { slot.read() }
                }
            };
            (at(row), at(display_row))
        });
        // SAFETY: the rows are the application's, as the C API requires.
        unsafe { png_read_row(png_ptr, r, d) };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live read struct; `info_ptr` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_end(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    if !guard(|| !png_ptr.is_null()) {
        return;
    }
    // SAFETY: the pointers are live or NULL, as `read_end` accepts.
    unsafe { read_end(png_ptr, info_ptr) };
}

/// `png_read_image`: read all the rows, every pass, into `image`.
pub(crate) fn read_image(png_ptr: *mut PngStruct, image: *mut *mut u8) {
    let passes = if with(png_ptr, |p| p.pending.row_init) {
        let missing = with(png_ptr, |p| {
            p.pending.interlaced && p.pending.transformations & flag::INTERLACE == 0
        });
        if missing {
            // The caller started the read without interlace handling; the
            // caller should have asked for it.
            raise_warning(
                png_ptr,
                c"Interlace handling should be turned on when using png_read_image",
            );
            with(png_ptr, |p| {
                let height = p.read.image.map_or(0, |i| i.height);
                if let Some(rows) = p.read.rows.as_mut() {
                    // The reader was built without handling; it now visits every row of every pass, as one built with it does.
                    rows.interlace_handling = true;
                    rows.num_rows = height;
                }
            });
        }
        // SAFETY: `png_ptr` is a live struct.
        unsafe { png_set_interlace_handling(png_ptr) }
    } else {
        // SAFETY: `png_ptr` is a live struct.
        let passes = unsafe { png_set_interlace_handling(png_ptr) };
        // SAFETY: `png_ptr` is a live read struct.
        unsafe { png_start_read_image(png_ptr) };
        passes
    };
    let height = with(png_ptr, |p| p.read.image.map_or(0, |i| i.height));
    for _ in 0..passes {
        for i in 0..height as usize {
            let slot = image.wrapping_add(i);
            // SAFETY: the application's array holds one pointer per row.
            let row = unsafe { slot.read() };
            // SAFETY: the rows are the application's, or this library's.
            unsafe { png_read_row(png_ptr, row, std::ptr::null_mut()) };
        }
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `png_ptr` is a read struct.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_lines)]
pub unsafe extern "C" fn png_read_png(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    transforms: c_int,
    _params: *mut std::ffi::c_void,
) {
    if !guard(|| !(png_ptr.is_null() || info_ptr.is_null())) {
        return;
    }
    // SAFETY: both are live.
    unsafe { read_info(png_ptr, info_ptr) };
    let (height, valid, sig_bit) = guard(|| {
        // SAFETY: `info_ptr` is live and nothing else borrows it.
        let info = unsafe { &*info_ptr };
        (info.ihdr.height, info.valid, info.sig_bit)
    });
    // Verified (RP2): upstream's refusal, and otherwise the table's size
    // without overflow (CVE-2004-0599); `alloc_rows` makes that table.
    if rcheck::row_table_bytes(height, size_of::<*mut u8>()).is_none() {
        fail(png_ptr, c"Image is too high to process with png_read_png()");
    }
    // The bits of the int, as upstream tests them: a negative value asks
    // for every transform.
    let t = transforms.cast_unsigned();
    let ask = |bit: u32| t & bit != 0;
    // Each flag of PNG_TRANSFORM_*, in upstream's order.
    if ask(png_transform::SCALE_16) {
        transforms::set_scale_16(png_ptr);
    }
    if ask(png_transform::STRIP_16) {
        transforms::set_strip_16(png_ptr);
    }
    if ask(png_transform::STRIP_ALPHA) {
        transforms::set_strip_alpha(png_ptr);
    }
    if ask(png_transform::PACKING) {
        transforms::set_packing(png_ptr);
    }
    if ask(png_transform::PACKSWAP) {
        transforms::set_packswap(png_ptr);
    }
    if ask(png_transform::EXPAND) {
        transforms::set_expand(png_ptr);
    }
    if ask(png_transform::INVERT_MONO) {
        transforms::set_invert_mono(png_ptr);
    }
    if ask(png_transform::SHIFT) && valid & INFO_SBIT != 0 {
        transforms::set_shift(png_ptr, &sig_bit);
    }
    if ask(png_transform::BGR) {
        transforms::set_bgr(png_ptr);
    }
    if ask(png_transform::SWAP_ALPHA) {
        transforms::set_swap_alpha(png_ptr);
    }
    if ask(png_transform::SWAP_ENDIAN) {
        transforms::set_swap(png_ptr);
    }
    if ask(png_transform::INVERT_ALPHA) {
        transforms::set_invert_alpha(png_ptr);
    }
    if ask(png_transform::GRAY_TO_RGB) {
        transforms::set_gray_to_rgb(png_ptr);
    }
    if ask(png_transform::EXPAND_16) {
        transforms::set_expand_16(png_ptr);
    }
    // read_image relies on interlace handling, and so must the update below.
    // SAFETY: `png_ptr` is a live struct.
    unsafe { png_set_interlace_handling(png_ptr) };
    // SAFETY: both are live.
    unsafe { png_read_update_info(png_ptr, info_ptr) };
    // The rows of an earlier read are replaced, unless the application's.
    // SAFETY: both are live; nothing droppable is live here.
    unsafe { free_info_data(png_ptr, info_ptr, FREE_ROWS, 0) };
    // SAFETY: `info_ptr` is live and nothing else borrows it.
    let attached = guard(|| unsafe { &*info_ptr }.row_pointers.0);
    let table = if attached.is_null() {
        let (h, rowbytes) = guard(|| {
            // SAFETY: `info_ptr` is live and nothing else borrows it.
            let info = unsafe { &*info_ptr };
            (info.ihdr.height as usize, info.rowbytes)
        });
        // SAFETY: both are live; nothing droppable is live here.
        unsafe { alloc_rows(png_ptr, info_ptr, h, rowbytes) }
    } else {
        attached
    };
    read_image(png_ptr, table);
    guard(|| {
        // SAFETY: `info_ptr` is live and nothing else borrows it.
        unsafe { &mut *info_ptr }.valid |= INFO_IDAT;
    });
    // SAFETY: both are live.
    unsafe { read_end(png_ptr, info_ptr) };
}

/// What a user transform function is given: `png_row_info`.
#[repr(C)]
pub(crate) struct CRowInfo {
    pub(crate) width: u32,
    /// The padding after `width`: always 0, so the bytes the callback reads are defined.
    pub(crate) pad_width: u32,
    pub(crate) rowbytes: usize,
    pub(crate) color_type: u8,
    pub(crate) bit_depth: u8,
    pub(crate) channels: u8,
    pub(crate) pixel_depth: u8,
    /// The padding after `pixel_depth`: always 0.
    pub(crate) pad_end: u32,
}

// The layout of `png_row_info` on the 64-bit targets cg-libpng supports (docs/design.md, support scope): no byte of it is left to the compiler's padding, and a 32-bit build stops here.
const _: () = assert!(
    std::mem::size_of::<CRowInfo>() == 24,
    "the png_row_info padding is the 64-bit layout"
);

/// A gamma table, or None when it was not built.
fn some<T>(table: &[T]) -> Option<&[T]> {
    (!table.is_empty()).then_some(table)
}

/// `png_do_read_transformations`, then the checks `png_read_row` makes of
/// what is left: the row's pixel depth is the one the buffers were sized
/// for. Returns the message of a depth that is not.
///
/// `index_check` runs the palette index check. The sequential reader always
/// runs it; the push reader only when a transformation is set, because
/// upstream's `png_push_process_row` skips `png_do_read_transformations`
/// otherwise.
pub(crate) fn apply_transforms(
    png_ptr: *mut PngStruct,
    index_check: bool,
) -> Result<(), &'static std::ffi::CStr> {
    let user = with(png_ptr, |p| {
        let image = p.read.image?;
        let flags = p.pending.transformations;
        let rows = p.read.rows.as_mut()?;
        // SAFETY: `p.read.bufs` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let (row_buf, _) = unsafe { p.read.bufs.slices() };
        let n = rows.row_bytes();
        let mut info = RowInfo {
            width: rows.iwidth,
            rowbytes: n,
            color_type: image.color_type,
            bit_depth: image.bit_depth,
            channels: image.channels(),
            pixel_depth: image.pixel_depth(),
        };
        let trans_color = p.read.trans_color;
        let num_trans = usize::from(p.working.num_trans);
        let row = &mut row_buf[1..];
        // Verified (TG1, item 8): with no row step asked for, every step
        // below is skipped, so the row and `info` are left as they are.
        if row_steps_idle(flags, index_check, info.color_type, p.read.num_palette_max) {
            if flags & flag::USER_TRANSFORM == 0 {
                // Nothing runs after the steps but the depth note: make it
                // here, in this borrow, with the depth the steps left (#627).
                let progressive = rows.progressive;
                return Some(Err(rows
                    .note_depth(u32::from(info.pixel_depth))
                    .map_err(|e| e.message(progressive))));
            }
            return Some(Ok((info, flags, false, false)));
        }
        // The palette the expansion reads when the struct has none: a
        // constant, so no row builds it.
        const BLANK: [cg_libpng_core::info::Color; 256] = [cg_libpng_core::info::Color {
            red: 0,
            green: 0,
            blue: 0,
        }; 256];
        // SAFETY: `p.working.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        let palette = match unsafe { p.working.palette.as_slice() } {
            [] => &BLANK[..],
            some => some,
        };
        let tables = Tables::new(
            // SAFETY: `p.read.gamma_table` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_table.as_slice() }),
            // SAFETY: `p.read.gamma_to_1` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_to_1.as_slice() }),
            // SAFETY: `p.read.gamma_from_1` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_from_1.as_slice() }),
            // SAFETY: `p.read.gamma_16_table` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_16_table.as_slice() }),
            // SAFETY: `p.read.gamma_16_to_1` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_16_to_1.as_slice() }),
            // SAFETY: `p.read.gamma_16_from_1` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            some(unsafe { p.read.gamma_16_from_1.as_slice() }),
            p.read.gamma_shift,
        );
        let steps = RowSteps {
            flags,
            index_check,
            image_color_type: image.color_type,
            num_trans,
            palette,
            alpha: &p.read.alpha_table,
            trans_color,
            tables,
            rgb_red: u32::from(p.pending.rgb_to_gray_red),
            rgb_green: u32::from(p.pending.rgb_to_gray_green),
            background_is_gray: p.read.background_is_gray,
            background: p.pending.background,
            background_1: p.read.background_1,
            optimize_alpha: p.pending.optimize_alpha,
            // SAFETY: `p.read.palette_lookup` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            palette_lookup: some(unsafe { p.read.palette_lookup.as_slice() }),
            // SAFETY: `p.read.quantize_index` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            quantize_index: some(unsafe { p.read.quantize_index.as_slice() }),
            shift: p.pending.shift,
            filler: p.pending.filler,
            filler_after: p.pending.filler_after,
            num_palette: p.working.num_palette,
        };
        // Verified (RP1): the chain, each step under its TG1 gate, in
        // upstream's order.
        let mut max = p.read.num_palette_max;
        let done = read_row_steps(&mut info, row, &steps, &mut max);
        p.read.num_palette_max = max;
        if done.nongray {
            p.read.rgb_to_gray_status = 1;
        }
        Some(Ok((info, flags, done.unexpected_encode, done.nongray)))
    });
    let (mut info, flags, unexpected_encode, nongray) = match user {
        None => return Ok(()),
        Some(Err(noted)) => return noted,
        Some(Ok(rest)) => rest,
    };
    if nongray {
        match nongray_action(flags) {
            NongrayAction::Warn => {
                raise_warning(png_ptr, c"png_do_rgb_to_gray found nongray pixel");
            }
            NongrayAction::Error => {
                fail(png_ptr, c"png_do_rgb_to_gray found nongray pixel");
            }
            NongrayAction::None => {}
        }
    }
    if unexpected_encode {
        raise_warning(png_ptr, c"png_do_encode_alpha: unexpected call");
    }
    if flags & flag::USER_TRANSFORM != 0 {
        let (callback, row) = with(png_ptr, |p| {
            (
                p.pending.read_user_transform_fn,
                // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
                unsafe { p.read.bufs.slices() }
                    .0
                    .get_mut(1..)
                    .map_or(std::ptr::null_mut(), <[u8]>::as_mut_ptr),
            )
        });
        let mut c = CRowInfo {
            width: info.width,
            pad_width: 0,
            rowbytes: info.rowbytes,
            color_type: info.color_type,
            bit_depth: info.bit_depth,
            channels: info.channels,
            pixel_depth: info.pixel_depth,
            pad_end: 0,
        };
        if let Some(callback) = callback {
            // SAFETY: the application's callback, called as the C API
            // defines, with the row's description and bytes.
            let c: *mut std::ffi::c_void = (&raw mut c).cast();
            // SAFETY: as above.
            unsafe { callback.call(png_ptr, c, row) };
        }
        // The user transform says what it made of the depth and the channels.
        let (user_depth, user_channels) = with(png_ptr, |p| {
            (
                p.pending.user_transform_depth,
                p.pending.user_transform_channels,
            )
        });
        // Verified (RU1): upstream's description after the callback.
        info = user_row_info(
            RowInfo {
                width: c.width,
                rowbytes: c.rowbytes,
                color_type: c.color_type,
                bit_depth: c.bit_depth,
                channels: c.channels,
                pixel_depth: c.pixel_depth,
            },
            (user_depth, user_channels),
        );
    }
    with(png_ptr, |p| {
        p.read.rows.as_mut().map_or(Ok(()), |r| {
            let progressive = r.progressive;
            r.note_depth(u32::from(info.pixel_depth))
                .map_err(|e| e.message(progressive))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A read user transform that reports two channels of an 8-bit gray
    /// row, a 16-bit pixel the transforms were not planned for.
    ///
    /// # Safety
    /// `info` points at the `png_row_info` the library passes.
    unsafe extern "C-unwind" fn deepen(
        _png: *mut PngStruct,
        info: *mut std::ffi::c_void,
        _row: *mut u8,
    ) {
        // SAFETY: the library passes its `png_row_info`.
        unsafe { (*info.cast::<CRowInfo>()).channels = 2 };
    }

    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn a_row_read_after_a_recovered_row_overflow_is_refused_and_left_alone() {
        use crate::callbacks::png_set_read_user_transform_fn;
        use crate::testutil::{chunk, jumping, read_struct, zlib_stored};
        let raw = [0u8, 1, 2, 3, 4, 0, 5, 6, 7, 8];
        let mut file = b"\x89PNG\r\n\x1a\n".to_vec();
        file.extend(chunk(b"IHDR", &[0, 0, 0, 4, 0, 0, 0, 2, 8, 0, 0, 0, 0]));
        file.extend(chunk(b"IDAT", &zlib_stored(&raw)));
        file.extend(chunk(b"IEND", &[]));
        let (mut p, _src) = read_struct(file);
        let mut info = Box::new(PngInfo::default());
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is live and the callback is ours.
        unsafe { png_set_read_user_transform_fn(png, Some(deepen)) };
        // SAFETY: both are live and `png` is a read struct.
        let read = jumping(png, || unsafe { png_read_info(png, &mut *info) });
        assert_eq!(read, Ok(()));
        // The row is twice what the image needs, so a 16-bit row written
        // into it stays inside it.
        let mut row = [0xaau8; 8];
        // SAFETY: `png` is live and `row` holds 8 bytes.
        let first = jumping(png, || unsafe {
            png_read_row(png, row.as_mut_ptr(), std::ptr::null_mut())
        });
        assert_eq!(first, Err("sequential row overflow".into()));
        // The application recovers and reads on: `combine` refuses the row.
        // SAFETY: as above.
        let second = jumping(png, || unsafe {
            png_read_row(png, row.as_mut_ptr(), std::ptr::null_mut())
        });
        assert_eq!(second, Err("sequential row overflow".into()));
        assert_eq!(row, [0xaa; 8], "the refused row was written");
    }
}
