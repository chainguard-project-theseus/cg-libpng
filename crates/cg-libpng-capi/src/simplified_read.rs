//! `png_image_finish_read`: reading the image into the application's buffer
//! in the format it asked for. Upstream: pngread.c.
//!
//! The direct path sets the libpng transforms that make the requested format
//! and reads the rows into the buffer; the three local paths (scaling an
//! interlaced 16 bit image, composing on a background the application gave,
//! and the RGB to gray with alpha that libpng cannot do alone) read each row
//! into a local row and finish it here. The errors jump to the setjmp
//! `safe_execute` runs (`simplified.rs`, `csrc/safe_execute.c`).

use std::ffi::{c_int, c_void};

use cg_libpng_core::gamma;
use cg_libpng_core::info::Color;
use cg_libpng_core::interlace::pass_width;

use crate::callbacks::set_alpha_mode_fixed;
use crate::error::fail;
use crate::guard::guard;
use crate::rows::{read_row, read_update_info};
use crate::simplified::{
    FORMAT_ALPHA, FORMAT_COLOR, FORMAT_COLORMAP, FORMAT_LINEAR, Image, image_error, png_image_free,
    safe_execute,
};
use crate::state::{PngInfo, PngStruct};

/// `PNG_IMAGE_FLAG_16BIT_sRGB`.
const FLAG_16BIT_SRGB: u32 = 0x04;

/// `PNG_ALPHA_PNG` and the gamma names the code uses.
const ALPHA_PNG: c_int = 0;
const GAMMA_LINEAR: i32 = gamma::FP_1;
const DEFAULT_SRGB: i32 = -1;

/// The passes' geometry (verified, SV1); `png_image_format` (verified,
/// SF1).
pub(crate) use cg_libpng_core::simplified::{file_format, pass_geometry};
// Each pass's pixels and where they lie in the row (verified, PW1).
use cg_libpng_core::simplified::{PassCursor, pass_columns};
// The background arithmetic (verified, RC1) and the composite's channel
// (verified, CQ1, over RC1's composites).
use cg_libpng_core::simplified::{blend, composite_channel};
// png_image_read_background's checks and 8 bit pixels over a background
// (verified, BG1), and its 16 bit pixels (verified, BG2).
use cg_libpng_core::simplified::{
    FORMAT_AFIRST, GrayBackgroundRefusal, gray_background_check, gray_background_pixels8, gray_px16,
};
// png_image_read_direct's transform choice (verified, DR1).
use cg_libpng_core::simplified::{DirectInfoRefusal, direct_info_check, direct_input, direct_plan};
// png_image_finish_read's argument checks (verified, FR1).
use cg_libpng_core::simplified::{ReadRefusal, read_geometry};
// Each output row's offset from the buffer (verified, RW1).
use cg_libpng_core::simplified::{RowOffsets, row_offsets};

/// `png_image_read_control`.
pub(crate) struct Display {
    pub(crate) image: *mut Image,
    pub(crate) buffer: *mut u8,
    pub(crate) row_stride: i32,
    pub(crate) colormap: *mut u8,
    /// The application's background colour, NULL or readable: read only
    /// where alpha is removed, as libpng reads it (`Display::background`).
    pub(crate) background: *const Color,
    pub(crate) local_row: crate::simplified::LocalRow,
    /// Each output row's byte offset from `buffer` (verified, RW1).
    pub(crate) rows: RowOffsets,
    /// `file_encoding` (`P_*`) and `gamma_to_linear`, for the colour-map.
    pub(crate) file_encoding: i32,
    pub(crate) gamma_to_linear: i32,
    /// `colormap_processing` (`PNG_CMAP_*`).
    pub(crate) colormap_processing: i32,
}

impl Display {
    /// The application's background colour, if it gave one.
    ///
    /// # Safety
    /// `background` is NULL or readable, as the caller of
    /// `png_image_finish_read` promised.
    pub(crate) unsafe fn background(&self) -> Option<Color> {
        // SAFETY: the caller's contract.
        unsafe { self.background.as_ref() }.copied()
    }
}

/// One byte of the application's buffer, written.
///
/// # Safety
/// `base + index` is inside the buffer the application gave.
pub(crate) unsafe fn put8(base: *mut u8, index: isize, value: u8) {
    let at = base.wrapping_offset(index);
    // SAFETY: the caller's contract.
    unsafe { at.write(value) };
}

/// A 16 bit sample of the application's buffer, written (`index` in samples).
///
/// # Safety
/// As `put8`, for two bytes.
pub(crate) unsafe fn put16(base: *mut u8, index: isize, value: u16) {
    let at = base.cast::<u16>().wrapping_offset(index);
    // SAFETY: the caller's contract; the buffer may not be aligned.
    unsafe { at.write_unaligned(value) };
}

/// The internal struct, for one short use.
///
/// # Safety
/// `png_ptr` is the live internal struct of the image being read, and no
/// other reference to it is live while the returned one is.
pub(crate) unsafe fn sref<'a>(png_ptr: *mut PngStruct) -> &'a mut PngStruct {
    // SAFETY: the internal struct is live while the image reads and nothing
    // else borrows it across these short uses.
    unsafe { &mut *png_ptr }
}

/// The passes of the image.
pub(crate) fn passes_of(png_ptr: *mut PngStruct) -> usize {
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    if unsafe { sref(png_ptr) }.pending.interlaced {
        7
    } else {
        1
    }
}

/// The row pointer of row `y`: `buffer` plus the row's offset, which is at
/// most the last row's (verified, RW1). Every caller's `y` is below the
/// height, so the offset is always `Some`.
pub(crate) fn row_at(display: &Display, y: usize) -> *mut u8 {
    display.buffer.wrapping_add(display.rows.at(y).unwrap_or(0))
}

/// `png_image_read_direct_scaled`.
fn read_direct_scaled(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    row_bytes: usize,
    height: u32,
) {
    for _ in 0..passes_of(png_ptr) {
        for y in 0..height as usize {
            // SAFETY: the local row holds a transformed row.
            unsafe {
                read_row(
                    png_ptr,
                    display.local_row.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            };
            let out = row_at(display, y);
            // SAFETY: the application's row holds `row_bytes` bytes: it is
            // `width` pixels of the format (DL1), and the row holds as many
            // (FR1).
            unsafe { std::ptr::copy_nonoverlapping(display.local_row.as_ptr(), out, row_bytes) };
        }
    }
}

/// `png_image_read_composite`.
fn read_composite(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    format: u32,
    width: u32,
    height: u32,
) {
    let channels = if format & FORMAT_COLOR != 0 {
        3usize
    } else {
        1
    };
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let interlaced = unsafe { sref(png_ptr) }.pending.interlaced;
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let optimize = unsafe { sref(png_ptr) }.pending.optimize_alpha;
    for pass in 0..passes_of(png_ptr) {
        if interlaced && pass_width(width, pass) == 0 {
            continue;
        }
        let (_, _, start_row, row_step) = pass_geometry(interlaced, pass);
        // The pass's pixels, each `channels` bytes inside the row (PW1).
        let columns = pass_columns(interlaced, pass, width);
        let mut y = start_row;
        while y < height as usize {
            // SAFETY: the local row holds a transformed row.
            unsafe {
                read_row(
                    png_ptr,
                    display.local_row.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            };
            let out = row_at(display, y);
            let mut inpos = 0usize;
            // `x` is each pixel's first byte in turn, `(start + k * step) *
            // channels`; its `channels` bytes end within the row's `width *
            // channels` (PW1, PW2). The row's `width * channels` fits a
            // `usize`, so the cursor is there.
            if let Some(mut pixels) = columns.cursor(channels) {
                while let Some(x) = pixels.pixel() {
                    let alpha = display.local_row[inpos + channels];
                    if alpha > 0 {
                        for c in 0..channels {
                            let component = display.local_row[inpos + c];
                            let at = isize::try_from(x + c).unwrap_or(0);
                            // The row's byte is read only under an alpha
                            // below 255, as upstream reads it.
                            let current = if alpha < 255 {
                                // SAFETY: `x + c` is inside the
                                // application's row: `x + channels <= width
                                // * channels` (PW2).
                                unsafe { out.wrapping_offset(at).read() }
                            } else {
                                0
                            };
                            // The opaque copy, or the linear (optimize) or
                            // premultiplied composition: verified (CQ1).
                            let value = composite_channel(component, alpha, current, optimize);
                            // SAFETY: as above.
                            unsafe { put8(out, at, value) };
                        }
                    }
                    inpos += channels + 1;
                }
            }
            y += row_step;
        }
    }
}

/// `png_image_read_background`: the gray+alpha rows libpng made with the RGB
/// to gray and the gamma but not the composition.
fn read_background(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    format: u32,
    width: u32,
    height: u32,
) {
    // The background is read here, on the path that removes alpha, as
    // libpng reads it.
    // SAFETY: the background is NULL or readable, as the caller of
    // png_image_finish_read promised.
    let background = unsafe { display.background() };
    let checked = {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        // SAFETY: the image is live while it reads, and no other reference to its info is live during this use.
        let info = unsafe { info_of(display) };
        // Verified (BG1): upstream's checks in its order.
        gray_background_check(
            p.pending.transformations,
            info.channels,
            info.ihdr.bit_depth,
            format,
        )
    };
    let sixteen = match checked {
        Ok(sixteen) => sixteen,
        Err(GrayBackgroundRefusal::LostRgbToGray) => fail(png_ptr, c"lost rgb to gray"),
        Err(GrayBackgroundRefusal::UnexpectedCompose) => fail(png_ptr, c"unexpected compose"),
        Err(GrayBackgroundRefusal::Channels) => fail(png_ptr, c"lost/gained channels"),
        Err(GrayBackgroundRefusal::EightBit) => fail(png_ptr, c"unexpected 8-bit transformation"),
        Err(GrayBackgroundRefusal::BitDepth) => fail(png_ptr, c"unexpected bit depth"),
    };
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let interlaced = unsafe { sref(png_ptr) }.pending.interlaced;
    let passes = passes_of(png_ptr);
    if !sixteen {
        // The 8 bit format has no alpha (BG1) and is gray, so a row of
        // the application's buffer is `width` bytes (FR1's stride check).
        let background8 = background.map(|bg| bg.green);
        for pass in 0..passes {
            if interlaced && pass_width(width, pass) == 0 {
                continue;
            }
            let (_, _, start_row, row_step) = pass_geometry(interlaced, pass);
            // The pass's pixels in a row, each one byte inside the row
            // (PW1).
            let columns = pass_columns(interlaced, pass, width);
            let count = columns.count();
            let mut y = start_row;
            while y < height as usize {
                // SAFETY: the local row holds a transformed row.
                unsafe {
                    read_row(
                        png_ptr,
                        display.local_row.as_mut_ptr(),
                        std::ptr::null_mut(),
                    )
                };
                let out = row_at(display, y);
                match background8 {
                    None => {
                        // Composed over the application's row, read only
                        // under a partial alpha, as upstream reads it: no
                        // slice of the row, whose other bytes may be
                        // uninitialised.
                        let mut inpos = 0usize;
                        // `x` is each pixel's column in turn, below
                        // `width` (PW1, PW2).
                        if let Some(mut pixels) = columns.cursor(1) {
                            while let Some(x) = pixels.pixel() {
                                let alpha = display.local_row[inpos + 1];
                                let gray = display.local_row[inpos];
                                let at = isize::try_from(x).unwrap_or(0);
                                if alpha > 0 {
                                    let mut component = gray;
                                    if alpha < 255 {
                                        // SAFETY: column `x` is below
                                        // `width`, inside the application's
                                        // row (PW2).
                                        let current = unsafe { out.wrapping_offset(at).read() };
                                        // Verified (RC1).
                                        component = blend(gray, alpha, current);
                                    }
                                    // SAFETY: as above.
                                    unsafe { put8(out, at, component) };
                                }
                                inpos += 2;
                            }
                        }
                    }
                    Some(back) => {
                        // Upstream only writes the application's row here,
                        // which may be uninitialised: the values are made
                        // in the local row (verified, BG1) and written
                        // through the pointer, with no slice of the row.
                        gray_background_pixels8(&mut display.local_row, count, back);
                        if let Some(mut pixels) = columns.cursor(1) {
                            for &value in &display.local_row[..count] {
                                // The cursor gives `count` columns, each
                                // below `width` (PW1, PW2).
                                let Some(x) = pixels.pixel() else { break };
                                let at = isize::try_from(x).unwrap_or(0);
                                // SAFETY: column `x` is inside the row.
                                unsafe { put8(out, at, value) };
                            }
                        }
                    }
                }
                y += row_step;
            }
        }
    } else {
        // The 16 bit rows are linear gray, with the alpha kept for an
        // ALPHA format: `w` bytes a column, 2 or 4.
        let alpha_kept = format & FORMAT_ALPHA != 0;
        let w = 2 * (1 + usize::from(alpha_kept));
        // The alpha first: `AFIRST` with the alpha kept.
        let swap = alpha_kept && format & FORMAT_AFIRST != 0;
        for pass in 0..passes {
            if interlaced && pass_width(width, pass) == 0 {
                continue;
            }
            let (_, _, start_row, row_step) = pass_geometry(interlaced, pass);
            // The pass's pixels in a row, each `w` bytes inside the row
            // (PW1).
            let columns = pass_columns(interlaced, pass, width);
            let count = columns.count();
            let mut y = start_row;
            while y < height as usize {
                // SAFETY: the local row holds a transformed row.
                unsafe {
                    read_row(
                        png_ptr,
                        display.local_row.as_mut_ptr(),
                        std::ptr::null_mut(),
                    )
                };
                // The step is doubled for this linear format, so
                // upstream's `y * (step / 2)` samples are `y * step` bytes.
                let out = row_at(display, y);
                // Upstream only writes the application's row here, which
                // may be uninitialised: each pixel's output bytes are made
                // (verified, BG2) and written through the pointer, with no
                // slice of the row.
                let (pixels, _) = display.local_row[..4 * count].as_chunks::<4>();
                // The row writer made for this layout: its `w` is the
                // cursor's.
                if let Some(cursor) = columns.cursor(w) {
                    if alpha_kept {
                        // SAFETY: `out` is row `y` of the application's
                        // buffer, `width * w` bytes or more (FR1, RW1), the
                        // row the cursor walks, and `w` is 4 here.
                        unsafe { write_gray16_row::<true>(out, pixels, cursor, swap) };
                    } else {
                        // SAFETY: as above, with `w` 2.
                        unsafe { write_gray16_row::<false>(out, pixels, cursor, swap) };
                    }
                }
                y += row_step;
            }
        }
    }
}

/// One row of `read_background`'s 16 bit pixels: each of `pixels` made
/// (verified, BG2) and written to `out` at the cursor's next position, 4
/// bytes when `ALPHA_KEPT` and 2 otherwise (the cursor's `w`). A function
/// of its own, kept out of line, so that the pixel loop has the registers
/// to itself (#578), and made once for each layout, so that the loop does
/// not test it per pixel (#595).
///
/// # Safety
/// `out` is the start of a row of the application's buffer that `cursor`
/// walks: writable for the cursor's `width * w` bytes. The cursor's `w` is
/// 4 when `ALPHA_KEPT` and 2 otherwise.
#[inline(never)]
unsafe fn write_gray16_row<const ALPHA_KEPT: bool>(
    out: *mut u8,
    pixels: &[[u8; 4]],
    mut cursor: PassCursor,
    swap: bool,
) {
    let little = cfg!(target_endian = "little");
    for &[b0, b1, b2, b3] in pixels {
        let (o0, o1, o2, o3) = gray_px16(b0, b1, b2, b3, swap, little);
        // The cursor gives a pixel's first byte, and its `w` bytes end
        // within the row's `width * w` (PW1, PW2).
        let Some(x) = cursor.pixel() else { break };
        let at = out.wrapping_add(x);
        if ALPHA_KEPT {
            // SAFETY: as just said, with `w` 4 here and 2 below (the
            // caller's contract); the write is unaligned and reads nothing.
            unsafe { at.cast::<[u8; 4]>().write_unaligned([o0, o1, o2, o3]) };
        } else {
            // SAFETY: as above.
            unsafe { at.cast::<[u8; 2]>().write_unaligned([o0, o1]) };
        }
    }
}

/// The info of the image being read: the one the finishing call was given,
/// which need not be where `png_image_begin_read_*` left the image (the
/// struct's `error_ptr`) if the application copied it in between.
///
/// # Safety
/// `display.image` is the live image being read, and no other reference to
/// its info is live while the returned one is.
pub(crate) unsafe fn info_of<'a>(display: &Display) -> &'a mut PngInfo {
    // SAFETY: the image is live while it reads.
    let control = unsafe { (*display.image).opaque };
    // SAFETY: the control block is live.
    let info = unsafe { (*control).info_ptr };
    // SAFETY: the info is live and nothing else borrows it during a use.
    unsafe { &mut *info }
}

/// `png_image_skip_unused_chunks`: ignore every chunk the read does not use.
pub(crate) fn skip_unused_chunks(png_ptr: *mut PngStruct) {
    const NEVER: c_int = 1;
    const AS_DEFAULT: c_int = 0;
    const USED: [u8; 35] = *b"bKGD\0cHRM\0cICP\0gAMA\0mDCV\0sBIT\0sRGB\0";
    // SAFETY: the struct is live; the list is `USED.len() / 5` names.
    unsafe {
        crate::data_chunks::png_set_keep_unknown_chunks(png_ptr, NEVER, std::ptr::null(), -1)
    };
    // SAFETY: as above.
    unsafe {
        crate::data_chunks::png_set_keep_unknown_chunks(png_ptr, AS_DEFAULT, USED.as_ptr(), 7)
    };
}

/// `png_image_read_direct`.
#[allow(clippy::too_many_lines)]
fn read_direct(display: &mut Display) -> bool {
    let image = display.image;
    // SAFETY: the image and its control block are live.
    let (png_ptr, format, flags, width, height) = guard(|| {
        // SAFETY: as above.
        let i = unsafe { &*image };
        // SAFETY: as above.
        let c = unsafe { &*i.opaque };
        (c.png_ptr, i.format, i.flags, i.width, i.height)
    });
    crate::transforms::set_expand(png_ptr);
    let base_format = {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        let (color_type, bit_depth) = p.read.image.map_or((0, 0), |i| (i.color_type, i.bit_depth));
        file_format(color_type, bit_depth, p.working.num_trans)
    } & !FORMAT_COLORMAP;
    let srgb16 = flags & FLAG_16BIT_SRGB != 0;
    // The colour step and the input gamma: verified (DR1).
    let input = direct_input(format, base_format, srgb16);
    if input.gray_to_rgb {
        crate::transforms::set_gray_to_rgb(png_ptr);
    }
    if input.rgb_to_gray {
        crate::callbacks::set_rgb_to_gray_fixed(png_ptr, 1, -1, -1);
    }
    let input_gamma = if input.input_gamma_linear {
        GAMMA_LINEAR
    } else {
        DEFAULT_SRGB
    };
    set_alpha_mode_fixed(png_ptr, ALPHA_PNG, input_gamma);
    let output_gamma = if format & FORMAT_LINEAR != 0 {
        GAMMA_LINEAR
    } else {
        DEFAULT_SRGB
    };
    // The local background's gamma test, after the alpha mode above set
    // the screen gamma, and only where the plan consults it.
    let gamma_insignificant = input.local_background && {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        let file = gamma::resolve_file_gamma(
            p.pending.file_gamma,
            p.read.chunk_gamma,
            p.pending.default_gamma,
            p.pending.screen_gamma,
        );
        gamma::muldiv(output_gamma, file, gamma::FP_1).is_some_and(|g| !gamma::significant(g))
    };
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let interlaced = unsafe { sref(png_ptr) }.pending.interlaced;
    // The transforms and local steps of the read: verified (DR1),
    // upstream's order, with the change left exactly the bits outside the
    // six flags handled.
    let plan = direct_plan(
        format,
        base_format,
        srgb16,
        gamma_insignificant,
        interlaced,
        !display.background.is_null(),
        cfg!(target_endian = "little"),
    );
    let linear = plan.output_linear;
    if plan.expand_16 {
        crate::transforms::set_expand_16(png_ptr);
    }
    if plan.scale_16 {
        crate::transforms::set_scale_16(png_ptr);
    }
    if plan.strip_alpha {
        crate::transforms::set_strip_alpha(png_ptr);
    }
    if plan.set_background {
        // SAFETY: the background is not NULL (the plan's premise), and
        // readable, as the caller of png_image_finish_read promised.
        if let Some(bg) = unsafe { display.background() } {
            let c = cg_libpng_core::info::Color16 {
                pad: 0,
                index: 0,
                red: u16::from(bg.red),
                green: u16::from(bg.green),
                blue: u16::from(bg.blue),
                gray: u16::from(bg.green),
            };
            // SAFETY: `c` is a readable colour.
            unsafe { crate::callbacks::set_background_fixed(png_ptr, &raw const c, 1, 0, 0) };
        }
    }
    if plan.add_alpha {
        let filler: u32 = if linear { 65535 } else { 255 };
        let place = if plan.add_alpha_first { 0 } else { 1 };
        // SAFETY: the struct is live.
        unsafe { crate::rtrans::png_set_add_alpha(png_ptr, filler, place) };
    }
    set_alpha_mode_fixed(png_ptr, plan.mode, output_gamma);
    if plan.bgr {
        crate::transforms::set_bgr(png_ptr);
    }
    if plan.swap_alpha {
        crate::transforms::set_swap_alpha(png_ptr);
    }
    if plan.swap {
        crate::transforms::set_swap(png_ptr);
    }
    if plan.change != 0 {
        fail(png_ptr, c"png_read_image: unsupported transformation");
    }
    let format = plan.format;
    let do_local_compose = plan.local_compose;
    // 0: no, 1: maybe, 2: required (to avoid double gamma correction).
    let do_local_background = plan.local_background;
    let do_local_scale = plan.local_scale;
    skip_unused_chunks(png_ptr);
    let mut passes = 0usize;
    if !do_local_compose && do_local_background != 2 {
        // SAFETY: the struct is live.
        passes = usize::try_from(unsafe { crate::callbacks::png_set_interlace_handling(png_ptr) })
            .unwrap_or(1);
    }
    // SAFETY: the image is live while it reads, and no other reference to
    // its info is live during this use.
    let info_ptr = std::ptr::from_mut(unsafe { info_of(display) });
    // SAFETY: both are live; the struct is a read struct.
    unsafe { read_update_info(png_ptr, info_ptr) };
    {
        // SAFETY: the image is live while it reads, and no other reference to its info is live during this use.
        let info = unsafe { info_of(display) };
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        // The format the transforms produced against the one asked for:
        // verified (DI1), upstream's three errors in its order.
        match direct_info_check(
            info.ihdr.color_type,
            info.ihdr.bit_depth,
            p.pending.transformations,
            p.pending.filler_after,
            format,
            do_local_compose,
            do_local_background,
        ) {
            Ok(()) => {}
            Err(DirectInfoRefusal::AlphaLost) => {
                fail(png_ptr, c"png_image_read: alpha channel lost");
            }
            Err(DirectInfoRefusal::UnexpectedSwap) => {
                fail(png_ptr, c"unexpected alpha swap transformation");
            }
            Err(DirectInfoRefusal::Invalid) => {
                fail(png_ptr, c"png_read_image: invalid transformations");
            }
        }
    }
    // The row step (doubled when linear) and each row's offset: verified
    // (RW1). A step that overflows an `isize`, or a last row past the
    // address space (32 bit only, ABI-019), is refused.
    match row_offsets(display.row_stride, linear, height) {
        Some(rows) => display.rows = rows,
        None => fail(png_ptr, c"png_image_finish_read: row_stride too large"),
    }
    // The transformed row the loops below read: `width` pixels of `format`
    // (the application's row, FR1), or, where a local compose or background
    // keeps an alpha `format` lacks, one more channel (the local row they
    // index). Verified over `png_read_update_info`'s row (DL1), for the
    // transforms set above (seam S-dl1).
    // SAFETY: the image is live while it reads, and no other reference to its info is live during this use.
    let row_bytes = unsafe { info_of(display) }.rowbytes;
    if do_local_compose {
        if !display.local_row.reset(row_bytes) {
            fail(png_ptr, c"Out of memory");
        }
        read_composite(display, png_ptr, format, width, height);
    } else if do_local_background == 2 {
        if !display.local_row.reset(row_bytes) {
            fail(png_ptr, c"Out of memory");
        }
        read_background(display, png_ptr, format, width, height);
    } else if do_local_scale {
        if !display.local_row.reset(row_bytes) {
            fail(png_ptr, c"Out of memory");
        }
        read_direct_scaled(display, png_ptr, row_bytes, height);
    } else {
        for _ in 0..passes {
            for y in 0..height as usize {
                let row = row_at(display, y);
                // SAFETY: the application's row holds a row of the format.
                unsafe { read_row(png_ptr, row, std::ptr::null_mut()) };
            }
        }
    }
    true
}

/// `png_image_finish_read`: read the image into `buffer` in the format set
/// in `image`.
///
/// # Safety
/// `image` is NULL or a live `png_image`; `background` is NULL or readable;
/// `buffer` is NULL or valid for the image in its format with `row_stride`;
/// `colormap` is NULL or valid for its entries.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_finish_read(
    image: *mut Image,
    background: *const Color,
    buffer: *mut c_void,
    row_stride: i32,
    colormap: *mut c_void,
) -> c_int {
    let image = guard(|| image);
    // SAFETY: the caller passes NULL or a live image.
    let Some((version, width, height, format, entries, has_control)) = guard(|| {
        // SAFETY: as above.
        unsafe { image.as_ref() }.map(|i| {
            (
                i.version,
                i.width,
                i.height,
                i.format,
                i.colormap_entries,
                !i.opaque.is_null(),
            )
        })
    }) else {
        return 0;
    };
    if version != crate::simplified::IMAGE_VERSION {
        return image_error(image, "png_image_finish_read: damaged PNG_IMAGE_VERSION");
    }
    // The argument checks and the row stride: verified (FR1), upstream's
    // order; a stride of 0 is too large.
    let row_stride = match read_geometry(
        format,
        width,
        height,
        row_stride,
        has_control && !buffer.is_null(),
        entries,
        !colormap.is_null(),
    ) {
        Ok(s) => s,
        Err(ReadRefusal::RowStrideTooLarge) => {
            return image_error(image, "png_image_finish_read: row_stride too large");
        }
        Err(ReadRefusal::InvalidArgument) => {
            return image_error(image, "png_image_finish_read: invalid argument");
        }
        Err(ReadRefusal::ImageTooLarge) => {
            return image_error(image, "png_image_finish_read: image too large");
        }
        Err(ReadRefusal::NoColormap) => {
            return image_error(image, "png_image_finish_read[color-map]: no color-map");
        }
    };
    let mut display = Display {
        image,
        buffer: buffer.cast(),
        row_stride,
        colormap: colormap.cast(),
        background,
        local_row: crate::simplified::LocalRow::NONE,
        rows: RowOffsets::none(),
        file_encoding: 0,
        gamma_to_linear: 0,
        colormap_processing: 0,
    };
    let result = if format & FORMAT_COLORMAP != 0 {
        // The colour-map first, then the pixels through it; a failure of the
        // first frees the image and the second does not run.
        safe_execute(image, || {
            crate::simplified_cmap::read_colormap(&mut display)
        }) != 0
            && safe_execute(image, || {
                crate::simplified_cmap::read_colormapped(&mut display)
            }) != 0
    } else {
        safe_execute(image, || read_direct(&mut display)) != 0
    };
    // The row buffer is freed here, after the reads, whether they succeeded
    // or an error jumped back to `safe_execute`.
    display.local_row.release();
    let result = c_int::from(result);
    // SAFETY: the caller's contract; a failed read has freed the image.
    unsafe { png_image_free(image) };
    result
}
