//! The colour-mapped output of `png_image_finish_read`: building the
//! colour-map for the file's colour type and mapping the rows to indices.
//! Upstream: pngread.c (`png_image_read_colormap`, `png_image_read_and_map`,
//! `png_image_read_colormapped`).

use cg_libpng_core::gamma;
// `PNG_RGB_INDEX`, `png_gamma_not_sRGB` and the background colours
// (verified, SV1).
use cg_libpng_core::info::{Color, Color16};
use cg_libpng_core::simplified::{colour, gamma_not_srgb, gray_colour};
// The pass's columns (verified, PW1, PW2) and the row's mapping to
// colour-map indices (verified, MR1; the indices MP1).
use cg_libpng_core::simplified::{map_indices, pass_columns};
// The colour-map entry's channel offsets (verified, ES1).
use cg_libpng_core::simplified::{EntrySlots, entry_slots};
// The colour-map read's final checks (verified, CK1).
use cg_libpng_core::simplified::{BackgroundRefusal, check_background, colormap_fits};
// The colour-mapped read's transforms and processing check (verified, MO1).
use cg_libpng_core::simplified::{colormap_transforms, colormapped_ok};
// Each output row's offset from the buffer (verified, RW1).
use cg_libpng_core::simplified::row_offsets;
// The colour-map entry's values: EP1's plan, the conversions and the
// premultiply (verified, EV1).
use cg_libpng_core::simplified::{EntryValues, entry_values};
// The colour-map read's background and default gamma (verified, BK1).
use cg_libpng_core::simplified::{
    colormap_background, colormap_default_gamma, colormap_needs_background,
};
// The colour-map read's plan choice (verified, CS1).
use cg_libpng_core::simplified::{ColormapArm, colormap_arm};
// The background compare's entry spans (verified, BE1).
use cg_libpng_core::simplified::{RGB_COLORMAP_ENTRIES, entry_span};
// Each plan's entry sequence, its compose and its outcome (verified, CE1,
// over GM1, GS1, GC1, GX1, RG1, MK1, HA1, PP1, DG1 and CC1).
use cg_libpng_core::cmapbuild::{CMAP_NONE, CmapBuild, CmapRefusal};

use crate::callbacks::set_alpha_mode_fixed;
use crate::error::fail;
use crate::rows::{read_row, read_update_info};
use crate::simplified::{FORMAT_LINEAR, Image};
use crate::simplified_read::{
    Display, info_of, pass_geometry, passes_of, put8, put16, row_at, skip_unused_chunks, sref,
};
use crate::state::PngStruct;

use cg_libpng_core::interlace::pass_width;
use std::ffi::CStr;

/// Encodings of the data (`P_*`).
use cg_libpng_core::simplified::{P_FILE, P_LINEAR8, P_NOTSET, P_SRGB};

/// `set_file_encoding`.
fn set_file_encoding(display: &mut Display, png_ptr: *mut PngStruct) {
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let p = unsafe { sref(png_ptr) };
    let g = gamma::resolve_file_gamma(
        p.pending.file_gamma,
        p.read.chunk_gamma,
        p.pending.default_gamma,
        p.pending.screen_gamma,
    );
    if g == 0 {
        fail(png_ptr, c"internal: default gamma not set");
    }
    if gamma::significant(g) {
        if gamma_not_srgb(g) {
            display.file_encoding = P_FILE;
            display.gamma_to_linear = gamma::reciprocal(g);
        } else {
            display.file_encoding = P_SRGB;
        }
    } else {
        display.file_encoding = P_LINEAR8;
    }
}

fn png_ptr_of(display: &Display) -> *mut PngStruct {
    // SAFETY: the image and its control block are live while it reads.
    let control = unsafe { (*display.image).opaque };
    // SAFETY: as above.
    unsafe { (*control).png_ptr }
}

/// Make the build's entries from request `*k` until it has none, in order:
/// each request resolved (`png_colormap_compose` for a composed entry, its
/// `decode_gamma` setting the file encoding first when a `P_FILE`
/// foreground needs it and it is not set), then written.
fn emit_entries(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    build: &CmapBuild,
    k: &mut u32,
    palette: &[Color],
    trans: &[u8],
) {
    // The output format and its channels' offsets in an entry (verified,
    // ES1: each below `channels` and distinct), read once for the build:
    // nothing the build does changes the image's format.
    // SAFETY: the image is live.
    let format = unsafe { (*display.image).format };
    let slots = entry_slots(format);
    // Each request's index, values and encoding (verified, CE1).
    while let Some(request) = build.request(*k, palette, trans) {
        if request.needs_file_encoding() && display.file_encoding == P_NOTSET {
            set_file_encoding(display, png_ptr);
        }
        let Some(e) = request.resolve(display.file_encoding, display.gamma_to_linear) else {
            fail(png_ptr, c"unexpected encoding (internal error)");
        };
        create_colormap_entry(
            display, png_ptr, format, &slots, e.index, e.red, e.green, e.blue, e.alpha, e.encoding,
        );
        *k += 1;
    }
}

/// `png_create_colormap_entry`, for the image's `format`, whose offsets
/// `slots` are.
#[allow(clippy::too_many_arguments)] // upstream's seven, plus png_ptr, format and slots read once per build (emit_entries)
fn create_colormap_entry(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    format: u32,
    slots: &EntrySlots,
    ip: u32,
    red: u32,
    green: u32,
    blue: u32,
    alpha: u32,
    mut encoding: i32,
) {
    if ip > 255 {
        fail(png_ptr, c"color-map index out of range");
    }
    if encoding == P_FILE {
        if display.file_encoding == P_NOTSET {
            set_file_encoding(display, png_ptr);
        }
        encoding = display.file_encoding;
    }
    // The conversions (EP1's plan), the output encoding test and, for a
    // linear output, the premultiply: verified (EV1), each value at most
    // 65535 for a linear output and 255 otherwise. None is upstream's
    // "bad encoding (internal error)", or a channel wider than its
    // encoding, which no caller passes.
    let Some(EntryValues {
        red,
        green,
        blue,
        alpha,
    }) = entry_values(
        format,
        EntryValues {
            red,
            green,
            blue,
            alpha,
        },
        encoding,
        display.gamma_to_linear,
    )
    else {
        fail(png_ptr, c"bad encoding (internal error)");
    };
    let s = slots;
    let channels = s.channels;
    let base = display.colormap;
    let ip = usize::try_from(ip).unwrap_or(usize::MAX);
    let linear = format & FORMAT_LINEAR != 0;
    let w = |i: usize, v: u32| {
        // The sample's offset, `ip * channels + i` and below
        // `256 * channels`: verified (EX1). The index was checked against
        // 255 and `i` is below `channels` (ES1), so it is always there.
        if let Some(at) = s.sample(ip, i) {
            if linear {
                // SAFETY: the colour-map holds `colormap_entries` entries
                // of the format, and the caller's entry is one of them.
                unsafe {
                    put16(
                        base,
                        at.cast_signed(),
                        u16::try_from(v & 0xffff).unwrap_or(0),
                    );
                }
            } else {
                // SAFETY: as above.
                unsafe { put8(base, at.cast_signed(), u8::try_from(v & 0xff).unwrap_or(0)) };
            }
        }
    };
    match channels {
        4 | 3 => {
            if channels == 4 {
                w(s.alpha, alpha);
            }
            w(s.blue, blue);
            w(s.green, green);
            w(s.red, red);
        }
        2 | 1 => {
            if channels == 2 {
                w(s.alpha, alpha);
            }
            w(s.green, green);
        }
        _ => {}
    }
}

fn set_background(png_ptr: *mut PngStruct, c: Color16) {
    // SAFETY: `c` is a readable colour.
    unsafe { crate::callbacks::set_background_fixed(png_ptr, &raw const c, 1, 0, 0) };
}

/// `png_image_read_colormap`: build the colour-map and set the transforms
/// that make libpng produce what the row mapping expects.
pub(crate) fn read_colormap(display: &mut Display) -> bool {
    let png_ptr = png_ptr_of(display);
    // SAFETY: the image is live.
    let (output_format, image_flags, entries_given) = unsafe {
        let i = &*display.image;
        (i.format, i.flags, i.colormap_entries)
    };
    let (color_type, bit_depth, num_trans, trans_gray) = {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        let ihdr = p.read.image.unwrap_or_default();
        (
            ihdr.color_type,
            ihdr.bit_depth,
            u32::from(p.working.num_trans),
            u32::from(p.read.trans_color.gray),
        )
    };
    // The application's background is read only where it is used, as
    // upstream reads it.
    let bg = if colormap_needs_background(color_type, num_trans, output_format) {
        // SAFETY: the background is NULL or readable, as the caller of
        // png_image_finish_read promised.
        unsafe { display.background() }
    } else {
        None
    };
    // Verified (BK1): black, the application's colour, or white.
    let Some(back) = colormap_background(color_type, num_trans, output_format, bg) else {
        fail(
            png_ptr,
            c"background color must be supplied to remove alpha/transparency",
        );
    };
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    unsafe { sref(png_ptr) }.pending.default_gamma =
        // Verified (BK1).
        colormap_default_gamma(bit_depth, image_flags);
    // The plan: verified (CS1).
    let arm = colormap_arm(color_type, bit_depth, num_trans, output_format, back);
    // Each plan's "too few entries" error (and the invalid colour type's).
    let too_few: &CStr = match arm {
        ColormapArm::Gray8 => c"gray[8] color-map: too few entries",
        ColormapArm::Gray16 => c"gray[16] color-map: too few entries",
        ColormapArm::GaAlpha => c"gray+alpha color-map: too few entries",
        ColormapArm::GaGray => c"gray-alpha color-map: too few entries",
        ColormapArm::GaCompose => c"ga-alpha color-map: too few entries",
        ColormapArm::RgbGa => c"rgb[ga] color-map: too few entries",
        ColormapArm::RgbGray => c"rgb[gray] color-map: too few entries",
        ColormapArm::RgbAlpha => c"rgb+alpha color-map: too few entries",
        ColormapArm::RgbBackground => c"rgb-alpha color-map: too few entries",
        ColormapArm::Rgb => c"rgb color-map: too few entries",
        ColormapArm::Palette => c"palette color-map: too few entries",
        ColormapArm::Invalid => c"invalid PNG color type",
    };
    // The palette and its tRNS alphas, for the palette plan: copies in
    // fixed arrays, not Vecs, since this frame may be jumped over by an
    // error (`fail` below), which skips destructors.
    let mut palette_all = [Color::default(); 256];
    let mut trans_all = [0u8; 256];
    let (n_palette, n_trans, num_palette) = if color_type == 3 {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
        let palette = unsafe { crate::arrays::RawExt::as_slice(&p.working.palette) };
        // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
        let alpha = unsafe { crate::arrays::RawExt::as_slice(&p.working.trans_alpha) };
        let n = palette.len().min(256);
        palette_all[..n].copy_from_slice(&palette[..n]);
        let m = alpha.len().min(256);
        trans_all[..m].copy_from_slice(&alpha[..m]);
        (n, m, p.working.num_palette)
    } else {
        (0, 0, 0)
    };
    let palette = &palette_all[..n_palette];
    let trans = &trans_all[..n_trans];
    // The file gamma the RGB-to-gray plan consults.
    let g = {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        gamma::resolve_file_gamma(
            p.pending.file_gamma,
            p.read.chunk_gamma,
            p.pending.default_gamma,
            p.pending.screen_gamma,
        )
    };
    // The plan's build, its entries checked against the application's
    // `colormap_entries`: verified (CE1).
    let mut build = match CmapBuild::new(
        color_type,
        bit_depth,
        num_trans,
        trans_gray,
        output_format,
        entries_given,
        bg,
        num_palette,
        n_trans,
        g,
    ) {
        Ok(b) => b,
        Err(CmapRefusal::NoBackground) => fail(
            png_ptr,
            c"background color must be supplied to remove alpha/transparency",
        ),
        Err(CmapRefusal::Invalid) => fail(png_ptr, c"invalid PNG color type"),
        Err(CmapRefusal::TooFew) => fail(png_ptr, too_few),
    };
    // The RGB-to-gray plans convert the RGB to gray first, then use the
    // gray maps.
    if matches!(arm, ColormapArm::RgbGa | ColormapArm::RgbGray) {
        crate::callbacks::set_rgb_to_gray_fixed(png_ptr, 1, -1, -1);
    }
    let mut k = 0;
    emit_entries(display, png_ptr, &build, &mut k, palette, trans);
    if matches!(arm, ColormapArm::RgbBackground) {
        // Does the entry the RGB algorithm picks for the background match
        // the one just made? Each entry's bytes, inside a colour-map of
        // `entries_given` entries: verified (BE1). Both are below the 244
        // entries checked above, so `None` is not reached.
        let (Some((own_at, len)), Some((std_at, _))) = (
            entry_span(output_format, RGB_COLORMAP_ENTRIES, entries_given),
            entry_span(output_format, build.background_cube_entry(), entries_given),
        ) else {
            fail(png_ptr, too_few);
        };
        // SAFETY: the application's colour-map holds `entries_given` entries of the format's size (the C API's contract), and each span lies inside it (BE1).
        let a = unsafe { std::slice::from_raw_parts(display.colormap.wrapping_add(own_at), len) };
        // SAFETY: as above.
        let b = unsafe { std::slice::from_raw_parts(display.colormap.wrapping_add(std_at), len) };
        if a == b {
            set_background(png_ptr, colour(back.0, back.1, back.2));
        } else {
            // The 27 half-alpha entries composed onto the background
            // follow (CE1).
            build.mix();
            emit_entries(display, png_ptr, &build, &mut k, palette, trans);
        }
    }
    // The gray background libpng substitutes: verified (CE1, GS1, RG1).
    if let Some(gray) = build.background_gray() {
        set_background(png_ptr, gray_colour(gray));
    }
    if matches!(arm, ColormapArm::Gray8 | ColormapArm::Palette) && bit_depth < 8 {
        crate::transforms::set_packing(png_ptr);
    }
    // The entries, processing, data encoding, background index and tRNS
    // expansion: verified (CE1).
    let o = build.outcome();
    finish_colormap(
        display,
        png_ptr,
        o.entries,
        o.processing,
        o.encoding,
        o.background_index,
        o.expand_trns,
    )
}

/// The end of `png_image_read_colormap`: the transforms the processing needs,
/// and the checks of the background index.
fn finish_colormap(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    cmap_entries: u32,
    output_processing: u32,
    data_encoding: i32,
    background_index: u32,
    expand_trns: bool,
) -> bool {
    let (num_trans, color_type, bit_depth) = {
        // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
        let p = unsafe { sref(png_ptr) };
        let ihdr = p.read.image.unwrap_or_default();
        (p.working.num_trans, ihdr.color_type, ihdr.bit_depth)
    };
    // The transforms, or the bad data option: verified (MO1); set in
    // upstream's order.
    let Some(t) = colormap_transforms(expand_trns, num_trans, color_type, bit_depth, data_encoding)
    else {
        fail(png_ptr, c"bad data option (internal error)");
    };
    if t.expand {
        crate::transforms::set_expand(png_ptr);
    }
    if t.srgb_alpha_mode {
        set_alpha_mode_fixed(png_ptr, 0, 220_000);
    }
    if t.scale_16 {
        crate::transforms::set_scale_16(png_ptr);
    }
    // SAFETY: the image is live.
    let given = unsafe { (*display.image).colormap_entries };
    // Verified (CK1).
    if !colormap_fits(cmap_entries, given) {
        fail(png_ptr, c"color map overflow (BAD internal error)");
    }
    // SAFETY: the image is live and nothing else borrows it.
    unsafe { (*display.image).colormap_entries = cmap_entries };
    // The background index each processing option expects: verified (CK1).
    match check_background(output_processing, background_index, cmap_entries) {
        Ok(()) => {}
        Err(BackgroundRefusal::Processing) => {
            fail(png_ptr, c"bad processing option (internal error)")
        }
        Err(BackgroundRefusal::Index) => fail(png_ptr, c"bad background index (internal error)"),
    }
    display.colormap_processing = i32::try_from(output_processing).unwrap_or(0);
    true
}

/// `png_image_read_and_map`: read the rows libpng made and map them to
/// colour-map indices.
fn read_and_map(display: &mut Display, png_ptr: *mut PngStruct, width: u32, height: u32) {
    // SAFETY: the internal struct is live while the image reads, and no other reference to it is live during this use.
    let interlaced = unsafe { sref(png_ptr) }.pending.interlaced;
    let proc = u32::try_from(display.colormap_processing).unwrap_or(0);
    for pass in 0..passes_of(png_ptr) {
        if interlaced && pass_width(width, pass) == 0 {
            continue;
        }
        let (_, _, start_row, step_row) = pass_geometry(interlaced, pass);
        // The pass's columns, each inside the row (PW1).
        let columns = pass_columns(interlaced, pass, width);
        let mut y = start_row;
        while y < height as usize {
            // SAFETY: the local row holds the row libpng makes.
            unsafe {
                read_row(
                    png_ptr,
                    display.local_row.as_mut_ptr(),
                    std::ptr::null_mut(),
                )
            };
            // The pass's pixels' indices, in place at the front of the local
            // row: verified (MR1; the indices MP1). Another mode maps
            // nothing, as upstream maps none.
            if map_indices(proc, &mut display.local_row, columns.count()) {
                let out = row_at(display, y);
                // Index `k` goes to the pass's column `k`, inside the
                // application's row (PW1, PW2). A plain row's columns are
                // all of its `width` bytes, so its indices are one copy.
                if !interlaced {
                    let n = columns.count().min(display.local_row.len());
                    // SAFETY: the application's row holds `width` bytes at
                    // `row_at` (RW1), and a plain pass's count is `width`
                    // (PW1); the local row is ours and does not overlap it.
                    unsafe { std::ptr::copy_nonoverlapping(display.local_row.as_ptr(), out, n) };
                } else if columns.step() == 1 {
                    // A pass of step 1 (Adam7's last) takes `count` adjacent
                    // columns from its first, so its indices are one copy
                    // too (#658).
                    if let Some(first) = columns.at(0, 1) {
                        let n = columns.count().min(display.local_row.len());
                        // SAFETY: the pass's last column, `first + n - 1`,
                        // is below `width` (PW1, step 1), so the `n` bytes
                        // at `first` are inside the application's row, which
                        // holds `width` bytes at `row_at` (RW1); the local
                        // row is ours and does not overlap it.
                        unsafe {
                            std::ptr::copy_nonoverlapping(
                                display.local_row.as_ptr(),
                                out.wrapping_add(first),
                                n,
                            )
                        };
                    }
                } else if let Some(mut pixels) = columns.cursor(1) {
                    // The row's `width` bytes fit a `usize`, so the cursor is
                    // there; it gives `count` columns, one an index.
                    for &index in display.local_row.iter().take(columns.count()) {
                        let Some(x) = pixels.pixel() else { break };
                        // SAFETY: `x` is inside the application's row: `x + 1
                        // <= width` (PW2); the row is the application's, which
                        // holds `width` bytes at `row_at` (RW1).
                        unsafe { out.wrapping_add(x).write(index) };
                    }
                }
            }
            y += step_row;
        }
    }
}

/// `png_image_read_colormapped`: read the rows through the colour-map.
pub(crate) fn read_colormapped(display: &mut Display) -> bool {
    let png_ptr = png_ptr_of(display);
    // SAFETY: the image is live.
    let (width, height, entries) = unsafe {
        let i: &Image = &*display.image;
        (i.width, i.height, i.colormap_entries)
    };
    skip_unused_chunks(png_ptr);
    let mut passes = 0usize;
    if u32::try_from(display.colormap_processing).is_ok_and(|p| p == CMAP_NONE) {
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
        let screen = unsafe { sref(png_ptr) }.pending.screen_gamma;
        let (ct, depth) = (info.ihdr.color_type, info.ihdr.bit_depth);
        let processing = u32::try_from(display.colormap_processing).unwrap_or(99);
        // Verified (MO1).
        if !colormapped_ok(processing, ct, depth, screen, entries) {
            fail(png_ptr, c"bad color-map processing (internal error)");
        }
    }
    // Each row's offset: verified (RW1). The step (one byte an index) always
    // fits an `isize`; a last row past the address space (32 bit only,
    // ABI-019) is refused.
    match row_offsets(display.row_stride, false, height) {
        Some(rows) => display.rows = rows,
        None => fail(png_ptr, c"png_image_finish_read: row_stride too large"),
    }
    if passes == 0 {
        // SAFETY: the image is live while it reads, and no other reference to its info is live during this use.
        let row_bytes = unsafe { info_of(display) }.rowbytes;
        if !display.local_row.reset(row_bytes) {
            fail(png_ptr, c"Out of memory");
        }
        read_and_map(display, png_ptr, width, height);
    } else {
        for _ in 0..passes {
            for y in 0..height as usize {
                let row = row_at(display, y);
                // SAFETY: the application's row holds a row of indices.
                unsafe { read_row(png_ptr, row, std::ptr::null_mut()) };
            }
        }
    }
    true
}
