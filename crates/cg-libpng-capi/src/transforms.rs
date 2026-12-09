//! The read transforms: asking for them, the setup before the first row and
//! what they do to the description of the image.
//!
//! Upstream: the `png_set_*` functions of pngrtran.c and pngtrans.c,
//! `png_init_read_transformations` and `png_read_transform_info`.

use cg_libpng_core::compose;
use cg_libpng_core::dispatch::Known;
use cg_libpng_core::gamma;
use cg_libpng_core::gplan;
use cg_libpng_core::info::{Color8, Color16};
use cg_libpng_core::rcheck;
// png_init_read_transformations' first half (verified, IT1).
use cg_libpng_core::rinit::{Phase1State, phase1};
// Its second half (verified, IT2).
use cg_libpng_core::rinit2::{Phase2State, phase2, phase2_plan};
use cg_libpng_core::rtran::{self, Shape, flag};

use crate::arrays::RawExt;
use crate::callbacks::rtran_ok;
use crate::error::{app_error, fail, raise_warning};
use crate::hookmem;
use crate::state::{PngInfo, PngStruct};
use crate::util::with as with_png;
use cg_libpng_core::stored::Raw;

/// Run `f` on the png_struct. The reference lives only for the call.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// The colour type and bit depth the IHDR gave a read or a write struct; 0
/// and 0 before it did, as upstream's zeroed `png_struct` has them.
pub(crate) fn image_of(p: &PngStruct) -> (u8, u8) {
    let image = if p.is_read() {
        p.read.image
    } else {
        p.write.image
    };
    image.map_or((0, 0), |i| (i.color_type, i.bit_depth))
}

/// Turn on `bits` if transforms may still be requested (`png_rtran_ok`).
pub(crate) fn request(png_ptr: *mut PngStruct, bits: u32) {
    if rtran_ok(png_ptr, false) {
        with(png_ptr, |p| p.pending.transformations |= bits);
    }
}

pub(crate) fn set_scale_16(png_ptr: *mut PngStruct) {
    request(png_ptr, flag::SCALE_16);
}

pub(crate) fn set_strip_16(png_ptr: *mut PngStruct) {
    request(png_ptr, flag::STRIP_16);
}

pub(crate) fn set_strip_alpha(png_ptr: *mut PngStruct) {
    request(png_ptr, flag::STRIP_ALPHA);
}

pub(crate) fn set_expand(png_ptr: *mut PngStruct) {
    request(png_ptr, flag::EXPAND | flag::EXPAND_TRNS);
}

pub(crate) fn set_expand_16(png_ptr: *mut PngStruct) {
    request(png_ptr, flag::EXPAND_16 | flag::EXPAND | flag::EXPAND_TRNS);
}

pub(crate) fn set_gray_to_rgb(png_ptr: *mut PngStruct) {
    if rtran_ok(png_ptr, false) {
        // `png_set_expand_gray_1_2_4_to_8`, then the colour.
        with(png_ptr, |p| {
            p.pending.transformations |= flag::EXPAND | flag::GRAY_TO_RGB
        });
    }
}

/// `png_set_packing` and `png_set_packswap`: only for low bit depths. A
/// read struct refuses packing that would widen its rows (an image below 8
/// bits) once reading has started (#768), whether `png_set_packing`,
/// `png_read_png` or the simplified API asks; at 8 bits or more the call
/// changes nothing, as upstream's does, and is taken.
pub(crate) fn set_packing(png_ptr: *mut PngStruct) {
    // Verified (FL1): whether pngtrans.c's depth test sets `PNG_PACK`.
    let widens = with(png_ptr, |p| {
        rcheck::packing(image_of(p).1, p.pending.transformations).1
    });
    if widens && !crate::rtrans::read_request_ok(png_ptr) {
        return;
    }
    with(png_ptr, |p| {
        // Verified (FL1).
        let (bits, applied) = rcheck::packing(image_of(p).1, p.pending.transformations);
        p.pending.transformations = bits;
        if applied {
            // A writer's rows are then one byte a pixel.
            p.write.usr_bit_depth = 8;
        }
    });
}

pub(crate) fn set_packswap(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        // Verified (FL1).
        p.pending.transformations = rcheck::packswap(image_of(p).1, p.pending.transformations);
    });
}

/// `png_set_swap`: only for 16-bit samples.
pub(crate) fn set_swap(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        // Verified (FL1).
        p.pending.transformations = rcheck::swap(image_of(p).1, p.pending.transformations);
    });
}

// Verified (UT1): the four plain flags, for png_read_png and the
// simplified API.
pub(crate) fn set_invert_mono(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        p.pending.transformations = rcheck::invert_mono(p.pending.transformations)
    });
}

pub(crate) fn set_invert_alpha(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        p.pending.transformations = rcheck::invert_alpha(p.pending.transformations)
    });
}

pub(crate) fn set_bgr(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        p.pending.transformations = rcheck::bgr(p.pending.transformations)
    });
}

pub(crate) fn set_swap_alpha(png_ptr: *mut PngStruct) {
    with(png_ptr, |p| {
        p.pending.transformations = rcheck::swap_alpha(p.pending.transformations)
    });
}

/// `png_set_shift`: the significant bits must fit the image.
pub(crate) fn set_shift(png_ptr: *mut PngStruct, true_bits: &Color8) {
    let invalid = with(png_ptr, |p| {
        let (color_type, depth) = image_of(p);
        // Verified (SS1).
        let invalid = !cg_libpng_core::wtran::shift_valid(color_type, depth, true_bits);
        if !invalid {
            p.pending.transformations |= flag::SHIFT;
            p.pending.shift = *true_bits;
        }
        invalid
    });
    if invalid {
        app_error(png_ptr, c"png_set_shift: invalid shift values");
    }
}

/// `png_build_gamma_table`: the 8 bit table for images of up to 8 bits,
/// else the 16 bit one, and for composing the tables to and from linear.
/// The tables are blocks the hooks serve, made here outside the guard.
fn build_gamma_tables(png_ptr: *mut PngStruct, file: i32, screen: i32, flags: u32) {
    // `plan_gamma_tables` (verified, GP1): the sizes and the gammas.
    let Some(plan) = with(png_ptr, |p| {
        gplan::plan_gamma_tables(p.read.image, p.read.sig_bit, file, screen, flags)
    }) else {
        return;
    };
    // Tables from an earlier call go, after the warning upstream gives, which
    // may jump: they are still the struct's then. Each is taken out just
    // before its free, so a free hook that raises strands one table alone.
    let had = with(png_ptr, |p| {
        !p.read.gamma_table.is_null() || !p.read.gamma_16_table.is_null()
    });
    if had {
        raise_warning(png_ptr, c"gamma table being rebuilt");
    }
    let eight: [fn(&mut PngStruct) -> &mut Raw<u8>; 3] = [
        |p| &mut p.read.gamma_table,
        |p| &mut p.read.gamma_to_1,
        |p| &mut p.read.gamma_from_1,
    ];
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for pick in eight.iter().copied() {
        let b = with(png_ptr, |p| std::mem::replace(pick(p), Raw::NONE));
        // SAFETY: each is empty or a block made by `hookmem`; nothing
        // droppable is live.
        unsafe { hookmem::free(png_ptr, b) };
    }
    let sixteen: [fn(&mut PngStruct) -> &mut Raw<u16>; 3] = [
        |p| &mut p.read.gamma_16_table,
        |p| &mut p.read.gamma_16_to_1,
        |p| &mut p.read.gamma_16_from_1,
    ];
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for pick in sixteen.iter().copied() {
        let b = with(png_ptr, |p| std::mem::replace(pick(p), Raw::NONE));
        // SAFETY: as above.
        unsafe { hookmem::free(png_ptr, b) };
    }
    if plan.bit_depth <= 8 {
        // SAFETY: the struct is live and nothing droppable is live.
        let table = unsafe { hookmem::alloc::<u8>(png_ptr, 256) };
        with(png_ptr, |p| p.read.gamma_table = table);
        if plan.linear {
            // SAFETY: as above.
            let to_1 = unsafe { hookmem::alloc::<u8>(png_ptr, 256) };
            with(png_ptr, |p| p.read.gamma_to_1 = to_1);
            // SAFETY: as above.
            let from_1 = unsafe { hookmem::alloc::<u8>(png_ptr, 256) };
            with(png_ptr, |p| p.read.gamma_from_1 = from_1);
        }
        with(png_ptr, |p| {
            // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
            unsafe { p.read.gamma_table.as_mut_slice() }
                .copy_from_slice(&gamma::table_8bit(plan.correction));
            if plan.linear {
                // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
                unsafe { p.read.gamma_to_1.as_mut_slice() }
                    .copy_from_slice(&gamma::table_8bit(plan.file_to_linear));
                // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
                unsafe { p.read.gamma_from_1.as_mut_slice() }
                    .copy_from_slice(&gamma::table_8bit(plan.linear_to_screen));
            }
        });
        return;
    }
    let len = gamma::table_16_len(plan.shift);
    // SAFETY: the struct is live and nothing droppable is live.
    let table = unsafe { hookmem::alloc::<u16>(png_ptr, len) };
    with(png_ptr, |p| p.read.gamma_16_table = table);
    if plan.linear {
        // SAFETY: as above.
        let to_1 = unsafe { hookmem::alloc::<u16>(png_ptr, len) };
        with(png_ptr, |p| p.read.gamma_16_to_1 = to_1);
        // SAFETY: as above.
        let from_1 = unsafe { hookmem::alloc::<u16>(png_ptr, len) };
        with(png_ptr, |p| p.read.gamma_16_from_1 = from_1);
    }
    with(png_ptr, |p| {
        p.read.gamma_shift = plan.shift;
        if plan.reducing {
            gamma::build_16to8_table(
                // SAFETY: `p.read.gamma_16_table` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.read.gamma_16_table.as_mut_slice() },
                plan.shift,
                gamma::reciprocal(plan.correction),
            );
        } else {
            gamma::build_16bit_table(
                // SAFETY: `p.read.gamma_16_table` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.read.gamma_16_table.as_mut_slice() },
                plan.shift,
                plan.correction,
            );
        }
        if plan.linear {
            gamma::build_16bit_table(
                // SAFETY: `p.read.gamma_16_to_1` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.read.gamma_16_to_1.as_mut_slice() },
                plan.shift,
                plan.file_to_linear,
            );
            gamma::build_16bit_table(
                // SAFETY: `p.read.gamma_16_from_1` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.read.gamma_16_from_1.as_mut_slice() },
                plan.shift,
                plan.linear_to_screen,
            );
        }
    });
}

/// Free the gamma tables and the quantizing tables, when the struct is
/// destroyed.
///
/// # Safety
/// `png_ptr` is a live read struct, and nothing droppable is live.
pub(crate) unsafe fn free_read_tables(png_ptr: *mut PngStruct) {
    // One at a time, each taken out just before its free, so a free hook
    // that raises strands that table alone (design 5.5).
    let bytes: [fn(&mut PngStruct) -> &mut Raw<u8>; 5] = [
        |p| &mut p.read.gamma_table,
        |p| &mut p.read.gamma_to_1,
        |p| &mut p.read.gamma_from_1,
        |p| &mut p.read.palette_lookup,
        |p| &mut p.read.quantize_index,
    ];
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for pick in bytes.iter().copied() {
        let b = with(png_ptr, |p| std::mem::replace(pick(p), Raw::NONE));
        // SAFETY: each is empty or a block made by `hookmem`.
        unsafe { hookmem::free(png_ptr, b) };
    }
    let words: [fn(&mut PngStruct) -> &mut Raw<u16>; 3] = [
        |p| &mut p.read.gamma_16_table,
        |p| &mut p.read.gamma_16_to_1,
        |p| &mut p.read.gamma_16_from_1,
    ];
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for pick in words.iter().copied() {
        let b = with(png_ptr, |p| std::mem::replace(pick(p), Raw::NONE));
        // SAFETY: as above.
        unsafe { hookmem::free(png_ptr, b) };
    }
}

/// `png_gamma_correct`: by the bit depth of the file.
fn gamma_correct(bit_depth: u8, value: u16, gamma_value: i32) -> u16 {
    if bit_depth == 8 {
        u16::from(gamma::correct_8bit(u32::from(value), gamma_value))
    } else {
        gamma::correct_16bit(u32::from(value), gamma_value)
    }
}

/// `png_init_read_transformations`, for the transforms that exist: what
/// the transforms imply for each other, for the palette and for the
/// background, and the gamma tables they need. Returns the message of an
/// error to raise.
/// What the first half of `png_init_read_transformations` leaves for the
/// second: the flags so far, the gamma, and whether the tables are needed.
type Phase1 = cg_libpng_core::rinit::Phase1Result;

/// The first half: what the transforms imply for each other, for the
/// palette and for the background, up to the decision about the gamma tables.
fn init_phase1(p: &mut PngStruct) -> Result<Phase1, &'static std::ffi::CStr> {
    let seen = p.read.seen;
    let mut s = Phase1State {
        flags: p.pending.transformations,
        image: p.read.image.map(|i| (i.color_type, i.bit_depth)),
        file_gamma: p.pending.file_gamma,
        chunk_gamma: p.read.chunk_gamma,
        default_gamma: p.pending.default_gamma,
        screen_gamma: p.pending.screen_gamma,
        optimize_alpha: p.pending.optimize_alpha,
        num_trans: p.working.num_trans,
        rgb_to_gray_set: p.pending.rgb_to_gray_set,
        rgb_to_gray_red: p.pending.rgb_to_gray_red,
        rgb_to_gray_green: p.pending.rgb_to_gray_green,
        seen_mdcv: seen.has(Known::Mdcv),
        seen_srgb: seen.has(Known::Srgb),
        seen_chrm: seen.has(Known::Chrm),
        chromaticities: p.read.chromaticities,
        background: p.pending.background,
        background_1: p.read.background_1,
        background_is_gray: p.read.background_is_gray,
        trans_color: p.read.trans_color,
        background_gamma_type: p.pending.background_gamma_type,
        background_gamma: p.pending.background_gamma,
    };
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    let palette = unsafe { p.working.palette.as_slice() };
    // SAFETY: the block is live: the fence frees it only outside this call, and nothing else borrows its items.
    let trans_alpha = unsafe { p.working.trans_alpha.as_mut_slice() };
    // The gamma, the alpha cancellations, the coefficients, the palette's or
    // the RGB image's steps, the background and the table decision, in
    // upstream's order: verified (IT1).
    let r = phase1(&mut s, palette, trans_alpha);
    // What the chain changes; the flags go to the second half.
    p.pending.file_gamma = s.file_gamma;
    p.pending.screen_gamma = s.screen_gamma;
    p.pending.optimize_alpha = s.optimize_alpha;
    p.working.num_trans = s.num_trans;
    p.pending.rgb_to_gray_red = s.rgb_to_gray_red;
    p.pending.rgb_to_gray_green = s.rgb_to_gray_green;
    p.pending.background = s.background;
    p.read.background_1 = s.background_1;
    p.read.background_is_gray = s.background_is_gray;
    p.read.trans_color = s.trans_color;
    r.map_err(|compose::CoefficientsInternal| c"internal error handling cHRM coefficients")
}

/// The second half: with the tables built, the palette and the background.
/// Returns whether to warn about the combination of gamma, background and
/// RGB to gray; an error carries that answer too, as upstream warns before
/// it raises.
fn init_phase2(p: &mut PngStruct, ph: Phase1) -> Result<bool, (bool, &'static std::ffi::CStr)> {
    let mut s = Phase2State {
        flags: p.pending.transformations,
        image: p.read.image.map(|i| (i.color_type, i.bit_depth)),
        num_palette: p.working.num_palette,
        num_trans: p.working.num_trans,
        optimize_alpha: p.pending.optimize_alpha,
        background: p.pending.background,
        background_1: p.read.background_1,
        background_gamma_type: p.pending.background_gamma_type,
        background_gamma: p.pending.background_gamma,
        sig_bit: p.read.sig_bit,
    };
    // Which gammas the background is corrected by, and at which depth
    // (verified, IT2); the corrections themselves are floating point,
    // which Verus does not reason about.
    let plan = phase2_plan(&s, ph);
    let bg = s.background;
    let by = |gv: i32| {
        gamma::significant(gv).then(|| Color16 {
            red: gamma_correct(plan.depth, bg.red, gv),
            green: gamma_correct(plan.depth, bg.green, gv),
            blue: gamma_correct(plan.depth, bg.blue, gv),
            gray: gamma_correct(plan.depth, bg.gray, gv),
            ..bg
        })
    };
    let fixed = match plan.gammas {
        Some((g, gs)) => (by(g), by(gs)),
        None => (None, None),
    };
    // SAFETY: the block is live: the fence frees it only outside this call, and nothing else borrows its items.
    let palette = unsafe { p.working.palette.as_mut_slice() };
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    let trans_alpha = unsafe { p.working.trans_alpha.as_slice() };
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    let table = unsafe { p.read.gamma_table.as_slice() };
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    let to_1 = unsafe { p.read.gamma_to_1.as_slice() };
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    let from_1 = unsafe { p.read.gamma_from_1.as_slice() };
    // PH1's step (the palette composed through the tables, the background
    // brought to the screen gamma, the palette through the gamma table, or
    // the palette composed without gamma), then the palette shift by sBIT,
    // in upstream's order: verified (IT2).
    let r = phase2(
        &mut s,
        ph,
        plan.gammas,
        fixed,
        palette,
        trans_alpha,
        table,
        to_1,
        from_1,
    );
    // What the chain changes.
    p.pending.transformations = s.flags;
    p.pending.optimize_alpha = s.optimize_alpha;
    p.pending.background = s.background;
    p.read.background_1 = s.background_1;
    p.pending.background_gamma_type = s.background_gamma_type;
    r.map_err(|warn| (warn, c"invalid background gamma type"))
}

/// Rebuild `read.alpha_table` from the decoder's tRNS alphas and count
/// (verified, TB1: `transform::alpha_table`). Called where either changes:
/// `set_trns` (the alphas) and the end of `init_read_transformations`
/// (the count the tRNS handler set, and what phase 1 makes of both).
pub(crate) fn refresh_alpha_table(p: &mut PngStruct) {
    // SAFETY: `p.working.trans_alpha` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
    let alpha = unsafe { p.working.trans_alpha.as_slice() };
    p.read.alpha_table =
        cg_libpng_core::transform::alpha_table(alpha, usize::from(p.working.num_trans));
}

pub(crate) fn init_read_transformations(png_ptr: *mut PngStruct) {
    let phase = match with(png_ptr, init_phase1) {
        Ok(ph) => ph,
        Err(message) => fail(png_ptr, message),
    };
    if phase.need_tables && phase.image_known {
        build_gamma_tables(png_ptr, phase.file, phase.screen, phase.flags);
    }
    match with(png_ptr, |p| init_phase2(p, phase)) {
        Ok(true) => {
            raise_warning(
                png_ptr,
                c"libpng does not support gamma+background+rgb_to_gray",
            );
        }
        Ok(false) => {}
        Err((warn, message)) => {
            if warn {
                raise_warning(
                    png_ptr,
                    c"libpng does not support gamma+background+rgb_to_gray",
                );
            }
            fail(png_ptr, message)
        }
    }
    with(png_ptr, refresh_alpha_table);
}

/// `png_read_transform_info`: what the transforms make of the description
/// in `info`.
/// # Safety
/// `info_ptr` is a live png_info that nothing else borrows.
pub(crate) unsafe fn read_transform_info(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    // The info is borrowed in two spans, before the raise below and after
    // it, so no reference to it is live while the error function runs.
    let (flags, num_trans, have_palette, mut shape) = {
        // SAFETY: the caller's contract; the borrow ends with the block.
        let info = unsafe { &mut *info_ptr };
        let (flags, num_trans, have_palette) = with(png_ptr, |p| {
            // The info's palette is the corrected copy of the decoder's.
            if info.ihdr.color_type == 3 {
                // SAFETY: `info.palette` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                let to = unsafe { info.palette.as_mut_slice() };
                // SAFETY: `p.working.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                let from = unsafe { p.working.palette.as_slice() };
                if to.len() == from.len() {
                    to.copy_from_slice(from);
                }
            }
            (
                p.pending.transformations,
                p.working.num_trans,
                !p.working.palette.is_null(),
            )
        });
        let shape = Shape {
            width: info.ihdr.width,
            color_type: info.ihdr.color_type,
            bit_depth: info.ihdr.bit_depth,
            channels: info.ihdr.channels(),
            pixel_depth: info.ihdr.pixel_depth(),
            rowbytes: info.rowbytes,
            num_trans: info.num_trans,
        };
        (flags, num_trans, have_palette, shape)
    };
    let user = with(png_ptr, |p| {
        (
            p.pending.user_transform_depth,
            p.pending.user_transform_channels,
        )
    });
    let have_cube = with(png_ptr, |p| !p.read.palette_lookup.is_null());
    if rtran::transform_info(flags, num_trans, have_palette, user, have_cube, &mut shape).is_err() {
        fail(png_ptr, rtran::PALETTE_MISSING);
    }
    // SAFETY: the caller's contract; nothing else borrows the info now.
    let info = unsafe { &mut *info_ptr };
    info.ihdr.color_type = shape.color_type;
    info.ihdr.bit_depth = shape.bit_depth;
    info.channels = shape.channels;
    info.num_trans = shape.num_trans;
    info.rowbytes = shape.rowbytes;
    with(png_ptr, |p| {
        p.read.info_rowbytes = shape.rowbytes;
        // The background composed on, and the file gamma now in effect.
        if flags & flag::COMPOSE != 0 {
            info.background = p.pending.background;
        }
        info.gamma = p.pending.file_gamma;
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::read_struct;
    use cg_libpng_core::ihdr::Ihdr;

    fn gray(bit_depth: u8) -> Ihdr {
        Ihdr {
            width: 1,
            height: 1,
            bit_depth,
            color_type: 0,
            ..Ihdr::default()
        }
    }

    /// `init_phase1` writes back what IT1's chain changes: the tRNS count
    /// the strip cancels, the tRNS colour and background the gray expansion
    /// scales, `background_1`, and the resolved gammas.
    #[test]
    fn init_phase1_stores_what_the_chain_changes() {
        let (mut p, _src) = read_struct(Vec::new());
        p.read.image = Some(gray(8));
        p.pending.transformations = flag::STRIP_ALPHA;
        p.working.num_trans = 1;
        p.pending.optimize_alpha = true;
        let ph = init_phase1(&mut p).expect("no coefficients asked for");
        assert_eq!(p.working.num_trans, 0);
        assert!(!p.pending.optimize_alpha);
        assert_eq!(
            (p.pending.file_gamma, p.pending.screen_gamma),
            (ph.file, ph.screen)
        );

        let (mut p, _src) = read_struct(Vec::new());
        p.read.image = Some(gray(2));
        p.pending.transformations = flag::BACKGROUND_EXPAND | flag::EXPAND;
        // A tRNS entry, or the alpha step drops the expansion.
        p.working.num_trans = 1;
        p.read.trans_color.gray = 1;
        p.pending.background.gray = 2;
        init_phase1(&mut p).expect("no coefficients asked for");
        // A 2 bit gray scales by 0x55 to 8 bits.
        assert_eq!(
            (
                p.read.trans_color.red,
                p.read.trans_color.green,
                p.read.trans_color.blue
            ),
            (0x55, 0x55, 0x55)
        );
        assert_eq!(p.pending.background.red, 0xaa);
        assert_eq!(p.read.background_1, p.pending.background);
    }

    /// `init_phase2` writes back what IT2's chain changes: the flags, the
    /// backgrounds and their gamma type (the background step), and
    /// `optimize_alpha` (the palette compose step).
    #[test]
    fn init_phase2_stores_what_the_chain_changes() {
        let ph = |flags| Phase1 {
            flags,
            file: 45455,
            screen: 220_000,
            need_tables: true,
            image_known: true,
        };
        // A gray image composed with a unique background gamma: both
        // gammas are significant, and the corrections differ.
        let (mut p, _src) = read_struct(Vec::new());
        p.read.image = Some(gray(8));
        p.pending.transformations = 0;
        let bg = Color16 {
            pad: 0,
            index: 0,
            red: 100,
            green: 100,
            blue: 100,
            gray: 100,
        };
        p.pending.background = bg;
        p.read.background_1 = bg;
        p.pending.background_gamma_type = 3;
        p.pending.background_gamma = 220_000;
        assert_eq!(init_phase2(&mut p, ph(flag::COMPOSE)), Ok(false));
        assert_eq!(p.pending.transformations, flag::COMPOSE);
        assert_eq!(p.pending.background_gamma_type, 1);
        let (back, one) = (p.pending.background, p.read.background_1);
        assert_ne!(back.gray, one.gray);
        assert_ne!(back.gray, 100);
        assert_ne!(one.gray, 100);
        // By 1/2.2 (to 1.0) a mid gray rises.
        assert!(one.gray > 100);

        // A palette image composed through the tables clears
        // `optimize_alpha` and `PNG_COMPOSE`.
        let (mut p, _src) = read_struct(Vec::new());
        p.read.image = Some(Ihdr {
            color_type: 3,
            ..gray(8)
        });
        p.pending.optimize_alpha = true;
        p.pending.background_gamma_type = 2;
        assert_eq!(
            init_phase2(&mut p, ph(flag::COMPOSE | flag::GAMMA)),
            Ok(false)
        );
        assert!(!p.pending.optimize_alpha);
        assert_eq!(p.pending.transformations, 0);
    }
}
