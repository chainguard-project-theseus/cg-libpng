//! The remaining getters of pngget.c, and the byte helpers of png.c and
//! pngrutil.c, that read what the info already holds.
//!
//! Each returns 0 (or NULL) for a NULL `png_ptr` or `png_info`, as upstream
//! does. Where upstream writes to an output without a NULL check, this
//! tolerates a NULL output (ABI-003).

use std::ffi::{c_char, c_int};

use cg_libpng_core::gamma::muldiv;
use cg_libpng_core::getval::{
    OFFSET_MICROMETER, OFFSET_PIXEL, aspect_ratio_fixed, offset_in, per_meter, ppi_from_ppm,
    sig_diff, sig_len,
};
use cg_libpng_core::info::{INFO_CHRM, INFO_CLLI, INFO_MDCV, INFO_OFFS, INFO_PHYS, INFO_SCAL};

use crate::calibration::scal_atof;
use crate::error::{fixed, raise_warning};
use crate::guard::guard;
use crate::header::put;
use crate::state::{PngInfo, PngStruct};
use crate::version::VER;

/// The info, when neither pointer is NULL.
///
/// # Safety
/// `info_ptr` is NULL or a live png_info, not borrowed mutably while the
/// returned reference is used.
unsafe fn info_of<'a>(png_ptr: *const PngStruct, info_ptr: *const PngInfo) -> Option<&'a PngInfo> {
    if png_ptr.is_null() {
        return None;
    }
    // SAFETY: the callers' contract: NULL or a live png_info.
    unsafe { info_ptr.as_ref() }
}

// ------------------------------------------------------------------ IHDR

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_color_type(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    guard(|| unsafe { info_of(png_ptr, info_ptr) }.map_or(0, |i| i.ihdr.color_type))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_bit_depth(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    guard(|| unsafe { info_of(png_ptr, info_ptr) }.map_or(0, |i| i.ihdr.bit_depth))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_filter_type(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    guard(|| unsafe { info_of(png_ptr, info_ptr) }.map_or(0, |i| i.ihdr.filter_type))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_compression_type(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    guard(|| unsafe { info_of(png_ptr, info_ptr) }.map_or(0, |i| i.ihdr.compression_type))
}

/// The channels `png_set_IHDR` or the reader stored: 0 until there is an
/// IHDR.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_channels(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    guard(|| unsafe { info_of(png_ptr, info_ptr) }.map_or(0, |i| i.channels))
}

// ------------------------------------------------------------------ pHYs

fn phys(png_ptr: *const PngStruct, info_ptr: *const PngInfo) -> Option<(u32, u32, u8)> {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    let i = unsafe { info_of(png_ptr, info_ptr) }?;
    (i.valid & INFO_PHYS != 0).then_some((
        i.x_pixels_per_unit,
        i.y_pixels_per_unit,
        i.phys_unit_type,
    ))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_pixels_per_meter(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    guard(|| phys(png_ptr, info_ptr).map_or(0, |(x, y, unit)| per_meter(x, y, unit).0))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_pixels_per_meter(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    guard(|| phys(png_ptr, info_ptr).map_or(0, |(x, y, unit)| per_meter(x, y, unit).1))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pixels_per_meter(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    guard(|| phys(png_ptr, info_ptr).map_or(0, |(x, y, unit)| per_meter(x, y, unit).2))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pixels_per_inch(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    // SAFETY: forwarded from the caller.
    guard(|| ppi_from_ppm(unsafe { png_get_pixels_per_meter(png_ptr, info_ptr) }))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_pixels_per_inch(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    // SAFETY: forwarded from the caller.
    guard(|| ppi_from_ppm(unsafe { png_get_x_pixels_per_meter(png_ptr, info_ptr) }))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_pixels_per_inch(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    // SAFETY: forwarded from the caller.
    guard(|| ppi_from_ppm(unsafe { png_get_y_pixels_per_meter(png_ptr, info_ptr) }))
}

/// `y_pixels_per_unit / x_pixels_per_unit` as a `float`; 0 without a pHYs
/// or with an x resolution of 0.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pixel_aspect_ratio(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> f32 {
    guard(|| match phys(png_ptr, info_ptr) {
        #[allow(clippy::cast_precision_loss)] // upstream divides two floats
        Some((x, y, _)) if x != 0 => y as f32 / x as f32,
        _ => 0.0,
    })
}

/// The same ratio scaled by 100,000; 0 when a resolution is 0 or over
/// `PNG_UINT_31_MAX`, or the result overflows.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pixel_aspect_ratio_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    guard(|| phys(png_ptr, info_ptr).map_or(0, |(x, y, _)| aspect_ratio_fixed(x, y)))
}

/// `png_get_pHYs_dpi`: the resolution, in dots per inch when the unit is the
/// metre.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pHYs_dpi(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    res_x: *mut u32,
    res_y: *mut u32,
    unit_type: *mut c_int,
) -> u32 {
    guard(|| {
        let Some((x, y, unit)) = phys(png_ptr, info_ptr) else {
            return 0;
        };
        let mut got = 0;
        let scale = |v: u32| -> u32 {
            #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // C's cast
            {
                (f64::from(v) * 0.0254 + 0.5) as u32
            }
        };
        // The inch scaling applies only when the caller asked for the unit.
        let metres = !unit_type.is_null() && unit == 1;
        if !res_x.is_null() {
            // SAFETY: non-null and valid for a write.
            unsafe { res_x.write(if metres { scale(x) } else { x }) };
            got |= INFO_PHYS;
        }
        if !res_y.is_null() {
            // SAFETY: as above.
            unsafe { res_y.write(if metres { scale(y) } else { y }) };
            got |= INFO_PHYS;
        }
        if !unit_type.is_null() {
            // SAFETY: as above.
            unsafe { unit_type.write(c_int::from(unit)) };
            got |= INFO_PHYS;
        }
        got
    })
}

// ------------------------------------------------------------------ oFFs

fn offs(png_ptr: *const PngStruct, info_ptr: *const PngInfo) -> Option<(i32, i32, u8)> {
    // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
    let i = unsafe { info_of(png_ptr, info_ptr) }?;
    (i.valid & INFO_OFFS != 0).then_some((i.x_offset, i.y_offset, i.offset_unit_type))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_offset_microns(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    guard(|| offs(png_ptr, info_ptr).map_or(0, |(x, y, u)| offset_in(x, y, u, OFFSET_MICROMETER).0))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_offset_microns(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    guard(|| offs(png_ptr, info_ptr).map_or(0, |(x, y, u)| offset_in(x, y, u, OFFSET_MICROMETER).1))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_offset_pixels(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    guard(|| offs(png_ptr, info_ptr).map_or(0, |(x, y, u)| offset_in(x, y, u, OFFSET_PIXEL).0))
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_offset_pixels(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    guard(|| offs(png_ptr, info_ptr).map_or(0, |(x, y, u)| offset_in(x, y, u, OFFSET_PIXEL).1))
}

/// `png_fixed_inches_from_microns`: metres times 1,000,000 to inches times
/// 100,000, with a warning and 0 on overflow.
fn fixed_inches(png_ptr: *const PngStruct, microns: i32) -> i32 {
    if let Some(r) = muldiv(microns, 500, 127) {
        return r;
    }
    raise_warning(png_ptr, c"fixed point overflow ignored");
    0
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_offset_inches_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    // SAFETY: forwarded from the caller.
    let microns = guard(|| unsafe { png_get_x_offset_microns(png_ptr, info_ptr) });
    fixed_inches(png_ptr, microns)
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_offset_inches_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> i32 {
    // SAFETY: forwarded from the caller.
    let microns = guard(|| unsafe { png_get_y_offset_microns(png_ptr, info_ptr) });
    fixed_inches(png_ptr, microns)
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_x_offset_inches(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> f32 {
    guard(|| {
        // SAFETY: forwarded from the caller.
        let microns = unsafe { png_get_x_offset_microns(png_ptr, info_ptr) };
        #[allow(clippy::cast_possible_truncation)] // upstream casts the double to float
        {
            (f64::from(microns) * 0.000_039_37) as f32
        }
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_y_offset_inches(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> f32 {
    guard(|| {
        // SAFETY: forwarded from the caller.
        let microns = unsafe { png_get_y_offset_microns(png_ptr, info_ptr) };
        #[allow(clippy::cast_possible_truncation)] // upstream casts the double to float
        {
            (f64::from(microns) * 0.000_039_37) as f32
        }
    })
}

// ----------------------------------------------- cHRM, cLLI, mDCV (double)

/// `png_get_cHRM`: the chromaticities as doubles.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_cHRM(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    whitex: *mut f64,
    whitey: *mut f64,
    redx: *mut f64,
    redy: *mut f64,
    greenx: *mut f64,
    greeny: *mut f64,
    bluex: *mut f64,
    bluey: *mut f64,
) -> u32 {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
        let Some(c) = unsafe { info_of(png_ptr, info_ptr) }
            .filter(|i| i.valid & INFO_CHRM != 0)
            .map(|i| i.chrm)
        else {
            return 0;
        };
        let f = |v: i32| 0.00001 * f64::from(v);
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(whitex, f(c.white_x)) };
        // SAFETY: as above.
        unsafe { put(whitey, f(c.white_y)) };
        // SAFETY: as above.
        unsafe { put(redx, f(c.red_x)) };
        // SAFETY: as above.
        unsafe { put(redy, f(c.red_y)) };
        // SAFETY: as above.
        unsafe { put(greenx, f(c.green_x)) };
        // SAFETY: as above.
        unsafe { put(greeny, f(c.green_y)) };
        // SAFETY: as above.
        unsafe { put(bluex, f(c.blue_x)) };
        // SAFETY: as above.
        unsafe { put(bluey, f(c.blue_y)) };
        INFO_CHRM
    })
}

/// `png_get_cLLI`: the light levels as doubles.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_cLLI(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    max_cll: *mut f64,
    max_fall: *mut f64,
) -> u32 {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
        let Some((cll, fall)) = unsafe { info_of(png_ptr, info_ptr) }
            .filter(|i| i.valid & INFO_CLLI != 0)
            .map(|i| (i.max_cll, i.max_fall))
        else {
            return 0;
        };
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(max_cll, f64::from(cll) * 0.0001) };
        // SAFETY: as above.
        unsafe { put(max_fall, f64::from(fall) * 0.0001) };
        INFO_CLLI
    })
}

/// `png_get_mDCV`: the mastering display values as doubles.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_mDCV(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    white_x: *mut f64,
    white_y: *mut f64,
    red_x: *mut f64,
    red_y: *mut f64,
    green_x: *mut f64,
    green_y: *mut f64,
    blue_x: *mut f64,
    blue_y: *mut f64,
    max_dl: *mut f64,
    min_dl: *mut f64,
) -> u32 {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
        let Some(m) = unsafe { info_of(png_ptr, info_ptr) }
            .filter(|i| i.valid & INFO_MDCV != 0)
            .map(|i| i.mastering)
        else {
            return 0;
        };
        let c = |v: u16| f64::from(v) * 0.00002;
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(white_x, c(m.white_x)) };
        // SAFETY: as above.
        unsafe { put(white_y, c(m.white_y)) };
        // SAFETY: as above.
        unsafe { put(red_x, c(m.red_x)) };
        // SAFETY: as above.
        unsafe { put(red_y, c(m.red_y)) };
        // SAFETY: as above.
        unsafe { put(green_x, c(m.green_x)) };
        // SAFETY: as above.
        unsafe { put(green_y, c(m.green_y)) };
        // SAFETY: as above.
        unsafe { put(blue_x, c(m.blue_x)) };
        // SAFETY: as above.
        unsafe { put(blue_y, c(m.blue_y)) };
        // SAFETY: as above.
        unsafe { put(max_dl, f64::from(m.max_dl) * 0.0001) };
        // SAFETY: as above.
        unsafe { put(min_dl, f64::from(m.min_dl) * 0.0001) };
        INFO_MDCV
    })
}

/// `png_get_eXIf`: upstream's deprecated getter only warns.
///
/// # Safety
/// `png_ptr` is NULL or live; `exif` is not read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_eXIf(
    png_ptr: *const PngStruct,
    _info_ptr: *mut PngInfo,
    _exif: *mut *mut u8,
) -> u32 {
    raise_warning(
        guard(|| png_ptr),
        c"png_get_eXIf does not work; use png_get_eXIf_1",
    );
    0
}

// ------------------------------------------------------------------ sCAL

/// `png_get_sCAL_s`: the unit and the width and height as text.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sCAL_s(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    unit: *mut c_int,
    width: *mut *mut c_char,
    height: *mut *mut c_char,
) -> u32 {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
        let Some(s) = unsafe { info_of(png_ptr, info_ptr) }
            .filter(|i| i.valid & INFO_SCAL != 0)
            .and_then(|i| i.scal)
        else {
            return 0;
        };
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(unit, c_int::from(s.unit)) };
        // SAFETY: as above.
        unsafe { put(width, s.width.ptr.cast::<c_char>()) };
        // SAFETY: as above.
        unsafe { put(height, s.height.ptr.cast::<c_char>()) };
        INFO_SCAL
    })
}

/// `png_get_sCAL_fixed`: the width and height scaled by 100,000; an error on
/// overflow.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sCAL_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    unit: *mut c_int,
    width: *mut i32,
    height: *mut i32,
) -> u32 {
    let Some(s) = guard(|| {
        // SAFETY: the caller passes NULL or a live png_info, not borrowed mutably here.
        unsafe { info_of(png_ptr, info_ptr) }
            .filter(|i| i.valid & INFO_SCAL != 0)
            .and_then(|i| i.scal)
    }) else {
        return 0;
    };
    // SAFETY: `s.width` and `s.height` are live NUL-terminated blocks (`set_scal` copies them with their NUL): the fence frees them only outside this call.
    let w = guard(|| unsafe { scal_atof(s.width) });
    // SAFETY: as above.
    let h = guard(|| unsafe { scal_atof(s.height) });
    // Upstream's order (pngget.c): the unit, then each value as it is converted, so an overflow in the height raises with the unit and the width written.
    // SAFETY: each output is NULL or valid for a write, per the caller.
    unsafe { put(unit, c_int::from(s.unit)) };
    let wf = fixed(png_ptr, w, c"sCAL width");
    // SAFETY: as above.
    unsafe { put(width, wf) };
    let hf = fixed(png_ptr, h, c"sCAL height");
    // SAFETY: as above.
    unsafe { put(height, hf) };
    INFO_SCAL
}

// ---------------------------------------------------- bytes and versions

/// `png_get_uint_16`: two bytes, big-endian.
///
/// # Safety
/// `buf` is NULL or readable for 2 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_uint_16(buf: *const u8) -> u16 {
    guard(|| {
        if buf.is_null() {
            return 0;
        }
        // SAFETY: `buf` is non-null and readable for 2 bytes.
        u16::from_be_bytes(unsafe { buf.cast::<[u8; 2]>().read_unaligned() })
    })
}

/// `png_get_uint_32`: four bytes, big-endian.
///
/// # Safety
/// `buf` is NULL or readable for 4 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_uint_32(buf: *const u8) -> u32 {
    guard(|| {
        if buf.is_null() {
            return 0;
        }
        // SAFETY: `buf` is non-null and readable for 4 bytes.
        u32::from_be_bytes(unsafe { buf.cast::<[u8; 4]>().read_unaligned() })
    })
}

/// `png_get_int_32`: four bytes, big-endian two's complement.
///
/// # Safety
/// `buf` is NULL or readable for 4 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_int_32(buf: *const u8) -> i32 {
    guard(|| {
        if buf.is_null() {
            return 0;
        }
        // SAFETY: `buf` is non-null and readable for 4 bytes.
        cg_libpng_core::chunkdata::be_i32(&unsafe { buf.cast::<[u8; 4]>().read_unaligned() })
    })
}

/// `png_save_uint_16`: the low 16 bits of `value`, big-endian.
///
/// # Safety
/// `buf` is NULL or writable for 2 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_save_uint_16(buf: *mut u8, value: u32) {
    guard(|| {
        if !buf.is_null() {
            let [_, _, hi, lo] = value.to_be_bytes();
            // SAFETY: `buf` is non-null and writable for 2 bytes.
            unsafe { buf.cast::<[u8; 2]>().write_unaligned([hi, lo]) };
        }
    })
}

/// `png_save_int_32`: four bytes, big-endian two's complement.
///
/// # Safety
/// `buf` is NULL or writable for 4 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_save_int_32(buf: *mut u8, value: i32) {
    guard(|| {
        if !buf.is_null() {
            // SAFETY: `buf` is non-null and writable for 4 bytes.
            unsafe { buf.cast::<[u8; 4]>().write_unaligned(value.to_be_bytes()) };
        }
    })
}

/// `png_sig_cmp`: compare `num_to_check` bytes of `sig` from `start` with
/// the PNG signature: 0 when they are the same, -1 when the arguments do
/// not name 1 to 8 bytes inside the signature.
///
/// # Safety
/// `sig` is NULL or readable for `start + num_to_check` bytes (at most 8).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_sig_cmp(sig: *const u8, start: usize, num_to_check: usize) -> c_int {
    guard(|| {
        let Some(n) = sig_len(start, num_to_check) else {
            return -1;
        };
        if sig.is_null() {
            return -1;
        }
        // SAFETY: `sig` is readable for `start + n <= 8` bytes (`sig_len`'s
        // contract), per the caller.
        let from = unsafe { sig.add(start) };
        // SAFETY: as above.
        let given = unsafe { std::slice::from_raw_parts(from, n) };
        sig_diff(given, start)
    })
}

/// `png_get_libpng_ver`: the version string, as `png_get_header_ver`.
///
/// # Safety
/// `png_ptr` is not read; any value is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_libpng_ver(_png_ptr: *const PngStruct) -> *const c_char {
    guard(|| VER.as_ptr())
}
