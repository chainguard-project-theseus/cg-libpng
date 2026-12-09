//! The colour chunks on `png_info`: gAMA, cHRM, sRGB, iCCP, cICP, cLLI and
//! mDCV. Upstream: pngset.c and pngget.c.
//!
//! The setters store what they are given. The consistency checks between
//! these chunks belong to the read path's chunk handlers, not here.

use std::ffi::{CStr, c_char, c_int};

use cg_libpng_core::info::{
    Chromaticities, Cicp, INFO_CHRM, INFO_CICP, INFO_CLLI, INFO_GAMA, INFO_ICCP, INFO_MDCV,
    INFO_SRGB, SetRefusal, iccp_reported_len,
};

use crate::arrays::RawExt;
use crate::blobs::{Bytes, set_iccp};
use crate::chunks::pair;
use crate::error::{Report, app_error, benign_error, chunk_report, fixed, raise_warning};
use crate::guard::guard;
use crate::header::put;
use crate::state::{PngInfo, PngStruct};

// ------------------------------------------------------------------ gAMA

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_gAMA_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    file_gamma: i32,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        if let Some((_, info)) = unsafe { pair(png_ptr, info_ptr) } {
            info.set_gamma(file_gamma);
        }
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_gAMA(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    file_gamma: f64,
) {
    let value = fixed(png_ptr, file_gamma, c"png_set_gAMA");
    // SAFETY: the caller's contract.
    guard(|| unsafe { png_set_gAMA_fixed(png_ptr, info_ptr, value) });
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `file_gamma` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_gAMA_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    file_gamma: *mut i32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_GAMA != 0 => {
                // SAFETY: `file_gamma` is NULL or valid for a write.
                unsafe { put(file_gamma, info.gamma) };
                INFO_GAMA
            }
            _ => 0,
        }
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `file_gamma` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_gAMA(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    file_gamma: *mut f64,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_GAMA != 0 => {
                // SAFETY: `file_gamma` is NULL or valid for a write.
                unsafe { put(file_gamma, 0.00001 * f64::from(info.gamma)) };
                INFO_GAMA
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ cHRM

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_cHRM_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    white_x: i32,
    white_y: i32,
    red_x: i32,
    red_y: i32,
    green_x: i32,
    green_y: i32,
    blue_x: i32,
    blue_y: i32,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        if let Some((_, info)) = unsafe { pair(png_ptr, info_ptr) } {
            info.set_chrm(Chromaticities {
                white_x,
                white_y,
                red_x,
                red_y,
                green_x,
                green_y,
                blue_x,
                blue_y,
            });
        }
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_cHRM_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    white_x: *mut i32,
    white_y: *mut i32,
    red_x: *mut i32,
    red_y: *mut i32,
    green_x: *mut i32,
    green_y: *mut i32,
    blue_x: *mut i32,
    blue_y: *mut i32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_CHRM == 0 {
            return 0;
        }
        let c = info.chrm;
        // SAFETY: each output is NULL or valid for a write, per the contract.
        unsafe { put(white_x, c.white_x) };
        // SAFETY: as above.
        unsafe { put(white_y, c.white_y) };
        // SAFETY: as above.
        unsafe { put(red_x, c.red_x) };
        // SAFETY: as above.
        unsafe { put(red_y, c.red_y) };
        // SAFETY: as above.
        unsafe { put(green_x, c.green_x) };
        // SAFETY: as above.
        unsafe { put(green_y, c.green_y) };
        // SAFETY: as above.
        unsafe { put(blue_x, c.blue_x) };
        // SAFETY: as above.
        unsafe { put(blue_y, c.blue_y) };
        INFO_CHRM
    })
}

// ------------------------------------------------------------------ sRGB

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sRGB(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    srgb_intent: c_int,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        if let Some((_, info)) = unsafe { pair(png_ptr, info_ptr) } {
            info.set_srgb(srgb_intent);
        }
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `file_srgb_intent` is NULL or
/// valid for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sRGB(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    file_srgb_intent: *mut c_int,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_SRGB != 0 => {
                // SAFETY: `file_srgb_intent` is NULL or valid for a write.
                unsafe { put(file_srgb_intent, info.rendering_intent) };
                INFO_SRGB
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ iCCP

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `name` is NULL or
/// NUL-terminated; `profile` is NULL or readable for `proflen` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_iCCP(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    name: *const c_char,
    compression_type: c_int,
    profile: *const u8,
    proflen: u32,
) {
    let usable =
        guard(|| !(png_ptr.is_null() || info_ptr.is_null() || name.is_null() || profile.is_null()));
    if !usable {
        return;
    }
    if compression_type != 0 {
        app_error(png_ptr, c"Invalid iCCP compression method");
    }
    // `name` and `profile` may point into the info's own iCCP data: the
    // setter copies them before it frees the old chunk.
    // SAFETY: `name` is non-null and NUL-terminated.
    let name_bytes = unsafe { CStr::from_ptr(name) }.to_bytes_with_nul();
    let len = usize::try_from(proflen).unwrap_or(usize::MAX);
    // SAFETY: `profile` is non-null and readable for `proflen` bytes.
    let profile_bytes = unsafe { Bytes::new(profile, len) };
    // SAFETY: both are live and distinct; nothing droppable is live.
    let failure = unsafe {
        set_iccp(
            png_ptr.cast_mut(),
            info_ptr,
            Bytes::of(name_bytes),
            profile_bytes,
        )
    }
    .err();
    if let Some(message) = failure {
        benign_error(png_ptr, message);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; the outputs other than
/// `compression_type` are NULL or valid for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_iCCP(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    name: *mut *mut c_char,
    compression_type: *mut c_int,
    profile: *mut *mut u8,
    proflen: *mut u32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_ICCP == 0 || name.is_null() || profile.is_null() || proflen.is_null() {
            return 0;
        }
        let Some(iccp) = info.iccp else {
            return 0;
        };
        // SAFETY: `iccp.profile` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        let reported = iccp_reported_len(unsafe { iccp.profile.as_slice() });
        // SAFETY: `name` is non-null and valid for a write.
        unsafe { name.write(iccp.name.ptr.cast::<c_char>()) };
        // SAFETY: `profile` is non-null and valid for a write.
        unsafe { profile.write(iccp.profile.ptr) };
        // SAFETY: `proflen` is non-null and valid for a write.
        unsafe { proflen.write(reported) };
        // SAFETY: `compression_type` is NULL or valid for a write.
        unsafe { put(compression_type, 0) };
        INFO_ICCP
    })
}

// ------------------------------------------------------------------ cICP

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_cICP(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    colour_primaries: u8,
    transfer_function: u8,
    matrix_coefficients: u8,
    video_full_range_flag: u8,
) {
    let warning = guard(|| {
        // SAFETY: the caller's contract.
        let (_, info) = unsafe { pair(png_ptr, info_ptr) }?;
        info.set_cicp(Cicp {
            colour_primaries,
            transfer_function,
            matrix_coefficients,
            video_full_range_flag,
        })
        .map(SetRefusal::text)
    });
    if let Some(message) = warning {
        raise_warning(png_ptr, message);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_cICP(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    colour_primaries: *mut u8,
    transfer_function: *mut u8,
    matrix_coefficients: *mut u8,
    video_full_range_flag: *mut u8,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        let any_null = colour_primaries.is_null()
            || transfer_function.is_null()
            || matrix_coefficients.is_null()
            || video_full_range_flag.is_null();
        if info.valid & INFO_CICP == 0 || any_null {
            return 0;
        }
        let c = info.cicp;
        // SAFETY: the pointer is non-null and valid for a write.
        unsafe { colour_primaries.write(c.colour_primaries) };
        // SAFETY: as above.
        unsafe { transfer_function.write(c.transfer_function) };
        // SAFETY: as above.
        unsafe { matrix_coefficients.write(c.matrix_coefficients) };
        // SAFETY: as above.
        unsafe { video_full_range_flag.write(c.video_full_range_flag) };
        INFO_CICP
    })
}

// ------------------------------------------------------------------ cLLI

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_cLLI_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    max_cll: u32,
    max_fall: u32,
) {
    let refused = guard(|| {
        // SAFETY: the caller's contract.
        let (_, info) = unsafe { pair(png_ptr, info_ptr) }?;
        info.set_clli(max_cll, max_fall).err().map(SetRefusal::text)
    });
    if let Some(message) = refused {
        chunk_report(png_ptr, message, Report::WriteError);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_cLLI_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    max_cll: *mut u32,
    max_fall: *mut u32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_CLLI != 0 => {
                // SAFETY: `max_cll` is NULL or valid for a write.
                unsafe { put(max_cll, info.max_cll) };
                // SAFETY: `max_fall` is NULL or valid for a write.
                unsafe { put(max_fall, info.max_fall) };
                INFO_CLLI
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ mDCV

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_mDCV_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    white_x: i32,
    white_y: i32,
    red_x: i32,
    red_y: i32,
    green_x: i32,
    green_y: i32,
    blue_x: i32,
    blue_y: i32,
    max_dl: u32,
    min_dl: u32,
) {
    let refused = guard(|| {
        // SAFETY: the caller's contract.
        let (_, info) = unsafe { pair(png_ptr, info_ptr) }?;
        let xy = [
            white_x, white_y, red_x, red_y, green_x, green_y, blue_x, blue_y,
        ];
        info.set_mdcv(xy, max_dl, min_dl)
            .err()
            .map(SetRefusal::text)
    });
    if let Some(message) = refused {
        chunk_report(png_ptr, message, Report::WriteError);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_mDCV_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    white_x: *mut i32,
    white_y: *mut i32,
    red_x: *mut i32,
    red_y: *mut i32,
    green_x: *mut i32,
    green_y: *mut i32,
    blue_x: *mut i32,
    blue_y: *mut i32,
    max_dl: *mut u32,
    min_dl: *mut u32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_MDCV == 0 {
            return 0;
        }
        let [wx, wy, rx, ry, gx, gy, bx, by] = info.mdcv_fixed();
        // SAFETY: each output is NULL or valid for a write, per the contract.
        unsafe { put(white_x, wx) };
        // SAFETY: as above.
        unsafe { put(white_y, wy) };
        // SAFETY: as above.
        unsafe { put(red_x, rx) };
        // SAFETY: as above.
        unsafe { put(red_y, ry) };
        // SAFETY: as above.
        unsafe { put(green_x, gx) };
        // SAFETY: as above.
        unsafe { put(green_y, gy) };
        // SAFETY: as above.
        unsafe { put(blue_x, bx) };
        // SAFETY: as above.
        unsafe { put(blue_y, by) };
        // SAFETY: as above.
        unsafe { put(max_dl, info.mastering.max_dl) };
        // SAFETY: as above.
        unsafe { put(min_dl, info.mastering.min_dl) };
        INFO_MDCV
    })
}
