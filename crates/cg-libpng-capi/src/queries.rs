//! `png_set_option`, the I/O state, the signature the reader saw, and the
//! cHRM end points as tristimulus values. Upstream: png.c, pngget.c,
//! pngset.c and pngrutil.c.

use std::ffi::c_int;

use cg_libpng_core::info::INFO_CHRM;
use cg_libpng_core::xyz::{Xyz, xy_from_xyz, xyz_from_xy};

use crate::error::{app_error, fixed};
use crate::guard::guard;
use crate::header::put;
use crate::state::{PngInfo, PngStruct};

/// `PNG_OPTION_NEXT`, `PNG_OPTION_INVALID`.
const OPTION_NEXT: c_int = 16;
const OPTION_INVALID: c_int = 1;

/// `png_set_option`: the setting of an option, as the number it was: 0
/// unset, 2 off, 3 on; 1 for a number that is not an option.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_option(
    png_ptr: *mut PngStruct,
    option: c_int,
    onoff: c_int,
) -> c_int {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        let Some(p) = (unsafe { png_ptr.as_mut() }) else {
            return OPTION_INVALID;
        };
        if !(0..OPTION_NEXT).contains(&option) || option & 1 != 0 {
            return OPTION_INVALID;
        }
        let shift = u32::try_from(option).unwrap_or(0);
        let mask = 3u32 << shift;
        let setting = (2 + u32::from(onoff != 0)) << shift;
        let current = p.options;
        p.options = (current & !mask) | setting;
        c_int::try_from((current & mask) >> shift).unwrap_or(0)
    })
}

/// `png_get_io_state`: what the last read or write was.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_io_state(png_ptr: *const PngStruct) -> u32 {
    // SAFETY: NULL or live.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.io_state))
}

/// `png_get_io_chunk_type`: the name of the chunk being read or written.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_io_chunk_type(png_ptr: *const PngStruct) -> u32 {
    // SAFETY: NULL or live.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.chunk_name))
}

/// `png_get_signature`: the signature bytes the reader read.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_signature(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> *const u8 {
    guard(|| {
        // SAFETY: NULL or live.
        if png_ptr.is_null() || info_ptr.is_null() {
            return std::ptr::null();
        }
        // The address comes from the caller's pointer, so it stays good
        // after the next call that borrows the info.
        // SAFETY: `info_ptr` is live; only an address is formed.
        unsafe { (&raw const (*info_ptr).signature).cast::<u8>() }
    })
}

// ------------------------------------------------------------ cHRM, XYZ

/// `png_set_cHRM_XYZ_fixed`: the chromaticities that the end points' XYZ
/// give, or an application error.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_cHRM_XYZ_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    red_x: i32,
    red_y: i32,
    red_z: i32,
    green_x: i32,
    green_y: i32,
    green_z: i32,
    blue_x: i32,
    blue_y: i32,
    blue_z: i32,
) {
    let stored = guard(|| {
        if png_ptr.is_null() {
            return None;
        }
        // SAFETY: NULL or live; the borrow ends with the closure.
        let info = unsafe { info_ptr.as_mut() }?;
        let xyz = Xyz {
            red_x,
            red_y,
            red_z,
            green_x,
            green_y,
            green_z,
            blue_x,
            blue_y,
            blue_z,
        };
        Some(match xy_from_xyz(&xyz) {
            Some(xy) => {
                info.chrm = xy;
                info.valid |= INFO_CHRM;
                true
            }
            None => false,
        })
    });
    if stored == Some(false) {
        app_error(png_ptr, c"invalid cHRM XYZ");
    }
}

/// `png_set_cHRM_XYZ`: the end points' XYZ as doubles.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_cHRM_XYZ(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    red_x: f64,
    red_y: f64,
    red_z: f64,
    green_x: f64,
    green_y: f64,
    green_z: f64,
    blue_x: f64,
    blue_y: f64,
    blue_z: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let rx = fixed(png_ptr, red_x, c"cHRM Red X");
    let ry = fixed(png_ptr, red_y, c"cHRM Red Y");
    let rz = fixed(png_ptr, red_z, c"cHRM Red Z");
    let gx = fixed(png_ptr, green_x, c"cHRM Green X");
    let gy = fixed(png_ptr, green_y, c"cHRM Green Y");
    let gz = fixed(png_ptr, green_z, c"cHRM Green Z");
    let bx = fixed(png_ptr, blue_x, c"cHRM Blue X");
    let by = fixed(png_ptr, blue_y, c"cHRM Blue Y");
    let bz = fixed(png_ptr, blue_z, c"cHRM Blue Z");
    // SAFETY: forwarded from the caller.
    unsafe { png_set_cHRM_XYZ_fixed(png_ptr, info_ptr, rx, ry, rz, gx, gy, gz, bx, by, bz) };
}

/// The XYZ the stored chromaticities give, when there are some and they do.
fn xyz_of(png_ptr: *const PngStruct, info_ptr: *const PngInfo) -> Option<Xyz> {
    // SAFETY: NULL or live.
    let info = unsafe { info_ptr.as_ref() }?;
    if png_ptr.is_null() || info.valid & INFO_CHRM == 0 {
        return None;
    }
    xyz_from_xy(&info.chrm)
}

/// `png_get_cHRM_XYZ_fixed`: the end points' XYZ scaled by 100,000.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_cHRM_XYZ_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    red_x: *mut i32,
    red_y: *mut i32,
    red_z: *mut i32,
    green_x: *mut i32,
    green_y: *mut i32,
    green_z: *mut i32,
    blue_x: *mut i32,
    blue_y: *mut i32,
    blue_z: *mut i32,
) -> u32 {
    guard(|| {
        let Some(x) = xyz_of(png_ptr, info_ptr) else {
            return 0;
        };
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(red_x, x.red_x) };
        // SAFETY: as above.
        unsafe { put(red_y, x.red_y) };
        // SAFETY: as above.
        unsafe { put(red_z, x.red_z) };
        // SAFETY: as above.
        unsafe { put(green_x, x.green_x) };
        // SAFETY: as above.
        unsafe { put(green_y, x.green_y) };
        // SAFETY: as above.
        unsafe { put(green_z, x.green_z) };
        // SAFETY: as above.
        unsafe { put(blue_x, x.blue_x) };
        // SAFETY: as above.
        unsafe { put(blue_y, x.blue_y) };
        // SAFETY: as above.
        unsafe { put(blue_z, x.blue_z) };
        INFO_CHRM
    })
}

/// `png_get_cHRM_XYZ`: the end points' XYZ as doubles.
///
/// # Safety
/// As `png_get_cHRM_XYZ_fixed`.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_cHRM_XYZ(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    red_x: *mut f64,
    red_y: *mut f64,
    red_z: *mut f64,
    green_x: *mut f64,
    green_y: *mut f64,
    green_z: *mut f64,
    blue_x: *mut f64,
    blue_y: *mut f64,
    blue_z: *mut f64,
) -> u32 {
    guard(|| {
        let Some(x) = xyz_of(png_ptr, info_ptr) else {
            return 0;
        };
        let f = |v: i32| 0.00001 * f64::from(v);
        // SAFETY: each output is NULL or valid for a write, per the caller.
        unsafe { put(red_x, f(x.red_x)) };
        // SAFETY: as above.
        unsafe { put(red_y, f(x.red_y)) };
        // SAFETY: as above.
        unsafe { put(red_z, f(x.red_z)) };
        // SAFETY: as above.
        unsafe { put(green_x, f(x.green_x)) };
        // SAFETY: as above.
        unsafe { put(green_y, f(x.green_y)) };
        // SAFETY: as above.
        unsafe { put(green_z, f(x.green_z)) };
        // SAFETY: as above.
        unsafe { put(blue_x, f(x.blue_x)) };
        // SAFETY: as above.
        unsafe { put(blue_y, f(x.blue_y)) };
        // SAFETY: as above.
        unsafe { put(blue_z, f(x.blue_z)) };
        INFO_CHRM
    })
}

/// `png_set_cHRM`: the chromaticities as doubles.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_cHRM(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    white_x: f64,
    white_y: f64,
    red_x: f64,
    red_y: f64,
    green_x: f64,
    green_y: f64,
    blue_x: f64,
    blue_y: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let wx = fixed(png_ptr, white_x, c"cHRM White X");
    let wy = fixed(png_ptr, white_y, c"cHRM White Y");
    let rx = fixed(png_ptr, red_x, c"cHRM Red X");
    let ry = fixed(png_ptr, red_y, c"cHRM Red Y");
    let gx = fixed(png_ptr, green_x, c"cHRM Green X");
    let gy = fixed(png_ptr, green_y, c"cHRM Green Y");
    let bx = fixed(png_ptr, blue_x, c"cHRM Blue X");
    let by = fixed(png_ptr, blue_y, c"cHRM Blue Y");
    // SAFETY: forwarded from the caller.
    unsafe { crate::color::png_set_cHRM_fixed(png_ptr, info_ptr, wx, wy, rx, ry, gx, gy, bx, by) };
}
