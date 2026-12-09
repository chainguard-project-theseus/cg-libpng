//! The remaining setters and settings of pngset.c, png.c and pngget.c that
//! change the struct or the info without a pixel transform: the double and
//! fixed forms of the colour chunks, the limits, the signature and the
//! validity bits, and the row pointers.

use std::ffi::{c_char, c_int};

use cg_libpng_core::fp::ascii_from_fixed;
use cg_libpng_core::info::{Color, FREE_ROWS, INFO_IDAT};

use crate::blobs::Bytes;
use crate::calibration::set_text;
use crate::color::{
    png_set_cHRM_fixed, png_set_cLLI_fixed, png_set_gAMA_fixed, png_set_mDCV_fixed, png_set_sRGB,
};
use crate::error::{app_error, fail, fixed, fixed_itu, raise_warning};
use crate::guard::guard;
use crate::info_mem::free_info_data;
use crate::keep::for_chunk;
use crate::state::{PngInfo, PngStruct};
use crate::tables;
use crate::util::bytes;

/// `PNG_GAMMA_sRGB_INVERSE`.
const GAMMA_SRGB_INVERSE: i32 = 45455;
/// `PNG_ALL_MNG_FEATURES`.
const ALL_MNG_FEATURES: u32 = 0x05;

// ------------------------------------------------------ doubles and fixed

/// `png_set_cLLI`: the light levels in nits, stored as the fixed form.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_cLLI(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    max_cll: f64,
    max_fall: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let cll = fixed_itu(png_ptr, max_cll, c"png_set_cLLI(maxCLL)");
    let fall = fixed_itu(png_ptr, max_fall, c"png_set_cLLI(maxFALL)");
    // SAFETY: forwarded from the caller.
    unsafe { png_set_cLLI_fixed(png_ptr, info_ptr, cll, fall) };
}

/// `png_set_mDCV`: the mastering display values, stored as the fixed form.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_mDCV(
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
    max_dl: f64,
    min_dl: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let f = |v: f64, name: &std::ffi::CStr| fixed(png_ptr, v, name);
    let wx = f(white_x, c"png_set_mDCV(white(x))");
    let wy = f(white_y, c"png_set_mDCV(white(y))");
    let rx = f(red_x, c"png_set_mDCV(red(x))");
    let ry = f(red_y, c"png_set_mDCV(red(y))");
    let gx = f(green_x, c"png_set_mDCV(green(x))");
    let gy = f(green_y, c"png_set_mDCV(green(y))");
    let bx = f(blue_x, c"png_set_mDCV(blue(x))");
    let by = f(blue_y, c"png_set_mDCV(blue(y))");
    let max = fixed_itu(png_ptr, max_dl, c"png_set_mDCV(maxDL)");
    let min = fixed_itu(png_ptr, min_dl, c"png_set_mDCV(minDL)");
    // SAFETY: forwarded from the caller.
    unsafe { png_set_mDCV_fixed(png_ptr, info_ptr, wx, wy, rx, ry, gx, gy, bx, by, max, min) };
}

/// `png_set_eXIf`: upstream's deprecated setter only warns.
///
/// # Safety
/// `png_ptr` is NULL or live; `exif` is not read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_eXIf(
    png_ptr: *const PngStruct,
    _info_ptr: *mut PngInfo,
    _exif: *mut u8,
) {
    raise_warning(
        guard(|| png_ptr),
        c"png_set_eXIf does not work; use png_set_eXIf_1",
    );
}

/// `png_set_sCAL_s`: the width and height as text.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; the strings are NULL or
/// NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sCAL_s(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: c_int,
    swidth: *const c_char,
    sheight: *const c_char,
) {
    // libpng's order: the pointers, the unit, the width and only then the
    // height are looked at (pngset.c:616-630), so a string after the first
    // failed check is never read.
    if guard(|| png_ptr.is_null() || info_ptr.is_null()) {
        return;
    }
    if unit != 1 && unit != 2 {
        fail(png_ptr, c"Invalid sCAL unit");
    }
    // SAFETY: the string is NULL or NUL-terminated, per the caller.
    let w = guard(|| unsafe { bytes(swidth) });
    // A height that passes stands in, so this checks the width alone.
    if let Err(refused) = cg_libpng_core::info::Scal::check(unit, w, b"1") {
        fail(png_ptr, refused.text());
    }
    // SAFETY: as above.
    let h = guard(|| unsafe { bytes(sheight) });
    // SAFETY: the bytes are readable until the call returns, and both pointers are NULL or live.
    unsafe { set_text(png_ptr, info_ptr, unit, Bytes::of(w), Bytes::of(h)) };
}

/// `png_set_sCAL_fixed`: the width and height scaled by 100,000.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sCAL_fixed(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: c_int,
    width: i32,
    height: i32,
) {
    if width <= 0 {
        raise_warning(png_ptr, c"Invalid sCAL width ignored");
    } else if height <= 0 {
        raise_warning(png_ptr, c"Invalid sCAL height ignored");
    } else {
        let (w, h) = guard(|| (ascii_from_fixed(width), ascii_from_fixed(height)));
        // SAFETY: the bytes are readable until the call returns, and both pointers are NULL or live.
        unsafe { set_text(png_ptr, info_ptr, unit, Bytes::of(&w), Bytes::of(&h)) };
    }
}

/// `png_set_sRGB_gAMA_and_cHRM`: the sRGB intent with its gamma and
/// chromaticities.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sRGB_gAMA_and_cHRM(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    srgb_intent: c_int,
) {
    guard(|| {
        if png_ptr.is_null() || info_ptr.is_null() {
            return;
        }
        // SAFETY: both are live.
        unsafe { png_set_sRGB(png_ptr, info_ptr, srgb_intent) };
        // SAFETY: both are live.
        unsafe { png_set_gAMA_fixed(png_ptr, info_ptr, GAMMA_SRGB_INVERSE) };
        // SAFETY: both are live.
        unsafe {
            png_set_cHRM_fixed(
                png_ptr, info_ptr, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000,
            );
        }
    })
}

// ---------------------------------------------------------------- limits

/// `png_set_chunk_cache_max`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_chunk_cache_max(png_ptr: *mut PngStruct, max: u32) {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.chunk_cache_max = max;
        }
    })
}

/// `png_set_chunk_malloc_max`: 0 means unlimited.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_chunk_malloc_max(png_ptr: *mut PngStruct, max: usize) {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.chunk_malloc_max = cg_libpng_core::chunkdata::malloc_limit(max);
        }
    })
}

/// `png_permit_mng_features`: the permitted features, masked.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_permit_mng_features(png_ptr: *mut PngStruct, features: u32) -> u32 {
    guard(|| match
        // SAFETY: NULL or live; the borrow ends with the closure.
        unsafe { png_ptr.as_mut() } {
        Some(p) => {
            p.mng_features_permitted = features & ALL_MNG_FEATURES;
            p.mng_features_permitted
        }
        None => 0,
    })
}

/// `png_set_check_for_invalid_index`: whether to track the largest palette
/// index the pixels use.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_check_for_invalid_index(png_ptr: *mut PngStruct, allowed: c_int) {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            let v = if allowed > 0 { 0 } else { -1 };
            p.read.num_palette_max = v;
            p.write.num_palette_max = v;
        }
    })
}

/// `png_get_palette_max`: the largest palette index seen, or -1.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_palette_max(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> c_int {
    guard(|| {
        // SAFETY: NULL or live.
        match (unsafe { png_ptr.as_ref() }, info_ptr.is_null()) {
            (Some(p), false) => {
                if p.is_read() {
                    p.read.num_palette_max
                } else {
                    p.write.num_palette_max
                }
            }
            _ => -1,
        }
    })
}

/// `png_set_sig_bytes`: how many signature bytes the application has read
/// or written.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sig_bytes(png_ptr: *mut PngStruct, num_bytes: c_int) {
    let nb = u32::try_from(num_bytes).unwrap_or(0);
    // SAFETY: NULL or live; the borrow ends with the closure.
    let live = guard(|| unsafe { png_ptr.as_mut() }.is_some());
    if !live {
        return;
    }
    if nb > 8 {
        fail(png_ptr, c"Too many bytes for PNG signature");
    }
    // SAFETY: live; the borrow ends with the closure.
    guard(|| unsafe { &mut *png_ptr }.read.sig_bytes = u8::try_from(nb).unwrap_or(0));
}

// ----------------------------------------------------------------- info

/// `png_set_invalid`: clear validity bits.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_invalid(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mask: c_int,
) {
    guard(|| {
        if png_ptr.is_null() {
            return;
        }
        // SAFETY: NULL or live.
        if let Some(i) = unsafe { info_ptr.as_mut() } {
            // C: `valid &= (unsigned int)(~mask)`.
            #[allow(clippy::cast_sign_loss)]
            {
                i.valid &= !(mask as u32);
            }
        }
    })
}

/// `png_set_rows`: attach the application's rows. The rows the info owned
/// are freed first, if they are not the ones given.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `rows` is NULL or an array of
/// pointers to rows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_rows(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    rows: *mut *mut u8,
) {
    if guard(|| png_ptr.is_null() || info_ptr.is_null()) {
        return;
    }
    // SAFETY: live; the borrow ends with the closure.
    let attached = guard(|| unsafe { &*info_ptr }.row_pointers.0);
    if !attached.is_null() && attached != rows {
        // SAFETY: both are live and nothing droppable is live.
        unsafe { free_info_data(png_ptr, info_ptr, FREE_ROWS, 0) };
    }
    guard(|| {
        // SAFETY: live; the borrow ends with the closure.
        let info = unsafe { &mut *info_ptr };
        // The count is for the table the library allocated. A new pointer
        // drops it. The same pointer keeps it, no larger than the height now:
        // that is right for the table given back, which a later taller
        // height must not walk past, and for a new table the allocator
        // placed at the old address after the application set its height.
        if info.row_pointers.0 == rows {
            info.owned_rows = info.owned_rows.min(info.ihdr.height as usize);
        } else {
            info.owned_rows = 0;
        }
        info.row_pointers.0 = rows;
        if !rows.is_null() {
            info.valid |= INFO_IDAT;
        }
    });
}

/// `png_data_freer`: whether the library or the application frees the
/// items of `mask` (`PNG_DESTROY_WILL_FREE_DATA` is 1, `PNG_USER_WILL_FREE_DATA` 2).
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_data_freer(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    freer: c_int,
    mask: u32,
) {
    if guard(|| png_ptr.is_null() || info_ptr.is_null()) {
        return;
    }
    let known = guard(|| {
        // SAFETY: live; the borrow ends with the closure.
        let info = unsafe { &mut *info_ptr };
        match freer {
            1 => {
                info.free_me |= mask;
                true
            }
            2 => {
                info.free_me &= !mask;
                if mask & FREE_ROWS != 0 {
                    // The rows are the application's now: it may free some
                    // and change the height before it hands them back.
                    info.owned_rows = 0;
                }
                true
            }
            _ => false,
        }
    });
    if !known {
        fail(png_ptr, c"Unknown freer parameter in png_data_freer");
    }
}

/// `png_set_unknown_chunk_location`: where chunk `chunk` of the info goes.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_unknown_chunk_location(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    chunk: c_int,
    location: c_int,
) {
    let found = guard(|| {
        if png_ptr.is_null() {
            return false;
        }
        // SAFETY: NULL or live.
        let Some(i) = (unsafe { info_ptr.as_ref() }) else {
            return false;
        };
        usize::try_from(chunk).is_ok_and(|c| c < i.unknown.len())
    });
    if !found {
        return;
    }
    let mut location = location;
    if location & 0x0b == 0 {
        app_error(png_ptr, c"invalid unknown chunk location");
        // The behaviour before 1.6.0: HAVE_IDAT (undocumented) is after the
        // image data, anything else after the IHDR.
        location = if location & 0x04 != 0 { 0x08 } else { 0x01 };
    }
    let checked = crate::data_chunks::check_location(png_ptr, location);
    guard(|| {
        // SAFETY: live; the borrow ends with the closure.
        let info = unsafe { &mut *info_ptr };
        if let Some(c) = usize::try_from(chunk)
            .ok()
            // SAFETY: the table is the info's, `len` live entries `grow` made, and no other reference to them is live.
            .and_then(|c| unsafe { tables::get_mut(&mut info.unknown, c) })
        {
            c.location = checked;
        }
    });
}

/// `png_handle_as_unknown`: the setting for the chunk named by four bytes,
/// or 0 (`PNG_HANDLE_CHUNK_AS_DEFAULT`).
///
/// # Safety
/// `png_ptr` is NULL or live; `chunk_name` is NULL or four readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_handle_as_unknown(
    png_ptr: *const PngStruct,
    chunk_name: *const u8,
) -> c_int {
    guard(|| {
        // SAFETY: NULL or live.
        let Some(p) = (unsafe { png_ptr.as_ref() }) else {
            return 0;
        };
        if chunk_name.is_null() {
            return 0;
        }
        // SAFETY: `chunk_name` is non-null and four bytes long.
        let name = unsafe { chunk_name.cast::<[u8; 4]>().read_unaligned() };
        for_chunk(p, name).map_or(0, c_int::from)
    })
}

/// `png_build_grayscale_palette`: the palette of a gray image of that bit
/// depth.
///
/// # Safety
/// `palette` is NULL or writable for the palette's entries (2, 4, 16 or 256).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_build_grayscale_palette(bit_depth: c_int, palette: *mut Color) {
    guard(|| {
        if palette.is_null() {
            return;
        }
        // The size and step: verified (GB1), the levels black to white.
        let (count, inc) = cg_libpng_core::info::grayscale_palette(bit_depth);
        let mut v = 0u32;
        for i in 0..count {
            let g = u8::try_from(v & 0xff).unwrap_or(0);
            // SAFETY: `palette` is writable for `count` entries, per the caller.
            let slot = unsafe { palette.add(i) };
            // SAFETY: as above.
            unsafe {
                slot.write(Color {
                    red: g,
                    green: g,
                    blue: g,
                });
            }
            v += inc;
        }
    })
}

// ------------------------------------------------------ legacy and zlib

unsafe extern "C" {
    fn malloc(size: usize) -> *mut std::ffi::c_void;
    fn free(ptr: *mut std::ffi::c_void);
}

/// `png_info_init_3`: reset an info the application made before the info
/// had its present size, replacing the block when it is too small, as
/// upstream does (with the C library's allocator).
///
/// # Safety
/// `ptr_ptr` is NULL or points to NULL or to a block `malloc` made that
/// `png_info_struct_size` describes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_info_init_3(ptr_ptr: *mut *mut PngInfo, png_info_struct_size: usize) {
    guard(|| {
        if ptr_ptr.is_null() {
            return;
        }
        // SAFETY: `ptr_ptr` is non-null and valid, per the contract.
        let mut info = unsafe { ptr_ptr.read() };
        if info.is_null() {
            return;
        }
        if size_of::<PngInfo>() > png_info_struct_size {
            // SAFETY: `ptr_ptr` is valid for a write.
            unsafe { ptr_ptr.write(std::ptr::null_mut()) };
            // The caller's block is too small for an info.
            // SAFETY: the block came from `malloc`, per the contract.
            unsafe { free(info.cast()) };
            // SAFETY: `malloc` has no preconditions.
            info = unsafe { malloc(size_of::<PngInfo>()) }.cast::<PngInfo>();
            if info.is_null() {
                return;
            }
            // SAFETY: `ptr_ptr` is valid for a write.
            unsafe { ptr_ptr.write(info) };
        } else {
            // The old contents are the caller's zeros or garbage, not an info.
        }
        // SAFETY: `info` is valid for a `PngInfo`; it holds no live value.
        unsafe { info.write(PngInfo::default()) };
    })
}

/// `png_reset_zstream`: reset the inflate stream; a stream that was never
/// started is a stream error.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_reset_zstream(png_ptr: *mut PngStruct) -> c_int {
    guard(|| {
        const Z_STREAM_ERROR: c_int = -2;
        let stream = {
            // SAFETY: NULL or live; the pointer is used after the borrow ends.
            unsafe { png_ptr.as_mut() }
                .and_then(|p| p.read.inflater.as_mut())
                .filter(|z| z.is_started())
                .map(std::ptr::from_mut)
        };
        let Some(stream) = stream else {
            return Z_STREAM_ERROR;
        };
        // SAFETY: `stream` points into the live struct, which nothing borrows.
        unsafe { (*stream).reset() }
    })
}
