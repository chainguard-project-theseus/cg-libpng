//! The IHDR in `png_info` and the getters on it. Upstream: pngset.c and
//! pngget.c, `png_check_IHDR` in png.c.

use std::ffi::c_int;

use cg_libpng_core::ihdr::{Context, Ihdr};
use cg_libpng_core::wchunk::low_byte;

use crate::error::{fail, raise_warning};
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct, mode};

/// `PNG_INFO_tRNS`.
const INFO_TRNS: u32 = 0x10;

fn context(p: &PngStruct) -> Context {
    Context {
        width_max: p.width_max,
        height_max: p.height_max,
        have_signature: p.mode & mode::HAVE_SIGNATURE != 0,
        mng_features_permitted: p.mng_features_permitted,
    }
}

/// `png_check_IHDR`: a warning for each problem, then the error. Does not
/// return when the IHDR is invalid. `png_ptr` is not NULL.
fn check_ihdr(png_ptr: *const PngStruct, ihdr: &Ihdr) {
    // SAFETY: the callers pass a live png_struct.
    let Some(p) = (unsafe { png_ptr.as_ref() }) else {
        return;
    };
    let ctx = context(p);
    let problems = guard(|| ihdr.check(&ctx));
    for problem in problems.iter() {
        raise_warning(png_ptr, problem.message());
    }
    if problems.is_error() {
        fail(png_ptr, c"Invalid IHDR data")
    }
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_set_IHDR(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    width: u32,
    height: u32,
    bit_depth: c_int,
    color_type: c_int,
    interlace_type: c_int,
    compression_type: c_int,
    filter_type: c_int,
) {
    let stored = guard(|| {
        if png_ptr.is_null() || info_ptr.is_null() {
            return None;
        }
        let ihdr = Ihdr {
            width,
            height,
            bit_depth: low_byte(bit_depth),
            color_type: low_byte(color_type),
            interlace_type: low_byte(interlace_type),
            compression_type: low_byte(compression_type),
            filter_type: low_byte(filter_type),
        };
        // The header is stored before the check, as upstream does: an invalid header is kept. The channels and the row size are set after it, as upstream sets them (pngset.c), so a recovered "Invalid IHDR data" leaves them as they were.
        // SAFETY: `info_ptr` is non-null and live; the borrow ends at the
        // semicolon, so none is held when the check calls the application.
        unsafe { &mut *info_ptr }.ihdr = ihdr;
        Some(ihdr)
    });
    let Some(ihdr) = stored else {
        return;
    };
    check_ihdr(png_ptr, &ihdr);
    guard(|| {
        // SAFETY: `info_ptr` is live; the handlers have returned, so this
        // borrow is new.
        let info = unsafe { &mut *info_ptr };
        info.channels = ihdr.channels();
        info.rowbytes = ihdr.rowbytes();
    });
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info; each output pointer is NULL or valid for a write.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)] // upstream's signature
pub unsafe extern "C" fn png_get_IHDR(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    width: *mut u32,
    height: *mut u32,
    bit_depth: *mut c_int,
    color_type: *mut c_int,
    interlace_type: *mut c_int,
    compression_type: *mut c_int,
    filter_type: *mut c_int,
) -> u32 {
    let header = guard(|| {
        if png_ptr.is_null() {
            return None;
        }
        // SAFETY: the caller passes NULL or a live png_info.
        let info = unsafe { info_ptr.as_ref() }?;
        let h = info.ihdr;
        // SAFETY: `width` is NULL or valid for a write, per the contract.
        unsafe { put(width, h.width) };
        // SAFETY: `height` is NULL or valid for a write, per the contract.
        unsafe { put(height, h.height) };
        // SAFETY: `bit_depth` is NULL or valid for a write, per the contract.
        unsafe { put(bit_depth, c_int::from(h.bit_depth)) };
        // SAFETY: `color_type` is NULL or valid for a write, per the contract.
        unsafe { put(color_type, c_int::from(h.color_type)) };
        // SAFETY: `compression_type` is NULL or valid for a write, per the contract.
        unsafe { put(compression_type, c_int::from(h.compression_type)) };
        // SAFETY: `filter_type` is NULL or valid for a write, per the contract.
        unsafe { put(filter_type, c_int::from(h.filter_type)) };
        // SAFETY: `interlace_type` is NULL or valid for a write, per the contract.
        unsafe { put(interlace_type, c_int::from(h.interlace_type)) };
        Some(h)
    });
    let Some(h) = header else {
        return 0;
    };
    // Upstream repeats the check here, in case the application changed the
    // struct itself; on an info that holds no header it raises the error.
    check_ihdr(png_ptr, &h);
    1
}

/// Write `value` through `dst` unless it is NULL.
///
/// # Safety
/// `dst` is NULL or valid for a write.
pub(crate) unsafe fn put<T>(dst: *mut T, value: T) {
    if !dst.is_null() {
        // SAFETY: `dst` is non-null and valid for a write, per the caller.
        unsafe { dst.write(value) };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_image_width(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    // SAFETY: the caller passes NULL or live objects, not borrowed mutably here.
    guard(|| unsafe { both(png_ptr, info_ptr) }.map_or(0, |(_, i)| i.ihdr.width))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_image_height(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u32 {
    // SAFETY: the caller passes NULL or live objects, not borrowed mutably here.
    guard(|| unsafe { both(png_ptr, info_ptr) }.map_or(0, |(_, i)| i.ihdr.height))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_interlace_type(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> u8 {
    // SAFETY: the caller passes NULL or live objects, not borrowed mutably here.
    guard(|| unsafe { both(png_ptr, info_ptr) }.map_or(0, |(_, i)| i.ihdr.interlace_type))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_rowbytes(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> usize {
    // SAFETY: the caller passes NULL or live objects, not borrowed mutably here.
    guard(|| unsafe { both(png_ptr, info_ptr) }.map_or(0, |(_, i)| i.rowbytes))
}

/// The `PNG_INFO_*` bits of `flag` that are set. A tRNS chunk the decoder
/// cancelled (no transparency entries) is not reported.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr` is NULL or a live
/// png_info.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_valid(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
    flag: u32,
) -> u32 {
    guard(|| {
        // SAFETY: the caller passes NULL or live objects, not borrowed mutably here.
        unsafe { both(png_ptr, info_ptr) }.map_or(0, |(p, i)| {
            if flag == INFO_TRNS && p.working.num_trans == 0 {
                0
            } else {
                i.valid & flag
            }
        })
    })
}

/// Both references, when neither pointer is NULL.
///
/// # Safety
/// Each pointer is NULL or a live object, not borrowed mutably while the
/// returned references are used.
unsafe fn both<'a>(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> Option<(&'a PngStruct, &'a PngInfo)> {
    // SAFETY: the callers' contract: NULL or live objects.
    let p = unsafe { png_ptr.as_ref() }?;
    // SAFETY: as above.
    let i = unsafe { info_ptr.as_ref() }?;
    Some((p, i))
}
