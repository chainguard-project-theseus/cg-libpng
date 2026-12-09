//! Byte helpers, the RFC 1123 date and `png_get_rows`. Upstream: pngwutil.c,
//! pngrutil.c, png.c and pngget.c.

use std::ffi::{CStr, c_char, c_int};

use cg_libpng_core::chunk::uint_31;
use cg_libpng_core::info::Time;
use cg_libpng_core::time::{from_tm, rfc1123};

use crate::error::fail;
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct};

/// Store `i` at `buf` in PNG byte order (big-endian).
///
/// # Safety
/// `buf` is NULL or valid for a write of 4 bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_save_uint_32(buf: *mut u8, i: u32) {
    guard(|| {
        if !buf.is_null() {
            let bytes = i.to_be_bytes();
            // SAFETY: `buf` is valid for 4 bytes, and `bytes` is a local.
            unsafe { buf.copy_from_nonoverlapping(bytes.as_ptr(), 4) };
        }
    })
}

/// Read 4 bytes at `buf` as a PNG integer, which must fit in 31 bits.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `buf` is NULL or readable for 4
/// bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_uint_31(png_ptr: *const PngStruct, buf: *const u8) -> u32 {
    let value = guard(|| {
        if buf.is_null() {
            return Ok(0);
        }
        // SAFETY: `buf` is non-null and readable for 4 bytes.
        let bytes = unsafe { buf.cast::<[u8; 4]>().read_unaligned() };
        uint_31(&bytes).ok_or(())
    });
    match value {
        Ok(v) => v,
        Err(()) => fail(png_ptr, c"PNG unsigned integer out of range"),
    }
}

/// Write `ptime` as an RFC 1123 date into `out`, which holds 29 bytes.
/// Returns 0 for a time the format cannot express.
///
/// # Safety
/// `out` is NULL or valid for 29 bytes of writes; `ptime` is NULL or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_convert_to_rfc1123_buffer(
    out: *mut c_char,
    ptime: *const Time,
) -> c_int {
    guard(|| {
        // SAFETY: the caller passes NULL or a readable time.
        let (false, Some(time)) = (out.is_null(), unsafe { ptime.as_ref() }) else {
            return 0;
        };
        let Some(text) = rfc1123(time) else {
            return 0;
        };
        // Upstream writes the text and its NUL, and no more.
        let n = text
            .iter()
            .position(|b| *b == 0)
            .map_or(text.len(), |end| end + 1);
        // SAFETY: `out` holds 29 bytes and `n` is at most 27; `text` is a local.
        unsafe { out.copy_from_nonoverlapping(text.as_ptr().cast::<c_char>(), n) };
        1
    })
}

/// The rows the application attached with `png_set_rows`, or that
/// `png_read_png` allocated; NULL when there are none.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_rows(
    png_ptr: *const PngStruct,
    info_ptr: *const PngInfo,
) -> *mut *mut u8 {
    guard(|| {
        if png_ptr.is_null() {
            return std::ptr::null_mut();
        }
        // SAFETY: the caller passes NULL or a live png_info.
        unsafe { info_ptr.as_ref() }.map_or(std::ptr::null_mut(), |i| i.row_pointers.0)
    })
}

/// The bytes of a C string, without the NUL; empty for NULL.
///
/// # Safety
/// `p` is NULL or NUL-terminated, and stays valid for `'a`.
pub(crate) unsafe fn bytes<'a>(p: *const c_char) -> &'a [u8] {
    if p.is_null() {
        &[]
    } else {
        // SAFETY: `p` is non-null and NUL-terminated, per the caller.
        unsafe { CStr::from_ptr(p) }.to_bytes()
    }
}

/// Run `f` on the png_struct, under `guard`. The reference lives only for the
/// call, so none is held across a callback, and `f` makes no callback and
/// raises no error: the pumps do both outside `with`, with nothing live
/// (design 4.3).
///
/// # Safety
/// `png_ptr` is a live png_struct and nothing else borrows it.
pub(crate) unsafe fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the caller's contract.
    guard(|| f(unsafe { &mut *png_ptr }))
}

/// `png_convert_to_rfc1123`: the time as text in the struct's own buffer;
/// NULL for a NULL struct, and for a time that is not valid, after a
/// warning.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `ptime` is NULL or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_convert_to_rfc1123(
    png_ptr: *mut PngStruct,
    ptime: *const Time,
) -> *const c_char {
    if guard(|| png_ptr.is_null()) {
        return std::ptr::null();
    }
    // The address comes from the caller's pointer, so the text returned
    // stays good after the next call that borrows the struct.
    // SAFETY: `png_ptr` is live; only an address is formed.
    let buffer = unsafe { (&raw mut (*png_ptr).time_buffer).cast::<c_char>() };
    // SAFETY: `buffer` is the struct's 29 bytes; `ptime` is as the caller says.
    if unsafe { png_convert_to_rfc1123_buffer(buffer, ptime) } == 0 {
        crate::error::raise_warning(png_ptr, c"Ignoring invalid time value");
        return std::ptr::null();
    }
    buffer
}

/// The first fields of C's `struct tm`, which is all `png_convert_from_struct_tm`
/// reads.
#[repr(C)]
pub struct Tm {
    tm_sec: c_int,
    tm_min: c_int,
    tm_hour: c_int,
    tm_mday: c_int,
    tm_mon: c_int,
    tm_year: c_int,
}

/// `png_convert_from_struct_tm`.
///
/// # Safety
/// `ptime` is NULL or writable; `ttime` is NULL or points to a C `struct tm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_convert_from_struct_tm(ptime: *mut Time, ttime: *const Tm) {
    guard(|| {
        // SAFETY: the caller passes NULL or a valid `ptime`.
        let time = unsafe { ptime.as_mut() };
        // SAFETY: the caller passes NULL or a valid `ttime`.
        let tm = unsafe { ttime.as_ref() };
        if let (Some(time), Some(tm)) = (time, tm) {
            *time = from_tm(
                tm.tm_sec, tm.tm_min, tm.tm_hour, tm.tm_mday, tm.tm_mon, tm.tm_year,
            );
        }
    })
}

unsafe extern "C" {
    fn gmtime_r(time: *const i64, result: *mut [i64; 8]) -> *mut [i64; 8];
}

/// `png_convert_from_time_t`: the time as UTC; all zero when `gmtime` cannot
/// convert it.
///
/// # Safety
/// `ptime` is NULL or writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_convert_from_time_t(ptime: *mut Time, ttime: i64) {
    guard(|| {
        // SAFETY: the caller passes NULL or a writable time.
        let Some(time) = (unsafe { ptime.as_mut() }) else {
            return;
        };
        // `struct tm` is at most 64 bytes on the targets built here.
        let mut tm = [0i64; 8];
        // SAFETY: `ttime` and `tm` are valid for the call; `gmtime_r` fills `tm`.
        let converted = unsafe { gmtime_r(&ttime, &mut tm) };
        if converted.is_null() {
            *time = Time::default();
            return;
        }
        // SAFETY: `tm` starts with the six ints of `struct tm`.
        let first = unsafe { tm.as_ptr().cast::<Tm>().read() };
        *time = from_tm(
            first.tm_sec,
            first.tm_min,
            first.tm_hour,
            first.tm_mday,
            first.tm_mon,
            first.tm_year,
        );
    })
}
