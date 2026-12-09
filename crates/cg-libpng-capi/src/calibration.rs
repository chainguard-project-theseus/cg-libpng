//! The pCAL and sCAL chunks on `png_info`. Upstream: pngset.c and pngget.c.
//!
//! The strings handed to a setter may point into the info's own pCAL data
//! (`png_set_pCAL(info, png_get_pCAL(info))`), so the copies are made
//! before any `&mut` to the info exists.

use std::ffi::{CStr, c_char, c_int};

use cg_libpng_core::fp::ascii_from_fp;
use cg_libpng_core::info::{INFO_PCAL, INFO_SCAL, Scal, check_pcal};

use crate::blobs::{Bytes, PcalFailure, set_pcal, set_scal};
use crate::chunks::pair;
use crate::error::{Report, chunk_report, fail, raise_warning};
use crate::guard::guard;
use crate::header::put;
use crate::state::{PngInfo, PngStruct};
use crate::util::bytes;

// ------------------------------------------------------------------ pCAL

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live. `purpose` and `units` are
/// NULL or NUL-terminated. `params` is NULL or points to `nparams` pointers,
/// each NULL or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_pCAL(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    purpose: *const c_char,
    x0: i32,
    x1: i32,
    equation_type: c_int,
    nparams: c_int,
    units: *const c_char,
    params: *mut *mut c_char,
) {
    /// What the checks made of a call: the strings to copy, or the refusal.
    struct Plan<'a> {
        purpose: &'a [u8],
        units: &'a [u8],
        kind: u8,
        count: usize,
        params: [&'a [u8]; 255],
    }
    let planned = guard(|| {
        if png_ptr.is_null()
            || info_ptr.is_null()
            || purpose.is_null()
            || units.is_null()
            || (nparams > 0 && params.is_null())
        {
            return None;
        }
        // The parameters are read only once the type and the count are known to
        // be in range, as upstream's checks run before its loop.
        let count = if (0..=3).contains(&equation_type) {
            usize::try_from(nparams).ok().filter(|&n| n <= 255)
        } else {
            None
        };
        let mut texts: [Option<&[u8]>; 255] = [None; 255];
        let mut n_texts = 0;
        if let Some(n) = count.filter(|&n| n > 0) {
            for (i, text) in texts.iter_mut().enumerate().take(n) {
                // SAFETY: `params` is non-null and holds `nparams` entries, so
                // entry `i` is in bounds.
                let slot = unsafe { params.add(i) };
                // SAFETY: `slot` is in bounds and readable.
                let entry = unsafe { slot.read() };
                n_texts += 1;
                if entry.is_null() {
                    break;
                }
                // SAFETY: a non-null entry is NUL-terminated.
                let t = unsafe { bytes(entry) };
                *text = Some(t);
                // libpng stops at the first parameter that is not a number,
                // so the entries after it are never read (pngset.c:527-538).
                if cg_libpng_core::fp::check_string(t).is_none() {
                    break;
                }
            }
        }
        let texts = &texts[..n_texts];
        if let Err(refused) = check_pcal(equation_type, nparams, texts) {
            return Some(Err(refused.text()));
        }
        let mut list: [&[u8]; 255] = [&[]; 255];
        for (slot, t) in list.iter_mut().zip(texts) {
            *slot = t.unwrap_or(&[]);
        }
        // SAFETY: `purpose` is non-null and NUL-terminated.
        let purpose = unsafe { bytes(purpose) };
        // SAFETY: `units` is non-null and NUL-terminated.
        let units = unsafe { bytes(units) };
        Some(Ok(Plan {
            purpose,
            units,
            kind: u8::try_from(equation_type).unwrap_or(0),
            count: texts.len(),
            params: list,
        }))
    });
    // The report and the stores can longjmp, so they come after the guard:
    // nothing that needs a drop is live then.
    let failure = match planned {
        None => return,
        Some(Err(message)) => Some(PcalFailure::Report(message)),
        Some(Ok(plan)) => {
            // The setter copies the strings, which may point into the info's
            // own pCAL data, before it frees the old chunk.
            // SAFETY: both are live and distinct; nothing droppable is live.
            unsafe {
                set_pcal(
                    png_ptr.cast_mut(),
                    info_ptr,
                    Bytes::of(plan.purpose),
                    x0,
                    x1,
                    plan.kind,
                    Bytes::of(plan.units),
                    &plan.params[..plan.count],
                )
            }
            .err()
        }
    };
    match failure {
        None => {}
        Some(PcalFailure::Report(message)) => chunk_report(png_ptr, message, Report::WriteError),
        Some(PcalFailure::Warn(message)) => raise_warning(png_ptr, message),
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; every output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pCAL(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    purpose: *mut *mut c_char,
    x0: *mut i32,
    x1: *mut i32,
    equation_type: *mut c_int,
    nparams: *mut c_int,
    units: *mut *mut c_char,
    params: *mut *mut *mut c_char,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_PCAL == 0
            || purpose.is_null()
            || x0.is_null()
            || x1.is_null()
            || equation_type.is_null()
            || nparams.is_null()
            || units.is_null()
            || params.is_null()
        {
            return 0;
        }
        let Some(pcal) = info.pcal else {
            return 0;
        };
        let count = c_int::try_from(pcal.nparams).unwrap_or(0);
        // SAFETY: `purpose` is non-null and valid for a write.
        unsafe { purpose.write(pcal.purpose.ptr.cast::<c_char>()) };
        // SAFETY: `x0` is non-null and valid for a write.
        unsafe { x0.write(pcal.x0) };
        // SAFETY: `x1` is non-null and valid for a write.
        unsafe { x1.write(pcal.x1) };
        // SAFETY: `equation_type` is non-null and valid for a write.
        unsafe { equation_type.write(c_int::from(pcal.kind)) };
        // SAFETY: `nparams` is non-null and valid for a write.
        unsafe { nparams.write(count) };
        // SAFETY: `units` is non-null and valid for a write.
        unsafe { units.write(pcal.units.ptr.cast::<c_char>()) };
        // SAFETY: `params` is non-null and valid for a write.
        unsafe { params.write(pcal.table.ptr) };
        INFO_PCAL
    })
}

// ------------------------------------------------------------------ sCAL

/// `png_set_sCAL_s`: store a width and height already formatted as text. The
/// message of a refusal or a failed allocation is returned, not raised, so
/// that the caller can drop what it holds before the jump: the checks are
/// errors and the allocation a warning.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; the bytes of `width` and
/// `height` are readable until the call returns.
unsafe fn store_text(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: c_int,
    width: Bytes,
    height: Bytes,
) -> Option<Result<&'static CStr, &'static CStr>> {
    if png_ptr.is_null() || info_ptr.is_null() {
        return None;
    }
    // SAFETY: the bytes are readable until `set_scal` frees the old chunk,
    // and the slice ends with the check.
    let width_bytes = unsafe { width.as_slice() };
    // SAFETY: as above, for `height`.
    let height_bytes = unsafe { height.as_slice() };
    let checked = Scal::check(unit, width_bytes, height_bytes);
    if let Err(refused) = checked {
        return Some(Err(refused.text()));
    }
    let unit = u8::try_from(unit).unwrap_or(0);
    // SAFETY: both are live and distinct; nothing droppable needs a raise.
    unsafe { set_scal(png_ptr.cast_mut(), info_ptr, unit, width, height) }
        .err()
        .map(Ok)
}

/// `png_set_sCAL_s` with a width and height that are already text.
///
/// # Safety
/// As `store_text`.
pub(crate) unsafe fn set_text(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: c_int,
    width: Bytes,
    height: Bytes,
) {
    // SAFETY: the bytes are readable until the call returns, and both pointers are NULL or live.
    match unsafe { store_text(png_ptr, info_ptr, unit, width, height) } {
        None => {}
        Some(Err(message)) => fail(png_ptr, message),
        Some(Ok(message)) => raise_warning(png_ptr, message),
    }
}

/// The text of a width or height, in a buffer that needs no drop.
const TEXT_ROOM: usize = 128;

fn text_of(value: f64) -> ([u8; TEXT_ROOM], usize) {
    let digits = ascii_from_fp(value);
    let mut out = [0u8; TEXT_ROOM];
    let n = digits.len().min(TEXT_ROOM);
    out[..n].copy_from_slice(&digits[..n]);
    (out, n)
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sCAL(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: c_int,
    width: f64,
    height: f64,
) {
    let texts = guard(|| {
        if width <= 0.0 {
            Err(c"Invalid sCAL width ignored")
        } else if height <= 0.0 {
            Err(c"Invalid sCAL height ignored")
        } else {
            Ok((text_of(width), text_of(height)))
        }
    });
    // The warning, the error and the store come after the guard, with nothing
    // droppable live.
    match texts {
        Err(message) => raise_warning(png_ptr, message),
        // SAFETY: the bytes are readable until the call returns, and both pointers are NULL or live.
        Ok(((w, wn), (h, hn))) => match unsafe {
            store_text(
                png_ptr,
                info_ptr,
                unit,
                Bytes::of(&w[..wn]),
                Bytes::of(&h[..hn]),
            )
        } {
            None => {}
            Some(Err(message)) => fail(png_ptr, message),
            Some(Ok(message)) => raise_warning(png_ptr, message),
        },
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; the outputs are NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sCAL(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unit: *mut c_int,
    width: *mut f64,
    height: *mut f64,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_SCAL != 0 => {
                let Some(scal) = info.scal else {
                    return 0;
                };
                // SAFETY: `scal.width` and `scal.height` are live NUL-terminated blocks (`set_scal` copies them with their NUL): the fence frees them only outside this call.
                let w = unsafe { scal_atof(scal.width) };
                // SAFETY: as above.
                let h = unsafe { scal_atof(scal.height) };
                // SAFETY: `unit` is NULL or valid for a write.
                unsafe { put(unit, c_int::from(scal.unit)) };
                // SAFETY: `width` is NULL or valid for a write.
                unsafe { put(width, w) };
                // SAFETY: `height` is NULL or valid for a write.
                unsafe { put(height, h) };
                INFO_SCAL
            }
            _ => 0,
        }
    })
}

/// C's `atof` of a stored sCAL value, as upstream's `png_get_sCAL` and `png_get_sCAL_fixed` convert it (pngget.c): it reads the number as the C locale's `LC_NUMERIC` says, so an application that set a decimal comma gets what it gets from libpng.
///
/// # Safety
/// `block` is a live NUL-terminated block.
pub(crate) unsafe fn scal_atof(block: cg_libpng_core::stored::Raw<u8>) -> f64 {
    unsafe extern "C" {
        #[link_name = "atof"]
        fn c_atof(text: *const c_char) -> f64;
    }
    // SAFETY: the caller's contract; `atof` runs no application code.
    unsafe { c_atof(block.ptr.cast::<c_char>()) }
}
