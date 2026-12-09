//! The ancillary-chunk setters and getters on `png_info`, and
//! `png_free_data`. Upstream: pngset.c, pngget.c and png.c.
//!
//! A setter copies the application's data into the info before it releases
//! what the info held, so `png_set_PLTE(info, png_get_PLTE(info))` is safe
//! (design.md 4.4). The data is snapshotted through raw pointers before
//! any `&mut` to the info exists, because the application's pointer may
//! point into the info's own arrays.

use std::ffi::c_int;

use cg_libpng_core::info::{
    Color, Color8, Color16, INFO_BKGD, INFO_HIST, INFO_OFFS, INFO_PHYS, INFO_PLTE, INFO_SBIT,
    INFO_TIME, INFO_TRNS, MAX_PALETTE_LENGTH, Refused, Time, plte_check,
};
use cg_libpng_core::wchunk::low_byte;

use crate::arrays::{set_hist, set_plte, set_trns};
use crate::error::{fail, raise_warning};
use crate::guard::guard;
use crate::header::put;
use crate::info_mem::free_info_data;
use crate::state::{PngInfo, PngStruct, mode};

/// `PNG_FLAG_MNG_EMPTY_PLTE`, a bit of `png_permit_mng_features`' mask.
const MNG_EMPTY_PLTE: u32 = 0x01;

/// Raise a refusal: a warning returns, an error does not.
pub(crate) fn raise(png_ptr: *const PngStruct, refused: Refused) {
    match refused {
        Refused::Warning(message) => raise_warning(png_ptr, message),
        Refused::Error(message) => fail(png_ptr, message),
    }
}

/// `n` values at `src`, copied out before anything else touches them.
///
/// # Safety
/// `src` is valid for reads of `n` values of `T`, or `n` is 0.
unsafe fn snapshot<T: Copy + Default, const N: usize>(src: *const T, n: usize) -> [T; N] {
    let mut out = [T::default(); N];
    let n = n.min(N);
    if n > 0 && !src.is_null() {
        // SAFETY: `src` is readable for `n` values, `out` holds `N >= n`,
        // and the two cannot overlap: `out` is a local.
        unsafe { std::ptr::copy_nonoverlapping(src, out.as_mut_ptr(), n) };
    }
    out
}

/// The struct and the info, when neither pointer is NULL.
///
/// # Safety
/// Each pointer is NULL or live, and nothing else borrows them.
pub(crate) unsafe fn pair<'a>(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
) -> Option<(&'a PngStruct, &'a mut PngInfo)> {
    // SAFETY: the caller's contract.
    let p = unsafe { png_ptr.as_ref() }?;
    // SAFETY: the caller's contract.
    let i = unsafe { info_ptr.as_mut() }?;
    Some((p, i))
}

// ------------------------------------------------------------------ bKGD

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `background` is NULL or
/// readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_bKGD(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    background: *const Color16,
) {
    guard(|| {
        // The value is read before the info is borrowed: it may be the
        // info's own, from png_get_bKGD.
        // SAFETY: the caller passes NULL or a readable value.
        let Some(value) = (!background.is_null()).then(|| unsafe { background.read() }) else {
            return;
        };
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return;
        };
        info.background = value;
        info.valid |= INFO_BKGD;
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `background` is NULL or
/// valid for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_bKGD(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    background: *mut *mut Color16,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_BKGD != 0 && !background.is_null() => {
                // The address comes from the caller's pointer, not from the
                // borrow above, so it stays good after the next call.
                // SAFETY: `info_ptr` is live; only an address is formed.
                let at = unsafe { &raw mut (*info_ptr).background };
                // SAFETY: `background` is non-null and valid for a write.
                unsafe { background.write(at) };
                INFO_BKGD
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ sBIT

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `sig_bit` is NULL or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sBIT(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sig_bit: *const Color8,
) {
    guard(|| {
        // Read before the info is borrowed, as in png_set_bKGD.
        // SAFETY: the caller passes NULL or a readable value.
        let Some(value) = (!sig_bit.is_null()).then(|| unsafe { sig_bit.read() }) else {
            return;
        };
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return;
        };
        info.sig_bit = value;
        info.valid |= INFO_SBIT;
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `sig_bit` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sBIT(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sig_bit: *mut *mut Color8,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_SBIT != 0 && !sig_bit.is_null() => {
                // The address comes from the caller's pointer, not from the
                // borrow above, so it stays good after the next call.
                // SAFETY: `info_ptr` is live; only an address is formed.
                let at = unsafe { &raw mut (*info_ptr).sig_bit };
                // SAFETY: `sig_bit` is non-null and valid for a write.
                unsafe { sig_bit.write(at) };
                INFO_SBIT
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ pHYs

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_pHYs(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    res_x: u32,
    res_y: u32,
    unit_type: c_int,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return;
        };
        info.x_pixels_per_unit = res_x;
        info.y_pixels_per_unit = res_y;
        info.phys_unit_type = low_byte(unit_type);
        info.valid |= INFO_PHYS;
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_pHYs(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    res_x: *mut u32,
    res_y: *mut u32,
    unit_type: *mut c_int,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_PHYS == 0 {
            return 0;
        }
        let mut got = 0;
        if !res_x.is_null() {
            // SAFETY: `res_x` is non-null and valid for a write.
            unsafe { put(res_x, info.x_pixels_per_unit) };
            got = INFO_PHYS;
        }
        if !res_y.is_null() {
            // SAFETY: `res_y` is non-null and valid for a write.
            unsafe { put(res_y, info.y_pixels_per_unit) };
            got = INFO_PHYS;
        }
        if !unit_type.is_null() {
            // SAFETY: `unit_type` is non-null and valid for a write.
            unsafe { put(unit_type, c_int::from(info.phys_unit_type)) };
            got = INFO_PHYS;
        }
        got
    })
}

// ------------------------------------------------------------------ oFFs

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_oFFs(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    offset_x: i32,
    offset_y: i32,
    unit_type: c_int,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return;
        };
        info.x_offset = offset_x;
        info.y_offset = offset_y;
        info.offset_unit_type = low_byte(unit_type);
        info.valid |= INFO_OFFS;
    })
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_oFFs(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    offset_x: *mut i32,
    offset_y: *mut i32,
    unit_type: *mut c_int,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_OFFS == 0
            || offset_x.is_null()
            || offset_y.is_null()
            || unit_type.is_null()
        {
            return 0;
        }
        // SAFETY: `offset_x` is non-null and valid for a write.
        unsafe { put(offset_x, info.x_offset) };
        // SAFETY: `offset_y` is non-null and valid for a write.
        unsafe { put(offset_y, info.y_offset) };
        // SAFETY: `unit_type` is non-null and valid for a write.
        unsafe { put(unit_type, c_int::from(info.offset_unit_type)) };
        INFO_OFFS
    })
}

// ------------------------------------------------------------------ tIME

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `mod_time` is NULL or
/// readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_tIME(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mod_time: *const Time,
) {
    let refused = guard(|| {
        // Read before the info is borrowed, as in png_set_bKGD.
        // SAFETY: the caller passes NULL or a readable value.
        let value = (!mod_time.is_null()).then(|| unsafe { mod_time.read() })?;
        // SAFETY: the caller's contract.
        let (p, info) = unsafe { pair(png_ptr, info_ptr) }?;
        if p.mode & mode::WROTE_TIME != 0 {
            return None;
        }
        info.set_time(value)
            .err()
            .map(|r| Refused::Warning(r.text()))
    });
    if let Some(refused) = refused {
        raise(png_ptr, refused);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `mod_time` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_tIME(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mod_time: *mut *mut Time,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_TIME != 0 && !mod_time.is_null() => {
                // The address comes from the caller's pointer, not from the
                // borrow above, so it stays good after the next call.
                // SAFETY: `info_ptr` is live; only an address is formed.
                let at = unsafe { &raw mut (*info_ptr).mod_time };
                // SAFETY: `mod_time` is non-null and valid for a write.
                unsafe { mod_time.write(at) };
                INFO_TIME
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ hIST

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `hist` is NULL or readable
/// for the info's palette length.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_hIST(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    hist: *const u16,
) {
    let step = guard(|| {
        if hist.is_null() || png_ptr.is_null() || info_ptr.is_null() {
            return None;
        }
        // SAFETY: `info_ptr` is non-null and live; the reference ends here.
        let len = unsafe { &*info_ptr }.hist_len();
        let n = match len {
            Ok(n) => n,
            Err(refused) => return Some(Err(Refused::Warning(refused.text()))),
        };
        // SAFETY: the caller passes `hist` readable for the palette length.
        let copy: [u16; MAX_PALETTE_LENGTH] = unsafe { snapshot(hist, n) };
        Some(Ok((copy, n)))
    });
    match step {
        None => {}
        Some(Err(refused)) => raise(png_ptr, refused),
        Some(Ok((copy, n))) => {
            // SAFETY: both are live and distinct; nothing droppable is live.
            unsafe { set_hist(png_ptr.cast_mut(), info_ptr, &copy[..n]) };
        }
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `hist` is NULL or valid for
/// a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_hIST(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    hist: *mut *mut u16,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_HIST != 0 && !hist.is_null() => {
                let p = info.hist.ptr;
                // SAFETY: `hist` is non-null and valid for a write.
                unsafe { hist.write(p) };
                INFO_HIST
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ PLTE

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `palette` is NULL or
/// readable for `num_palette` entries.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_PLTE(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    palette: *const Color,
    num_palette: c_int,
) {
    let step = guard(|| {
        if png_ptr.is_null() || info_ptr.is_null() {
            return None;
        }
        // SAFETY: `png_ptr` is non-null and live; the read ends at the semicolon.
        let mng = unsafe { (*png_ptr).mng_features_permitted };
        // SAFETY: `info_ptr` is non-null and live; the reference ends at the
        // semicolon.
        let ihdr = unsafe { &*info_ptr }.ihdr;
        let checked = plte_check(
            ihdr.color_type,
            ihdr.bit_depth,
            num_palette,
            !palette.is_null(),
            mng & MNG_EMPTY_PLTE != 0,
        );
        if let Err(refused) = checked {
            // A warning ends the call; an error does not return.
            return Some(Err(refused.refused()));
        }
        let n = usize::try_from(num_palette).unwrap_or(0);
        // SAFETY: `plte_check` accepted `num_palette`, so the caller's array
        // holds `n` entries when `n > 0`.
        let copy: [Color; MAX_PALETTE_LENGTH] = unsafe { snapshot(palette, n) };
        Some(Ok((copy, n.min(MAX_PALETTE_LENGTH))))
    });
    match step {
        None => {}
        Some(Err(refused)) => raise(png_ptr, refused),
        Some(Ok((copy, n))) => {
            // SAFETY: both are live and distinct; nothing droppable is live.
            unsafe { set_plte(png_ptr, info_ptr, &copy[..n]) };
        }
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `palette` is NULL or valid
/// for a write, and so is `num_palette` when `palette` is not NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_PLTE(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    palette: *mut *mut Color,
    num_palette: *mut c_int,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if info.valid & INFO_PLTE != 0 && !palette.is_null() => {
                let p = info.palette.ptr;
                // SAFETY: `palette` is non-null and valid for a write.
                unsafe { palette.write(p) };
                // SAFETY: `num_palette` is NULL or valid for a write.
                unsafe { put(num_palette, c_int::from(info.num_palette)) };
                INFO_PLTE
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------------------ tRNS

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `trans_alpha` is NULL or
/// readable for `num_trans` bytes; `trans_color` is NULL or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_tRNS(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    trans_alpha: *const u8,
    num_trans: c_int,
    trans_color: *const Color16,
) {
    let plan = guard(|| {
        if png_ptr.is_null() || info_ptr.is_null() {
            return None;
        }
        let usable = usize::try_from(num_trans)
            .ok()
            .filter(|n| (1..=MAX_PALETTE_LENGTH).contains(n));
        let alpha_len = usable.unwrap_or(0);
        // SAFETY: when `trans_alpha` is non-null and the count is in range, the
        // caller passes it readable for `num_trans` bytes; otherwise the length
        // is 0 and nothing is read.
        let alpha: [u8; MAX_PALETTE_LENGTH] = unsafe { snapshot(trans_alpha, alpha_len) };
        // SAFETY: the caller passes NULL or a readable value.
        let color = unsafe { trans_color.as_ref() }.copied();
        // The outer None is a NULL pointer; the inner one a count of no use.
        let alpha_arg = if trans_alpha.is_null() {
            None
        } else {
            Some(usable.map(|n| &alpha[..n]))
        };
        let alpha_arg = alpha_arg.map(|a| a.map(|s| s.len()));
        Some((alpha, alpha_arg, color))
    });
    let Some((alpha, alpha_len, color)) = plan else {
        return;
    };
    let given = alpha_len.map(|n| n.map(|n| &alpha[..n]));
    // SAFETY: both are live and distinct; nothing droppable is live.
    let warning = unsafe { set_trns(png_ptr, info_ptr, given, num_trans, color) };
    if let Some(message) = warning {
        raise_warning(png_ptr, message);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_tRNS(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    trans_alpha: *mut *mut u8,
    num_trans: *mut c_int,
    trans_color: *mut *mut Color16,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_TRNS == 0 {
            return 0;
        }
        let alpha = info.trans_alpha.ptr;
        let palette = info.ihdr.color_type == 3;
        let num = info.num_trans;
        // `info` is not used again: the colour's address comes from the
        // caller's pointer, so it stays good after the next call.
        // SAFETY: `info_ptr` is live; only an address is formed.
        let color = unsafe { &raw mut (*info_ptr).trans_color };
        let mut got = 0;
        if palette {
            if !trans_alpha.is_null() {
                // SAFETY: `trans_alpha` is non-null and valid for a write.
                unsafe { trans_alpha.write(alpha) };
                got = INFO_TRNS;
            }
            if !trans_color.is_null() {
                // SAFETY: `trans_color` is non-null and valid for a write.
                unsafe { trans_color.write(color) };
            }
        } else {
            if !trans_color.is_null() {
                // SAFETY: `trans_color` is non-null and valid for a write.
                unsafe { trans_color.write(color) };
                got = INFO_TRNS;
            }
            if !trans_alpha.is_null() {
                // SAFETY: `trans_alpha` is non-null and valid for a write.
                unsafe { trans_alpha.write(std::ptr::null_mut()) };
            }
        }
        if !num_trans.is_null() {
            // SAFETY: `num_trans` is non-null and valid for a write.
            unsafe { put(num_trans, c_int::from(num)) };
            got = INFO_TRNS;
        }
        got
    })
}

// ------------------------------------------------------------ free_data

/// Free the items of `mask` the info owns; `num` picks one item of the
/// multiple-item kinds, or -1 for all.
///
/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_free_data(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mask: u32,
    num: c_int,
) {
    if guard(|| png_ptr.is_null() || info_ptr.is_null()) {
        return;
    }
    // SAFETY: both are live per the contract; nothing droppable is live.
    unsafe { free_info_data(png_ptr, info_ptr, mask, num) };
}
