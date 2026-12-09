//! Limits and the CRC policy. Upstream: pngset.c, pngget.c and pngrtran.c.

use std::ffi::c_int;

use cg_libpng_core::crc;

use crate::error::raise_warning;
use crate::guard::guard;
use crate::state::PngStruct;

/// Reject images wider or taller than these (`png_set_IHDR` checks them).
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_user_limits(
    png_ptr: *mut PngStruct,
    user_width_max: u32,
    user_height_max: u32,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.width_max = user_width_max;
            p.height_max = user_height_max;
        }
    })
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_user_width_max(png_ptr: *const PngStruct) -> u32 {
    // SAFETY: the caller passes NULL or a live png_struct.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.width_max))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_user_height_max(png_ptr: *const PngStruct) -> u32 {
    // SAFETY: the caller passes NULL or a live png_struct.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.height_max))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_chunk_cache_max(png_ptr: *const PngStruct) -> u32 {
    // SAFETY: the caller passes NULL or a live png_struct.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.chunk_cache_max))
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_chunk_malloc_max(png_ptr: *const PngStruct) -> usize {
    // SAFETY: the caller passes NULL or a live png_struct.
    guard(|| unsafe { png_ptr.as_ref() }.map_or(0, |p| p.chunk_malloc_max))
}

/// How to react to a bad CRC in critical and in ancillary chunks.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_crc_action(
    png_ptr: *mut PngStruct,
    crit_action: c_int,
    ancil_action: c_int,
) {
    let warn = guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        let p = unsafe { png_ptr.as_mut() }?;
        let (critical, warn) = crc::apply_critical(p.crc_critical, crit_action);
        p.crc_critical = critical;
        Some(warn)
    });
    let Some(warn) = warn else {
        return;
    };
    // Upstream warns between the two switches; the ancillary setting is
    // applied after the warning returns.
    if warn {
        raise_warning(png_ptr, c"Can't discard critical data on CRC error");
    }
    guard(|| {
        // SAFETY: the warning handler cannot free the struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.crc_ancillary = crc::apply_ancillary(p.crc_ancillary, ancil_action);
        }
    });
}
