//! Version and copyright strings. Upstream: png.c.

use std::ffi::{CStr, c_char};

use crate::guard::guard;
use crate::state::PngStruct;

/// `PNG_LIBPNG_VER_STRING`: the one version cg-libpng reports (design 3.2).
pub(crate) const VER: &CStr = c"1.6.59";

/// `PNG_LIBPNG_VER`.
const VER_NUMBER: u32 = 10659;

/// `PNG_HEADER_VERSION_STRING`, which ends in a newline, plus the newline
/// `png_get_header_version` appends.
const HEADER_VERSION: &CStr = c" libpng version 1.6.59\n\n";

const COPYRIGHT: &CStr = c"\nlibpng version 1.6.59\nCopyright (c) 2018-2026 Cosmin Truta\nCopyright (c) 1998-2002,2004,2006-2018 Glenn Randers-Pehrson\nCopyright (c) 1996-1997 Andreas Dilger\nCopyright (c) 1995-1996 Guy Eric Schalnat, Group 42, Inc.\n";

#[unsafe(no_mangle)]
pub extern "C" fn png_access_version_number() -> u32 {
    guard(|| VER_NUMBER)
}

/// # Safety
/// `png_ptr` is not read; any value is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_header_ver(_png_ptr: *const PngStruct) -> *const c_char {
    guard(|| VER.as_ptr())
}

/// # Safety
/// `png_ptr` is not read; any value is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_header_version(_png_ptr: *const PngStruct) -> *const c_char {
    guard(|| HEADER_VERSION.as_ptr())
}

/// # Safety
/// `png_ptr` is not read; any value is fine.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_copyright(_png_ptr: *const PngStruct) -> *const c_char {
    guard(|| COPYRIGHT.as_ptr())
}
