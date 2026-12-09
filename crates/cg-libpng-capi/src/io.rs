//! The application's I/O callbacks. Upstream: pngrio.c, pngwio.c and
//! `png_init_io` and `png_get_io_ptr` in png.c and pngget.c.

use std::ffi::c_void;

use crate::call_out::App;
use crate::error::raise_warning;
use crate::guard::guard;
use crate::state::{FlushFn, Hook, PngStruct, RwFn};

pub(crate) const BOTH_FNS: &std::ffi::CStr =
    c"Can't set both read_data_fn and write_data_fn in the same structure";

/// Install a read callback, or upstream's stdio default when it is NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_read_fn(
    png_ptr: *mut PngStruct,
    io_ptr: *mut c_void,
    read_data_fn: Option<RwFn>,
) {
    let had_writer = guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        let p = unsafe { png_ptr.as_mut() }?;
        p.io_ptr = io_ptr;
        p.read_fn = read_data_fn.map_or(Hook::Default, |f| Hook::User(App::new(f)));
        // A struct reads or writes, not both: the write side is dropped.
        let had_writer = p.write_fn.is_set();
        p.write_fn = Hook::Unset;
        p.flush_fn = Hook::Unset;
        Some(had_writer)
    });
    if had_writer == Some(true) {
        raise_warning(png_ptr, BOTH_FNS);
    }
}

/// Install write and flush callbacks, or upstream's stdio defaults when they
/// are NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_write_fn(
    png_ptr: *mut PngStruct,
    io_ptr: *mut c_void,
    write_data_fn: Option<RwFn>,
    output_flush_fn: Option<FlushFn>,
) {
    let had_reader = guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        let p = unsafe { png_ptr.as_mut() }?;
        p.io_ptr = io_ptr;
        p.write_fn = write_data_fn.map_or(Hook::Default, |f| Hook::User(App::new(f)));
        p.flush_fn = output_flush_fn.map_or(Hook::Default, |f| Hook::User(App::new(f)));
        let had_reader = p.read_fn.is_set();
        p.read_fn = Hook::Unset;
        Some(had_reader)
    });
    if had_reader == Some(true) {
        raise_warning(png_ptr, BOTH_FNS);
    }
}

/// Use `fp`, a `FILE *`, as the stream the default callbacks read or write.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_init_io(png_ptr: *mut PngStruct, fp: *mut c_void) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.io_ptr = fp;
        }
    })
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_io_ptr(png_ptr: *const PngStruct) -> *mut c_void {
    guard(|| {
        if png_ptr.is_null() {
            return std::ptr::null_mut();
        }
        // One field through the pointer: an I/O or error function may ask for
        // it from inside a hook zlib called (design 5.5).
        // SAFETY: `png_ptr` is a live png_struct; one field.
        unsafe { (*png_ptr).io_ptr }
    })
}
