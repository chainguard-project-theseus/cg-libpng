//! Write configuration and whole-image and chunk-at-a-time writing:
//! the compression settings, `png_set_filter`, flushing, `png_write_image`
//! and `png_write_sig`, `png_write_chunk_start`, `png_write_chunk_data`
//! and `png_write_chunk_end`. Upstream: pngwrite.c, pngset.c, pngwutil.c.
//! The checks of the settings are the core's verified `wset`
//! (verus/theorems/WS1.md); this file raises their messages.

use std::ffi::c_int;

use cg_libpng_core::wfilter::{self, Started};
use cg_libpng_core::wset::{self, BufferSize, WindowWarning};

use crate::call_out::stdio;
use crate::callbacks::png_set_interlace_handling;
use crate::error::{app_error, app_warning, fail, raise_warning};
use crate::guard::guard;
use crate::state::{Hook, PngStruct};
use crate::wout;
use crate::write::png_write_row;
use crate::zlib::Z_SYNC_FLUSH;

/// Run `f` on the png_struct, under `guard`.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> Option<R> {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        unsafe { png_ptr.as_mut() }.map(f)
    })
}

// ------------------------------------------------------------ compression

/// `png_set_compression_level`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_level(png_ptr: *mut PngStruct, level: c_int) {
    guard(|| with(png_ptr, |p| p.write.level = level).unwrap_or_default())
}

/// `png_set_compression_mem_level`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_mem_level(png_ptr: *mut PngStruct, mem_level: c_int) {
    guard(|| with(png_ptr, |p| p.write.mem_level = mem_level).unwrap_or_default())
}

/// `png_set_compression_strategy`: the application's strategy replaces the
/// dynamic choice.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_strategy(png_ptr: *mut PngStruct, strategy: c_int) {
    guard(|| with(png_ptr, |p| p.write.strategy = Some(strategy)).unwrap_or_default())
}

/// The window bits PNG allows (`wset::window_bits`), after raising the
/// warning for the others.
fn window_bits(png_ptr: *mut PngStruct, bits: c_int) -> c_int {
    let (bits, warning) = wset::window_bits(bits);
    match warning {
        Some(WindowWarning::TooLarge) => {
            raise_warning(png_ptr, c"Only compression windows <= 32k supported by PNG");
        }
        Some(WindowWarning::TooSmall) => {
            raise_warning(png_ptr, c"Only compression windows >= 256 supported by PNG");
        }
        None => {}
    }
    bits
}

/// `png_set_compression_window_bits`: 8 to 15, with a warning outside.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_window_bits(png_ptr: *mut PngStruct, bits: c_int) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    let bits = window_bits(png_ptr, bits);
    with(png_ptr, |p| p.write.window_bits = bits);
}

/// `png_set_compression_method`: only 8 is PNG's, and anything else warns.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_method(png_ptr: *mut PngStruct, method: c_int) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    if !wset::is_deflate(method) {
        raise_warning(png_ptr, c"Only compression method 8 is supported by PNG");
    }
    with(png_ptr, |p| p.write.method = method);
}

/// `png_set_text_compression_level`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text_compression_level(png_ptr: *mut PngStruct, level: c_int) {
    guard(|| with(png_ptr, |p| p.write.text_level = level).unwrap_or_default())
}

/// `png_set_text_compression_mem_level`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text_compression_mem_level(
    png_ptr: *mut PngStruct,
    mem_level: c_int,
) {
    guard(|| with(png_ptr, |p| p.write.text_mem_level = mem_level).unwrap_or_default())
}

/// `png_set_text_compression_window_bits`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text_compression_window_bits(
    png_ptr: *mut PngStruct,
    bits: c_int,
) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    let bits = window_bits(png_ptr, bits);
    with(png_ptr, |p| p.write.text_window_bits = bits);
}

/// `png_set_text_compression_method`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text_compression_method(png_ptr: *mut PngStruct, method: c_int) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    if !wset::is_deflate(method) {
        raise_warning(png_ptr, c"Only compression method 8 is supported by PNG");
    }
    with(png_ptr, |p| p.write.text_method = method);
}

/// `png_get_compression_buffer_size`: the IDAT read size of a read struct,
/// the IDAT chunk size of a write struct.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_compression_buffer_size(png_ptr: *const PngStruct) -> usize {
    guard(|| {
        // SAFETY: NULL or live.
        match unsafe { png_ptr.as_ref() } {
            Some(p) if p.is_read() => p.read.idat_read_size as usize,
            Some(p) => p.write.zbuffer_size,
            None => 0,
        }
    })
}

/// `png_set_compression_buffer_size`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_compression_buffer_size(png_ptr: *mut PngStruct, size: usize) {
    let Some((read, in_use, current)) = with(png_ptr, |p| {
        (p.is_read(), p.write.zowner != 0, p.write.zbuffer_size)
    }) else {
        return;
    };
    match wset::buffer_size(size, read, in_use, current) {
        BufferSize::Invalid => fail(png_ptr, c"invalid compression buffer size"),
        BufferSize::ReadSize(size) => {
            with(png_ptr, |p| p.read.idat_read_size = size);
        }
        BufferSize::InUse => raise_warning(
            png_ptr,
            c"Compression buffer size cannot be changed because it is in use",
        ),
        // Deflate can loop forever on a sync flush with less.
        BufferSize::TooSmall => raise_warning(
            png_ptr,
            c"Compression buffer size cannot be reduced below 6",
        ),
        BufferSize::Keep => {}
        BufferSize::Replace => {
            // The buffer made for the old size goes back through the hooks.
            // SAFETY: `png_ptr` is a live write struct; nothing droppable is live.
            unsafe { crate::wbuf_mem::free_z(png_ptr) };
            with(png_ptr, |p| p.write.zbuffer_size = size);
        }
    }
}

// ----------------------------------------------------------------- filter

/// `png_set_filter`: which row filters the writer may choose from.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_filter(png_ptr: *mut PngStruct, method: c_int, filters: c_int) {
    let Some(method_ok) = with(png_ptr, |p| {
        wset::filter_method_ok(p.mng_features_permitted, method)
    }) else {
        return;
    };
    if !method_ok {
        fail(png_ptr, c"Unknown custom filter method");
    }
    let set = with(png_ptr, |p| {
        let started = (!p.write.row_buf.is_empty()).then(|| {
            let (width, height) = p.write.image.map_or((0, 0), |i| (i.width, i.height));
            Started {
                width,
                height,
                prev_row: !p.write.prev_row.is_empty(),
            }
        });
        wfilter::set_filter(filters, started)
    })
    .unwrap_or_else(|| wfilter::set_filter(0, None));
    if set.unknown_filter {
        app_error(png_ptr, c"Unknown row filter for method 0");
    }
    if set.late_prev_row_filters {
        app_warning(
            png_ptr,
            c"png_set_filter: UP/AVG/PAETH cannot be added after start",
        );
    }
    with(png_ptr, |p| p.write.do_filter = set.do_filter);
}

/// `png_set_filter_heuristics`: upstream's version of this ignores its
/// arguments.
///
/// # Safety
/// No pointer is read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_filter_heuristics(
    _png_ptr: *mut PngStruct,
    _heuristic_method: c_int,
    _num_weights: c_int,
    _filter_weights: *const f64,
    _filter_costs: *const f64,
) {
    guard(|| ())
}

/// `png_set_filter_heuristics_fixed`: ignores its arguments, as upstream does.
///
/// # Safety
/// No pointer is read.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_filter_heuristics_fixed(
    _png_ptr: *mut PngStruct,
    _heuristic_method: c_int,
    _num_weights: c_int,
    _filter_weights: *const i32,
    _filter_costs: *const i32,
) {
    guard(|| ())
}

// ------------------------------------------------------------------ flush

/// `png_set_flush`: rows between flushes, 0 (or negative) for none.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_flush(png_ptr: *mut PngStruct, nrows: c_int) {
    guard(|| with(png_ptr, |p| p.write.flush_dist = wset::flush_dist(nrows)).unwrap_or_default())
}

/// The output flush callback, or `fflush` of the I/O pointer (`png_flush`).
///
/// # Safety
/// `png_ptr` is a live write struct; nothing droppable is live.
pub(crate) unsafe fn flush_output(png_ptr: *mut PngStruct) {
    let (hook, io) =
        with(png_ptr, |p| (p.flush_fn, p.io_ptr)).unwrap_or((Hook::Unset, std::ptr::null_mut()));
    match hook {
        // SAFETY: the application's callback, called as the C API defines.
        Hook::User(f) => unsafe { f.call(png_ptr) },
        // Upstream's `png_default_flush` calls `fflush(io_ptr)` with no check, so a NULL `io_ptr` flushes every output stream (pngwio.c).
        Hook::Default => {
            // SAFETY: the default hook's I/O pointer is a `FILE *` or NULL, which `fflush` takes.
            unsafe { stdio::pngrs_fflush(io) };
        }
        _ => {}
    }
}

/// `png_write_flush`: compress and write what is waiting, now.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_flush(png_ptr: *mut PngStruct) {
    let Some(done) = with(png_ptr, |p| p.write.row_number >= p.write.num_rows) else {
        return;
    };
    // All the data is out already.
    if done {
        return;
    }
    // SAFETY: a null input of length 0 is how a flush is requested.
    unsafe { wout::compress_idat(png_ptr, std::ptr::null(), 0, Z_SYNC_FLUSH) };
    with(png_ptr, |p| p.write.flush_rows = 0);
    // SAFETY: `png_ptr` is a live write struct; nothing droppable is live.
    unsafe { flush_output(png_ptr) };
}

// ---------------------------------------------- the image and the chunks

/// `png_write_image`: every row of every pass.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct; `image` is NULL or an array of
/// a row pointer for each row of the image.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_image(png_ptr: *mut PngStruct, image: *mut *mut u8) {
    if with(png_ptr, |_| ()).is_none() || image.is_null() {
        return;
    }
    // SAFETY: `png_ptr` is live.
    let passes = unsafe { png_set_interlace_handling(png_ptr) };
    let height = with(png_ptr, |p| p.write.image.map_or(0, |i| i.height)).unwrap_or(0);
    for _ in 0..passes {
        for y in 0..height as usize {
            let row = guard(|| {
                let slot = image.wrapping_add(y);
                // SAFETY: the application's array holds a pointer per row.
                unsafe { slot.read() }
            });
            // SAFETY: the rows are the application's, as the C API requires.
            unsafe { png_write_row(png_ptr, row) };
        }
    }
}

/// `png_write_sig`: the signature bytes not yet written.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_sig(png_ptr: *mut PngStruct) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_sig(png_ptr) };
}

/// `png_write_chunk_start`: the length and the four-byte name.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct; `chunk_string` is four bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_chunk_start(
    png_ptr: *mut PngStruct,
    chunk_string: *const u8,
    length: u32,
) {
    let name = guard(|| {
        if chunk_string.is_null() {
            return None;
        }
        // SAFETY: four readable bytes, per the caller.
        Some(u32::from_be_bytes(unsafe {
            chunk_string.cast::<[u8; 4]>().read_unaligned()
        }))
    });
    let (Some(name), Some(())) = (name, with(png_ptr, |_| ())) else {
        return;
    };
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_chunk_header(png_ptr, name, length) };
}

/// `png_write_chunk_data`: some of the data of the chunk started.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct; `data` is NULL or readable for
/// `length` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_chunk_data(
    png_ptr: *mut PngStruct,
    data: *const u8,
    length: usize,
) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    // SAFETY: `png_ptr` is live; `data` is as the caller promised.
    unsafe { wout::write_chunk_data(png_ptr, data, length) };
}

/// `png_write_chunk_end`: the CRC of the chunk started.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_chunk_end(png_ptr: *mut PngStruct) {
    if with(png_ptr, |_| ()).is_none() {
        return;
    }
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_chunk_end(png_ptr) };
}
