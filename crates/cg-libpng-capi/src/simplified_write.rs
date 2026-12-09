//! The simplified API's writers: `png_image_write_to_file`, `_stdio` and
//! `_memory`. Upstream: pngwrite.c. The errors of the internal struct jump to
//! the `setjmp` of `csrc/safe_execute.c`, run by `simplified.rs` (design 5.3).

use std::ffi::{c_char, c_int, c_void};

use cg_libpng_core::info::Color;
// Each pixel's unpremultiply, 16 and 8 bit (verified, UP1).
use cg_libpng_core::simplified::{unpremultiply_pixel8, unpremultiply_pixel16};
// Each pixel's alpha and colour offsets (verified, WX1).
use cg_libpng_core::simplified::alpha_pixels;
// png_image_write_main's size checks and header choice (verified, WM1).
use cg_libpng_core::simplified::{RowWalk, WriteRefusal, write_geometry, write_header};
// The memory sink's step and result, and the local row's size (verified, MS1).
use cg_libpng_core::simplified::{SinkStep, local_row_len, sink_overrun, sink_step};
// The palette entries' layout (verified, ES1) and values (verified, WP1).
use cg_libpng_core::simplified::{entry_slots, plte_entry8, plte_entry16, plte_gray16};
// Each input row's offset from the buffer (verified, RW1).
use cg_libpng_core::simplified::{RowOffsets, row_offsets};
use cg_libpng_core::srgb;

use crate::call_out::stdio;
use crate::error::fail;
use crate::guard::guard;
use crate::simplified::{
    Control, FLAG_COLORSPACE_NOT_SRGB, FORMAT_ALPHA, FORMAT_LINEAR, IMAGE_VERSION, Image,
    image_error, png_image_free, safe_execute,
};
use crate::state::{PngInfo, PngStruct};

/// `PNG_IMAGE_FLAG_FAST`.
const FLAG_FAST: u32 = 0x02;
const GAMMA_LINEAR: i32 = 100_000;
const GAMMA_SRGB_INVERSE: i32 = 45_455;

unsafe extern "C" {
    fn ferror(stream: *mut c_void) -> c_int;
}

/// `png_image_write_control`.
struct Display {
    image: *mut Image,
    buffer: *const u8,
    row_stride: i32,
    colormap: *const u8,
    convert_to_8bit: bool,
    local_row: crate::simplified::LocalRow,
    /// Each input row's byte offset from `buffer` (verified, RW1).
    rows: RowOffsets,
}

/// What `png_image_write_to_memory` writes into. The png_struct's io pointer
/// is this, not the `Display`: `write_main` holds the display for the whole
/// write, and the write function runs inside it.
struct Sink {
    memory: *mut u8,
    memory_bytes: usize,
    output_bytes: usize,
}

fn parts(display: &Display) -> (*mut PngStruct, *mut PngInfo) {
    // SAFETY: the image and its control block are live while it writes.
    let control = unsafe { crate::simplified::control_at(display.image) };
    control.map_or((std::ptr::null_mut(), std::ptr::null_mut()), |c| {
        (c.png_ptr, c.info_ptr)
    })
}

/// `image_memory_write`: the write function of `png_image_write_to_memory`.
///
/// # Safety
/// `png_ptr` is live; its io pointer is the `Sink`; `data` holds `len`
/// bytes.
pub(crate) unsafe fn memory_write(png_ptr: *mut PngStruct, data: *const u8, len: usize) {
    // SAFETY: the caller's contract; one field.
    let io = unsafe { (*png_ptr).io_ptr };
    // SAFETY: the io pointer is the sink the write started with.
    let sink = unsafe { &mut *io.cast::<Sink>() };
    let ob = sink.output_bytes;
    match sink_step(ob, len, sink.memory_bytes, !sink.memory.is_null()) {
        SinkStep::Store(end) => {
            // SAFETY: `memory` is non-null and holds `memory_bytes >= end =
            // ob + len` bytes (MS1).
            unsafe { std::ptr::copy_nonoverlapping(data, sink.memory.wrapping_add(ob), len) };
            sink.output_bytes = end;
        }
        SinkStep::Count(end) => sink.output_bytes = end,
        SinkStep::TooBig => fail(png_ptr, c"png_image_write_to_memory: PNG too big"),
    }
}

/// `png_image_write_init`.
fn write_init(image: *mut Image) -> bool {
    // SAFETY: `VER` is NUL-terminated; the image outlives the struct.
    let png_ptr = unsafe {
        crate::lifecycle::png_create_write_struct(
            crate::version::VER.as_ptr(),
            image.cast(),
            Some(crate::simplified::safe_error),
            Some(crate::simplified::safe_warning),
        )
    };
    if !png_ptr.is_null() {
        // SAFETY: `png_ptr` is the struct just made.
        let info_ptr = unsafe { crate::lifecycle::png_create_info_struct(png_ptr) };
        if !info_ptr.is_null() {
            let control = crate::simplified::new_control(
                png_ptr,
                Control {
                    png_ptr,
                    info_ptr,
                    error_buf: std::ptr::null_mut(),
                    memory: std::ptr::null(),
                    size: 0,
                    for_write: true,
                    owned_file: false,
                },
            );
            if control.is_null() {
                let mut png_ptr = png_ptr;
                let mut info_ptr = info_ptr;
                // SAFETY: the struct and info are the ones made above.
                unsafe {
                    crate::lifecycle::png_destroy_write_struct(&raw mut png_ptr, &raw mut info_ptr)
                };
                image_error(image, "png_image_write_: out of memory");
                return false;
            }
            guard(|| {
                // SAFETY: both are live and distinct.
                if let Some(p) = unsafe { png_ptr.as_mut() } {
                    p.unwind_errors = true;
                }
                // SAFETY: as above.
                if let Some(i) = unsafe { image.as_mut() } {
                    i.opaque = control;
                }
            });
            return true;
        }
        let mut png_ptr = png_ptr;
        // SAFETY: the struct is the one made above.
        unsafe {
            crate::lifecycle::png_destroy_write_struct(&raw mut png_ptr, std::ptr::null_mut())
        };
    }
    image_error(image, "png_image_write_: out of memory");
    false
}

fn get16(base: *const u8, index: usize) -> u16 {
    let at = base.wrapping_add(index * 2);
    // SAFETY: the application's buffer holds the pixel (the alpha walks take
    // `index` from `AlphaPixels::at`, inside the row's `width * (channels +
    // 1)` components, WX1); it may be unaligned.
    unsafe { at.cast::<u16>().read_unaligned() }
}

/// The input row `y` as a pointer: `buffer` plus the row's offset, which
/// is at most the last row's (verified, RW1). Every caller's `y` is below
/// the height, so the offset is always `Some`.
fn input_row(display: &Display, y: usize) -> *const u8 {
    display.buffer.wrapping_add(display.rows.at(y).unwrap_or(0))
}

/// `png_write_image_16bit`.
fn write_image_16bit(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    format: u32,
    width: u32,
    height: u32,
) {
    if format & FORMAT_ALPHA == 0 {
        fail(png_ptr, c"png_write_image: internal call error");
    }
    // Each pixel's alpha and colour offsets in the row (verified, WX1: they
    // end within the row's `width * (channels + 1)` components).
    let pixels = alpha_pixels(format, width);
    let channels = pixels.channels();
    // The row is built in the local row, not in a Vec: the write below may
    // raise, which jumps over this frame and skips destructors.
    // The row's size, `width * (channels + 1) * 2` without overflow (MS1).
    match local_row_len(width, channels, true, true) {
        Some(n) if display.local_row.reset(n) => {}
        _ => fail(png_ptr, c"Out of memory"),
    }
    let put = |out: &mut [u8], i: usize, v: u16| {
        if let Some(s) = out.get_mut(2 * i..2 * i + 2) {
            s.copy_from_slice(&v.to_ne_bytes());
        }
    };
    for y in 0..height as usize {
        let row = input_row(display, y);
        let out = &mut *display.local_row;
        let color = channels == 3;
        for x in 0..width as usize {
            let Some((a, c)) = pixels.at(x) else { break };
            let alpha = get16(row, a);
            put(out, a, alpha);
            let input = if color {
                (get16(row, c), get16(row, c + 1), get16(row, c + 2))
            } else {
                (get16(row, c), 0, 0)
            };
            // The reciprocal and the unpremultiply: verified (UP1).
            let (c0, c1, c2) = unpremultiply_pixel16(alpha, input, color);
            put(out, c, c0);
            if color {
                put(out, c + 1, c1);
                put(out, c + 2, c2);
            }
        }
        // SAFETY: the local row holds a row of the PNG's format.
        unsafe { crate::write::png_write_row(png_ptr, display.local_row.as_ptr()) };
    }
}

/// `png_write_image_8bit`.
fn write_image_8bit(
    display: &mut Display,
    png_ptr: *mut PngStruct,
    format: u32,
    width: u32,
    height: u32,
) {
    // Each pixel's alpha and colour offsets in the row, when it has an alpha
    // (verified, WX1: they end within the row's `width * (channels + 1)`
    // components).
    let pixels = alpha_pixels(format, width);
    let channels = pixels.channels();
    // The row is built in the local row, not in a Vec: the write below may
    // raise, which jumps over this frame and skips destructors.
    let with_alpha = format & FORMAT_ALPHA != 0;
    // The row's size, `width * (channels + alpha)` without overflow (MS1).
    match local_row_len(width, channels, with_alpha, false) {
        Some(n) if display.local_row.reset(n) => {}
        _ => fail(png_ptr, c"Out of memory"),
    }
    for y in 0..height as usize {
        let row = input_row(display, y);
        let out = &mut *display.local_row;
        if with_alpha {
            let color = channels == 3;
            for x in 0..width as usize {
                let Some((a, c)) = pixels.at(x) else { break };
                let alpha = get16(row, a);
                let input = if color {
                    (get16(row, c), get16(row, c + 1), get16(row, c + 2))
                } else {
                    (get16(row, c), 0, 0)
                };
                // The alpha byte, the reciprocal and the unpremultiply:
                // verified (UP1).
                let (alphabyte, c0, c1, c2) = unpremultiply_pixel8(alpha, input, color);
                out[a] = alphabyte;
                out[c] = c0;
                if color {
                    out[c + 1] = c1;
                    out[c + 2] = c2;
                }
            }
        } else {
            for (i, o) in out.iter_mut().enumerate() {
                *o = srgb::from_linear_16(u32::from(get16(row, i)));
            }
        }
        // SAFETY: the local row holds a row of the PNG's format.
        unsafe { crate::write::png_write_row(png_ptr, display.local_row.as_ptr()) };
    }
}

/// `png_image_set_PLTE`.
fn set_plte(display: &Display, png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    // SAFETY: the image is live.
    let (format, entries_given) = unsafe {
        let i = &*display.image;
        (i.format, i.colormap_entries)
    };
    let entries = entries_given.min(256) as usize;
    // The entry's layout (verified, ES1: every offset in use is below the
    // channel count, so each read stays inside its entry).
    let slots = entry_slots(format);
    let channels = slots.channels;
    let has_alpha = channels & 1 == 0;
    let mut palette = [Color::default(); 256];
    let mut trns = [255u8; 256];
    let mut num_trans = 0usize;
    let cmap = display.colormap;
    for i in 0..entries {
        // Each sample's offset, `i * channels + k` and below
        // `256 * channels`: verified (EX1). `i` is below `entries`, at most
        // 256, and every slot read is below `channels` (ES1), so it is
        // always there.
        let at = |k: usize| slots.sample(i, k).unwrap_or(0);
        // Each entry's colour and tRNS byte: verified (WP1).
        let entry = if format & FORMAT_LINEAR != 0 {
            let e = |k: usize| get16(cmap, at(k));
            let alpha = if has_alpha { e(slots.alpha) } else { 0 };
            if channels <= 2 {
                plte_gray16(has_alpha, alpha, e(slots.green))
            } else {
                plte_entry16(
                    has_alpha,
                    alpha,
                    e(slots.red),
                    e(slots.green),
                    e(slots.blue),
                )
            }
        } else {
            let e = |k: usize| {
                let p = cmap.wrapping_add(at(k));
                // SAFETY: the application's colour-map holds the entry.
                unsafe { p.read() }
            };
            let alpha = if has_alpha { e(slots.alpha) } else { 0 };
            plte_entry8(
                has_alpha,
                alpha,
                e(slots.red),
                e(slots.green),
                e(slots.blue),
            )
        };
        palette[i] = entry.color;
        trns[i] = entry.trns;
        if entry.trns < 255 {
            num_trans = i + 1;
        }
    }
    // SAFETY: the pointers are live; the palette holds `entries` colours.
    unsafe {
        crate::chunks::png_set_PLTE(
            png_ptr,
            info_ptr,
            palette.as_ptr(),
            i32::try_from(entries).unwrap_or(0),
        )
    };
    if num_trans > 0 {
        // SAFETY: as above; `trns` holds `num_trans` bytes.
        unsafe {
            crate::chunks::png_set_tRNS(
                png_ptr,
                info_ptr,
                trns.as_ptr(),
                i32::try_from(num_trans).unwrap_or(0),
                std::ptr::null(),
            );
        }
    }
    // SAFETY: the image is live and nothing else borrows it.
    unsafe { (*display.image).colormap_entries = u32::try_from(entries).unwrap_or(0) };
}

/// `png_image_write_main`.
#[allow(clippy::too_many_lines)]
fn write_main(display: &mut Display) -> bool {
    let (png_ptr, info_ptr) = parts(display);
    // SAFETY: the image is live.
    let (format, width, height, flags, entries) = unsafe {
        let i = &*display.image;
        (i.format, i.width, i.height, i.flags, i.colormap_entries)
    };
    // The header and the transforms: verified (WM1).
    let header = write_header(
        format,
        entries,
        display.convert_to_8bit,
        cfg!(target_endian = "little"),
    );
    let colormap = header.colormap;
    let linear = header.linear;
    let write_16bit = header.write_16bit;
    // SAFETY: the struct is live.
    unsafe { crate::error::png_set_benign_errors(png_ptr, 0) };
    // The size checks, upstream's, in its order: verified (WM1). A width
    // of 0 is refused as too large.
    match write_geometry(format, width, height, display.row_stride) {
        Ok(g) => display.row_stride = g.row_stride,
        Err(WriteRefusal::RowStrideTooLarge) => fail(png_ptr, c"image row stride too large"),
        Err(WriteRefusal::RowStrideTooSmall) => fail(png_ptr, c"supplied row stride too small"),
        Err(WriteRefusal::ImageTooLarge) => fail(png_ptr, c"memory image too large"),
    }
    if colormap && (display.colormap.is_null() || entries == 0) {
        fail(png_ptr, c"no color-map for color-mapped image");
    }
    // SAFETY: the pointers are live.
    unsafe {
        crate::header::png_set_IHDR(
            png_ptr,
            info_ptr,
            width,
            height,
            header.bit_depth,
            header.color_type,
            0,
            0,
            0,
        )
    };
    if colormap {
        set_plte(display, png_ptr, info_ptr);
    }
    if write_16bit {
        // SAFETY: the pointers are live.
        unsafe { crate::color::png_set_gAMA_fixed(png_ptr, info_ptr, GAMMA_LINEAR) };
        if flags & FLAG_COLORSPACE_NOT_SRGB == 0 {
            // SAFETY: as above.
            unsafe {
                crate::color::png_set_cHRM_fixed(
                    png_ptr, info_ptr, 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000,
                );
            }
        }
    } else if flags & FLAG_COLORSPACE_NOT_SRGB == 0 {
        // SAFETY: as above; 0 is the perceptual intent.
        unsafe { crate::color::png_set_sRGB(png_ptr, info_ptr, 0) };
    } else {
        // SAFETY: as above.
        unsafe { crate::color::png_set_gAMA_fixed(png_ptr, info_ptr, GAMMA_SRGB_INVERSE) };
    }
    // SAFETY: the pointers are live.
    unsafe { crate::write::png_write_info(png_ptr, info_ptr) };
    if header.swap {
        crate::transforms::set_swap(png_ptr);
    }
    if header.bgr {
        crate::transforms::set_bgr(png_ptr);
    }
    if header.swap_alpha {
        crate::transforms::set_swap_alpha(png_ptr);
    }
    // SAFETY: the image is live.
    let entries_now = unsafe { (*display.image).colormap_entries };
    if colormap && entries_now <= 16 {
        crate::transforms::set_packing(png_ptr);
    }
    if header.unsupported {
        fail(png_ptr, c"png_write_image: unsupported transformation");
    }
    // The row step (doubled when linear) and each row's offset: verified
    // (RW1). A step that overflows an `isize`, or a last row past the
    // address space (32 bit only, ABI-019), is refused.
    match row_offsets(display.row_stride, linear, height) {
        Some(rows) => display.rows = rows,
        None => fail(png_ptr, c"image row stride too large"),
    }
    if flags & FLAG_FAST != 0 {
        // SAFETY: the struct is live.
        unsafe { crate::wconfig::png_set_filter(png_ptr, 0, 0) };
        // SAFETY: as above.
        unsafe { crate::wconfig::png_set_compression_level(png_ptr, 3) };
    }
    // The walk: verified (WM1); the 16 and 8 bit walks only for a direct
    // linear format, whose rows hold 16 bit samples (CVE-2025-64506).
    match header.walk {
        RowWalk::Walk16 => write_image_16bit(display, png_ptr, format_of(display), width, height),
        RowWalk::Walk8 => write_image_8bit(display, png_ptr, format_of(display), width, height),
        RowWalk::Rows => {
            for y in 0..height as usize {
                let row = input_row(display, y);
                // SAFETY: the application's row holds a row of the format.
                unsafe { crate::write::png_write_row(png_ptr, row) };
            }
        }
    }
    // SAFETY: the pointers are live.
    unsafe { crate::write::png_write_end(png_ptr, info_ptr) };
    true
}

/// The image's format as the application set it (`write_main` clears the
/// BGR and alpha-first bits of its own copy).
fn format_of(display: &Display) -> u32 {
    // SAFETY: the image is live.
    unsafe { (*display.image).format }
}

/// The checks every writer begins with; Some(result) ends the call.
fn begin_write(image: *mut Image, name: &str, valid: bool) -> Option<c_int> {
    // SAFETY: the caller passes NULL or a live image.
    let Some(version) = guard(|| unsafe { image.as_ref() }.map(|i| i.version)) else {
        return Some(0);
    };
    if version != IMAGE_VERSION {
        return Some(crate::simplified::image_error_named(
            image,
            name,
            "incorrect PNG_IMAGE_VERSION",
        ));
    }
    if !valid {
        return Some(crate::simplified::image_error_named(
            image,
            name,
            "invalid argument",
        ));
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn new_display(
    image: *mut Image,
    buffer: *const c_void,
    row_stride: i32,
    colormap: *const c_void,
    convert_to_8bit: c_int,
) -> Display {
    Display {
        image,
        buffer: buffer.cast(),
        row_stride,
        colormap: colormap.cast(),
        convert_to_8bit: convert_to_8bit != 0,
        local_row: crate::simplified::LocalRow::NONE,
        rows: RowOffsets::none(),
    }
}

/// `png_image_write_to_memory`.
///
/// # Safety
/// `image` is NULL or a live `png_image`; `memory` is NULL or valid for
/// `*memory_bytes` bytes of writes; `memory_bytes` is NULL or valid;
/// `buffer` and `colormap` are as `png_image_finish_read`'s are.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_write_to_memory(
    image: *mut Image,
    memory: *mut c_void,
    memory_bytes: *mut usize,
    convert_to_8bit: c_int,
    buffer: *const c_void,
    row_stride: i32,
    colormap: *const c_void,
) -> c_int {
    let image = guard(|| image);
    if let Some(r) = begin_write(
        image,
        "png_image_write_to_memory",
        !memory_bytes.is_null() && !buffer.is_null(),
    ) {
        return r;
    }
    if memory.is_null() {
        // SAFETY: `memory_bytes` is non-null and valid.
        unsafe { memory_bytes.write(0) };
    }
    if !write_init(image) {
        return 0;
    }
    let mut display = new_display(image, buffer, row_stride, colormap, convert_to_8bit);
    let mut sink = Sink {
        memory: memory.cast(),
        // SAFETY: `memory_bytes` is non-null and valid.
        memory_bytes: unsafe { memory_bytes.read() },
        output_bytes: 0,
    };
    let sink_ptr: *mut Sink = &raw mut sink;
    let io: *mut Display = &raw mut display;
    let mut result = safe_execute(image, || {
        // The memory-specific setup, then the write, in the protected context.
        crate::simplified::with_struct(image, |_, p| {
            p.io_ptr = sink_ptr.cast();
            p.write_fn = crate::state::Hook::Memory;
            p.flush_fn = crate::state::Hook::Memory;
        });
        // SAFETY: `io` is the live display.
        write_main(unsafe { &mut *io })
    });
    display.local_row.release();
    // SAFETY: the caller's contract.
    unsafe { png_image_free(image) };
    if result != 0 {
        // Running out of buffer returns 0 but still reports the size.
        if sink_overrun(!memory.is_null(), sink.output_bytes, sink.memory_bytes) {
            result = 0;
        }
        // SAFETY: `memory_bytes` is non-null and valid.
        unsafe { memory_bytes.write(sink.output_bytes) };
    }
    result
}

/// `png_image_write_to_stdio`.
///
/// # Safety
/// As `png_image_write_to_memory`, with `file` NULL or an open `FILE *`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_write_to_stdio(
    image: *mut Image,
    file: *mut c_void,
    convert_to_8bit: c_int,
    buffer: *const c_void,
    row_stride: i32,
    colormap: *const c_void,
) -> c_int {
    let image = guard(|| image);
    if let Some(r) = begin_write(
        image,
        "png_image_write_to_stdio",
        !file.is_null() && !buffer.is_null(),
    ) {
        return r;
    }
    if !write_init(image) {
        return 0;
    }
    crate::simplified::with_struct(image, |_, p| p.io_ptr = file);
    let mut display = new_display(image, buffer, row_stride, colormap, convert_to_8bit);
    let result = safe_execute(image, || write_main(&mut display));
    display.local_row.release();
    // SAFETY: the caller's contract.
    unsafe { png_image_free(image) };
    result
}

/// `png_image_write_to_file`.
///
/// # Safety
/// As `png_image_write_to_memory`, with `file_name` NULL or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_write_to_file(
    image: *mut Image,
    file_name: *const c_char,
    convert_to_8bit: c_int,
    buffer: *const c_void,
    row_stride: i32,
    colormap: *const c_void,
) -> c_int {
    let image = guard(|| image);
    if let Some(r) = begin_write(
        image,
        "png_image_write_to_file",
        !file_name.is_null() && !buffer.is_null(),
    ) {
        return r;
    }
    // SAFETY: `file_name` is NUL-terminated, as the C API requires.
    let fp = unsafe { stdio::pngrs_fopen(file_name, c"wb".as_ptr()) };
    if fp.is_null() {
        let errno = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        return crate::simplified::image_error_errno(image, errno);
    }
    // SAFETY: `fp` is an open file and the rest is the caller's.
    let ok = unsafe {
        png_image_write_to_stdio(image, fp, convert_to_8bit, buffer, row_stride, colormap)
    };
    if ok == 0 {
        // Clean up: just the opened file.
        // SAFETY: `fp` is open and owned here.
        let _ = unsafe { stdio::pngrs_fclose(fp) };
        // SAFETY: `file_name` is NUL-terminated.
        let _ = unsafe { stdio::pngrs_remove(file_name) };
        return 0;
    }
    // Make sure the file is flushed correctly.
    // SAFETY: `fp` is open.
    let flushed = unsafe { stdio::pngrs_fflush(fp) } == 0
        // SAFETY: as above.
        && unsafe { ferror(fp) } == 0;
    let error;
    if flushed {
        // SAFETY: `fp` is open and owned here.
        if unsafe { stdio::pngrs_fclose(fp) } == 0 {
            return 1;
        }
        error = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
    } else {
        error = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
        // SAFETY: `fp` is open and owned here.
        let _ = unsafe { stdio::pngrs_fclose(fp) };
    }
    // SAFETY: `file_name` is NUL-terminated.
    let _ = unsafe { stdio::pngrs_remove(file_name) };
    // The image has already been cleaned up; this only sets the error.
    crate::simplified::image_error_errno(image, error)
}
