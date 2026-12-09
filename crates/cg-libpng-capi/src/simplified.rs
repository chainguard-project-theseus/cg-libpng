//! The simplified API (`png_image_*`): the structure, the catch of the
//! errors of its internal png_struct, and reading the header. Upstream:
//! pngread.c, pngwrite.c, png.c and pngerror.c.
//!
//! Upstream's internal png_struct has `png_safe_error` as its error function,
//! which `longjmp`s to the `setjmp` in `png_safe_execute`. So does this one:
//! Rust cannot call `setjmp`, so `csrc/safe_execute.c` does it, and an
//! internal struct is flagged (`PngStruct::unwind_errors`) so that `fail`
//! records the message as `png_safe_error` does and jumps there. The frames
//! jumped over hold nothing with a destructor (the row buffer is a
//! `LocalRow`; design 5.3). A C++ exception from the application's stdio
//! stream stops at `csrc/call_out.c` (design 5.2, ABI-018).

use std::ffi::{CStr, c_char, c_int, c_void};

use cg_libpng_core::simplified::file_format;
// png_image_read_header's colour-map entry count and colour space flag
// (verified, HD1).
use cg_libpng_core::simplified::{header_colormap_entries, header_not_srgb};

use crate::call_out::stdio;
use crate::guard::guard;
use crate::lifecycle::{
    png_create_info_struct, png_create_read_struct, png_destroy_read_struct,
    png_destroy_write_struct,
};
use crate::state::{Hook, PngInfo, PngStruct};

/// `PNG_IMAGE_VERSION`.
pub(crate) const IMAGE_VERSION: u32 = 1;
/// `PNG_IMAGE_WARNING` and `PNG_IMAGE_ERROR`.
pub(crate) const IMAGE_WARNING: u32 = 1;
pub(crate) const IMAGE_ERROR: u32 = 2;

/// `PNG_FORMAT_FLAG_*`.
pub(crate) use cg_libpng_core::simplified::{
    FORMAT_ALPHA, FORMAT_COLOR, FORMAT_COLORMAP, FORMAT_LINEAR,
};
/// `PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB`.
pub(crate) const FLAG_COLORSPACE_NOT_SRGB: u32 = 0x01;

/// `png_image`.
#[repr(C)]
pub struct Image {
    pub(crate) opaque: *mut Control,
    pub(crate) version: u32,
    pub(crate) width: u32,
    pub(crate) height: u32,
    pub(crate) format: u32,
    pub(crate) flags: u32,
    pub(crate) colormap_entries: u32,
    pub(crate) warning_or_error: u32,
    pub(crate) message: [u8; 64],
    /// The padding after `message`: always 0.
    pub(crate) pad_end: u32,
}

// The layout of `png_image` on the 64-bit targets cg-libpng supports (docs/design.md, support scope): no byte of it is left to the compiler's padding.
const _: () = assert!(
    std::mem::size_of::<Image>() == 104,
    "the png_image padding is the 64-bit layout"
);

/// `png_control`: what an image owns.
pub(crate) struct Control {
    pub(crate) png_ptr: *mut PngStruct,
    pub(crate) info_ptr: *mut PngInfo,
    /// `error_buf`: the jump buffer of the running `safe_execute`, NULL when
    /// no error is being caught.
    pub(crate) error_buf: *mut c_void,
    /// The memory to read from, for `png_image_begin_read_from_memory`.
    pub(crate) memory: *const u8,
    pub(crate) size: usize,
    pub(crate) for_write: bool,
    pub(crate) owned_file: bool,
}

/// A row buffer of the simplified API: a block from `calloc` with no
/// destructor, freed by its owner with `free`. The frames that hold it may be
/// jumped over (an error longjmps to `safe_execute`'s `setjmp`, and an
/// application may longjmp out of a stdio function), which skips destructors;
/// a skipped one here only leaks, as libpng's `local_row` does.
pub(crate) struct LocalRow {
    ptr: *mut u8,
    len: usize,
}

unsafe extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}

impl LocalRow {
    pub(crate) const NONE: LocalRow = LocalRow {
        ptr: std::ptr::null_mut(),
        len: 0,
    };

    /// Replace the block with a zeroed one of `n` bytes. False when the
    /// allocator refuses; the caller raises "Out of memory", as `png_malloc`.
    pub(crate) fn reset(&mut self, n: usize) -> bool {
        self.release();
        // SAFETY: `calloc` has no preconditions.
        let ptr = unsafe { calloc(n.max(1), 1) }.cast::<u8>();
        if ptr.is_null() {
            return false;
        }
        self.ptr = ptr;
        self.len = n;
        true
    }

    /// Free the block, if any.
    pub(crate) fn release(&mut self) {
        let ptr = std::mem::replace(&mut self.ptr, std::ptr::null_mut());
        self.len = 0;
        // SAFETY: `ptr` is NULL or the block `reset` made, freed once.
        unsafe { free(ptr.cast()) };
    }
}

impl std::ops::Deref for LocalRow {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        if self.ptr.is_null() {
            return &[];
        }
        // SAFETY: `ptr` is the live block of `len` bytes `reset` made.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl std::ops::DerefMut for LocalRow {
    fn deref_mut(&mut self) -> &mut [u8] {
        if self.ptr.is_null() {
            return &mut [];
        }
        // SAFETY: as above, and `&mut self` is the only way to the bytes.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

/// The image behind a pointer from the application.
///
/// # Safety
/// `image` is NULL or a live `png_image` that nothing else borrows for `'a`.
unsafe fn image_ref<'a>(image: *mut Image) -> Option<&'a mut Image> {
    // SAFETY: the caller's contract.
    unsafe { image.as_mut() }
}

/// The control block of the image at a pointer.
///
/// # Safety
/// `image` is NULL or a live `png_image` whose `opaque` is NULL or the live
/// block, which nothing else borrows for `'a`.
pub(crate) unsafe fn control_at<'a>(image: *mut Image) -> Option<&'a mut Control> {
    // SAFETY: the caller's contract.
    let i = unsafe { image.as_mut() }?;
    // SAFETY: as above.
    unsafe { i.opaque.as_mut() }
}

/// The control block of an image, NULL-safe.
///
/// # Safety
/// `image.opaque` is NULL or the live block this API made, which nothing
/// else borrows for `'a`.
unsafe fn control_of<'a>(image: &Image) -> Option<&'a mut Control> {
    // SAFETY: the caller's contract.
    unsafe { image.opaque.as_mut() }
}

/// The internal struct of a control block.
///
/// # Safety
/// `control.png_ptr` is NULL or the live struct, which nothing else borrows
/// for `'a`.
unsafe fn struct_of<'a>(control: &Control) -> Option<&'a mut PngStruct> {
    // SAFETY: the caller's contract.
    unsafe { control.png_ptr.as_mut() }
}

/// The image an internal struct reports to (its error pointer).
///
/// # Safety
/// `png_ptr` is NULL or a live internal struct whose error pointer is its
/// image, which nothing else borrows for `'a`.
unsafe fn image_of<'a>(png_ptr: *const PngStruct) -> Option<&'a mut Image> {
    // SAFETY: the caller's contract.
    let p = unsafe { png_ptr.as_ref() }?;
    // SAFETY: as above.
    unsafe { p.error_ptr.cast::<Image>().as_mut() }
}

/// Run `f` on the control block and the internal struct of an image that
/// has both.
pub(crate) fn with_struct(image: *mut Image, f: impl FnOnce(&mut Control, &mut PngStruct)) {
    guard(|| {
        // SAFETY: the callers pass a live image that has its control block.
        let Some(c) = (unsafe { control_at(image) }) else {
            return;
        };
        // SAFETY: the control block's struct is live.
        if let Some(p) = unsafe { c.png_ptr.as_mut() } {
            f(c, p);
        }
    });
}

/// `png_safecat` at the start of the message: truncated, NUL-terminated.
fn set_message(image: &mut Image, text: &[u8]) {
    let n = text.len().min(image.message.len() - 1);
    image.message[..n].copy_from_slice(&text[..n]);
    image.message[n] = 0;
}

/// `png_safe_error`: record the error in the image and, when an error is
/// being caught, jump to the running `safe_execute`'s `setjmp`. Called by
/// `fail` for an internal struct; it does not return.
pub(crate) fn raise_safe(png_ptr: *const PngStruct, message: &CStr) -> ! {
    // SAFETY: `png_ptr` is live; the image is the error pointer the
    // simplified API gave it and outlives the struct.
    let image = unsafe { image_of(png_ptr) };
    if let Some(image) = image {
        set_message(image, message.to_bytes());
        image.warning_or_error |= IMAGE_ERROR;
        // SAFETY: `opaque` is NULL or the live control block.
        // SAFETY: as above.
        let buf = unsafe { control_of(image) }.map_or(std::ptr::null_mut(), |c| c.error_buf);
        if !buf.is_null() {
            // SAFETY: `buf` is the jump buffer of the `safe_execute` running
            // now, in a frame above this one.
            unsafe { pngrs_safe_longjmp(buf) };
        }
    }
    // An internal programming error.
    std::process::abort()
}

/// `png_safe_warning`: the first warning is kept, unless an error came first.
///
/// # Safety
/// `png_ptr` is NULL or the simplified API's internal struct, whose error
/// pointer is its live `png_image`; `message` is NULL or NUL-terminated.
pub(crate) unsafe extern "C-unwind" fn safe_warning(
    png_ptr: *mut PngStruct,
    message: *const c_char,
) {
    guard(|| {
        // SAFETY: `png_ptr` is live; the error pointer is the image.
        let image = unsafe { image_of(png_ptr) };
        if let Some(image) = image
            && image.warning_or_error == 0
            && !message.is_null()
        {
            // SAFETY: the message is NUL-terminated, as the C API requires.
            set_message(image, unsafe { CStr::from_ptr(message) }.to_bytes());
            image.warning_or_error |= IMAGE_WARNING;
        }
    });
}

/// `png_safe_error` as the struct's error function. `fail` takes the
/// internal struct's errors first, and `fail` is the only caller of
/// `png_error` in this crate (`ci/lint-guard.sh` checks that); if something
/// did call it, it records the message and jumps, as `fail` does.
///
/// # Safety
/// `png_ptr` is the simplified API's internal struct, whose error pointer is
/// its live `png_image`, with a `safe_execute` running for it; `message` is
/// NULL or NUL-terminated. The caller's frames hold nothing that needs a
/// drop: this jumps.
pub(crate) unsafe extern "C-unwind" fn safe_error(png_ptr: *mut PngStruct, message: *const c_char) {
    let text = if message.is_null() {
        c"undefined"
    } else {
        // SAFETY: NUL-terminated, as the C API requires.
        unsafe { CStr::from_ptr(message) }
    };
    raise_safe(png_ptr, text)
}

/// `png_image_error`: log an error, free the image, return 0.
pub(crate) fn image_error(image: *mut Image, message: &str) -> c_int {
    image_error_bytes(image, message.as_bytes())
}

/// `png_image_error` with a message of raw bytes.
pub(crate) fn image_error_bytes(image: *mut Image, message: &[u8]) -> c_int {
    guard(|| {
        // SAFETY: the caller passes a live image.
        if let Some(i) = unsafe { image_ref(image) } {
            set_message(i, message);
            i.warning_or_error |= IMAGE_ERROR;
        }
    });
    // SAFETY: as above.
    unsafe { png_image_free(image) };
    0
}

/// `png_image_error` with "`name`: `what`", built on the stack as
/// upstream's `png_safecat` into the image's message (no allocation, so
/// nothing can abort).
pub(crate) fn image_error_named(image: *mut Image, name: &str, what: &str) -> c_int {
    let mut text = [0u8; 128];
    let mut n = 0;
    for part in [name.as_bytes(), b": ", what.as_bytes()] {
        let take = part.len().min(text.len() - n);
        text[n..n + take].copy_from_slice(&part[..take]);
        n += take;
    }
    image_error_bytes(image, &text[..n])
}

/// `png_image_error` with `strerror(errno)`, as upstream copies it.
pub(crate) fn image_error_errno(image: *mut Image, errno: c_int) -> c_int {
    // SAFETY: strerror returns a NUL-terminated string, read before the next
    // call.
    let raw = unsafe { strerror(errno) };
    if raw.is_null() {
        return image_error_bytes(image, b"");
    }
    // SAFETY: as above.
    image_error_bytes(image, unsafe { CStr::from_ptr(raw) }.to_bytes())
}

/// The image's control block, in a block from the C library, as upstream
/// takes it with `png_malloc_warn` from the internal struct (which has no
/// hooks): on a refusal the struct warns "Out of memory" and NULL comes
/// back, where a Rust allocation would abort.
pub(crate) fn new_control(png_ptr: *mut PngStruct, control: Control) -> *mut Control {
    // SAFETY: `calloc` has no preconditions.
    let block = unsafe { calloc(1, size_of::<Control>()) }.cast::<Control>();
    if block.is_null() {
        crate::error::raise_warning(png_ptr, c"Out of memory");
        return block;
    }
    // SAFETY: `block` is valid and aligned for a `Control` (the C library
    // aligns for any object).
    guard(|| unsafe { block.write(control) });
    block
}

unsafe extern "C" {
    fn strerror(errnum: c_int) -> *const c_char;
}

unsafe extern "C" {
    /// `csrc/safe_execute.c`: run `job(arg)` with `*error_buf` pointing at a
    /// jump buffer; 1 for success, 0 for a failure or a caught error.
    pub(crate) fn pngrs_safe_execute(
        error_buf: *mut *mut c_void,
        job: unsafe extern "C" fn(*mut c_void) -> c_int,
        arg: *mut c_void,
    ) -> c_int;
    /// Jump to the buffer `pngrs_safe_execute` set.
    fn pngrs_safe_longjmp(error_buf: *mut c_void) -> !;
}

/// The job `pngrs_safe_execute` runs: the closure behind `arg`, run once.
///
/// # Safety
/// `arg` points at a live `Option<F>`.
unsafe extern "C" fn safe_job<F: FnOnce() -> bool>(arg: *mut c_void) -> c_int {
    // SAFETY: the caller's contract.
    let f = unsafe { (*arg.cast::<Option<F>>()).take() };
    c_int::from(f.is_some_and(|f| f()))
}

/// `png_safe_execute`: run `f`; an error in it jumps back here. The image is
/// freed on failure unless an outer `safe_execute` is running.
///
/// `f` must hold nothing with a destructor: a jump skips it.
pub(crate) fn safe_execute<F: FnOnce() -> bool>(image: *mut Image, f: F) -> c_int {
    const {
        assert!(
            !std::mem::needs_drop::<F>(),
            "a jump would skip its destructor"
        )
    };
    // SAFETY: the caller passes a live image with its control block.
    let control: *mut Control =
        guard(|| unsafe { image_ref(image) }.map_or(std::ptr::null_mut(), |i| i.opaque));
    if control.is_null() {
        return 0;
    }
    // SAFETY: `control` is the live block; one field is read.
    let outer = !unsafe { (*control).error_buf }.is_null();
    let mut job = Some(f);
    // SAFETY: `control` is live; only the field's address is formed.
    let slot = unsafe { &raw mut (*control).error_buf };
    // SAFETY: `slot` is the live field, and `job` lives until the call
    // returns.
    let ok = unsafe { pngrs_safe_execute(slot, safe_job::<F>, (&raw mut job).cast()) };
    if ok != 0 {
        return 1;
    }
    if !outer {
        // SAFETY: the caller's contract.
        unsafe { png_image_free(image) };
    }
    0
}

/// `png_image_free_function`.
fn free_function(image: &mut Image) {
    let control = image.opaque;
    // SAFETY: `opaque` is the block `read_init` or `write_init` made.
    let Some(cp) = (unsafe { control_of(image) }) else {
        return;
    };
    if cp.png_ptr.is_null() {
        return;
    }
    if cp.owned_file {
        // SAFETY: the struct is live.
        let fp = unsafe { struct_of(cp) }.map_or(std::ptr::null_mut(), |p| p.io_ptr);
        cp.owned_file = false;
        if !fp.is_null() {
            // SAFETY: the struct is live.
            if let Some(p) = unsafe { struct_of(cp) } {
                p.io_ptr = std::ptr::null_mut();
            }
            // Errors are ignored here.
            // SAFETY: `fp` is open and owned.
            let _ = unsafe { stdio::pngrs_fclose(fp) };
        }
    }
    // SAFETY: the block was made by `new_control` and is read once.
    let mut c = unsafe { control.read() };
    // SAFETY: as above; `Control` needs no drop, and is freed once.
    unsafe { free(control.cast()) };
    image.opaque = std::ptr::null_mut();
    if c.for_write {
        // SAFETY: the pointers are the live structs the control owns.
        unsafe { png_destroy_write_struct(&raw mut c.png_ptr, &raw mut c.info_ptr) };
    } else {
        // SAFETY: as above.
        unsafe {
            png_destroy_read_struct(
                &raw mut c.png_ptr,
                &raw mut c.info_ptr,
                std::ptr::null_mut(),
            )
        };
    }
}

/// `png_image_free`: free what the image owns, at any time after it is set
/// up, and set `opaque` to NULL.
///
/// # Safety
/// `image` is NULL or a live `png_image` whose `opaque` is NULL or made by
/// this API.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_free(image: *mut Image) {
    // SAFETY: the caller's contract.
    let Some(i) = guard(|| unsafe { image_ref(image) }) else {
        return;
    };
    // Not while an error is being caught: the catch frees it after the return.
    // SAFETY: `opaque` is NULL or the live block.
    if unsafe { control_of(i) }.is_some_and(|c| c.error_buf.is_null()) {
        free_function(i);
        i.opaque = std::ptr::null_mut();
    }
}

/// `png_image_read_init`: the internal structs and the control block.
fn read_init(image: *mut Image) -> bool {
    // SAFETY: the caller passes a live image.
    let opaque_null = guard(|| unsafe { image_ref(image) }.is_some_and(|i| i.opaque.is_null()));
    if !opaque_null {
        image_error(image, "png_image_read: opaque pointer not NULL");
        return false;
    }
    // SAFETY: `VER` is NUL-terminated; the image outlives the struct.
    let png_ptr = unsafe {
        png_create_read_struct(
            crate::version::VER.as_ptr(),
            image.cast(),
            Some(safe_error),
            Some(safe_warning),
        )
    };
    guard(|| {
        // SAFETY: the image is live; the rest is zeroed as upstream does.
        if let Some(i) = unsafe { image_ref(image) } {
            *i = Image {
                opaque: std::ptr::null_mut(),
                version: IMAGE_VERSION,
                width: 0,
                height: 0,
                format: 0,
                flags: 0,
                colormap_entries: 0,
                warning_or_error: 0,
                message: [0; 64],
                pad_end: 0,
            };
        }
    });
    if !png_ptr.is_null() {
        // SAFETY: `png_ptr` is the struct just made.
        let mut info_ptr = unsafe { png_create_info_struct(png_ptr) };
        if !info_ptr.is_null() {
            let control = new_control(
                png_ptr,
                Control {
                    png_ptr,
                    info_ptr,
                    error_buf: std::ptr::null_mut(),
                    memory: std::ptr::null(),
                    size: 0,
                    for_write: false,
                    owned_file: false,
                },
            );
            if control.is_null() {
                let mut png_ptr = png_ptr;
                // SAFETY: the struct and info are the ones made above.
                unsafe {
                    png_destroy_read_struct(
                        &raw mut png_ptr,
                        &raw mut info_ptr,
                        std::ptr::null_mut(),
                    )
                };
                image_error(image, "png_image_read: out of memory");
                return false;
            }
            guard(|| {
                // SAFETY: both are live and distinct.
                if let Some(p) = unsafe { png_ptr.as_mut() } {
                    p.unwind_errors = true;
                }
                // SAFETY: as above.
                if let Some(i) = unsafe { image_ref(image) } {
                    i.opaque = control;
                }
            });
            return true;
        }
        let mut png_ptr = png_ptr;
        // SAFETY: the struct and info are the ones made above.
        unsafe {
            png_destroy_read_struct(&raw mut png_ptr, &raw mut info_ptr, std::ptr::null_mut())
        };
    }
    image_error(image, "png_image_read: out of memory");
    false
}

/// `png_image_read_header`: read the info and fill in the image.
fn read_header(image: *mut Image) -> bool {
    // SAFETY: the caller passes a live image with its control block.
    let (png_ptr, info_ptr) = guard(|| {
        // SAFETY: as above.
        let control = unsafe { control_at(image) };
        control.map_or((std::ptr::null_mut(), std::ptr::null_mut()), |c| {
            (c.png_ptr, c.info_ptr)
        })
    });
    // SAFETY: the struct is live.
    unsafe { crate::error::png_set_benign_errors(png_ptr, 1) };
    // SAFETY: both are live; the struct is a read struct.
    unsafe { crate::handlers::read_info(png_ptr, info_ptr) };
    guard(|| {
        // SAFETY: `png_ptr` is live and distinct from `image`.
        let p = unsafe { png_ptr.as_ref() };
        // SAFETY: `image` is live and distinct from `png_ptr`.
        let i = unsafe { image_ref(image) };
        let (Some(p), Some(i)) = (p, i) else {
            return;
        };
        let Some(ihdr) = p.read.image else {
            return;
        };
        i.width = ihdr.width;
        i.height = ihdr.height;
        let format = file_format(ihdr.color_type, ihdr.bit_depth, p.working.num_trans);
        i.format = format;
        // Unset primaries read as zeros, as upstream's do.
        let xy = p.read.chromaticities.unwrap_or_default();
        // Verified (HD1): a colour format whose file is not sRGB.
        if header_not_srgb(format, p.read.seen, &xy) {
            i.flags |= FLAG_COLORSPACE_NOT_SRGB;
        }
        // The most entries a colour-map can need, whatever format is asked:
        // verified (HD1).
        i.colormap_entries =
            header_colormap_entries(ihdr.color_type, ihdr.bit_depth, p.working.num_palette);
    });
    true
}

/// The first part of every `png_image_begin_read_*`: the version check, the
/// argument check, `read_init`, then `setup` (which says how to read) and the
/// header.
fn begin_read(image: *mut Image, name: &str, valid: bool, setup: impl FnOnce(*mut Image)) -> c_int {
    // SAFETY: the caller passes NULL or a live image.
    let Some(version) = guard(|| unsafe { image.as_ref() }.map(|i| i.version)) else {
        return 0;
    };
    if version != IMAGE_VERSION {
        return image_error_named(image, name, "incorrect PNG_IMAGE_VERSION");
    }
    if !valid {
        return image_error_named(image, name, "invalid argument");
    }
    if !read_init(image) {
        return 0;
    }
    setup(image);
    safe_execute(image, || read_header(image))
}

/// `png_image_begin_read_from_stdio`.
///
/// # Safety
/// `image` is NULL or a live `png_image`; `file` is NULL or an open `FILE *`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_begin_read_from_stdio(
    image: *mut Image,
    file: *mut c_void,
) -> c_int {
    let image = guard(|| image);
    begin_read(
        image,
        "png_image_begin_read_from_stdio",
        !file.is_null(),
        |image| {
            // The struct's `io_ptr` is all `png_init_io` sets.
            with_struct(image, |_, p| p.io_ptr = file);
        },
    )
}

/// `png_image_begin_read_from_file`.
///
/// # Safety
/// `image` is NULL or a live `png_image`; `file_name` is NULL or NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_begin_read_from_file(
    image: *mut Image,
    file_name: *const c_char,
) -> c_int {
    let image = guard(|| image);
    let version_ok = guard(|| {
        // SAFETY: the caller passes NULL or a live image.
        unsafe { image.as_ref() }.is_some_and(|i| i.version == IMAGE_VERSION)
    });
    // The file is opened after the checks and before the structs are made.
    let mut fp: *mut c_void = std::ptr::null_mut();
    if version_ok && !file_name.is_null() {
        // SAFETY: `file_name` is NUL-terminated, as the C API requires.
        fp = unsafe { stdio::pngrs_fopen(file_name, c"rb".as_ptr()) };
        if fp.is_null() {
            let errno = std::io::Error::last_os_error().raw_os_error().unwrap_or(0);
            return image_error_errno(image, errno);
        }
    }
    let adopted = std::cell::Cell::new(false);
    let result = begin_read(
        image,
        "png_image_begin_read_from_file",
        !file_name.is_null(),
        |image| {
            adopted.set(true);
            with_struct(image, |c, p| {
                p.io_ptr = fp;
                c.owned_file = true;
            });
        },
    );
    if !fp.is_null() && !adopted.get() {
        // The structs were never made: just the opened file to close.
        // SAFETY: `fp` is open and owned here.
        let _ = unsafe { stdio::pngrs_fclose(fp) };
    }
    result
}

/// `png_image_memory_read`: the read function of an image read from memory.
///
/// # Safety
/// `png_ptr` is NULL or a live struct whose io pointer is the live
/// `png_image` being read from memory; `out` is valid for `need` bytes of
/// writes.
pub(crate) unsafe fn memory_read(png_ptr: *mut PngStruct, out: *mut u8, need: usize) {
    // SAFETY: `png_ptr` is live; its io pointer is the image.
    let image =
        unsafe { png_ptr.as_ref() }.map_or(std::ptr::null_mut(), |p| p.io_ptr.cast::<Image>());
    // SAFETY: the image is live while its struct reads.
    let Some(cp) = (unsafe { control_at(image) }) else {
        crate::error::fail(png_ptr, c"invalid memory read");
    };
    if !cp.memory.is_null() && cp.size >= need {
        // SAFETY: `memory` holds `size >= need` bytes and `out` has room.
        unsafe { std::ptr::copy_nonoverlapping(cp.memory, out, need) };
        // SAFETY: `need <= size`.
        cp.memory = unsafe { cp.memory.add(need) };
        cp.size -= need;
        return;
    }
    crate::error::fail(png_ptr, c"read beyond end of data");
}

/// `png_image_begin_read_from_memory`.
///
/// # Safety
/// `image` is NULL or a live `png_image`; `memory` is NULL or valid for
/// `size` bytes of reads, until the image is freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_image_begin_read_from_memory(
    image: *mut Image,
    memory: *const c_void,
    size: usize,
) -> c_int {
    let image = guard(|| image);
    begin_read(
        image,
        "png_image_begin_read_from_memory",
        !memory.is_null() && size > 0,
        |image| {
            with_struct(image, |c, p| {
                c.memory = memory.cast();
                c.size = size;
                p.io_ptr = image.cast();
                p.read_fn = Hook::Memory;
            });
        },
    )
}
