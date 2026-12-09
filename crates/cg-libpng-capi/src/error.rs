//! The error contract (design.md 5.3): `png_error`, the replaceable
//! handlers, and the `longjmp` the applications rely on.
//!
//! Upstream: pngerror.c, and png_set_benign_errors in pngset.c.

use std::ffi::{CStr, c_char, c_int, c_void};

use cg_libpng_core::report::{
    self, JMP_BUF_WORD, JmpPlan, Message, chunk_message, chunk_name_message,
    fixed_overflow_message, jmp_plan,
};
use cg_libpng_core::stored::Raw;

use crate::call_out::App;
use crate::call_out::stdio;
use crate::guard::guard;
use crate::state::{JMP_BUF_LOCAL, LongjmpFn, MessageFn, PngStruct, mode};

/// Write `<prefix><message>\n` to stderr, as upstream's default handlers do
/// (PNG_CONSOLE_IO_SUPPORTED). A closed stderr is not an error. A NULL
/// message prints as `if_null`: upstream's `png_default_error` substitutes
/// "undefined", while `png_default_warning` passes it to `fprintf("%s")`,
/// which glibc prints as "(null)".
fn console(prefix: &CStr, message: *const c_char, if_null: &'static [u8]) {
    let text: &[u8] = guard(|| {
        if message.is_null() {
            if_null
        } else {
            // SAFETY: the caller passes a NUL-terminated message, as the C API
            // requires.
            unsafe { CStr::from_ptr(message) }.to_bytes()
        }
    });
    // From C: a write to stderr is a cancellation point (design 5.2).
    // SAFETY: `prefix` is NUL-terminated and `text` holds `text.len()` bytes.
    unsafe { stdio::pngrs_console(prefix.as_ptr(), text.as_ptr().cast::<c_char>(), text.len()) };
}

/// Jump to the application's `setjmp`, or abort as upstream does when the
/// application installed none. Callers hold no value that needs dropping.
fn raise_longjmp(png_ptr: *const PngStruct, val: c_int) -> ! {
    if !png_ptr.is_null() {
        // SAFETY: `png_ptr` is a png_struct from png_create_*_struct.
        let jump = unsafe { (*png_ptr).longjmp_fn };
        // SAFETY: as above.
        let buf = unsafe { jmp_buf_of(png_ptr) };
        if let Some(jump) = jump
            && let Some(buf) = buf
        {
            // SAFETY: the application gave `jump` and the buffer it was sized
            // for to png_set_longjmp_fn, and promised a live `setjmp` on it.
            unsafe { jump.call(buf, val) };
        }
    }
    std::process::abort()
}

fn default_error(png_ptr: *const PngStruct, message: *const c_char) -> ! {
    console(c"libpng error: ", message, b"undefined");
    raise_longjmp(png_ptr, 1)
}

/// One field of the struct, read through the pointer, with no reference to
/// the whole struct: a free hook may raise from inside zlib while a stream
/// field is borrowed (design 5.5, R2), and so may a warning or error
/// function called from there. None for a NULL struct.
macro_rules! field {
    ($png_ptr:expr, $name:ident) => {{
        let p: *const PngStruct = $png_ptr;
        if p.is_null() {
            None
        } else {
            // SAFETY: `p` is a live png_struct; one field is read.
            Some(unsafe { (*p).$name })
        }
    }};
}

/// `png_warning`: the application's warning handler, else stderr.
pub(crate) fn raise_warning(png_ptr: *const PngStruct, message: &CStr) {
    raise_warning_ptr(png_ptr, message.as_ptr());
}

/// `raise_warning` for a message that may be NULL, as the C API allows.
pub(crate) fn raise_warning_ptr(png_ptr: *const PngStruct, message: *const c_char) {
    // The handler is read under `guard()`, and called outside it (design 4.3); `console` runs under it too, so the exports that only warn (`png_warning`, `png_get_eXIf`) have their logic guarded.
    if let Some(Some(handler)) = guard(|| field!(png_ptr, warning_fn)) {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { handler.call(png_ptr.cast_mut(), message) };
        return;
    }
    console(c"libpng warning: ", message, b"(null)");
}

/// `png_error`: calls the application's error handler, which must not
/// return, and else (or if it does) the default one, which jumps.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct, and `error_message` is NULL or
/// NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_error(png_ptr: *const PngStruct, error_message: *const c_char) -> ! {
    if let Some(Some(handler)) = field!(png_ptr, error_fn) {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { handler.call(png_ptr.cast_mut(), error_message) };
    }
    default_error(png_ptr, error_message)
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_error_fn(
    png_ptr: *mut PngStruct,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warning_fn: Option<MessageFn>,
) {
    guard(|| {
        if png_ptr.is_null() {
            return;
        }
        // Field by field through the pointer, as `field!` reads: an error
        // function may set itself again from inside a hook zlib called.
        // SAFETY: `png_ptr` is a live png_struct; one field.
        unsafe { (*png_ptr).error_ptr = error_ptr };
        // SAFETY: as above.
        unsafe { (*png_ptr).error_fn = error_fn.map(App::new) };
        // SAFETY: as above.
        unsafe { (*png_ptr).warning_fn = warning_fn.map(App::new) };
    })
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_error_ptr(png_ptr: *const PngStruct) -> *mut c_void {
    guard(|| field!(png_ptr, error_ptr).unwrap_or(std::ptr::null_mut()))
}

// The block is of `u128` words, as the core's plan counts them (JB1).
const _: () = assert!(size_of::<u128>() == JMP_BUF_WORD);

/// The buffer the application calls `setjmp` on, once it has one. The pointer
/// comes from `png_ptr`, not from a reference to the struct: the application
/// writes through it, and a pointer made from a shared or later-reborrowed
/// reference would not allow that.
///
/// # Safety
/// `png_ptr` is a live png_struct.
pub(crate) unsafe fn jmp_buf_of(png_ptr: *const PngStruct) -> Option<*mut c_void> {
    // SAFETY: the caller's contract; one field.
    if !unsafe { (*png_ptr).jmp_buf_set } {
        return None;
    }
    // SAFETY: as above; one field.
    let big = unsafe { (*png_ptr).jmp_buf_big };
    if big.is_null() {
        // SAFETY: as above; the address of one field.
        let local = unsafe { &raw const (*png_ptr).jmp_buf_local };
        Some(local.cast_mut().cast::<c_void>())
    } else {
        Some(big.ptr.cast::<c_void>())
    }
}

/// The application states the size of its `jmp_buf` once; it must not
/// change after that (pngerror.c, png_set_longjmp_fn). Field by field
/// through the pointer: `png_jmpbuf` runs inside an error function, and
/// that may be called from a hook zlib called while a stream field is
/// borrowed (design 5.5). The decision and the block's word count are the
/// core's `jmp_plan` (verified, JB1).
///
/// # Safety
/// `png_ptr` is a live png_struct.
unsafe fn attach_jmp_buf(png_ptr: *mut PngStruct, size: usize) -> JmpPlan {
    // SAFETY: the caller's contract; one field.
    let set = unsafe { (*png_ptr).jmp_buf_set };
    // SAFETY: as above.
    let recorded = unsafe { (*png_ptr).jmp_buf_size };
    let plan = jmp_plan(set, recorded, size, JMP_BUF_LOCAL);
    if let JmpPlan::Ready { record } = plan {
        // SAFETY: as above.
        unsafe { (*png_ptr).jmp_buf_set = true };
        // SAFETY: as above.
        unsafe { (*png_ptr).jmp_buf_size = record };
    }
    plan
}

/// Install the application's `longjmp` and return the `jmp_buf` it calls
/// `setjmp` on (the `png_jmpbuf` macro). NULL when the buffer cannot be
/// allocated or the size differs from the first call's.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_longjmp_fn(
    png_ptr: *mut PngStruct,
    longjmp_fn: Option<LongjmpFn>,
    jmp_buf_size: usize,
) -> *mut c_void {
    if png_ptr.is_null() {
        return std::ptr::null_mut();
    }
    // SAFETY: `png_ptr` is a live png_struct.
    let state = guard(|| unsafe { attach_jmp_buf(png_ptr, jmp_buf_size) });
    let buf = match state {
        JmpPlan::Ready { .. } => std::ptr::null_mut(),
        JmpPlan::NeedsBlock { words } => {
            // SAFETY: `png_ptr` is live, and nothing droppable is live.
            let block = unsafe { crate::hookmem::try_alloc::<u128>(png_ptr, words) };
            if block.is_null() {
                // `png_malloc_warn`'s warning.
                raise_warning(png_ptr, c"Out of memory");
                return std::ptr::null_mut();
            }
            let buf = block.ptr.cast::<c_void>();
            guard(|| {
                // SAFETY: `png_ptr` is live; one field.
                unsafe { (*png_ptr).jmp_buf_big = block };
                // SAFETY: as above.
                unsafe { (*png_ptr).jmp_buf_size = jmp_buf_size };
                // SAFETY: as above.
                unsafe { (*png_ptr).jmp_buf_set = true };
            });
            buf
        }
        JmpPlan::SizeChanged => {
            raise_warning(png_ptr, c"Application jmp_buf size changed");
            return std::ptr::null_mut();
        }
    };
    // SAFETY: as above; one field.
    guard(|| unsafe { (*png_ptr).longjmp_fn = longjmp_fn.map(App::new) });
    if buf.is_null() {
        // The struct's own buffer: the address is made from `png_ptr`, so
        // the application may write it.
        // SAFETY: `png_ptr` is live.
        return unsafe { jmp_buf_of(png_ptr) }.unwrap_or(std::ptr::null_mut());
    }
    buf
}

// "C-unwind": it is stored in the `longjmp` slot, whose type that is; it `longjmp`s and never unwinds.
unsafe extern "C-unwind" {
    /// `csrc/safe_execute.c`: `longjmp` to the `jmp_buf` at `jb`.
    fn pngrs_jump(jb: *mut c_void, val: c_int) -> !;
}

/// What `catch_job` is given: the struct, where `pngrs_safe_execute` puts
/// the address of its `jmp_buf`, and the step.
struct CatchJob<F> {
    png_ptr: *mut PngStruct,
    slot: *mut *mut c_void,
    step: Option<F>,
}

/// The job `pngrs_safe_execute` runs for `catch_raise`: point the struct's
/// jump target at the `jmp_buf`, then run the step once.
///
/// # Safety
/// `arg` points at a live `CatchJob<F>` whose `png_ptr` is a live struct.
unsafe extern "C" fn catch_job<F: FnOnce()>(arg: *mut c_void) -> c_int {
    let job = arg.cast::<CatchJob<F>>();
    // SAFETY: the caller's contract; one field each.
    let png_ptr = unsafe { (*job).png_ptr };
    // SAFETY: as above.
    let slot = unsafe { (*job).slot };
    // SAFETY: `pngrs_safe_execute` has set the slot to its `jmp_buf`.
    let jb = unsafe { *slot };
    // SAFETY: `png_ptr` is live; one field each. The block is the `jmp_buf`
    // in `pngrs_safe_execute`'s frame, live while the step runs; nothing
    // frees it (`catch_raise` puts the old fields back).
    unsafe {
        (*png_ptr).jmp_buf_big = Raw {
            ptr: jb.cast(),
            len: 1,
        }
    };
    // SAFETY: as above.
    unsafe { (*png_ptr).jmp_buf_set = true };
    // SAFETY: as above.
    unsafe { (*png_ptr).longjmp_fn = Some(App::<LongjmpFn>::new(pngrs_jump)) };
    // SAFETY: the caller's contract; one field.
    if let Some(step) = unsafe { (*job).step.take() } {
        step();
    }
    1
}

/// Run `step` with `png_ptr`'s errors caught: its jump target is a `setjmp`
/// of `csrc/safe_execute.c` and its `longjmp` a C `longjmp`, as upstream's
/// `png_create_png_struct` and `png_free_jmpbuf` point `jmp_buf_ptr` at a
/// local `jmp_buf` with `longjmp_fn = longjmp`. An error raised in the step
/// (by a hook, or the default handler) comes back here. The struct's jump
/// fields are put back on both paths. Returns whether the step finished.
///
/// # Safety
/// `png_ptr` is a live struct that nothing borrows, and the step holds
/// nothing that needs a drop (the jump skips its frames).
pub(crate) unsafe fn catch_raise<F: FnOnce()>(png_ptr: *mut PngStruct, step: F) -> bool {
    const { assert!(!std::mem::needs_drop::<F>(), "the step is jumped over") };
    // Miri cannot run the C `setjmp`; its tests raise no error here, so the
    // step runs uncaught.
    if cfg!(miri) {
        step();
        return true;
    }
    // SAFETY: the caller's contract; one field each.
    let saved_big = unsafe { (*png_ptr).jmp_buf_big };
    // SAFETY: as above.
    let saved_set = unsafe { (*png_ptr).jmp_buf_set };
    // SAFETY: as above.
    let saved_fn = unsafe { (*png_ptr).longjmp_fn };
    let mut slot: *mut c_void = std::ptr::null_mut();
    let mut job = CatchJob {
        png_ptr,
        slot: &raw mut slot,
        step: Some(step),
    };
    // SAFETY: `slot` and `job` outlive the call; `catch_job` takes `F`.
    let ok = unsafe {
        crate::simplified::pngrs_safe_execute(&raw mut slot, catch_job::<F>, (&raw mut job).cast())
    };
    // SAFETY: as above.
    unsafe { (*png_ptr).jmp_buf_big = saved_big };
    // SAFETY: as above.
    unsafe { (*png_ptr).jmp_buf_set = saved_set };
    // SAFETY: as above.
    unsafe { (*png_ptr).longjmp_fn = saved_fn };
    ok != 0
}

/// Treat benign errors as warnings (`allowed` non-zero) or as errors.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_benign_errors(png_ptr: *mut PngStruct, allowed: c_int) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            let on = allowed != 0;
            p.benign_errors_warn = on;
            p.app_warnings_warn = on;
            p.app_errors_warn = on;
        }
    })
}

/// `png_error` for a message the fence owns. Does not return.
pub(crate) fn fail(png_ptr: *const PngStruct, message: &CStr) -> ! {
    // A test that calls the Rust-ABI fence functions can catch the raise.
    #[cfg(test)]
    if crate::testutil::CATCH_FAIL.with(std::cell::Cell::get) {
        std::panic::resume_unwind(Box::new(crate::testutil::Raised(
            message.to_string_lossy().into_owned(),
        )));
    }
    if field!(png_ptr, unwind_errors).unwrap_or(false) {
        crate::simplified::raise_safe(png_ptr, message);
    }
    // SAFETY: `png_ptr` is NULL or a live png_struct, and the message is
    // NUL-terminated.
    unsafe { png_error(png_ptr, message.as_ptr()) }
}

/// `fail` for a message the library formats (`png_chunk_error`,
/// `png_fixed_error`). Upstream formats it in its own stack frame, which is
/// gone once the error function jumps; an application that prints the
/// message after its `longjmp` (pngcrush does) reads a dead frame. Here the
/// message is copied into the png_struct (`error_text`) and the error
/// function gets that copy, valid until the next such error or the struct's
/// destruction (ABI-017).
pub(crate) fn fail_formatted(png_ptr: *const PngStruct, message: &Message) -> ! {
    #[cfg(test)]
    if crate::testutil::CATCH_FAIL.with(std::cell::Cell::get) {
        fail(png_ptr, message.as_c_str());
    }
    if png_ptr.is_null() || field!(png_ptr, unwind_errors).unwrap_or(true) {
        fail(png_ptr, message.as_c_str());
    }
    let mut text = [0u8; report::CAPACITY];
    let bytes = message.as_c_str().to_bytes_with_nul();
    if let Some(head) = text.get_mut(..bytes.len()) {
        head.copy_from_slice(bytes);
    }
    // SAFETY: `png_ptr` is a live png_struct (not NULL, checked above); one
    // field, written whole.
    unsafe { (*png_ptr.cast_mut()).error_text = text };
    // SAFETY: as above; a raw pointer to the field, no reference.
    let kept = unsafe { &raw const (*png_ptr).error_text }.cast::<c_char>();
    // SAFETY: `png_ptr` is a live png_struct, and `kept` is the NUL-terminated
    // copy in it.
    unsafe { png_error(png_ptr, kept) }
}

/// `png_app_error`: a mistake by the application is an error, or a warning
/// once the application has asked for benign errors.
pub(crate) fn app_error(png_ptr: *const PngStruct, message: &CStr) {
    if field!(png_ptr, app_errors_warn).unwrap_or(false) {
        raise_warning(png_ptr, message);
    } else {
        fail(png_ptr, message);
    }
}

/// `png_app_warning`: a warning-grade mistake by the application, an error
/// unless the struct was told to warn.
pub(crate) fn app_warning(png_ptr: *const PngStruct, message: &CStr) {
    if field!(png_ptr, app_warnings_warn).unwrap_or(false) {
        raise_warning(png_ptr, message);
    } else {
        fail(png_ptr, message);
    }
}

/// `png_chunk_warning`: a warning prefixed with the chunk's name.
pub(crate) fn chunk_warning(png_ptr: *const PngStruct, message: &CStr) {
    chunk_warning_opt(png_ptr, Some(message));
}

/// `chunk_warning` for a message that may be NULL.
fn chunk_warning_opt(png_ptr: *const PngStruct, message: Option<&CStr>) {
    let name = field!(png_ptr, chunk_name).unwrap_or(0);
    let text = chunk_text_opt(name, message);
    raise_warning(png_ptr, text.as_c_str());
}

/// `png_chunk_error`: an error prefixed with the chunk's name.
pub(crate) fn chunk_error(png_ptr: *const PngStruct, message: &CStr) -> ! {
    chunk_error_opt(png_ptr, Some(message))
}

/// `chunk_error` for a message that may be NULL.
fn chunk_error_opt(png_ptr: *const PngStruct, message: Option<&CStr>) -> ! {
    let name = field!(png_ptr, chunk_name).unwrap_or(0);
    let text = chunk_text_opt(name, message);
    fail_formatted(png_ptr, &text)
}

/// `png_chunk_benign_error`: a chunk warning when benign errors are allowed,
/// else a chunk error.
pub(crate) fn chunk_benign_error(png_ptr: *const PngStruct, message: &CStr) {
    if field!(png_ptr, benign_errors_warn).unwrap_or(false) {
        chunk_warning(png_ptr, message);
    } else {
        chunk_error(png_ptr, message);
    }
}

/// `png_benign_error`: a warning when benign errors are allowed, else an
/// error; a read struct inside a chunk prefixes the chunk's name.
pub(crate) fn benign_error(png_ptr: *const PngStruct, message: &CStr) {
    benign_error_opt(png_ptr, Some(message));
}

/// `benign_error` for a message that may be NULL: outside a chunk it reaches the handler as NULL, inside one the chunk's name stands alone, as upstream's `png_benign_error` passes it on.
fn benign_error_opt(png_ptr: *const PngStruct, message: Option<&CStr>) {
    let (Some(mode), Some(name), Some(warn)) = (
        field!(png_ptr, mode),
        field!(png_ptr, chunk_name),
        field!(png_ptr, benign_errors_warn),
    ) else {
        fail_opt(png_ptr, message)
    };
    let in_chunk = mode & mode::IS_READ != 0 && name != 0;
    match (warn, in_chunk) {
        (true, true) => chunk_warning_opt(png_ptr, message),
        (true, false) => warn_opt(png_ptr, message),
        (false, true) => chunk_error_opt(png_ptr, message),
        (false, false) => fail_opt(png_ptr, message),
    }
}

/// How `png_chunk_report` treats a problem (`PNG_CHUNK_*`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Report {
    /// Never an error.
    Warning,
    /// An error only when writing.
    WriteError,
}

/// `png_chunk_report`: reading, a problem is a chunk warning; writing, it is
/// an application error or warning.
pub(crate) fn chunk_report(png_ptr: *const PngStruct, message: &CStr, level: Report) {
    let Some(mode) = field!(png_ptr, mode) else {
        return;
    };
    if mode & mode::IS_READ != 0 {
        chunk_warning(png_ptr, message);
    } else if level == Report::Warning {
        app_warning(png_ptr, message);
    } else {
        app_error(png_ptr, message);
    }
}

/// `png_fixed_error`: "fixed point overflow in <name>", as an error.
pub(crate) fn fixed_error(png_ptr: *const PngStruct, name: &CStr) -> ! {
    let text = fixed_overflow_message(name);
    fail_formatted(png_ptr, &text)
}

/// `png_fixed_ITU`: `fp` scaled by 10,000 and rounded, as an unsigned
/// value, or the overflow error.
pub(crate) fn fixed_itu(png_ptr: *const PngStruct, fp: f64, name: &CStr) -> u32 {
    let r = guard(|| (10_000.0 * fp + 0.5).floor());
    if !(0.0..=2_147_483_647.0).contains(&r) {
        fixed_error(png_ptr, name);
    }
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // r is in range
    {
        r as u32
    }
}

/// `png_fixed`: `fp` scaled by 100,000 and rounded, or the overflow error.
pub(crate) fn fixed(png_ptr: *const PngStruct, fp: f64, name: &CStr) -> i32 {
    let r = guard(|| (100_000.0 * fp + 0.5).floor());
    if !(-2_147_483_648.0..=2_147_483_647.0).contains(&r) {
        fixed_error(png_ptr, name);
    }
    #[allow(clippy::cast_possible_truncation)] // r is within i32's range, checked above
    {
        r as i32
    }
}

/// A message from the C API as a `CStr`, or `None` for NULL, which upstream passes on as NULL or formats as the chunk name alone.
///
/// # Safety
/// `message` is NULL or NUL-terminated and outlives the result.
unsafe fn message_of<'a>(message: *const c_char) -> Option<&'a CStr> {
    if message.is_null() {
        None
    } else {
        // SAFETY: the caller's contract.
        Some(unsafe { CStr::from_ptr(message) })
    }
}

/// `png_error` with a message that may be NULL, which the error function then gets as NULL, as upstream passes it.
fn fail_opt(png_ptr: *const PngStruct, message: Option<&CStr>) -> ! {
    match message {
        Some(m) => fail(png_ptr, m),
        // The simplified API's internal struct takes no message from the application, so a NULL one only reaches `png_error`.
        // SAFETY: `png_ptr` is NULL or a live png_struct; a NULL message is upstream's to pass.
        None => unsafe { png_error(png_ptr, std::ptr::null()) },
    }
}

/// `png_warning` with a message that may be NULL.
fn warn_opt(png_ptr: *const PngStruct, message: Option<&CStr>) {
    raise_warning_ptr(png_ptr, message.map_or(std::ptr::null(), CStr::as_ptr));
}

/// `png_format_buffer`: the chunk's name, then `: ` and the message, or the name alone for a NULL message.
fn chunk_text_opt(name: u32, message: Option<&CStr>) -> Message {
    match message {
        Some(m) => chunk_message(name, m),
        None => chunk_name_message(name),
    }
}

/// `png_warning`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `warning_message` is NULL or
/// NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_warning(png_ptr: *const PngStruct, warning_message: *const c_char) {
    raise_warning_ptr(guard(|| png_ptr), warning_message);
}

/// `png_benign_error`: a warning when benign errors are allowed, else an
/// error.
///
/// # Safety
/// As `png_warning`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_benign_error(png_ptr: *const PngStruct, error_message: *const c_char) {
    // SAFETY: the caller's contract.
    let text = guard(|| unsafe { message_of(error_message) });
    benign_error_opt(png_ptr, text);
}

/// `png_chunk_warning`: a warning prefixed with the chunk's name.
///
/// # Safety
/// As `png_warning`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_chunk_warning(
    png_ptr: *const PngStruct,
    warning_message: *const c_char,
) {
    // SAFETY: the caller's contract.
    let text = guard(|| unsafe { message_of(warning_message) });
    if png_ptr.is_null() {
        warn_opt(png_ptr, text);
    } else {
        chunk_warning_opt(png_ptr, text);
    }
}

/// `png_chunk_error`: an error prefixed with the chunk's name.
///
/// # Safety
/// As `png_warning`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_chunk_error(
    png_ptr: *const PngStruct,
    error_message: *const c_char,
) -> ! {
    // SAFETY: the caller's contract.
    let text = guard(|| unsafe { message_of(error_message) });
    if png_ptr.is_null() {
        fail_opt(png_ptr, text)
    } else {
        chunk_error_opt(png_ptr, text)
    }
}

/// `png_chunk_benign_error`: a chunk warning when benign errors are
/// allowed, else a chunk error.
///
/// # Safety
/// As `png_warning`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_chunk_benign_error(
    png_ptr: *const PngStruct,
    error_message: *const c_char,
) {
    // SAFETY: the caller's contract.
    let text = guard(|| unsafe { message_of(error_message) });
    if field!(png_ptr, benign_errors_warn).unwrap_or(false) {
        chunk_warning_opt(png_ptr, text);
    } else {
        chunk_error_opt(png_ptr, text);
    }
}

/// `png_longjmp`: jump to the application's `setjmp`, or abort.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_longjmp(png_ptr: *const PngStruct, val: c_int) -> ! {
    raise_longjmp(guard(|| png_ptr), val)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{jumped_message_ptr, jumping, read_struct};

    /// Fill the stack below the caller with 0xaa, as later calls reuse the
    /// frames an error function's `longjmp` left.
    #[inline(never)]
    fn scribble() -> u8 {
        let mut junk = [0xaau8; 4096];
        std::hint::black_box(&mut junk);
        junk[4095]
    }

    /// ABI-017: the message `png_chunk_error` and `png_fixed_error` format is
    /// the copy in the png_struct, which still reads as upstream's text after
    /// the error function has jumped and the stack has been reused.
    #[test]
    fn a_formatted_error_message_outlives_the_jump() {
        let (mut png, _source) = read_struct(Vec::new());
        let p: *mut PngStruct = &raw mut *png;
        // SAFETY: `p` is the live struct above; one field.
        unsafe { (*p).chunk_name = u32::from_be_bytes(*b"IDAT") };
        // SAFETY: as above; a raw pointer to the field.
        let kept = unsafe { &raw const (*p).error_text }.cast::<c_char>();
        for (raise, want) in [
            (0, c"IDAT: incorrect data check"),
            (1, c"fixed point overflow in gAMA"),
        ] {
            let outcome = jumping(p, || {
                if raise == 0 {
                    chunk_error(p, c"incorrect data check");
                } else {
                    fixed_error(p, c"gAMA");
                }
            });
            assert_eq!(outcome, Err(want.to_string_lossy().into_owned()));
            assert_eq!(jumped_message_ptr(), kept);
            assert_eq!(scribble(), 0xaa);
            // SAFETY: `kept` is the NUL-terminated copy in the live struct.
            assert_eq!(unsafe { CStr::from_ptr(jumped_message_ptr()) }, want);
        }
    }

    thread_local! {
        static JMP_WARNINGS: std::cell::RefCell<Vec<String>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }

    /// # Safety
    /// `message` is NUL-terminated.
    unsafe extern "C-unwind" fn record_jmp_warning(_png: *mut PngStruct, message: *const c_char) {
        // SAFETY: the library passes a NUL-terminated message.
        let text = unsafe { CStr::from_ptr(message) }
            .to_string_lossy()
            .into_owned();
        JMP_WARNINGS.with(|w| w.borrow_mut().push(text));
    }

    fn jmp_warnings() -> Vec<String> {
        JMP_WARNINGS.with(|w| std::mem::take(&mut *w.borrow_mut()))
    }

    extern "C-unwind" fn never_jumps(_buf: *mut c_void, _val: c_int) -> ! {
        std::process::abort()
    }

    fn jmp_struct() -> *mut PngStruct {
        // SAFETY: `VER` is NUL-terminated; the handler is ours.
        let png = unsafe {
            crate::lifecycle::png_create_read_struct(
                crate::version::VER.as_ptr(),
                std::ptr::null_mut(),
                None,
                Some(record_jmp_warning),
            )
        };
        assert!(!png.is_null());
        png
    }

    fn set_jmp(png: *mut PngStruct, size: usize) -> *mut c_void {
        // SAFETY: `png` is live; the function is never called.
        unsafe { png_set_longjmp_fn(png, Some(never_jumps), size) }
    }

    fn drop_jmp_struct(png: *mut PngStruct) {
        // SAFETY: `png` came from `jmp_struct` and is freed once.
        unsafe {
            crate::lifecycle::png_destroy_read_struct(
                &mut { png },
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            )
        };
    }

    const CHANGED: &str = "Application jmp_buf size changed";

    /// JB1: a size that fits gives the struct's own buffer, and later calls
    /// must state that buffer's size, not the first call's.
    #[test]
    fn a_small_jmp_buf_is_the_structs_own_and_its_size_is_fixed() {
        jmp_warnings();
        for first in [0, 1, JMP_BUF_LOCAL] {
            let png = jmp_struct();
            // SAFETY: `png` is live; the address of one field.
            let local = unsafe { &raw const (*png).jmp_buf_local }
                .cast_mut()
                .cast::<c_void>();
            assert_eq!(set_jmp(png, first), local, "{first}");
            assert_eq!(set_jmp(png, JMP_BUF_LOCAL), local);
            assert!(jmp_warnings().is_empty());
            for other in [0, JMP_BUF_LOCAL - 1, JMP_BUF_LOCAL + 1, usize::MAX] {
                assert!(set_jmp(png, other).is_null(), "{first} {other}");
                assert_eq!(jmp_warnings(), [CHANGED]);
            }
            // SAFETY: `png` is live; one field.
            assert!(unsafe { (*png).jmp_buf_big }.is_null());
            drop_jmp_struct(png);
        }
    }

    /// JB1: a size beyond the struct's own gets a block of at least that
    /// many bytes, and later calls must state the same size.
    #[test]
    fn a_large_jmp_buf_is_a_block_of_its_size() {
        jmp_warnings();
        // Whole words and not: the first is a multiple of 16, the others not.
        let whole = (JMP_BUF_LOCAL / 16 + 1) * 16;
        for size in [whole, JMP_BUF_LOCAL + 1, whole + 8, JMP_BUF_LOCAL * 3 + 5] {
            let png = jmp_struct();
            let buf = set_jmp(png, size);
            assert!(!buf.is_null());
            // SAFETY: `png` is live; one field.
            let big = unsafe { (*png).jmp_buf_big };
            assert_eq!(big.ptr.cast::<c_void>(), buf);
            assert_eq!(big.len, size.div_ceil(16), "{size}");
            assert_eq!(set_jmp(png, size), buf);
            assert!(jmp_warnings().is_empty());
            for other in [0, JMP_BUF_LOCAL, size - 1, size + 1] {
                assert!(set_jmp(png, other).is_null(), "{size} {other}");
                assert_eq!(jmp_warnings(), [CHANGED]);
            }
            drop_jmp_struct(png);
        }
    }

    /// JB1: a size no allocator serves is upstream's `png_malloc_warn`
    /// failure, and leaves the struct unset for a later call.
    #[test]
    fn a_huge_jmp_buf_is_out_of_memory_and_sets_nothing() {
        jmp_warnings();
        for size in [usize::MAX, usize::MAX - 15, usize::MAX / 2] {
            let png = jmp_struct();
            assert!(set_jmp(png, size).is_null(), "{size}");
            assert_eq!(jmp_warnings(), ["Out of memory"]);
            // SAFETY: `png` is live; the address of one field.
            let local = unsafe { &raw const (*png).jmp_buf_local }
                .cast_mut()
                .cast::<c_void>();
            assert_eq!(set_jmp(png, 1), local);
            assert!(jmp_warnings().is_empty());
            drop_jmp_struct(png);
        }
    }
}
