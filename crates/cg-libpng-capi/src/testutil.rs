//! Helpers for the unit tests that read a synthetic stream.

use std::ffi::{CStr, c_char};

use cg_libpng_core::chunk::crc32_update;

use crate::call_out::App;
use crate::state::{Hook, PngStruct, mode};

/// The stream the test callback reads from.
pub(crate) struct Source {
    pub(crate) data: Vec<u8>,
    pub(crate) pos: usize,
}

/// # Safety
/// `png_ptr` is a live struct whose io pointer is a live `Source`; `buf` is
/// valid for `len` bytes of writes.
pub(crate) unsafe extern "C-unwind" fn from_source(
    png_ptr: *mut PngStruct,
    buf: *mut u8,
    len: usize,
) {
    // SAFETY: `png_ptr` is live.
    let io_ptr = unsafe { (*png_ptr).io_ptr };
    // SAFETY: the tests set `io_ptr` to a live `Source`.
    let src = unsafe { &mut *io_ptr.cast::<Source>() };
    let end = src.pos + len;
    assert!(end <= src.data.len(), "the test stream ran out");
    // SAFETY: `buf` holds `len` bytes.
    unsafe { std::ptr::copy_nonoverlapping(src.data[src.pos..end].as_ptr(), buf, len) };
    src.pos = end;
}

thread_local! {
    static WARNINGS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// # Safety
/// `message` is NULL or NUL-terminated.
unsafe extern "C-unwind" fn count_warning(_png_ptr: *mut PngStruct, message: *const c_char) {
    // SAFETY: the library passes a NUL-terminated message.
    let text = unsafe { CStr::from_ptr(message) }
        .to_string_lossy()
        .into_owned();
    WARNINGS.with(|w| w.borrow_mut().push(text));
}

pub(crate) fn warnings() -> Vec<String> {
    WARNINGS.with(|w| std::mem::take(&mut *w.borrow_mut()))
}

pub(crate) fn chunk(name: &[u8; 4], data: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
    out.extend_from_slice(name);
    out.extend_from_slice(data);
    let crc = crc32_update(crc32_update(0, name), data);
    out.extend_from_slice(&crc.to_be_bytes());
    out
}

pub(crate) fn adler32(data: &[u8]) -> u32 {
    let (mut a, mut b) = (1u32, 0u32);
    for &x in data {
        a = (a + u32::from(x)) % 65521;
        b = (b + a) % 65521;
    }
    (b << 16) | a
}

/// A zlib stream of `data` in one stored block.
pub(crate) fn zlib_stored(data: &[u8]) -> Vec<u8> {
    let mut out = vec![0x78, 0x01, 0x01];
    let len = u16::try_from(data.len()).unwrap();
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&(!len).to_le_bytes());
    out.extend_from_slice(data);
    out.extend_from_slice(&adler32(data).to_be_bytes());
    out
}

/// A `Source` the png_struct reads from through a raw pointer. A `Box` would
/// do, but moving a `Box` asserts that nothing else names its contents, which
/// the struct's `io_ptr` does.
pub(crate) struct SourceGuard(*mut Source);

impl std::ops::Deref for SourceGuard {
    type Target = Source;

    fn deref(&self) -> &Source {
        // SAFETY: the pointer came from `Box::into_raw` and is freed only by
        // `drop`.
        unsafe { &*self.0 }
    }
}

impl std::ops::DerefMut for SourceGuard {
    fn deref_mut(&mut self) -> &mut Source {
        // SAFETY: as `deref`.
        unsafe { &mut *self.0 }
    }
}

impl Drop for SourceGuard {
    fn drop(&mut self) {
        // SAFETY: the pointer came from `Box::into_raw` and is freed here once.
        drop(unsafe { Box::from_raw(self.0) });
    }
}

pub(crate) fn read_struct(stream: Vec<u8>) -> (Box<PngStruct>, SourceGuard) {
    let src = Box::into_raw(Box::new(Source {
        data: stream,
        pos: 0,
    }));
    let mut p = Box::new(PngStruct::new(
        std::ptr::null_mut(),
        None,
        Some(App::<crate::state::MessageFn>::new(count_warning)),
    ));
    p.mode |= mode::IS_READ;
    p.read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source));
    p.io_ptr = src.cast();
    (p, SourceGuard(src))
}

thread_local! {
    /// While set, `fail` unwinds with `Raised` instead of jumping or
    /// aborting, so a test can catch the error of a Rust-ABI fence function.
    pub(crate) static CATCH_FAIL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// The payload of a caught `fail`: its message.
#[derive(Debug)]
pub(crate) struct Raised(pub(crate) String);

/// Run `f` with `fail` caught: the message it raised, or its result.
pub(crate) fn raising<R>(f: impl FnOnce() -> R) -> Result<R, String> {
    CATCH_FAIL.with(|c| c.set(true));
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    CATCH_FAIL.with(|c| c.set(false));
    match r {
        Ok(v) => Ok(v),
        Err(payload) => match payload.downcast::<Raised>() {
            Ok(raised) => Err(raised.0),
            Err(other) => std::panic::resume_unwind(other),
        },
    }
}

unsafe extern "C" {
    /// `csrc/safe_execute.c`: run `job(arg)` with `*error_buf` pointing at a
    /// jump buffer in its frame; 1 for success, 0 for a jump back.
    fn pngrs_safe_execute(
        error_buf: *mut *mut std::ffi::c_void,
        job: unsafe extern "C" fn(*mut std::ffi::c_void) -> std::ffi::c_int,
        arg: *mut std::ffi::c_void,
    ) -> std::ffi::c_int;
    /// Jump to the buffer `pngrs_safe_execute` set.
    fn pngrs_safe_longjmp(error_buf: *mut std::ffi::c_void) -> !;
}

thread_local! {
    /// The jump buffer of the running `jumping`, and the message of the error
    /// that jumped to it.
    static JUMP_BUF: std::cell::Cell<*mut std::ffi::c_void> =
        const { std::cell::Cell::new(std::ptr::null_mut()) };
    static JUMP_MESSAGE: std::cell::RefCell<Option<String>> =
        const { std::cell::RefCell::new(None) };
    /// The pointer the error function was given, as an application that
    /// keeps it past its `longjmp` (pngcrush) holds it.
    static JUMP_MESSAGE_PTR: std::cell::Cell<*const c_char> =
        const { std::cell::Cell::new(std::ptr::null()) };
}

/// The message pointer the last `jumping` error function was given.
pub(crate) fn jumped_message_ptr() -> *const c_char {
    JUMP_MESSAGE_PTR.with(std::cell::Cell::get)
}

/// An application's error function that `longjmp`s to its own buffer, as
/// `tests/abi/hooks.c` does: the frames it jumps over run no drop.
///
/// # Safety
/// `message` is NUL-terminated, and a `jumping` call is running on this
/// thread, whose frames above hold nothing that needs a drop.
unsafe extern "C-unwind" fn jump_error(_png_ptr: *mut PngStruct, message: *const c_char) {
    {
        // SAFETY: the library passes a NUL-terminated message.
        let text = unsafe { CStr::from_ptr(message) }
            .to_string_lossy()
            .into_owned();
        JUMP_MESSAGE.with(|m| m.borrow_mut().replace(text));
        JUMP_MESSAGE_PTR.with(|p| p.set(message));
    }
    // SAFETY: `jumping` set the buffer and its `setjmp` frame is live.
    unsafe { pngrs_safe_longjmp(JUMP_BUF.with(std::cell::Cell::get)) }
}

/// The job `pngrs_safe_execute` runs: the closure behind `arg`, run once.
///
/// # Safety
/// `arg` points at a live `Option<F>`.
unsafe extern "C" fn jump_job<F: FnOnce()>(arg: *mut std::ffi::c_void) -> std::ffi::c_int {
    // SAFETY: the caller's contract.
    if let Some(f) = unsafe { (*arg.cast::<Option<F>>()).take() } {
        f();
    }
    1
}

/// Run `f` with `png_ptr`'s errors raised as an application raises them: its
/// error function `longjmp`s back here, over the library's frames, which run
/// no drop (design 4.3). Unlike `raising`, which unwinds and so drops what
/// those frames hold, a value the jump skips stays undropped, and a block it
/// would have freed stays in the test pool. The message, or Ok.
pub(crate) fn jumping(png_ptr: *mut PngStruct, f: impl FnOnce()) -> Result<(), String> {
    fn run<F: FnOnce()>(png_ptr: *mut PngStruct, f: F) -> Result<(), String> {
        const { assert!(!std::mem::needs_drop::<F>(), "the job is jumped over") };
        // SAFETY: the tests pass a live png_struct; one field.
        let saved = unsafe { (*png_ptr).error_fn };
        // SAFETY: as above.
        unsafe { (*png_ptr).error_fn = Some(App::<crate::state::MessageFn>::new(jump_error)) };
        JUMP_MESSAGE.with(|m| m.borrow_mut().take());
        let mut job = Some(f);
        let buf = JUMP_BUF.with(std::cell::Cell::as_ptr);
        // SAFETY: `buf` and `job` outlive the call; `jump_job` takes `F`.
        let ok = unsafe { pngrs_safe_execute(buf, jump_job::<F>, (&raw mut job).cast()) };
        // SAFETY: as above.
        unsafe { (*png_ptr).error_fn = saved };
        if ok != 0 {
            Ok(())
        } else {
            Err(JUMP_MESSAGE
                .with(|m| m.borrow_mut().take())
                .unwrap_or_default())
        }
    }
    run(png_ptr, f)
}
