//! Every call into application code goes through `csrc/call_out.c` (design 5.2; CONTRIBUTING S3).
//!
//! Each callback pointer is wrapped in [`App`], whose pointer is private to this module, so the only way to call it is `App::call`, one per callback type. That passes the pointer to its C function in `csrc/call_out.c`, which makes the call from a frame without unwind tables: a C++ exception the callback throws ends in `std::terminate` there, and a thread cancellation ends in glibc's `longjmp` to the thread's start, so no unwind reaches a Rust frame (ABI-018). The stdio functions that may run application code, and the C library calls that are cancellation points, are made there too ([`stdio`]).
//!
//! A callback may leave by `longjmp` (an error function, `png_longjmp`'s target), over the C frame and the Rust frames above it; those hold nothing to drop while application code runs (design 4.3).
//!
//! The unit tests call the pointers directly: their callbacks raise by panicking (`testutil::Raised`), which a frame without unwind tables would turn into an abort. `tests/abi/throw.cpp` checks the C path against the built library (`ci/abi.sh`).

use std::ffi::{c_char, c_int, c_void};

use cg_libpng_core::stored::UnknownChunk;

use crate::state::{
    FlushFn, FreeFn, InfoFn, LongjmpFn, MallocFn, MessageFn, PngInfo, PngStruct, RowFn,
    RowStatusFn, RwFn, UserChunkFn, UserTransformFn,
};

/// An application's callback pointer, of the `extern "C-unwind"` type `F`. It is called only through `App::call`.
#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub(crate) struct App<F>(F);

impl<F: Copy> App<F> {
    /// The pointer the application gave.
    pub(crate) const fn new(f: F) -> Self {
        Self(f)
    }
}

#[cfg(not(test))]
unsafe extern "C" {
    fn pngrs_call_msg(f: MessageFn, png: *mut c_void, message: *const c_char);
    fn pngrs_call_malloc(f: MallocFn, png: *mut c_void, size: usize) -> *mut c_void;
    fn pngrs_call_free(f: FreeFn, png: *mut c_void, block: *mut c_void);
    fn pngrs_call_longjmp(f: LongjmpFn, buf: *mut c_void, val: c_int);
    fn pngrs_call_user_chunk(f: UserChunkFn, png: *mut c_void, chunk: *mut c_void) -> c_int;
    fn pngrs_call_row_status(f: RowStatusFn, png: *mut c_void, row: u32, pass: c_int);
    fn pngrs_call_user_transform(
        f: UserTransformFn,
        png: *mut c_void,
        row_info: *mut c_void,
        row: *mut u8,
    );
    fn pngrs_call_info(f: InfoFn, png: *mut c_void, info: *mut c_void);
    fn pngrs_call_row(f: RowFn, png: *mut c_void, row: *mut u8, number: u32, pass: c_int);
    fn pngrs_call_rw(f: RwFn, png: *mut c_void, data: *mut u8, length: usize);
    fn pngrs_call_flush(f: FlushFn, png: *mut c_void);
}

/// One `call` for a callback type: through its C function, with the struct pointers as `void *`, or, in the unit tests, directly.
macro_rules! app_call {
    ($fn_ty:ty, $shim:ident, ($($arg:ident: $ty:ty),*) $(-> $ret:ty)?, ($($c:expr),*)) => {
        impl App<$fn_ty> {
            /// Call the application's pointer with these arguments.
            ///
            /// # Safety
            /// The arguments meet the C API's contract for this callback.
            pub(crate) unsafe fn call(self, $($arg: $ty),*) $(-> $ret)? {
                #[cfg(not(test))]
                // SAFETY: the caller's contract; the C function only calls the pointer.
                return unsafe { $shim(self.0, $($c),*) };
                #[cfg(test)]
                // SAFETY: the caller's contract.
                return unsafe { (self.0)($($arg),*) };
            }
        }
    };
}

app_call!(MessageFn, pngrs_call_msg, (png: *mut PngStruct, message: *const c_char), (png.cast(), message));
app_call!(MallocFn, pngrs_call_malloc, (png: *mut PngStruct, size: usize) -> *mut c_void, (png.cast(), size));
app_call!(FreeFn, pngrs_call_free, (png: *mut PngStruct, block: *mut c_void), (png.cast(), block));
app_call!(UserChunkFn, pngrs_call_user_chunk, (png: *mut PngStruct, chunk: *mut UnknownChunk) -> c_int, (png.cast(), chunk.cast()));
app_call!(RowStatusFn, pngrs_call_row_status, (png: *mut PngStruct, row: u32, pass: c_int), (png.cast(), row, pass));
app_call!(UserTransformFn, pngrs_call_user_transform, (png: *mut PngStruct, row_info: *mut c_void, row: *mut u8), (png.cast(), row_info, row));
app_call!(InfoFn, pngrs_call_info, (png: *mut PngStruct, info: *mut PngInfo), (png.cast(), info.cast()));
app_call!(RowFn, pngrs_call_row, (png: *mut PngStruct, row: *mut u8, number: u32, pass: c_int), (png.cast(), row, number, pass));
app_call!(RwFn, pngrs_call_rw, (png: *mut PngStruct, data: *mut u8, length: usize), (png.cast(), data, length));
app_call!(FlushFn, pngrs_call_flush, (png: *mut PngStruct), (png.cast()));

impl App<LongjmpFn> {
    /// Call the application's `longjmp`, which does not return.
    ///
    /// # Safety
    /// `buf` is the jump buffer the application gave with the pointer, with a live `setjmp`.
    pub(crate) unsafe fn call(self, buf: *mut c_void, val: c_int) {
        #[cfg(not(test))]
        // SAFETY: the caller's contract; the C function only calls the pointer.
        unsafe {
            pngrs_call_longjmp(self.0, buf, val);
        }
        #[cfg(test)]
        // SAFETY: the caller's contract.
        unsafe {
            (self.0)(buf, val);
        }
    }
}

/// The C library calls that may run application code (a stream from `fopencookie`) or are cancellation points, made from `csrc/call_out.c`.
pub(crate) mod stdio {
    use std::ffi::{c_char, c_int, c_void};

    unsafe extern "C" {
        pub(crate) fn pngrs_fread(
            ptr: *mut c_void,
            size: usize,
            n: usize,
            stream: *mut c_void,
        ) -> usize;
        pub(crate) fn pngrs_fwrite(
            ptr: *const c_void,
            size: usize,
            n: usize,
            stream: *mut c_void,
        ) -> usize;
        pub(crate) fn pngrs_fflush(stream: *mut c_void) -> c_int;
        pub(crate) fn pngrs_fopen(name: *const c_char, mode: *const c_char) -> *mut c_void;
        pub(crate) fn pngrs_fclose(stream: *mut c_void) -> c_int;
        pub(crate) fn pngrs_remove(name: *const c_char) -> c_int;
        pub(crate) fn pngrs_console(prefix: *const c_char, text: *const c_char, length: usize);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        static SEEN: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
    }

    /// # Safety
    /// `message` is NUL-terminated.
    unsafe extern "C-unwind" fn first_byte(_png: *mut PngStruct, message: *const c_char) {
        // SAFETY: the caller's contract.
        let b = unsafe { std::ffi::CStr::from_ptr(message) }
            .to_bytes()
            .first()
            .copied();
        SEEN.with(|s| s.set(b.unwrap_or(0)));
    }

    #[test]
    fn a_call_reaches_the_pointer() {
        let f = App::<MessageFn>::new(first_byte);
        // SAFETY: `first_byte` takes any struct pointer and a NUL-terminated message.
        unsafe { f.call(std::ptr::null_mut(), c"x".as_ptr()) };
        assert_eq!(SEEN.with(std::cell::Cell::get), b'x');
    }
}
