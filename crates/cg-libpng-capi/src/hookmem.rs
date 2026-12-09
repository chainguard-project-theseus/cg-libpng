//! Typed arrays of the png_struct served by the application's hooks (design
//! 5.5, stage 4): what upstream makes with `png_malloc` or `png_calloc` and
//! keeps in the struct. A `Raw<T>` is a pointer and a length with no `Drop`;
//! the fence frees it, outside `guard`, when the struct or the table goes.

use cg_libpng_core::stored::Raw;

use crate::alloc::{alloc_base, free_base};
use crate::error::fail;
use crate::guard::guard;
use crate::state::PngStruct;

/// A zeroed array of `n` items of `T`. An empty `Raw` when the allocator
/// refuses, with no error (`png_malloc_base`).
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn try_alloc<T>(png_ptr: *mut PngStruct, n: usize) -> Raw<T> {
    let Some(bytes) = n.checked_mul(size_of::<T>()) else {
        return Raw::NONE;
    };
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_base(png_ptr, bytes.max(1)) }.cast::<T>();
    if block.is_null() {
        return Raw::NONE;
    }
    // SAFETY: `block` is valid for `bytes.max(1)` bytes.
    guard(|| unsafe { std::ptr::write_bytes(block.cast::<u8>(), 0, bytes.max(1)) });
    Raw { ptr: block, len: n }
}

/// As `try_alloc`, raising "Out of memory" when refused (`png_malloc`).
///
/// # Safety
/// As `try_alloc`.
pub(crate) unsafe fn alloc<T>(png_ptr: *mut PngStruct, n: usize) -> Raw<T> {
    // SAFETY: the caller's contract.
    let block = unsafe { try_alloc::<T>(png_ptr, n) };
    if block.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    block
}

/// Free an array, through the hooks, which may raise.
///
/// # Safety
/// `block` is empty or from `try_alloc`/`alloc` of this struct; the caller
/// holds no value that needs a drop.
pub(crate) unsafe fn free<T>(png_ptr: *mut PngStruct, block: Raw<T>) {
    // SAFETY: the caller's contract.
    unsafe { free_base(png_ptr, block.ptr.cast()) };
}
