//! The `png_malloc` family, `png_set_mem_fn` and `png_get_mem_ptr`.
//! Upstream: pngmem.c.
//!
//! Memory comes from the png_struct's hooks when it has them, else from the
//! C library's `malloc` and `free`, as upstream does. `alloc_base` and
//! `free_base` are the one place a hook is called. Both run outside
//! `guard` and `util::with`, with nothing droppable live, because a free
//! hook may raise (design 5.5, R2). The creators and `png_set_mem_fn`
//! take the hooks, and everything the struct and its infos keep comes
//! from them.

use std::ffi::c_void;

use crate::call_out::App;
use crate::error::{fail, raise_warning};
use crate::guard::guard;
use crate::state::{FreeFn, MallocFn, PngStruct};

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}

/// `png_malloc_base`: `size` bytes from the struct's `malloc_fn`, else from
/// `malloc`. NULL when the allocator refuses; nothing is raised. A NULL
/// `png_ptr` means `malloc`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct, and the caller holds no value
/// that needs a drop.
pub(crate) unsafe fn alloc_base(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    // Only the one field is read, through the pointer and with no reference
    // to the struct: zlib calls this while the read stream, a field of the
    // struct, is borrowed, and a reference to the whole struct would overlap
    // that borrow.
    let hook = if png_ptr.is_null() {
        None
    } else {
        // SAFETY: the caller's contract.
        unsafe { (*png_ptr).malloc_fn }
    };
    match hook {
        // SAFETY: the application's hook, called as the C API defines.
        Some(f) => unsafe { f.call(png_ptr.cast_mut(), size) },
        // SAFETY: `malloc` has no preconditions.
        None => unsafe { malloc(size) },
    }
}

/// `png_free`: `ptr` to the struct's `free_fn`, else to `free`. Nothing for
/// a NULL `png_ptr` or `ptr`. The hook may raise.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `ptr` is NULL or what
/// `alloc_base` returned for it; the caller holds no value that needs a
/// drop.
pub(crate) unsafe fn free_base(png_ptr: *const PngStruct, ptr: *mut c_void) {
    if png_ptr.is_null() || ptr.is_null() {
        return;
    }
    // SAFETY: as `alloc_base`: one field, read through the pointer.
    let hook = unsafe { (*png_ptr).free_fn };
    match hook {
        // SAFETY: the application's hook, called as the C API defines.
        Some(f) => unsafe { f.call(png_ptr.cast_mut(), ptr) },
        // SAFETY: `ptr` is a live `malloc` block, per the caller.
        None => unsafe { free(ptr) },
    }
}

/// Allocate `size` bytes; an error when there is no memory, NULL when
/// `png_ptr` is NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_malloc(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: forwarded from the caller.
    unsafe { malloc_or_fail(png_ptr, size) }
}

/// `png_malloc` with a Rust ABI, so that a test can catch its error.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct, and nothing droppable is live.
pub(crate) unsafe fn malloc_or_fail(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    if !guard(|| !png_ptr.is_null()) {
        return std::ptr::null_mut();
    }
    // SAFETY: `png_ptr` is live, and nothing droppable is live here.
    let p = unsafe { alloc_base(png_ptr, size) };
    if p.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    p
}

/// `png_malloc`, zero-filled.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_calloc(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: forwarded from the caller.
    unsafe { calloc_or_fail(png_ptr, size) }
}

/// `png_calloc` with a Rust ABI, so that a test can catch its error.
///
/// # Safety
/// As `malloc_or_fail`.
pub(crate) unsafe fn calloc_or_fail(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    // SAFETY: forwarded from the caller.
    let p = unsafe { malloc_or_fail(png_ptr, size) };
    if !p.is_null() {
        // SAFETY: `p` is valid for `size` bytes.
        guard(|| unsafe { std::ptr::write_bytes(p.cast::<u8>(), 0, size) });
    }
    p
}

/// `png_malloc`, but a warning and NULL when there is no memory.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_malloc_warn(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    if !guard(|| !png_ptr.is_null()) {
        return std::ptr::null_mut();
    }
    // SAFETY: `png_ptr` is live, and nothing droppable is live here.
    let p = unsafe { alloc_base(png_ptr, size) };
    if p.is_null() {
        warn_out_of_memory(png_ptr);
    }
    p
}

/// The warning `png_malloc_warn` gives when the allocator refuses. Sites
/// that libpng serves with `png_malloc_warn` raise it once what they made
/// before the refusal is freed, then their own message: the warning
/// function may jump.
pub(crate) fn warn_out_of_memory(png_ptr: *const PngStruct) {
    raise_warning(png_ptr, c"Out of memory");
}

/// `png_malloc` that ignores the application's hooks (deprecated upstream).
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_malloc_default(png_ptr: *const PngStruct, size: usize) -> *mut c_void {
    if !guard(|| !png_ptr.is_null()) {
        return std::ptr::null_mut();
    }
    // SAFETY: a NULL png_ptr means `malloc`; nothing droppable is live.
    let p = unsafe { alloc_base(std::ptr::null(), size) };
    if p.is_null() {
        fail(png_ptr, c"Out of Memory");
    }
    p
}

/// Free memory from `png_malloc`, through the hook when there is one.
/// Nothing happens for NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `ptr` is NULL or came from
/// `png_malloc` for it and has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_free(png_ptr: *const PngStruct, ptr: *mut c_void) {
    if guard(|| png_ptr.is_null() || ptr.is_null()) {
        return;
    }
    // SAFETY: the caller's contract; nothing droppable is live here.
    unsafe { free_base(png_ptr, ptr) };
}

/// `free_base`, or the C library's `free` when there is no struct to name:
/// for a zlib stream made without one (the tests).
///
/// # Safety
/// As `free_base`.
pub(crate) unsafe fn free_any(png_ptr: *const PngStruct, ptr: *mut c_void) {
    if png_ptr.is_null() {
        // SAFETY: `ptr` is NULL or a live `malloc` block, per the caller.
        unsafe { free(ptr) };
    } else {
        // SAFETY: forwarded from the caller.
        unsafe { free_base(png_ptr, ptr) };
    }
}

/// `png_free` that ignores the application's hooks (deprecated upstream).
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `ptr` is NULL or a `malloc`
/// block that has not been freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_free_default(png_ptr: *const PngStruct, ptr: *mut c_void) {
    guard(|| {
        if png_ptr.is_null() || ptr.is_null() {
            return;
        }
        // SAFETY: `ptr` is a live `malloc` block, per the caller.
        unsafe { free(ptr) };
    })
}

/// `png_set_mem_fn`: from now on the struct's allocations go to `malloc_fn`
/// and `free_fn` (the C library's when NULL), with `mem_ptr` for
/// `png_get_mem_ptr`. Memory already allocated is freed by the new
/// `free_fn`, as upstream's is.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_mem_fn(
    png_ptr: *mut PngStruct,
    mem_ptr: *mut c_void,
    malloc_fn: Option<MallocFn>,
    free_fn: Option<FreeFn>,
) {
    guard(|| {
        if !png_ptr.is_null() {
            // Three fields are written through the pointer, with no reference
            // to the struct: an application's hook may call this while the
            // library holds a borrow of another field.
            // SAFETY: the caller passes NULL or a live png_struct.
            unsafe { (*png_ptr).mem_ptr = mem_ptr };
            // SAFETY: as above.
            unsafe { (*png_ptr).malloc_fn = malloc_fn.map(App::new) };
            // SAFETY: as above.
            unsafe { (*png_ptr).free_fn = free_fn.map(App::new) };
        }
    })
}

/// The `mem_ptr` the application gave for its memory hooks.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_mem_ptr(png_ptr: *const PngStruct) -> *mut c_void {
    guard(|| {
        if png_ptr.is_null() {
            std::ptr::null_mut()
        } else {
            // SAFETY: the caller passes NULL or a live png_struct; one field
            // is read through the pointer, as in `alloc_base`.
            unsafe { (*png_ptr).mem_ptr }
        }
    })
}
