//! The memory of a `png_info` that the application can free or replace:
//! the rows `png_read_png` allocates and the table that points at them
//! (design 5.5, stage 2).
//!
//! The rows come from the struct's hooks (R6), so the fence allocates and
//! frees them, outside `guard` and `util::with`. The core records them
//! (`Info::store_owned_rows`, `Info::take_owned_rows`) and never owns the
//! memory.

use std::ffi::c_int;

use crate::alloc::free_base;
use crate::error::fail;
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct};

/// `png_free_data`: free the items of `mask` the info owns. The rows go
/// through the hooks first, as each hook may raise; then the core forgets
/// them and the other items.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, nothing else borrows the info, and the
/// caller holds no value that needs a drop.
pub(crate) unsafe fn free_info_data(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mask: u32,
    num: c_int,
) {
    // The rows go one at a time, each entry cleared before its free, with
    // the table attached until they are gone: a free hook that raises
    // strands one block, and the next free finds the rest (design 5.5, R2).
    // SAFETY: the caller's contract; the borrow ends with the closure.
    let rows = guard(|| unsafe { info_ptr.as_ref() }.and_then(|i| i.rows_to_free(mask)));
    if let Some((table, count)) = rows {
        for i in 0..count {
            // SAFETY: the table holds `count` entries.
            let slot = unsafe { table.add(i) };
            // SAFETY: the entry is NULL or a block `alloc_rows` made.
            let row = unsafe { slot.read() };
            // SAFETY: `slot` is in the table, which nothing else borrows.
            unsafe { slot.write(std::ptr::null_mut()) };
            // SAFETY: `row` is NULL or a block from `alloc_base`.
            unsafe { free_base(png_ptr, row.cast()) };
        }
        // SAFETY: the caller's contract; the borrow ends with the closure.
        let taken = guard(|| unsafe { info_ptr.as_mut() }.and_then(|i| i.take_owned_rows(mask)));
        if let Some((table, _)) = taken {
            // SAFETY: `table` is the block `alloc_rows` made, or the one the
            // application attached for the library to free.
            unsafe { free_base(png_ptr, table.cast()) };
        }
    }
    // The tables of text, palettes and unknown chunks, and their blocks.
    // SAFETY: the caller's contract.
    unsafe { crate::tables::free_tables(png_ptr, info_ptr, mask, num) };
    // SAFETY: as above.
    unsafe { crate::arrays::free_arrays(png_ptr, info_ptr, mask) };
    // SAFETY: as above.
    unsafe { crate::blobs::free_blobs(png_ptr, info_ptr, mask) };
    // SAFETY: the caller's contract; the borrow ends with the closure.
    guard(|| unsafe { info_ptr.as_mut() }.map(|i| i.free_data(mask, num)));
}

unsafe extern "C" {
    fn calloc(n: usize, size: usize) -> *mut std::ffi::c_void;
}

/// A block of `size` bytes, all zero, for the info: from `calloc` when the
/// struct has no memory hooks, so the pages of a large block are the kernel's
/// zero pages and become resident only when written; from the hooks, then
/// cleared, when it has them, as the hooks have no zeroed allocation. NULL
/// when the allocator refuses.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
unsafe fn alloc_zeroed(png_ptr: *const PngStruct, size: usize) -> *mut u8 {
    // Only the one field is read, through the pointer, as `alloc_base` does.
    // SAFETY: the caller's contract.
    let hooked = unsafe { (*png_ptr).malloc_fn.is_some() };
    if !hooked {
        // SAFETY: `calloc` has no preconditions.
        return unsafe { calloc(1, size) }.cast::<u8>();
    }
    // SAFETY: the caller's contract; `png_ptr` is live, and the helper reads the one field `alloc_base` reads.
    unsafe { crate::chunk_mem::alloc_zeroed(png_ptr.cast_mut(), size) }
}

/// Allocate `height` zeroed rows of `rowbytes` and their table for the info,
/// as `png_read_png` does with `png_malloc`: an error "Out of memory" when
/// the allocator refuses. The table is recorded first, so a raise part way
/// leaves rows `png_free_data` frees.
///
/// Every row is zero when made: the bits of a decoded row's last byte that
/// no pass writes, and the rows not yet decoded, read as zero. On the default
/// allocator the rows are zero pages, so an image whose data ends early
/// leaves the rows it never reached non-resident.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, nothing else borrows the info, and the
/// caller holds no value that needs a drop.
pub(crate) unsafe fn alloc_rows(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    height: usize,
    rowbytes: usize,
) -> *mut *mut u8 {
    let Some(table_bytes) = height.checked_mul(size_of::<*mut u8>()) else {
        fail(png_ptr, c"Out of memory");
    };
    // SAFETY: the caller's contract.
    let table = unsafe { alloc_zeroed(png_ptr, table_bytes) }.cast::<*mut u8>();
    if table.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: the caller's contract; the borrow ends with the closure.
    guard(|| unsafe { info_ptr.as_mut() }.map(|i| i.store_owned_rows(table, height)));
    for i in 0..height {
        // SAFETY: the caller's contract.
        let row = unsafe { alloc_zeroed(png_ptr, rowbytes) };
        if row.is_null() {
            fail(png_ptr, c"Out of memory");
        }
        // SAFETY: `table` holds `height` entries and `i` is below that.
        let slot = guard(|| unsafe { table.add(i) });
        // SAFETY: `slot` is valid for a write.
        guard(|| unsafe { slot.write(row) });
    }
    table
}
