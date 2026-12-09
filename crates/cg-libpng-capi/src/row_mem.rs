//! The reader's row buffers (design 5.5, stage 2b).
//!
//! The fence allocates the two buffers through the struct's hooks, at the
//! size the core computed (`RowReader::buffer_len`), as upstream does with
//! `png_malloc`. The core receives them as slices for the length of a call
//! and owns nothing. They are freed by `free_read_bufs`, outside `guard`,
//! when the reader starts again and when the struct is destroyed.

use crate::alloc::{alloc_base, free_base};
use crate::error::fail;
use crate::guard::guard;
use crate::state::PngStruct;
use crate::util::with as with_png;

/// What follows each row buffer, as upstream's `row_bytes + 48` leaves: a
/// user transform that writes a little past the row it was told about lands
/// in memory the library owns.
const SLACK: usize = 48;

/// The current row and the previous row of a read struct: plain data, no
/// `Drop`, so nothing leaks into a raise.
#[derive(Clone, Copy)]
pub(crate) struct RowBufs {
    row: *mut u8,
    prev: *mut u8,
    len: usize,
}

impl RowBufs {
    pub(crate) const NONE: RowBufs = RowBufs {
        row: std::ptr::null_mut(),
        prev: std::ptr::null_mut(),
        len: 0,
    };

    /// The addresses and the length, for the tests.
    #[cfg(test)]
    pub(crate) fn parts(&self) -> (usize, usize, usize) {
        (self.row as usize, self.prev as usize, self.len)
    }

    /// The row's first pixel byte, after the filter byte, from the block's
    /// own pointer: a pointer handed to a row callback stays good while the
    /// callback calls back in. NULL when there are no buffers.
    pub(crate) fn row_ptr(&self) -> *mut u8 {
        if self.row.is_null() || self.prev.is_null() || self.len == 0 {
            std::ptr::null_mut()
        } else {
            self.row.wrapping_add(1)
        }
    }

    /// The two buffers, the current row first. Both are empty until
    /// `alloc_read_bufs` has made them.
    ///
    /// # Safety
    /// The buffers are live (the fence does not free them for the length of
    /// the borrow) and no other reference to their bytes is live.
    pub(crate) unsafe fn slices(&mut self) -> (&mut [u8], &mut [u8]) {
        if self.row.is_null() || self.prev.is_null() {
            return (&mut [], &mut []);
        }
        // SAFETY: `row` names `len` live bytes, per the caller.
        let row = unsafe { std::slice::from_raw_parts_mut(self.row, self.len) };
        // SAFETY: `prev` is another block of `len` live bytes, per the caller.
        let prev = unsafe { std::slice::from_raw_parts_mut(self.prev, self.len) };
        (row, prev)
    }
}

/// Run `f` on the png_struct. The reference lives only for the call.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// Free the row buffers, through the hooks, which may raise.
///
/// # Safety
/// `png_ptr` is a live png_struct, and the caller holds no value that needs
/// a drop.
pub(crate) unsafe fn free_read_bufs(png_ptr: *mut PngStruct) {
    // One at a time, each taken out just before its free, so a free hook
    // that raises strands that buffer alone (design 5.5); `slices` is empty
    // while either is missing.
    let row = with(png_ptr, |p| {
        p.read.bufs.len = 0;
        std::mem::replace(&mut p.read.bufs.row, std::ptr::null_mut())
    });
    // SAFETY: `row` is NULL or a block from `alloc_base`.
    unsafe { free_base(png_ptr, row.cast()) };
    let prev = with(png_ptr, |p| {
        std::mem::replace(&mut p.read.bufs.prev, std::ptr::null_mut())
    });
    // SAFETY: as above.
    unsafe { free_base(png_ptr, prev.cast()) };
}

/// Replace the row buffers with two zeroed ones of `len` bytes: an error
/// "Out of memory" when the allocator refuses. Each is recorded as it is
/// made, so a raise between them leaves what `free_read_bufs` frees.
///
/// # Safety
/// As `free_read_bufs`.
pub(crate) unsafe fn alloc_read_bufs(png_ptr: *mut PngStruct, len: usize) {
    // SAFETY: the caller's contract.
    unsafe { free_read_bufs(png_ptr) };
    let Some(size) = len.checked_add(SLACK) else {
        fail(png_ptr, c"Out of memory");
    };
    // SAFETY: the caller's contract.
    let row = unsafe { alloc_base(png_ptr, size) }.cast::<u8>();
    if row.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: `row` is valid for `size` bytes.
    guard(|| unsafe { std::ptr::write_bytes(row, 0, size) });
    with(png_ptr, |p| {
        p.read.bufs.row = row;
        p.read.bufs.len = len;
    });
    // SAFETY: the caller's contract.
    let prev = unsafe { alloc_base(png_ptr, size) }.cast::<u8>();
    if prev.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: `prev` is valid for `size` bytes.
    guard(|| unsafe { std::ptr::write_bytes(prev, 0, size) });
    with(png_ptr, |p| p.read.bufs.prev = prev);
}
