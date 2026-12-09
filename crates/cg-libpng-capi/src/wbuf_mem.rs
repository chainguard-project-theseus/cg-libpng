//! The writer's row, filter and compression buffers (design 5.5, stage 2c).
//!
//! Each is one block served by the struct's hooks, made by the fence at the
//! size the write setup computes, as upstream does with `png_malloc`. A
//! `Block` is a pointer and a length with no `Drop`, and lends its bytes
//! through the `unsafe` `as_slice` and `as_mut_slice`.
//! `free_write_bufs` frees them outside `guard`, when the struct is
//! destroyed; `fresh_block` frees the one it replaces.

use crate::alloc::{alloc_base, free_base};
use crate::error::fail;
use crate::guard::guard;
use crate::state::PngStruct;
use crate::util::with as with_png;

/// A hook-served block: plain data, so nothing leaks into a raise.
#[derive(Clone, Copy)]
pub(crate) struct Block {
    ptr: *mut u8,
    len: usize,
}

impl Block {
    pub(crate) const NONE: Block = Block {
        ptr: std::ptr::null_mut(),
        len: 0,
    };

    /// A block of `len` used bytes at `ptr`.
    pub(crate) fn of(ptr: *mut u8, len: usize) -> Block {
        Block { ptr, len }
    }

    #[cfg(test)]
    pub(crate) fn parts(&self) -> (usize, usize) {
        (self.ptr as usize, self.len)
    }
}

impl Block {
    /// The length in bytes; no memory is read.
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The address of the first byte, NULL when there is no block.
    pub(crate) fn as_ptr(&self) -> *const u8 {
        self.ptr
    }

    pub(crate) fn as_mut_ptr(&mut self) -> *mut u8 {
        self.ptr
    }

    /// The block's bytes.
    ///
    /// # Safety
    /// The block is live (the fence does not replace or free it for the
    /// length of the borrow) and no `&mut` to its bytes is live.
    pub(crate) unsafe fn as_slice(&self) -> &[u8] {
        if self.ptr.is_null() {
            return &[];
        }
        // SAFETY: `ptr` names `len` live bytes, per the caller.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    /// The block's bytes, mutable.
    ///
    /// # Safety
    /// The block is live (as for `as_slice`) and no other reference to its
    /// bytes, from this value or a copy of it, is live.
    pub(crate) unsafe fn as_mut_slice(&mut self) -> &mut [u8] {
        if self.ptr.is_null() {
            return &mut [];
        }
        // SAFETY: `ptr` names `len` live bytes, unaliased, per the caller.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

/// The writer's blocks.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    /// The row being built, filter byte first.
    Row,
    /// The previous row, when a filter needs it.
    Prev,
    /// The filtered row with its filter byte.
    Filtered,
    /// One IDAT chunk of compressed output.
    Z,
}

const SLOTS: [Slot; 4] = [Slot::Row, Slot::Prev, Slot::Filtered, Slot::Z];

fn slot(p: &mut PngStruct, which: Slot) -> &mut Block {
    match which {
        Slot::Row => &mut p.write.row_buf,
        Slot::Prev => &mut p.write.prev_row,
        Slot::Filtered => &mut p.write.filtered,
        Slot::Z => &mut p.write.zbuffer,
    }
}

fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// Free one block, through the hooks, which may raise.
///
/// # Safety
/// `png_ptr` is a live write struct, and the caller holds no value that
/// needs a drop.
unsafe fn free_block(png_ptr: *mut PngStruct, which: Slot) {
    let old = with(png_ptr, |p| std::mem::replace(slot(p, which), Block::NONE));
    // SAFETY: `old.ptr` is NULL or a block from `alloc_base`.
    unsafe { free_base(png_ptr, old.ptr.cast()) };
}

/// Free the IDAT buffer, as `png_set_compression_buffer_size` does when the
/// size changes.
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn free_z(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract.
    unsafe { free_block(png_ptr, Slot::Z) };
}

/// Free all the blocks.
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn free_write_bufs(png_ptr: *mut PngStruct) {
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for which in SLOTS.iter().copied() {
        // SAFETY: the caller's contract.
        unsafe { free_block(png_ptr, which) };
    }
    // SAFETY: the caller's contract.
    unsafe { free_pieces(png_ptr) };
    // SAFETY: the caller's contract.
    unsafe { free_writing(png_ptr) };
}

/// Replace a block with a zeroed one of `size` bytes: an error "Out of
/// memory" when the allocator refuses, as `png_malloc` raises it.
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn fresh_block(png_ptr: *mut PngStruct, which: Slot, size: usize) {
    // SAFETY: the caller's contract.
    unsafe { free_block(png_ptr, which) };
    let n = size.max(1);
    // SAFETY: the caller's contract.
    let ptr = unsafe { alloc_base(png_ptr, n) }.cast::<u8>();
    if ptr.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: `ptr` is valid for `n` bytes.
    guard(|| unsafe { std::ptr::write_bytes(ptr, 0, n) });
    with(png_ptr, |p| *slot(p, which) = Block { ptr, len: size });
}

/// The start of every piece: the next piece, and the bytes used of this
/// one. The data follows, `zbuffer_size` bytes of room.
#[repr(C)]
#[derive(Clone, Copy)]
struct Header {
    next: *mut u8,
    used: usize,
}

pub(crate) const HEADER: usize = size_of::<Header>();

/// One piece of compressed text: a pointer to its header, plain data.
#[derive(Clone, Copy)]
pub(crate) struct Piece(*mut u8);

impl Piece {
    /// The piece at `ptr`.
    ///
    /// # Safety
    /// `ptr` is a node `push_piece` made, live while the `Piece` is used.
    pub(crate) unsafe fn of(ptr: *mut u8) -> Piece {
        Piece(ptr)
    }

    fn header(self) -> Header {
        // SAFETY: a `Piece` is a live node of at least `HEADER` bytes. The
        // hooks give memory aligned for any C object (lifecycle.rs relies on
        // that for the structs), but this read does not, and reads unaligned.
        guard(|| unsafe { self.0.cast::<Header>().read_unaligned() })
    }

    fn set_header(self, h: Header) {
        // SAFETY: as `header`.
        guard(|| unsafe { self.0.cast::<Header>().write_unaligned(h) });
    }

    /// The node's address, as `free_written` takes it.
    pub(crate) fn as_ptr(self) -> *mut u8 {
        self.0
    }

    /// The next piece, if any.
    pub(crate) fn next(self) -> Option<Piece> {
        let n = self.header().next;
        (!n.is_null()).then_some(Piece(n))
    }

    /// The used bytes, as a block.
    pub(crate) fn data(self) -> Block {
        // SAFETY: the data begins `HEADER` bytes in and the node holds
        // `HEADER` bytes and more; `used` is at most the room.
        let at = guard(|| unsafe { self.0.add(HEADER) });
        Block::of(at, self.header().used)
    }

    /// The whole room of a piece, for `deflate` to fill.
    pub(crate) fn room(self, size: usize) -> Block {
        // SAFETY: as `data`.
        let at = guard(|| unsafe { self.0.add(HEADER) });
        Block::of(at, size)
    }

    pub(crate) fn set_used(self, used: usize) {
        let h = self.header();
        self.set_header(Header { used, ..h });
    }
}

/// A zeroed piece with `size` bytes of room, from the hooks, linked at the
/// end of the list. None when the allocator refuses; nothing is raised.
///
/// # Safety
/// `png_ptr` is a live write struct, and the caller holds no value that
/// needs a drop.
pub(crate) unsafe fn push_piece(png_ptr: *mut PngStruct, size: usize) -> Option<Piece> {
    let n = HEADER.checked_add(size.max(1))?;
    // SAFETY: the caller's contract.
    let ptr = unsafe { alloc_base(png_ptr, n) }.cast::<u8>();
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `ptr` is valid for `n` bytes.
    guard(|| unsafe { std::ptr::write_bytes(ptr, 0, n) });
    let piece = Piece(ptr);
    with(png_ptr, |p| {
        if p.write.pieces_head.is_null() {
            p.write.pieces_head = ptr;
        } else {
            let tail = Piece(p.write.pieces_tail);
            let h = tail.header();
            tail.set_header(Header { next: ptr, ..h });
        }
        p.write.pieces_tail = ptr;
    });
    Some(piece)
}

/// A zeroed node with `size` bytes of room, from the hooks, for the data a
/// chunk builder fills (the core sizes and fills it, design 5.5): linked
/// at the front of `pieces_writing` as a chain of one, so a chunk the write
/// callback writes in the meantime leaves it alone and a raise leaves it
/// for the destroy. Its room is `room(size)`; `free_written(node, node)`
/// frees it once its chunk is written. An error "Out of memory" when the
/// allocator refuses, as `png_malloc` raises it (ABI-016).
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn push_writing(png_ptr: *mut PngStruct, size: usize) -> Piece {
    let Some(n) = HEADER.checked_add(size.max(1)) else {
        fail(png_ptr, c"Out of memory");
    };
    // SAFETY: the caller's contract.
    let ptr = unsafe { alloc_base(png_ptr, n) }.cast::<u8>();
    if ptr.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: `ptr` is valid for `n` bytes.
    guard(|| unsafe { std::ptr::write_bytes(ptr, 0, n) });
    let node = Piece(ptr);
    let older = with(png_ptr, |p| p.write.pieces_writing);
    node.set_header(Header {
        next: older,
        used: size,
    });
    with(png_ptr, |p| p.write.pieces_writing = ptr);
    node
}

/// The pieces of a chunk about to be written: the chain moves from
/// `pieces_head` to the front of `pieces_writing`, so a compressed chunk the
/// write callback writes in the meantime finds no pieces to free. Returns
/// the chain's first and last node, NULL when there are none.
pub(crate) fn detach_pieces(png_ptr: *mut PngStruct) -> (*mut u8, *mut u8) {
    let (head, tail, older) = with(png_ptr, |p| {
        let head = std::mem::replace(&mut p.write.pieces_head, std::ptr::null_mut());
        let tail = std::mem::replace(&mut p.write.pieces_tail, std::ptr::null_mut());
        (head, tail, p.write.pieces_writing)
    });
    if head.is_null() {
        return (head, tail);
    }
    let last = Piece(tail);
    let h = last.header();
    last.set_header(Header { next: older, ..h });
    with(png_ptr, |p| p.write.pieces_writing = head);
    (head, tail)
}

/// The node after `piece` within a chain `detach_pieces` returned, whose
/// last node is `tail`: None after the last.
pub(crate) fn next_in_chain(piece: Piece, tail: *mut u8) -> Option<Piece> {
    if piece.0 == tail { None } else { piece.next() }
}

/// Free a chain `detach_pieces` returned, once its chunk is written. Chunks
/// nest, so it is at the front of `pieces_writing`; if it is not (a raise
/// left another), it stays for the destroy.
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn free_written(png_ptr: *mut PngStruct, head: *mut u8, tail: *mut u8) {
    if head.is_null() || with(png_ptr, |p| p.write.pieces_writing) != head {
        return;
    }
    // One node at a time, each taken off the front of `pieces_writing` just before its free, so a free hook that raises strands that node alone and destroy finds the rest (design 5.5, R2). The tail's `next` is the older chain, which is left at the front once the tail is freed.
    let mut at = head;
    loop {
        let next = Piece(at).header().next;
        with(png_ptr, |p| p.write.pieces_writing = next);
        // SAFETY: `at` is a node of the chain, from `push_piece`.
        unsafe { free_base(png_ptr, at.cast()) };
        if at == tail {
            break;
        }
        at = next;
    }
}

/// Free every chain left in `pieces_writing`, one node at a time.
///
/// # Safety
/// As `free_block`.
unsafe fn free_writing(png_ptr: *mut PngStruct) {
    loop {
        let head = with(png_ptr, |p| p.write.pieces_writing);
        if head.is_null() {
            break;
        }
        let next = Piece(head).header().next;
        with(png_ptr, |p| p.write.pieces_writing = next);
        // SAFETY: `head` is a node from `push_piece`.
        unsafe { free_base(png_ptr, head.cast()) };
    }
}

/// Free the compressed text's pieces, one at a time, through the hooks,
/// which may raise: only a plain `Piece` is live across each call.
///
/// # Safety
/// As `free_block`.
pub(crate) unsafe fn free_pieces(png_ptr: *mut PngStruct) {
    loop {
        let head = with(png_ptr, |p| p.write.pieces_head);
        if head.is_null() {
            break;
        }
        let next = Piece(head).header().next;
        with(png_ptr, |p| {
            p.write.pieces_head = next;
            if next.is_null() {
                p.write.pieces_tail = std::ptr::null_mut();
            }
        });
        // SAFETY: `head` is a node from `push_piece`.
        unsafe { free_base(png_ptr, head.cast()) };
    }
    with(png_ptr, |p| p.write.compressed_len = 0);
}
