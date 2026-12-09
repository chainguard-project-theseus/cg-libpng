//! The reader's chunk buffer (design 5.5, stage 2b): `png_read_buffer`.
//!
//! One block, served by the struct's hooks, that holds the chunk being
//! handled. It only grows: when a chunk needs more, the old block is freed
//! and a larger one made, as upstream does. The core never sees it; the
//! handlers get a pointer, and `ChunkBuf::bytes` lends a slice for a call.

use crate::alloc::{alloc_base, free_base};
use crate::guard::guard;
use crate::state::PngStruct;
use crate::util::with as with_png;

/// Pointer and length of the block: plain data, no `Drop`.
#[derive(Clone, Copy)]
pub(crate) struct ChunkBuf {
    ptr: *mut u8,
    len: usize,
}

impl ChunkBuf {
    pub(crate) const NONE: ChunkBuf = ChunkBuf {
        ptr: std::ptr::null_mut(),
        len: 0,
    };

    /// The block's bytes; empty when there is none.
    ///
    /// # Safety
    /// The block is live for `'a` (the fence neither grows nor frees it) and
    /// no `&mut` to its bytes is live.
    pub(crate) unsafe fn bytes<'a>(&self) -> &'a [u8] {
        if self.ptr.is_null() {
            return &[];
        }
        // SAFETY: `ptr` names `len` live bytes, per the caller.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    /// A block of `len` bytes, for `replace_chunk_buf`.
    pub(crate) fn of(ptr: *mut u8, len: usize) -> ChunkBuf {
        ChunkBuf { ptr, len }
    }

    pub(crate) fn ptr(&self) -> *mut u8 {
        self.ptr
    }

    #[cfg(test)]
    pub(crate) fn parts(&self) -> (usize, usize) {
        (self.ptr as usize, self.len)
    }
}

fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// The reader's hook-served blocks.
#[derive(Clone, Copy)]
pub(crate) enum Slot {
    /// `png_read_buffer`: the chunk being handled.
    Chunk,
    /// The entries of an sPLT chunk while it is stored.
    Scratch,
    /// The data of the unknown chunk being handled.
    Unknown,
}

fn slot(p: &mut PngStruct, which: Slot) -> &mut ChunkBuf {
    match which {
        Slot::Chunk => &mut p.read.chunk_buf,
        Slot::Scratch => &mut p.read.scratch,
        Slot::Unknown => &mut p.read.unknown_buf,
    }
}

/// Free a block, through the hooks, which may raise.
///
/// # Safety
/// `png_ptr` is a live png_struct, and the caller holds no value that needs
/// a drop.
pub(crate) unsafe fn free_slot(png_ptr: *mut PngStruct, which: Slot) {
    let old = with(png_ptr, |p| {
        if let Slot::Unknown = which {
            // What `unknown_chunk.data` holds is the block, as upstream frees
            // it: the user chunk callback may have taken it (NULL) or put
            // another there, and may have raised before returning.
            let data = std::mem::replace(&mut p.read.unknown_chunk.data, std::ptr::null_mut());
            p.read.unknown_buf = ChunkBuf::NONE;
            return ChunkBuf::of(data, 1);
        }
        std::mem::replace(slot(p, which), ChunkBuf::NONE)
    });
    // SAFETY: `old.ptr` is NULL or a block from `alloc_base`.
    unsafe { free_base(png_ptr, old.ptr.cast()) };
}

/// Free the chunk buffer.
///
/// # Safety
/// As `free_slot`.
pub(crate) unsafe fn free_chunk_buf(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract.
    unsafe { free_slot(png_ptr, Slot::Chunk) };
}

/// Free the block, then make a zeroed one of `n` bytes in its place. NULL
/// when the allocator refuses.
///
/// # Safety
/// As `free_slot`.
pub(crate) unsafe fn fresh_slot(png_ptr: *mut PngStruct, which: Slot, n: usize) -> *mut u8 {
    // SAFETY: the caller's contract.
    unsafe { free_slot(png_ptr, which) };
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_zeroed(png_ptr, n) };
    if !block.is_null() {
        with(png_ptr, |p| {
            *slot(p, which) = ChunkBuf::of(block, n.max(1));
            if let Slot::Unknown = which {
                p.read.unknown_chunk.data = block;
            }
        });
    }
    block
}

/// What `read_unknown_block` clears and reads at a time: a chunk of this
/// size or less is one read, as it is upstream.
const UNKNOWN_PIECE: usize = 64 * 1024;

/// Make the unknown-chunk block of `n` bytes, with no byte written:
/// `read_unknown_block` clears each part as it fills it. NULL when the
/// allocator refuses.
///
/// # Safety
/// As `free_slot`, and the unknown slot is empty (`free_slot` ran). The
/// caller reads no byte of the block that `read_unknown_block` has not
/// filled.
pub(crate) unsafe fn fresh_unknown_block(png_ptr: *mut PngStruct, n: usize) -> *mut u8 {
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_base(png_ptr, n.max(1)) }.cast::<u8>();
    if !block.is_null() {
        with(png_ptr, |p| {
            p.read.unknown_buf = ChunkBuf::of(block, n.max(1));
            p.read.unknown_chunk.data = block;
        });
    }
    block
}

/// Read `n` bytes of the chunk into `block`, from `fresh_unknown_block`, in
/// pieces of `UNKNOWN_PIECE`, each cleared just before it is filled, so that
/// a stream that ends early costs what arrived and no byte is read before it
/// is written. The CRC runs over each piece.
///
/// # Safety
/// `png_ptr` is a live read struct, `block` is `n` bytes from
/// `fresh_unknown_block`, and nothing has been read into it.
pub(crate) unsafe fn read_unknown_block(png_ptr: *mut PngStruct, block: *mut u8, n: usize) {
    let mut done = 0;
    while done < n {
        let piece = (n - done).min(UNKNOWN_PIECE);
        // Inside the block: `done + piece <= n`.
        let at = block.wrapping_add(done);
        // SAFETY: `at` is valid for `piece` bytes.
        guard(|| unsafe { std::ptr::write_bytes(at, 0, piece) });
        // SAFETY: the piece is cleared and the caller's contract.
        unsafe { crate::read::crc_read(png_ptr, at, piece) };
        done += piece;
    }
}

/// Give up the chunk buffer to the caller, who keeps it: upstream's
/// `png_ptr->read_buffer = NULL; /*steal*/`. NULL when there is none.
pub(crate) fn take_chunk_buf(png_ptr: *mut PngStruct) -> *mut u8 {
    with(png_ptr, |p| {
        std::mem::replace(&mut p.read.chunk_buf, ChunkBuf::NONE).ptr
    })
}

/// `png_read_buffer`: room for `n` bytes, which only grows; the old
/// contents are not kept when it does. NULL when the allocator refuses.
///
/// # Safety
/// As `free_chunk_buf`.
pub(crate) unsafe fn chunk_buf(png_ptr: *mut PngStruct, n: usize) -> *mut u8 {
    let have = with(png_ptr, |p| p.read.chunk_buf);
    if !have.ptr.is_null() && n <= have.len {
        return have.ptr;
    }
    // SAFETY: the caller's contract.
    unsafe { free_chunk_buf(png_ptr) };
    let size = n.max(1);
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_base(png_ptr, size) }.cast::<u8>();
    if block.is_null() {
        return block;
    }
    // SAFETY: `block` is valid for `size` bytes.
    guard(|| unsafe { std::ptr::write_bytes(block, 0, size) });
    with(png_ptr, |p| p.read.chunk_buf = ChunkBuf::of(block, size));
    block
}

/// Allocate a zeroed block of `size` bytes for the caller to fill and hand
/// to `ChunkBuf::of`. NULL when the allocator refuses.
///
/// # Safety
/// As `free_chunk_buf`.
pub(crate) unsafe fn alloc_zeroed(png_ptr: *mut PngStruct, size: usize) -> *mut u8 {
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_base(png_ptr, size.max(1)) }.cast::<u8>();
    if !block.is_null() {
        // SAFETY: `block` is valid for `size.max(1)` bytes.
        guard(|| unsafe { std::ptr::write_bytes(block, 0, size.max(1)) });
    }
    block
}
