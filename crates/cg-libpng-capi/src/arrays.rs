//! The png_info's palette, histogram and transparency arrays, and the
//! decoder's copies of the palette and transparency (design 5.5, stage 3).
//!
//! Each is one block of 256 entries from the struct's hooks, as upstream's
//! `png_calloc` and `png_malloc` make them: the info's, and a separate one
//! for the png_struct (so freeing the info's cannot leave the decoder's
//! dangling, design 4.4). The core records them (`Info::install_plte`,
//! `install_hist`, `set_trans`) and the fence allocates and frees, outside
//! `guard`. `RawExt` lends a block as a slice for the length of a call, through
//! `unsafe` methods: each call site says why the block is live and unaliased.

use std::ffi::{c_int, c_void};

use cg_libpng_core::info::{
    Color, FREE_HIST, FREE_PLTE, FREE_TRNS, MAX_PALETTE_LENGTH, SetRefusal, TransAlpha, Working,
};
use cg_libpng_core::stored::Raw;

use crate::alloc::free_base;
use crate::chunk_mem::alloc_zeroed;
use crate::error::{fail, raise_warning};
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct};

/// A block as a slice, for the length of a borrow.
///
/// `Raw` is plain data with public fields, `Copy`, and the fence frees the
/// block it names, so a slice made from it is only as good as the caller's
/// word that the block is still there: both methods are `unsafe`.
pub(crate) trait RawExt<T> {
    /// # Safety
    /// The block is live (the fence has not freed it, and does not for the
    /// length of the borrow) and no `&mut` to its items is live.
    unsafe fn as_slice(&self) -> &[T];
    /// # Safety
    /// The block is live (as for `as_slice`) and no other reference to its
    /// items, from this value or a copy of it, is live.
    unsafe fn as_mut_slice(&mut self) -> &mut [T];
}

impl<T> RawExt<T> for Raw<T> {
    unsafe fn as_slice(&self) -> &[T] {
        if self.ptr.is_null() {
            return &[];
        }
        // SAFETY: `ptr` names `len` items, live and unaliased by a `&mut`,
        // per the caller.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }

    unsafe fn as_mut_slice(&mut self) -> &mut [T] {
        if self.ptr.is_null() {
            return &mut [];
        }
        // SAFETY: `ptr` names `len` items, live and unaliased, per the caller.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

/// A zeroed block of `MAX_PALETTE_LENGTH` items of `T`. NULL when the
/// allocator refuses.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
unsafe fn alloc_array<T>(png_ptr: *mut PngStruct) -> Raw<T> {
    // SAFETY: the caller's contract.
    let ptr = unsafe { alloc_zeroed(png_ptr, MAX_PALETTE_LENGTH * size_of::<T>()) }.cast::<T>();
    Raw {
        ptr,
        len: if ptr.is_null() { 0 } else { MAX_PALETTE_LENGTH },
    }
}

/// Two arrays, or an error "Out of memory" with nothing left behind.
///
/// # Safety
/// As `alloc_array`.
unsafe fn alloc_pair<T>(png_ptr: *mut PngStruct) -> (Raw<T>, Raw<T>) {
    // SAFETY: the caller's contract.
    let first = unsafe { alloc_array::<T>(png_ptr) };
    if first.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    // SAFETY: as above.
    let second = unsafe { alloc_array::<T>(png_ptr) };
    if second.is_null() {
        // SAFETY: `first` is the block just made.
        unsafe { free_base(png_ptr, first.ptr.cast()) };
        fail(png_ptr, c"Out of memory");
    }
    (first, second)
}

/// `png_set_PLTE`'s storage: the palette into the info and the decoder.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live and distinct, and the caller holds no
/// value that needs a drop.
pub(crate) unsafe fn set_plte(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo, palette: &[Color]) {
    // The old palette of the info goes first, as `png_free_data` does.
    // SAFETY: the caller's contract.
    unsafe { crate::info_mem::free_info_data(png_ptr, info_ptr, FREE_PLTE, 0) };
    // SAFETY: as above.
    let (mut info_block, mut working_block) = unsafe { alloc_pair::<Color>(png_ptr) };
    let n = palette.len().min(MAX_PALETTE_LENGTH);
    guard(|| {
        for block in [&mut info_block, &mut working_block] {
            // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            if let Some(head) = unsafe { block.as_mut_slice() }.get_mut(..n) {
                head.copy_from_slice(&palette[..n]);
            }
        }
    });
    let old = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let p = unsafe { &mut *png_ptr };
        // SAFETY: `info_ptr` is live and a different object.
        let info = unsafe { &mut *info_ptr };
        let count = u16::try_from(n).unwrap_or(0);
        info.install_plte(&mut p.working, info_block, working_block, count)
    });
    // SAFETY: `old` is NULL or the decoder's old block.
    unsafe { free_base(png_ptr, old.ptr.cast()) };
}

/// `png_set_hIST`'s storage.
///
/// # Safety
/// As `set_plte`.
pub(crate) unsafe fn set_hist(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo, hist: &[u16]) {
    // SAFETY: the caller's contract.
    unsafe { crate::info_mem::free_info_data(png_ptr, info_ptr, FREE_HIST, 0) };
    // SAFETY: as above.
    let mut block = unsafe { alloc_array::<u16>(png_ptr) };
    if block.is_null() {
        // `png_malloc_warn`: a warning, and the histogram stays unset.
        crate::alloc::warn_out_of_memory(png_ptr);
        raise_warning(png_ptr, c"Insufficient memory for hIST chunk data");
        return;
    }
    let n = hist.len().min(MAX_PALETTE_LENGTH);
    guard(|| {
        // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        if let Some(head) = unsafe { block.as_mut_slice() }.get_mut(..n) {
            head.copy_from_slice(&hist[..n]);
        }
    });
    // SAFETY: `info_ptr` is live; the borrow ends with the closure.
    guard(|| unsafe { &mut *info_ptr }.install_hist(block));
}

/// `png_set_tRNS`'s storage. `alpha` is None for a NULL pointer, and
/// Some(None) for a count of no use. Returns the warning for the colour.
///
/// # Safety
/// As `set_plte`.
pub(crate) unsafe fn set_trns(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    alpha: Option<Option<&[u8]>>,
    num_trans: c_int,
    color: Option<cg_libpng_core::info::Color16>,
) -> Option<&'static std::ffi::CStr> {
    if alpha.is_some() {
        // SAFETY: the caller's contract.
        unsafe { crate::info_mem::free_info_data(png_ptr, info_ptr, FREE_TRNS, 0) };
    }
    let blocks = match alpha {
        Some(Some(values)) => {
            // SAFETY: as above.
            let (mut info_block, mut working_block) = unsafe { alloc_pair::<u8>(png_ptr) };
            let n = values.len().min(MAX_PALETTE_LENGTH);
            guard(|| {
                for block in [&mut info_block, &mut working_block] {
                    // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                    let all = unsafe { block.as_mut_slice() };
                    all.fill(0xff);
                    if let Some(head) = all.get_mut(..n) {
                        head.copy_from_slice(&values[..n]);
                    }
                }
            });
            TransAlpha::Copied {
                info: info_block,
                working: working_block,
            }
        }
        Some(None) => TransAlpha::Unusable,
        None => TransAlpha::Untouched,
    };
    let (warning, old) = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let p = unsafe { &mut *png_ptr };
        // SAFETY: `info_ptr` is live and a different object.
        let info = unsafe { &mut *info_ptr };
        let r = info.set_trans(&mut p.working, blocks, num_trans, color);
        crate::transforms::refresh_alpha_table(p);
        r
    });
    // SAFETY: `old` is NULL or the decoder's old block.
    unsafe { free_base(png_ptr, old.ptr.cast()) };
    warning.map(SetRefusal::text)
}

/// The blocks `png_free_data` frees for the arrays of `mask` the info owns;
/// the core forgets them afterwards.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, and the caller holds no value that
/// needs a drop.
pub(crate) unsafe fn free_arrays(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, mask: u32) {
    // One at a time, each taken out of the info just before its free, so a
    // free hook that raises strands that block alone (design 5.5, R2, R5).
    let take = |flag: u32, pick: fn(&mut PngInfo) -> *mut c_void| {
        guard(|| {
            // SAFETY: `info_ptr` is live; the borrow ends with the closure.
            let info = unsafe { &mut *info_ptr };
            if mask & info.free_me & flag != 0 {
                pick(info)
            } else {
                std::ptr::null_mut()
            }
        })
    };
    let palette = take(FREE_PLTE, |i| std::mem::take(&mut i.palette).ptr.cast());
    // SAFETY: NULL or a block a setter made; nothing droppable is live.
    unsafe { free_base(png_ptr, palette) };
    let hist = take(FREE_HIST, |i| std::mem::take(&mut i.hist).ptr.cast());
    // SAFETY: as above.
    unsafe { free_base(png_ptr, hist) };
    let trans = take(FREE_TRNS, |i| std::mem::take(&mut i.trans_alpha).ptr.cast());
    // SAFETY: as above.
    unsafe { free_base(png_ptr, trans) };
}

/// Free the decoder's palette and alpha copies, when the struct is
/// destroyed.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn free_working(png_ptr: *mut PngStruct) {
    // One at a time, each taken out of the struct just before its free, so a free hook that raises strands that block alone (design 5.5, R2).
    let palette: Raw<Color> = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let w: &mut Working = &mut unsafe { &mut *png_ptr }.working;
        std::mem::take(&mut w.palette)
    });
    // SAFETY: NULL or a block a setter made.
    unsafe { free_base(png_ptr, palette.ptr.cast()) };
    let alpha: Raw<u8> = guard(|| {
        // SAFETY: as above.
        let w: &mut Working = &mut unsafe { &mut *png_ptr }.working;
        std::mem::take(&mut w.trans_alpha)
    });
    // SAFETY: as above.
    unsafe { free_base(png_ptr, alpha.ptr.cast()) };
}

/// The decoder's palette when it had none (`png_set_quantize` on an image
/// without a PLTE): an owned block of 256 entries holding `palette`, which
/// is not the caller's pointer.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn adopt_working_palette(png_ptr: *mut PngStruct, palette: &[Color]) {
    // SAFETY: the caller's contract.
    let mut block = unsafe { alloc_array::<Color>(png_ptr) };
    if block.is_null() {
        fail(png_ptr, c"Out of memory");
    }
    guard(|| {
        let n = palette.len().min(MAX_PALETTE_LENGTH);
        // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        if let Some(head) = unsafe { block.as_mut_slice() }.get_mut(..n) {
            head.copy_from_slice(&palette[..n]);
        }
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        unsafe { &mut *png_ptr }.working.palette = block;
    });
}
