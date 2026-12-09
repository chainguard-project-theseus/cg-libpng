//! The png_info's eXIf, iCCP, pCAL and sCAL chunks (design 5.5, stage 3).
//!
//! Each is a handful of blocks from the struct's hooks: the eXIf data, the
//! iCCP name and profile, the pCAL purpose, units, parameter table and one
//! string per parameter, and the sCAL width and height. The setters copy
//! first, because the caller's pointers may point into the info's own data
//! (a getter's result passed back to the setter), then free the old chunk
//! and record the new one. A refused allocation frees what the setter made
//! and keeps the old chunk. The core records the blocks (`Info::store_*`);
//! the fence allocates and frees, outside `guard`.

use std::ffi::{CStr, c_char};

use cg_libpng_core::info::{FREE_EXIF, FREE_ICCP, FREE_PCAL, FREE_SCAL, Iccp, Pcal, Scal};
use cg_libpng_core::stored::Raw;

use crate::alloc::{free_base, warn_out_of_memory};
use crate::arrays::RawExt;
use crate::chunk_mem::alloc_zeroed;
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct};

/// Bytes named by a pointer and a length, with no reference to them. A setter
/// takes these, not a `&[u8]`, because the bytes may be the chunk it replaces
/// (`png_set_eXIf_1(info, n, exif)` with what `png_get_eXIf_1` gave): a
/// reference passed as an argument must stay valid for the whole call, and
/// the call frees the old chunk.
#[derive(Clone, Copy)]
pub(crate) struct Bytes {
    ptr: *const u8,
    len: usize,
}

impl Bytes {
    /// # Safety
    /// `ptr` is readable for `len` bytes until the setter has copied them.
    pub(crate) unsafe fn new(ptr: *const u8, len: usize) -> Bytes {
        Bytes { ptr, len }
    }

    /// The bytes of a slice the caller holds.
    pub(crate) fn of(s: &[u8]) -> Bytes {
        Bytes {
            ptr: s.as_ptr(),
            len: s.len(),
        }
    }

    pub(crate) fn len(self) -> usize {
        self.len
    }

    /// # Safety
    /// The bytes are still readable: the setter has not freed the old chunk.
    pub(crate) unsafe fn as_slice<'a>(self) -> &'a [u8] {
        if self.len == 0 {
            return &[];
        }
        // SAFETY: readable for `len` bytes, per the caller.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

/// A block holding `src`, and a NUL after it when `nul` is set. NULL (a
/// `Raw::NONE`) when the allocator refuses.
///
/// # Safety
/// `png_ptr` is live, the caller holds no value that needs a drop, and `src`
/// is readable.
unsafe fn copy_block(png_ptr: *mut PngStruct, src: Bytes, nul: bool) -> Raw<u8> {
    let size = src.len + usize::from(nul);
    // SAFETY: the caller's contract.
    let ptr = unsafe { alloc_zeroed(png_ptr, size) };
    if ptr.is_null() {
        return Raw::NONE;
    }
    if src.len > 0 {
        // SAFETY: `ptr` is valid for `size >= src.len` bytes, a block just
        // made, and `src` is readable for `src.len` bytes, per the caller.
        guard(|| unsafe { std::ptr::copy_nonoverlapping(src.ptr, ptr, src.len) });
    }
    Raw { ptr, len: size }
}

fn on_info<R>(info_ptr: *mut PngInfo, f: impl FnOnce(&mut PngInfo) -> R) -> R {
    // SAFETY: the callers pass a live png_info that nothing else borrows.
    guard(|| f(unsafe { &mut *info_ptr }))
}

// ------------------------------------------------------------- the slots

/// Which chunk of a kind: the info's own, or its spare (a chunk a setter is
/// building or freeing).
#[derive(Clone, Copy)]
enum Slot {
    Live,
    Spare,
}

fn exif_at(i: &mut PngInfo, s: Slot) -> &mut Raw<u8> {
    match s {
        Slot::Live => &mut i.exif,
        Slot::Spare => &mut i.spare_exif,
    }
}

fn iccp_at(i: &mut PngInfo, s: Slot) -> &mut Option<Iccp> {
    match s {
        Slot::Live => &mut i.iccp,
        Slot::Spare => &mut i.spare_iccp,
    }
}

fn pcal_at(i: &mut PngInfo, s: Slot) -> &mut Option<Pcal> {
    match s {
        Slot::Live => &mut i.pcal,
        Slot::Spare => &mut i.spare_pcal,
    }
}

fn scal_at(i: &mut PngInfo, s: Slot) -> &mut Option<Scal> {
    match s {
        Slot::Live => &mut i.scal,
        Slot::Spare => &mut i.spare_scal,
    }
}

/// Take one block out of the info, then free it. A free hook that raises
/// strands that block alone; the others stay where the next free finds
/// them (design 5.5, R2 and R5).
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, the caller holds no value that needs
/// a drop, and `take` returns NULL or a block a setter made.
unsafe fn free_one(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    take: impl FnOnce(&mut PngInfo) -> *mut u8,
) {
    let block = on_info(info_ptr, take);
    // SAFETY: the caller's contract.
    unsafe { free_base(png_ptr, block.cast()) };
}

/// Free the eXIf block of `slot`.
///
/// # Safety
/// As `free_one`.
unsafe fn free_exif(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, slot: Slot) {
    // SAFETY: the caller's contract.
    unsafe { free_one(png_ptr, info_ptr, |i| std::mem::take(exif_at(i, slot)).ptr) };
}

/// Free the iCCP blocks of `slot`, the name first.
///
/// # Safety
/// As `free_one`.
unsafe fn free_iccp(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, slot: Slot) {
    let field = |pick: fn(&mut Iccp) -> &mut Raw<u8>| {
        move |i: &mut PngInfo| {
            iccp_at(i, slot)
                .as_mut()
                .map_or(std::ptr::null_mut(), |c| std::mem::take(pick(c)).ptr)
        }
    };
    // SAFETY: the caller's contract.
    unsafe { free_one(png_ptr, info_ptr, field(|c| &mut c.name)) };
    // SAFETY: as above.
    unsafe { free_one(png_ptr, info_ptr, field(|c| &mut c.profile)) };
    on_info(info_ptr, |i| *iccp_at(i, slot) = None);
}

/// Free the pCAL blocks of `slot`: the parameters, their table, the purpose
/// and the units.
///
/// # Safety
/// As `free_one`.
unsafe fn free_pcal(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, slot: Slot) {
    // The parameters only: the table's last entry is the NULL that ends it,
    // and libpng frees `i < nparams` (png.c:553-554).
    let count = on_info(info_ptr, |i| {
        pcal_at(i, slot).map_or(0, |p| p.nparams.min(p.table.len))
    });
    for k in 0..count {
        // Entry `k` of the table, cleared; the table stays.
        let take_entry = |i: &mut PngInfo| {
            pcal_at(i, slot).as_mut().map_or(std::ptr::null_mut(), |p| {
                // SAFETY: the table is live: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { p.table.as_mut_slice() }
                    .get_mut(k)
                    .map_or(std::ptr::null_mut(), |e| {
                        std::mem::replace(e, std::ptr::null_mut()).cast()
                    })
            })
        };
        // SAFETY: the caller's contract.
        unsafe { free_one(png_ptr, info_ptr, take_entry) };
    }
    let field = |pick: fn(&mut Pcal) -> *mut u8| {
        move |i: &mut PngInfo| pcal_at(i, slot).as_mut().map_or(std::ptr::null_mut(), pick)
    };
    let table = field(|p| std::mem::take(&mut p.table).ptr.cast());
    // SAFETY: as above.
    unsafe { free_one(png_ptr, info_ptr, table) };
    let purpose = field(|p| std::mem::take(&mut p.purpose).ptr);
    // SAFETY: as above.
    unsafe { free_one(png_ptr, info_ptr, purpose) };
    let units = field(|p| std::mem::take(&mut p.units).ptr);
    // SAFETY: as above.
    unsafe { free_one(png_ptr, info_ptr, units) };
    on_info(info_ptr, |i| *pcal_at(i, slot) = None);
}

/// Free the sCAL blocks of `slot`, the width first.
///
/// # Safety
/// As `free_one`.
unsafe fn free_scal(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, slot: Slot) {
    let field = |pick: fn(&mut Scal) -> &mut Raw<u8>| {
        move |i: &mut PngInfo| {
            scal_at(i, slot)
                .as_mut()
                .map_or(std::ptr::null_mut(), |c| std::mem::take(pick(c)).ptr)
        }
    };
    // SAFETY: the caller's contract.
    unsafe { free_one(png_ptr, info_ptr, field(|c| &mut c.width)) };
    // SAFETY: as above.
    unsafe { free_one(png_ptr, info_ptr, field(|c| &mut c.height)) };
    on_info(info_ptr, |i| *scal_at(i, slot) = None);
}

// ------------------------------------------------------------------ eXIf

/// Copy `data` into a new eXIf block and replace the old chunk with it.
/// False when the allocator refuses; the old chunk stays.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live and distinct, and the caller holds no
/// value that needs a drop.
pub(crate) unsafe fn set_exif(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    data: Bytes,
) -> bool {
    // No spare is left from an earlier call: the only block, the old one, is
    // taken out of the spare before its free, raise or not.
    // SAFETY: the caller's contract.
    let block = unsafe { copy_block(png_ptr, data, false) };
    if block.is_null() {
        warn_out_of_memory(png_ptr);
        return false;
    }
    on_info(info_ptr, |i| {
        i.spare_exif = block;
        i.swap_in_exif(data.len());
    });
    // The old chunk, which is the spare now.
    // SAFETY: as above.
    unsafe { free_exif(png_ptr, info_ptr, Slot::Spare) };
    true
}

// ------------------------------------------------------------------ iCCP

/// Copy the name (with its NUL) and profile into new blocks and replace the
/// old chunk. Err is the message of a refused allocation; the old chunk
/// stays.
///
/// # Safety
/// As `set_exif`.
pub(crate) unsafe fn set_iccp(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    name: Bytes,
    profile: Bytes,
) -> Result<(), &'static CStr> {
    // SAFETY: the caller's contract.
    unsafe { free_iccp(png_ptr, info_ptr, Slot::Spare) };
    // SAFETY: as above.
    let name_block = unsafe { copy_block(png_ptr, name, false) };
    if name_block.is_null() {
        warn_out_of_memory(png_ptr);
        return Err(c"Insufficient memory to process iCCP chunk");
    }
    // The new chunk is built in the spare, where a raise leaves it findable.
    on_info(info_ptr, |i| {
        i.spare_iccp = Some(Iccp {
            name: name_block,
            profile: Raw::NONE,
        });
    });
    // SAFETY: as above.
    let profile_block = unsafe { copy_block(png_ptr, profile, false) };
    if profile_block.is_null() {
        // SAFETY: as above.
        unsafe { free_iccp(png_ptr, info_ptr, Slot::Spare) };
        warn_out_of_memory(png_ptr);
        return Err(c"Insufficient memory to process iCCP profile");
    }
    on_info(info_ptr, |i| {
        if let Some(c) = i.spare_iccp.as_mut() {
            c.profile = Raw {
                len: profile.len(),
                ..profile_block
            };
        }
        i.swap_in_iccp();
    });
    // SAFETY: as above.
    unsafe { free_iccp(png_ptr, info_ptr, Slot::Spare) };
    Ok(())
}

/// The iCCP reader's store, as `png_handle_iCCP` does it: the info's iCCP
/// goes (`png_free_data(PNG_FREE_ICCP)`), the name (with its NUL) is copied
/// into a block from the hooks with no warning (`png_malloc_base`), and the
/// chunk buffer, which holds the `profile_len` bytes of the profile, becomes
/// the info's. Err "out of memory" when the name's block is refused; the
/// profile stays in the chunk buffer.
///
/// # Safety
/// As `set_exif`, and the chunk buffer holds the profile.
pub(crate) unsafe fn steal_iccp(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    name: Bytes,
    profile_len: usize,
) -> Result<(), &'static CStr> {
    // SAFETY: the caller's contract.
    unsafe { crate::chunks::png_free_data(png_ptr, info_ptr, FREE_ICCP, 0) };
    // SAFETY: as above.
    let name_block = unsafe { copy_block(png_ptr, name, false) };
    if name_block.is_null() {
        return Err(c"out of memory");
    }
    let profile = crate::chunk_mem::take_chunk_buf(png_ptr);
    on_info(info_ptr, |i| {
        i.store_iccp(Iccp {
            name: name_block,
            profile: Raw {
                ptr: profile,
                len: profile_len,
            },
        });
    });
    Ok(())
}

// ------------------------------------------------------------------ pCAL

/// How a pCAL setter failed.
pub(crate) enum PcalFailure {
    /// Reported as a chunk error (`png_chunk_report`).
    Report(&'static CStr),
    /// A warning.
    Warn(&'static CStr),
}

/// Copy the pCAL strings into new blocks, with the table of parameters, and
/// replace the old chunk. A refused allocation frees what was made and keeps
/// the old chunk.
///
/// # Safety
/// As `set_exif`.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn set_pcal(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    purpose: Bytes,
    x0: i32,
    x1: i32,
    kind: u8,
    units: Bytes,
    params: &[&[u8]],
) -> Result<(), PcalFailure> {
    // SAFETY: the caller's contract.
    unsafe { free_pcal(png_ptr, info_ptr, Slot::Spare) };
    // SAFETY: as above.
    let purpose_block = unsafe { copy_block(png_ptr, purpose, true) };
    if purpose_block.is_null() {
        warn_out_of_memory(png_ptr);
        return Err(PcalFailure::Report(c"Insufficient memory for pCAL purpose"));
    }
    // The new chunk is built in the spare, where a raise leaves it findable.
    on_info(info_ptr, |i| {
        i.spare_pcal = Some(Pcal {
            purpose: purpose_block,
            units: Raw::NONE,
            x0,
            x1,
            kind,
            nparams: params.len(),
            table: Raw::NONE,
        });
    });
    // A refusal from here on frees the spare, then warns.
    let refused = |message: &'static CStr| {
        // SAFETY: as above.
        unsafe { free_pcal(png_ptr, info_ptr, Slot::Spare) };
        warn_out_of_memory(png_ptr);
        Err(PcalFailure::Warn(message))
    };
    // SAFETY: as above.
    let units_block = unsafe { copy_block(png_ptr, units, true) };
    if units_block.is_null() {
        return refused(c"Insufficient memory for pCAL units");
    }
    on_info(info_ptr, |i| {
        if let Some(p) = i.spare_pcal.as_mut() {
            p.units = units_block;
        }
    });
    let entries = params.len() + 1;
    // SAFETY: as above.
    let table_at = unsafe { alloc_zeroed(png_ptr, entries * size_of::<*mut c_char>()) };
    if table_at.is_null() {
        return refused(c"Insufficient memory for pCAL params");
    }
    on_info(info_ptr, |i| {
        if let Some(p) = i.spare_pcal.as_mut() {
            p.table = Raw {
                ptr: table_at.cast::<*mut c_char>(),
                len: entries,
            };
        }
    });
    for (k, param) in params.iter().enumerate() {
        // SAFETY: as above.
        let string = unsafe { copy_block(png_ptr, Bytes::of(param), true) };
        if string.is_null() {
            return refused(c"Insufficient memory for pCAL parameter");
        }
        on_info(info_ptr, |i| {
            if let Some(p) = i.spare_pcal.as_mut()
                // SAFETY: the table is live: the fence frees it only outside this call, and nothing else borrows its items.
                && let Some(slot) = unsafe { p.table.as_mut_slice() }.get_mut(k)
            {
                *slot = string.ptr.cast();
            }
        });
    }
    on_info(info_ptr, PngInfo::swap_in_pcal);
    // SAFETY: as above.
    unsafe { free_pcal(png_ptr, info_ptr, Slot::Spare) };
    Ok(())
}

/// The parameter strings of a stored pCAL, each with its NUL, in the first
/// `n` of the array's entries (a pCAL has at most 255).
///
/// # Safety
/// `pcal` is the info's stored chunk: its table holds `nparams` live
/// NUL-terminated blocks `set_pcal` made, none of them borrowed mutably.
pub(crate) unsafe fn pcal_params(pcal: &Pcal) -> ([&[u8]; 255], usize) {
    let mut out: [&[u8]; 255] = [&[]; 255];
    let mut n = 0;
    for (slot, &s) in out
        .iter_mut()
        // SAFETY: `pcal.table` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        .zip(unsafe { pcal.table.as_slice() }.iter().take(pcal.nparams))
    {
        // SAFETY: each of the first `nparams` entries is a NUL-terminated
        // block `set_pcal` made, live as long as the chunk.
        *slot = unsafe { CStr::from_ptr(s) }.to_bytes_with_nul();
        n += 1;
    }
    (out, n)
}

// ------------------------------------------------------------------ sCAL

/// Copy the width and height text (without NULs; they are added) into new
/// blocks and replace the old chunk. Err is the warning for a refused
/// allocation; the old chunk stays.
///
/// # Safety
/// As `set_exif`.
pub(crate) unsafe fn set_scal(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    unit: u8,
    width: Bytes,
    height: Bytes,
) -> Result<(), &'static CStr> {
    const REFUSED: &CStr = c"Memory allocation failed while processing sCAL";
    // SAFETY: the caller's contract.
    unsafe { free_scal(png_ptr, info_ptr, Slot::Spare) };
    // SAFETY: as above.
    let width_block = unsafe { copy_block(png_ptr, width, true) };
    if width_block.is_null() {
        warn_out_of_memory(png_ptr);
        return Err(REFUSED);
    }
    // The new chunk is built in the spare, where a raise leaves it findable.
    on_info(info_ptr, |i| {
        i.spare_scal = Some(Scal {
            unit,
            width: width_block,
            height: Raw::NONE,
        });
    });
    // SAFETY: as above.
    let height_block = unsafe { copy_block(png_ptr, height, true) };
    if height_block.is_null() {
        // SAFETY: as above.
        unsafe { free_scal(png_ptr, info_ptr, Slot::Spare) };
        warn_out_of_memory(png_ptr);
        return Err(REFUSED);
    }
    on_info(info_ptr, |i| {
        if let Some(c) = i.spare_scal.as_mut() {
            c.height = height_block;
        }
        i.swap_in_scal();
    });
    // SAFETY: as above.
    unsafe { free_scal(png_ptr, info_ptr, Slot::Spare) };
    Ok(())
}

// ------------------------------------------------------------------ free

/// One of `free_exif`, `free_iccp`, `free_pcal` and `free_scal`.
type FreeKind = unsafe fn(*const PngStruct, *mut PngInfo, Slot);

/// Free the chunks of `mask` the info owns, and any spare of those kinds, a
/// block at a time; the core forgets them after.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, and the caller holds no value that
/// needs a drop.
pub(crate) unsafe fn free_blobs(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, mask: u32) {
    let owned = on_info(info_ptr, |info| mask & info.free_me);
    let kinds: [(u32, FreeKind); 4] = [
        (FREE_EXIF, free_exif),
        (FREE_ICCP, free_iccp),
        (FREE_PCAL, free_pcal),
        (FREE_SCAL, free_scal),
    ];
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for (flag, free_kind) in kinds.iter().copied() {
        if owned & flag != 0 {
            // SAFETY: the caller's contract; each block is NONE or one a
            // setter made.
            unsafe { free_kind(png_ptr, info_ptr, Slot::Live) };
        }
    }
    // A slice iterator, not an array iterator: it has no drop, and a hook
    // can jump while it is live (guard.rs).
    for (flag, free_kind) in kinds.iter().copied() {
        if mask & flag != 0 {
            // SAFETY: as above; a spare is always the library's.
            unsafe { free_kind(png_ptr, info_ptr, Slot::Spare) };
        }
    }
}
