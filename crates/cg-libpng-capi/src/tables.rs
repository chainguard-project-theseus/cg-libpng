//! The png_info's text, sPLT and unknown-chunk tables (design 5.5, stage 3).
//!
//! Each table is an array of C structs from the struct's hooks, and each
//! entry points at blocks of its own, also from the hooks. The core keeps
//! the counts and decides which array each slot holds and which goes back
//! to be freed (`stored::Table`, verified: verus/theorems/TS1.md); this
//! module allocates, copies, writes through the pointers and frees, as the
//! core's decision says, outside `guard` and `util::with`, so a raising
//! `free_fn` finds nothing droppable live. A table's entry is freed by its
//! blocks' pointers, which are the exact ones the hook returned (R1).

use std::ffi::c_int;

use cg_libpng_core::info::{FREE_SPLT, FREE_TEXT, FREE_UNKN};
use cg_libpng_core::stored::{
    FreeSlot, Splt, SpltEntry, Table, Text, TextGrow, TextLayout, UnknownChunk, array_bytes,
    array_total, fill_text, free_slot, text_entry, text_grow,
};

use crate::alloc::{alloc_base, free_base};
use crate::chunk_mem::alloc_zeroed;
use crate::guard::guard;
use crate::state::{PngInfo, PngStruct};

/// Run `f` on the info, under `guard`. The reference lives only for the call.
fn on_info<R>(info_ptr: *mut PngInfo, f: impl FnOnce(&mut PngInfo) -> R) -> R {
    // SAFETY: the callers pass a live png_info that nothing else borrows.
    guard(|| f(unsafe { &mut *info_ptr }))
}

/// A block of `size` bytes from the struct's hooks, zeroed when `clear`, and
/// as the hook left it otherwise (the caller writes every byte before it
/// reads one). NULL when the allocator refuses.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
unsafe fn block(png_ptr: *const PngStruct, size: usize, clear: bool) -> *mut u8 {
    if clear {
        // SAFETY: the caller's contract.
        unsafe { alloc_zeroed(png_ptr.cast_mut(), size) }
    } else {
        // SAFETY: the caller's contract.
        unsafe { alloc_base(png_ptr, size.max(1)) }.cast()
    }
}

/// Entry `i` of a table, or None past its end.
///
/// # Safety
/// `table.ptr` is NULL or a live array of `table.len` entries that `grow`
/// made, and no `&mut` to its entries is live.
pub(crate) unsafe fn get<T: Copy>(table: &Table<T>, i: usize) -> Option<T> {
    // `has` (verified, TS1): `i < len`, so the live array is not NULL.
    if !table.has(i) {
        return None;
    }
    // SAFETY: `ptr` is a live table of `len` entries from `grow`.
    let all = unsafe { std::slice::from_raw_parts(table.ptr(), table.len()) };
    all.get(i).copied()
}

/// Entry `i` of a table, to change in place.
///
/// # Safety
/// As `get`, and no other reference to its entries is live while the
/// returned one is.
pub(crate) unsafe fn get_mut<T>(table: &mut Table<T>, i: usize) -> Option<&mut T> {
    // `has` (verified, TS1): `i < len`, so the live array is not NULL.
    if !table.has(i) {
        return None;
    }
    // SAFETY: `ptr` is a live table of `len` entries from `grow`.
    let all = unsafe { std::slice::from_raw_parts_mut(table.ptr(), table.len()) };
    all.get_mut(i)
}

/// Move the table to a new array of room for `cap` entries, keeping the old
/// array alive in `retired` until `finish`. False when the allocator
/// refuses. With `tail` None the array is zeroed when made. With `Some(t)`
/// it is taken uncleared, the old entries are copied into it and every
/// entry past them is set to `t`, so each of its bytes is written before
/// anything reads it and the cost is one pass over the array, not two.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live, and the caller holds no value that
/// needs a drop.
unsafe fn grow<T: Copy>(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sel: fn(&mut PngInfo) -> &mut Table<T>,
    cap: usize,
    tail: Option<T>,
) -> bool {
    // `array_bytes` (verified, TS1): the exact size, refused on overflow.
    let Some(bytes) = array_bytes(cap, size_of::<T>()) else {
        return false;
    };
    // SAFETY: the caller's contract.
    let new = unsafe { block(png_ptr, bytes, tail.is_none()) }.cast::<T>();
    if new.is_null() {
        return false;
    }
    // `install` (verified, TS1) makes `new` the live array and moves the
    // others: an array an earlier call retired and a raise kept from
    // `finish` may be the one this call's entries are read from (a getter's
    // table passed back), so it moves to `stale` and goes back in `finish`,
    // after the copy. Only an older one, two raises back, is given back to
    // free here.
    let moved = on_info(info_ptr, |info| {
        let m = sel(info).install(new, cap)?;
        let old: &[T] = if m.from.is_null() {
            &[]
        } else {
            // SAFETY: `from` is the live table of `copy` entries before.
            unsafe { std::slice::from_raw_parts(m.from, m.copy) }
        };
        // SAFETY: `new` has room for `cap >= copy` entries and is distinct. The entries are `MaybeUninit` because an array taken uncleared holds none yet.
        let room =
            unsafe { std::slice::from_raw_parts_mut(new.cast::<std::mem::MaybeUninit<T>>(), cap) };
        if let Some((head, rest)) = room.split_at_mut_checked(old.len()) {
            for (slot, entry) in head.iter_mut().zip(old) {
                slot.write(*entry);
            }
            if let Some(fill) = tail {
                for slot in rest {
                    slot.write(fill);
                }
            }
        }
        Some(m.free)
    });
    // SAFETY: `new` is the block just made, which the table refused, or
    // the table gave back NULL or an array an earlier `grow` made.
    unsafe { free_base(png_ptr, moved.unwrap_or(new).cast()) };
    moved.is_some()
}

/// Append an entry within the room `grow` made.
///
/// # Safety
/// `table.ptr` is NULL or a live array of `table.cap` entries that `grow`
/// made, and no other reference to its entries is live.
unsafe fn push<T: Copy>(table: &mut Table<T>, item: T) {
    // `push` (verified, TS1): the index `len` and one more entry when
    // `len < cap`, so the live array is not NULL; else nothing.
    if let Some(at) = table.push() {
        // SAFETY: `ptr` is a live table of `cap` entries and `at < cap`.
        let all = unsafe { std::slice::from_raw_parts_mut(table.ptr(), table.cap()) };
        if let Some(slot) = all.get_mut(at) {
            *slot = item;
        }
    }
}

/// Free the array `grow` retired.
///
/// # Safety
/// As `grow`.
unsafe fn finish<T>(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sel: fn(&mut PngInfo) -> &mut Table<T>,
) {
    // One at a time, each taken out just before its free (design 5.5):
    // `take_retired`, then `take_stale` (verified, TS1), each giving back
    // the slot's array and leaving it NULL.
    for pick in 0..2 {
        let old = on_info(info_ptr, |info| {
            let t = sel(info);
            if pick == 0 {
                t.take_retired()
            } else {
                t.take_stale()
            }
        });
        // SAFETY: `old` is NULL or an array `grow` made.
        unsafe { free_base(png_ptr, old.cast()) };
    }
}

/// Free the blocks an entry points at and, for all of them, the table.
/// `release(entry, k)` takes block `k` (0 or 1) out of the entry, NULL when
/// it has none; once both are out the entry reads as a freed one.
///
/// # Safety
/// As `grow`.
unsafe fn free_table<T: Copy>(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sel: fn(&mut PngInfo) -> &mut Table<T>,
    num: c_int,
    release: fn(&mut T, usize) -> *mut u8,
) {
    // `free_slot` (verified): every entry for -1, entry `num` when it is
    // inside the table, else none.
    let slot = on_info(info_ptr, |i| free_slot(num, sel(i).len()));
    let all = slot == FreeSlot::All;
    let range = match slot {
        FreeSlot::All => 0..on_info(info_ptr, |i| sel(i).len()),
        FreeSlot::One(n) => n..n + 1,
        FreeSlot::Nothing => 0..0,
    };
    for n in range {
        // An entry's blocks one at a time: `release` takes block `k` out of
        // the entry, leaving the other where the next free finds it.
        for k in 0..2 {
            let block = on_info(info_ptr, |info| {
                // SAFETY: the table is the info's, `len` live entries `grow` made, and no other reference to them is live.
                unsafe { get_mut(sel(info), n) }.map_or(std::ptr::null_mut(), |e| release(e, k))
            });
            // SAFETY: `block` is NULL or a block the setter made.
            unsafe { free_base(png_ptr, block.cast()) };
        }
    }
    if all {
        // The arrays one at a time, each taken out just before its free
        // (verified, TS1: each `take_*` gives back the slot's array and
        // leaves it NULL; `take_live` makes the count and room 0).
        for pick in 0..3 {
            let array = on_info(info_ptr, |info| {
                let t = sel(info);
                match pick {
                    0 => t.take_live(),
                    1 => t.take_retired(),
                    _ => t.take_stale(),
                }
            });
            // SAFETY: NULL or an array `grow` made.
            unsafe { free_base(png_ptr, array.cast()) };
        }
    }
}

fn text_table(info: &mut PngInfo) -> &mut Table<Text> {
    &mut info.text
}

fn splt_table(info: &mut PngInfo) -> &mut Table<Splt> {
    &mut info.splt
}

fn unknown_table(info: &mut PngInfo) -> &mut Table<UnknownChunk> {
    &mut info.unknown
}

/// `png_free_data` for the tables of `mask` the info owns: `num` picks one
/// entry, or -1 frees them all and the table.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn free_tables(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    mask: u32,
    num: c_int,
) {
    let owned = on_info(info_ptr, |i| mask & i.free_me);
    if owned & FREE_TEXT != 0 {
        // SAFETY: the caller's contract.
        unsafe { free_table(png_ptr, info_ptr, text_table, num, release_text) };
    }
    if owned & FREE_SPLT != 0 {
        // SAFETY: the caller's contract.
        unsafe { free_table(png_ptr, info_ptr, splt_table, num, release_splt) };
    }
    if owned & FREE_UNKN != 0 {
        // SAFETY: the caller's contract.
        unsafe { free_table(png_ptr, info_ptr, unknown_table, num, release_unknown) };
    }
    // The retired and stale arrays are always the library's, even when the
    // application has taken the table (`png_data_freer`): they go whenever
    // the whole table is named, as the spares of `free_blobs` do.
    if num == -1 {
        let mine = mask & !owned;
        if mine & FREE_TEXT != 0 {
            // SAFETY: the caller's contract.
            unsafe { free_old_arrays(png_ptr, info_ptr, text_table) };
        }
        if mine & FREE_SPLT != 0 {
            // SAFETY: the caller's contract.
            unsafe { free_old_arrays(png_ptr, info_ptr, splt_table) };
        }
        if mine & FREE_UNKN != 0 {
            // SAFETY: the caller's contract.
            unsafe { free_old_arrays(png_ptr, info_ptr, unknown_table) };
        }
    }
}

/// Free a table's `retired` and `stale` arrays, one at a time, each taken
/// out just before its free; the live array is left alone.
///
/// # Safety
/// As `grow`.
unsafe fn free_old_arrays<T>(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    sel: fn(&mut PngInfo) -> &mut Table<T>,
) {
    // `take_retired`, then `take_stale` (verified, TS1): each gives back the
    // slot's array and leaves it NULL.
    for pick in 0..2 {
        let array = on_info(info_ptr, |info| {
            let t = sel(info);
            if pick == 0 {
                t.take_retired()
            } else {
                t.take_stale()
            }
        });
        // SAFETY: NULL or an array `grow` made.
        unsafe { free_base(png_ptr, array.cast()) };
    }
}

/// A text entry's one block, the key (the text and language follow it in
/// the same block); the entry keeps its compression.
fn release_text(t: &mut Text, k: usize) -> *mut u8 {
    if k != 0 {
        return std::ptr::null_mut();
    }
    let key = std::mem::replace(&mut t.key, std::ptr::null_mut());
    *t = Text {
        compression: t.compression,
        pad: [0; 4],
        key: std::ptr::null_mut(),
        text: std::ptr::null_mut(),
        text_length: 0,
        itxt_length: 0,
        lang: std::ptr::null_mut(),
        lang_key: std::ptr::null_mut(),
    };
    key.cast()
}

/// An sPLT entry's name, then its entries.
fn release_splt(s: &mut Splt, k: usize) -> *mut u8 {
    if k == 0 {
        std::mem::replace(&mut s.name, std::ptr::null_mut()).cast()
    } else {
        std::mem::replace(&mut s.entries, std::ptr::null_mut()).cast()
    }
}

/// An unknown chunk's data.
fn release_unknown(c: &mut UnknownChunk, k: usize) -> *mut u8 {
    if k == 0 {
        std::mem::replace(&mut c.data, std::ptr::null_mut())
    } else {
        std::ptr::null_mut()
    }
}

// ------------------------------------------------------------------ text

/// Room for `n` more text entries, by upstream's rule. Err: too many, or the
/// allocator refuses.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn text_reserve(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    n: i32,
) -> Result<(), ()> {
    // `text_grow` (verified): upstream's rule, the capacity rounded up to a
    // multiple of 8 when it must grow. The capacity is an `int` upstream.
    let plan = on_info(info_ptr, |i| {
        text_grow(
            i.text.len(),
            i32::try_from(i.text.cap()).unwrap_or(i32::MAX),
            n,
        )
    });
    match plan {
        TextGrow::TooMany => Err(()),
        TextGrow::Room => Ok(()),
        TextGrow::Grow(cap) => {
            let cap = usize::try_from(cap).unwrap_or(0);
            // SAFETY: the caller's contract.
            if unsafe { grow(png_ptr, info_ptr, text_table, cap, None) } {
                on_info(info_ptr, |i| i.free_me |= FREE_TEXT);
                Ok(())
            } else {
                Err(())
            }
        }
    }
}

/// Store a text entry: its block, then its place in the table. False when
/// the allocator refuses.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn text_push(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    layout: &TextLayout,
    compression: c_int,
    itxt: bool,
    strings: [&[u8]; 4],
) -> bool {
    let size = layout.size;
    // SAFETY: the caller's contract.
    let at = unsafe { block(png_ptr, size, true) };
    if at.is_null() {
        return false;
    }
    let [key, lang, lang_key, text] = strings;
    guard(|| {
        // SAFETY: `at` is valid for `size` bytes.
        let out = unsafe { std::slice::from_raw_parts_mut(at, size) };
        // `layout` is `text_layout`'s for these strings, so `fill_text`'s
        // premise holds and its `len` bytes fit in `size` (SG1, SG2).
        fill_text(layout, out, key, lang, lang_key, text, itxt);
    });
    let entry = text_entry(layout, compression, text.len(), at);
    // SAFETY: the table has room for `cap` live entries `grow` made, and no other reference to them is live.
    on_info(info_ptr, |i| unsafe { push(&mut i.text, entry) });
    true
}

/// Free the array a reservation retired.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn text_finish(png_ptr: *const PngStruct, info_ptr: *mut PngInfo) {
    // SAFETY: the caller's contract.
    unsafe { finish(png_ptr, info_ptr, text_table) };
}

// ------------------------------------------------------------------ sPLT

/// Room for `add` more palettes: a new array of exactly the total.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn splt_reserve(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    add: usize,
) -> Result<(), ()> {
    // `array_total` (verified): exactly the total, refused past `INT_MAX`.
    let cap = on_info(info_ptr, |i| array_total(i.splt.len(), add)).ok_or(())?;
    // SAFETY: the caller's contract.
    if unsafe { grow(png_ptr, info_ptr, splt_table, cap, None) } {
        on_info(info_ptr, |i| i.free_me |= FREE_SPLT);
        Ok(())
    } else {
        Err(())
    }
}

/// Store a palette: its name (with the NUL) and entries get blocks of their
/// own. False when the allocator refuses; nothing is kept then.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn splt_push(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    name: &[u8],
    depth: u8,
    entries: &[SpltEntry],
) -> bool {
    // SAFETY: the caller's contract.
    let name_at = unsafe { block(png_ptr, name.len(), true) };
    if name_at.is_null() {
        return false;
    }
    // SAFETY: as above.
    let table_at = unsafe { block(png_ptr, size_of_val(entries), true) };
    if table_at.is_null() {
        // SAFETY: `name_at` is the block just made.
        unsafe { free_base(png_ptr, name_at.cast()) };
        return false;
    }
    let table_at = table_at.cast::<SpltEntry>();
    guard(|| {
        // SAFETY: `name_at` is valid for `name.len()` bytes.
        let out = unsafe { std::slice::from_raw_parts_mut(name_at, name.len()) };
        out.copy_from_slice(name);
        // SAFETY: `table_at` is valid for `entries.len()` entries.
        let out = unsafe { std::slice::from_raw_parts_mut(table_at, entries.len()) };
        out.copy_from_slice(entries);
    });
    let s = Splt {
        name: name_at.cast(),
        depth,
        pad_depth: [0; 7],
        entries: table_at,
        nentries: i32::try_from(entries.len()).unwrap_or(i32::MAX),
        pad_end: [0; 4],
    };
    // SAFETY: the table has room for `cap` live entries `grow` made, and no other reference to them is live.
    on_info(info_ptr, |i| unsafe { push(&mut i.splt, s) });
    true
}

/// Free the array a reservation retired.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn splt_finish(png_ptr: *const PngStruct, info_ptr: *mut PngInfo) {
    // SAFETY: the caller's contract.
    unsafe { finish(png_ptr, info_ptr, splt_table) };
}

// --------------------------------------------------------- unknown chunks

/// An entry of all zero bytes: `UnknownChunk` has no padding (the layout assertion in `stored.rs`), so each of its bytes is a field, and NULL is zero on the targets cg-libpng supports.
const EMPTY_UNKNOWN: UnknownChunk = UnknownChunk {
    pad_end: [0; 7],
    pad_name: [0; 3],
    name: [0; 5],
    data: std::ptr::null_mut(),
    size: 0,
    location: 0,
};

/// Room for `add` more unknown chunks. While the array has the room, it stays. Otherwise a new array has room for twice the old entries, or the total when that is more, so storing n chunks one at a time copies O(n) entries; when the allocator refuses that size, one of exactly the total is asked for, as libpng does. The entries of the new array past those copied are set to zero, so no byte of it is one the allocator left.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn unknown_reserve(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    add: usize,
) -> Result<(), ()> {
    // `array_total` (verified): exactly the total, refused past `INT_MAX`.
    let (total, room) = on_info(info_ptr, |i| {
        (array_total(i.unknown.len(), add), i.unknown.cap())
    });
    let total = total.ok_or(())?;
    if total > room {
        let doubled = total.max(room.saturating_mul(2)).min(i32::MAX as usize);
        // The doubled size, then the exact total when that is a smaller ask.
        let asks = [doubled, total];
        let tries = if doubled > total { 2 } else { 1 };
        // SAFETY: the caller's contract.
        let made = asks
            .into_iter()
            .take(tries)
            .any(|cap| unsafe { grow(png_ptr, info_ptr, unknown_table, cap, Some(EMPTY_UNKNOWN)) });
        if !made {
            return Err(());
        }
    }
    on_info(info_ptr, |i| i.free_me |= FREE_UNKN);
    Ok(())
}

/// Store an unknown chunk, with a block for its data when it has any. False
/// when the allocator refuses; nothing is kept then.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn unknown_push(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    name: [u8; 4],
    location: u8,
    data: &[u8],
) -> bool {
    let mut chunk = UnknownChunk {
        pad_end: [0; 7],
        pad_name: [0; 3],
        name: [name[0], name[1], name[2], name[3], 0],
        data: std::ptr::null_mut(),
        size: 0,
        location,
    };
    if !data.is_empty() {
        // SAFETY: the caller's contract.
        let at = unsafe { block(png_ptr, data.len(), true) };
        if at.is_null() {
            return false;
        }
        guard(|| {
            // SAFETY: `at` is valid for `data.len()` bytes.
            let out = unsafe { std::slice::from_raw_parts_mut(at, data.len()) };
            out.copy_from_slice(data);
        });
        chunk.data = at;
        chunk.size = data.len();
    }
    // SAFETY: the table has room for `cap` live entries `grow` made, and no other reference to them is live.
    on_info(info_ptr, |i| unsafe { push(&mut i.unknown, chunk) });
    true
}

/// Free the array a reservation retired.
///
/// # Safety
/// As `grow`.
pub(crate) unsafe fn unknown_finish(png_ptr: *const PngStruct, info_ptr: *mut PngInfo) {
    // SAFETY: the caller's contract.
    unsafe { finish(png_ptr, info_ptr, unknown_table) };
}
