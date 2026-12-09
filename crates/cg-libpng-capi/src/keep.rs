//! The unknown-chunk policy (`png_set_keep_unknown_chunks`), design 5.5.
//!
//! The list of chunks with a setting of their own is one block from the
//! struct's hooks, as upstream's `chunk_list` is: five bytes a chunk, its
//! name and its setting. `set` allocates the new list, merges into it and
//! frees the old one, outside `guard`; a setting of the default allocates
//! nothing and edits the old list.

use std::ffi::{CStr, c_int};

use cg_libpng_core::keeplist::{self, RECORD};
use cg_libpng_core::stored::{HANDLED_CHUNKS, KeepVerdict, Raw, keep_verdict};

use crate::alloc::free_base;
use crate::arrays::RawExt;
use crate::chunk_mem::alloc_zeroed;
use crate::error::fail;
use crate::guard::guard;
use crate::state::PngStruct;

/// The setting for `name`, if the list has one.
pub(crate) fn for_chunk(p: &PngStruct, name: [u8; 4]) -> Option<u8> {
    // SAFETY: the block is live: the fence frees it only outside this call, and no `&mut` to its items is live.
    keeplist::setting_of(unsafe { p.keep.list.as_slice() }, p.keep.count, name)
}

/// `png_set_keep_unknown_chunks`. `chunk_list` holds `num_chunks_in` names,
/// five bytes apart, when `num_chunks_in` is positive. The error text is for
/// `png_app_error`.
///
/// # Safety
/// `png_ptr` is live, `chunk_list` is NULL or readable for `num_chunks_in`
/// records of five bytes, and the caller holds no value that needs a drop.
pub(crate) unsafe fn set(
    png_ptr: *mut PngStruct,
    keep: c_int,
    chunk_list: *const u8,
    num_chunks_in: c_int,
) -> Result<(), &'static CStr> {
    let old = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let p = unsafe { &*png_ptr };
        (p.keep.list, p.keep.count)
    });
    // Upstream's checks, in its order (`keep_verdict`, verified): the
    // setting, a count of 0, a list for a positive count, and the bound on
    // the list, UINT_MAX / 5 records, before the caller's list is read or
    // anything is allocated. The default is set for a count that is not
    // positive, whatever follows.
    let verdict = keep_verdict(keep, num_chunks_in, !chunk_list.is_null(), old.1);
    if verdict == KeepVerdict::BadKeep {
        return Err(c"png_set_keep_unknown_chunks: invalid keep");
    }
    if num_chunks_in <= 0 {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        guard(|| unsafe { &mut *png_ptr }.keep.default = keep);
    }
    let given = match verdict {
        KeepVerdict::Apply(n) => n,
        KeepVerdict::NoList => return Err(c"png_set_keep_unknown_chunks: no chunk list"),
        KeepVerdict::TooMany => return Err(c"png_set_keep_unknown_chunks: too many chunks"),
        KeepVerdict::Default | KeepVerdict::BadKeep => return Ok(()),
    };
    // At most UINT_MAX bytes: `keep_verdict` bounds the records, so the
    // refusal (its own) is never reached.
    let Some(bytes) = keeplist::list_bytes(old.1, given) else {
        return Err(c"png_set_keep_unknown_chunks: too many chunks");
    };
    // A setting of the default only removes records, so it works on the old
    // list in place and allocates nothing, as upstream does; any other
    // setting makes a new list, and a refusal by the hooks is `png_malloc`'s
    // error.
    let setting = u8::try_from(keep).unwrap_or(0);
    let in_place = setting == 0;
    // The default for names on no list changes nothing, and libpng does not
    // read the caller's list then (`new_list = NULL`).
    if in_place && (old.0.ptr.is_null() || old.1 == 0) {
        return Ok(());
    }
    let mut block = if in_place {
        old.0
    } else {
        // SAFETY: the caller's contract.
        let at = unsafe { alloc_zeroed(png_ptr, bytes) };
        if at.is_null() {
            fail(png_ptr, c"Out of memory");
        }
        Raw {
            ptr: at,
            len: bytes,
        }
    };
    // The old records, then each name given: set in place, or added when the
    // setting is not the default, and a setting of the default removed.
    let count = guard(|| {
        // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let list = unsafe { block.as_mut_slice() };
        let count = old.1.min(old.0.len / RECORD);
        if !in_place {
            // SAFETY: `old.0` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            list[..count * RECORD].copy_from_slice(&unsafe { old.0.as_slice() }[..count * RECORD]);
        }
        // Each name given is set (or added), then records set to the
        // default go (theorem KM1). Upstream reads the four name bytes of
        // each of the caller's five byte records: `5 * given - 1` bytes.
        let (names, stride): (&[u8], usize) = if num_chunks_in < 0 {
            (HANDLED_CHUNKS.as_flattened(), 4)
        } else {
            // `given` is positive and `given * RECORD` fits (`list_bytes`),
            // so this is never 0.
            let len = given
                .checked_mul(RECORD)
                .and_then(|n| n.checked_sub(1))
                .unwrap_or(0);
            // SAFETY: the caller's list holds `given` records, as the C API
            // requires, so its first `len` bytes are readable.
            (
                unsafe { std::slice::from_raw_parts(chunk_list, len) },
                RECORD,
            )
        };
        keeplist::merge(list, count, names, stride, given, setting)
    });
    if in_place {
        guard(|| {
            // SAFETY: `png_ptr` is live; the borrow ends with the closure.
            unsafe { &mut *png_ptr }.keep.count = count;
        });
        return Ok(());
    }
    let old_block = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let p = unsafe { &mut *png_ptr };
        p.keep.count = count;
        std::mem::replace(&mut p.keep.list, block)
    });
    // SAFETY: `old_block` is NONE or the list a previous call made.
    unsafe { free_base(png_ptr, old_block.ptr.cast()) };
    Ok(())
}

/// Free the list, when the struct is destroyed.
///
/// # Safety
/// `png_ptr` is live, and the caller holds no value that needs a drop.
pub(crate) unsafe fn free_list(png_ptr: *mut PngStruct) {
    let list = guard(|| {
        // SAFETY: `png_ptr` is live; the borrow ends with the closure.
        let p = unsafe { &mut *png_ptr };
        p.keep.count = 0;
        std::mem::take(&mut p.keep.list)
    });
    // SAFETY: `list` is NONE or a block `set` made.
    unsafe { free_base(png_ptr, list.ptr.cast()) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::read_struct;

    fn set_names(
        p: &mut PngStruct,
        keep: c_int,
        names: &[[u8; 4]],
        num: c_int,
    ) -> Result<(), &'static CStr> {
        let records: Vec<u8> = names
            .iter()
            .flat_map(|n| [n[0], n[1], n[2], n[3], 0])
            .collect();
        // SAFETY: `p` is live; the records are `num` of five bytes.
        unsafe { set(p, keep, records.as_ptr(), num) }
    }

    #[test]
    fn default_and_list() {
        let (mut p, _src) = read_struct(Vec::new());
        assert_eq!(set_names(&mut p, 3, &[], 0), Ok(()));
        assert_eq!(p.keep.default, 3);
        assert_eq!(set_names(&mut p, 1, &[*b"vpAg", *b"sTER"], 2), Ok(()));
        assert_eq!(p.keep.default, 3, "a list does not change the default");
        assert_eq!(for_chunk(&p, *b"vpAg"), Some(1));
        assert_eq!(for_chunk(&p, *b"sTER"), Some(1));
        assert_eq!(for_chunk(&p, *b"IDAT"), None);
        // Setting a chunk to the default removes it.
        assert_eq!(set_names(&mut p, 0, &[*b"vpAg"], 1), Ok(()));
        assert_eq!(for_chunk(&p, *b"vpAg"), None);
        assert_eq!(for_chunk(&p, *b"sTER"), Some(1));
        assert_eq!(p.keep.count, 1);
        // A later setting replaces an earlier one.
        set_names(&mut p, 2, &[*b"sTER"], 1).unwrap();
        assert_eq!(for_chunk(&p, *b"sTER"), Some(2));
        assert_eq!(p.keep.count, 1);
        // SAFETY: `p` is live and nothing droppable is live.
        unsafe { free_list(&mut *p) };
    }

    /// A setting of the default edits the old list, as upstream does, so it
    /// needs no allocation.
    #[test]
    fn the_default_setting_edits_the_list_in_place() {
        let (mut p, _src) = read_struct(Vec::new());
        set_names(&mut p, 1, &[*b"vpAg", *b"sTER"], 2).unwrap();
        let block = p.keep.list.ptr;
        set_names(&mut p, 0, &[*b"vpAg"], 1).unwrap();
        assert_eq!(p.keep.list.ptr, block);
        assert_eq!(p.keep.count, 1);
        assert_eq!(for_chunk(&p, *b"sTER"), Some(1));
        // SAFETY: `p` is live and nothing droppable is live.
        unsafe { free_list(&mut *p) };
    }

    #[test]
    fn a_negative_count_names_the_handled_chunks_and_the_default() {
        let (mut p, _src) = read_struct(Vec::new());
        assert_eq!(set_names(&mut p, 1, &[], -1), Ok(()));
        assert_eq!(p.keep.default, 1);
        for name in [*b"tEXt", *b"zTXt", *b"sTER", *b"bKGD", *b"iTXt"] {
            assert_eq!(for_chunk(&p, name), Some(1));
        }
        assert_eq!(for_chunk(&p, *b"IDAT"), None);
        assert_eq!(p.keep.count, 21);
        // SAFETY: `p` is live and nothing droppable is live.
        unsafe { free_list(&mut *p) };
    }

    #[test]
    fn refusals() {
        let (mut p, _src) = read_struct(Vec::new());
        assert_eq!(
            set_names(&mut p, -1, &[], 0),
            Err(c"png_set_keep_unknown_chunks: invalid keep")
        );
        assert_eq!(
            set_names(&mut p, 4, &[], 0),
            Err(c"png_set_keep_unknown_chunks: invalid keep")
        );
        // SAFETY: `p` is live; a NULL list is the case under test.
        let none = unsafe { set(&mut *p, 1, std::ptr::null(), 3) };
        assert_eq!(none, Err(c"png_set_keep_unknown_chunks: no chunk list"));
        // More than UINT_MAX / 5 records in all is refused before the list,
        // one record long here, is read.
        // SAFETY: `p` is live; the list is not read.
        let many = unsafe { set(&mut *p, 1, b"vpAg".as_ptr(), 900_000_000) };
        assert_eq!(many, Err(c"png_set_keep_unknown_chunks: too many chunks"));
        assert_eq!(p.keep.default, 0);
    }

    #[test]
    fn the_default_for_names_on_no_list_reads_no_list() {
        let (mut p, _src) = read_struct(Vec::new());
        // libpng reads nothing of the list here: a count far past the one
        // record given is not read either.
        // SAFETY: `p` is live; the list is not read.
        let quiet = unsafe { set(&mut *p, 0, b"vpAg".as_ptr(), 1_000_000) };
        assert_eq!(quiet, Ok(()));
        assert_eq!(p.keep.count, 0);
    }
}
