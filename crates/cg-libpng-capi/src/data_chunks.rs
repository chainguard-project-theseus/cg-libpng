//! Chunks stored as arrays: text, suggested palettes, unknown chunks and
//! eXIf, and the policy for keeping unknown chunks. Upstream: pngset.c and
//! pngget.c.
//!
//! A setter may be given a pointer into the array it is about to replace
//! (the getter's result handed back). The stores keep the replaced array
//! until the setter is done (`finish`), and the copies of the strings are
//! made before any `&mut` to the info is taken.

use std::ffi::{CStr, c_int, c_void};

use cg_libpng_core::info::{INFO_EXIF, INFO_SPLT};
use cg_libpng_core::stored::{
    Splt, TEXT_COMPRESSION_LAST, Text, UnknownChunk, c_count, entry_count, text_compression,
    text_layout, unknown_location,
};

use crate::blobs::{Bytes, set_exif};
use crate::call_out::App;
use crate::chunks::pair;
use crate::error::{Report, app_error, chunk_report, fail, raise_warning};
use crate::guard::guard;
use crate::header::put;
use crate::state::{PngInfo, PngStruct, UserChunkFn, mode};
use crate::tables::{
    splt_finish, splt_push, splt_reserve, text_finish, text_push, text_reserve, unknown_finish,
    unknown_push, unknown_reserve,
};
use crate::util::bytes;

/// One field of the application's struct at `$at`, read on its own: libpng
/// reads only some fields of each struct, and the rest may be left
/// uninitialised, which a read of the whole struct would copy.
macro_rules! read_field {
    ($at:expr, $f:ident) => {{
        // SAFETY: `$at` points at a readable struct, per the caller; the
        // address of one field is formed.
        let field = unsafe { &raw const (*$at).$f };
        // SAFETY: as above; that field alone is read.
        unsafe { field.read() }
    }};
}

// ------------------------------------------------------------------ text

/// What one entry of `png_set_text_2` came to.
enum TextStep {
    /// Stored, or skipped without a word.
    Next,
    /// To be stored: the entry as the caller gave it.
    Store(Text),
    /// Skipped, with a report.
    Report(&'static CStr),
    /// The allocator refused: report, and stop.
    OutOfMemory,
}

/// `png_set_text_2`: 0 for success, 1 for a failure it has reported.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live; `text_ptr` is readable for `num_text`
/// entries whose strings are NUL-terminated.
pub(crate) unsafe fn set_text_2(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    text_ptr: *const Text,
    num_text: c_int,
) -> c_int {
    if guard(|| num_text <= 0 || text_ptr.is_null()) {
        return 0;
    }
    // SAFETY: both are live and nothing droppable is live here.
    let reserved = unsafe { text_reserve(png_ptr, info_ptr, num_text) };
    if reserved.is_err() {
        chunk_report(png_ptr, c"too many text chunks", Report::WriteError);
        return 1;
    }
    for i in 0..entry_count(num_text) {
        let step = guard(|| {
            // SAFETY: entry `i` is inside the caller's array.
            let at = unsafe { text_ptr.add(i) };
            // The fields libpng reads, one at a time: an entry's other fields
            // (the lengths, and the language fields of tEXt and zTXt) may
            // be left uninitialised.
            let key = read_field!(at, key);
            if key.is_null() {
                return TextStep::Next;
            }
            let compression = read_field!(at, compression);
            if !(-1..TEXT_COMPRESSION_LAST).contains(&compression) {
                return TextStep::Report(c"text compression mode is out of range");
            }
            let text = read_field!(at, text);
            let (lang, lang_key) = if compression > 0 {
                let lang = read_field!(at, lang);
                (lang, read_field!(at, lang_key))
            } else {
                (std::ptr::null_mut(), std::ptr::null_mut())
            };
            TextStep::Store(Text {
                compression,
                pad: [0; 4],
                key,
                text,
                text_length: 0,
                itxt_length: 0,
                lang,
                lang_key,
            })
        });
        let step = match step {
            TextStep::Store(t) => {
                // SAFETY: the strings are NUL-terminated or NULL, per the
                // caller, and `text_push` keeps no reference past the call.
                let stored = unsafe { store_text(png_ptr, info_ptr, &t) };
                if stored {
                    TextStep::Next
                } else {
                    TextStep::OutOfMemory
                }
            }
            other => other,
        };
        match step {
            TextStep::Next | TextStep::Store(_) => {}
            TextStep::Report(message) => chunk_report(png_ptr, message, Report::WriteError),
            TextStep::OutOfMemory => {
                chunk_report(png_ptr, c"text chunk: out of memory", Report::WriteError);
                // SAFETY: both are live and nothing droppable is live here.
                unsafe { text_finish(png_ptr, info_ptr) };
                return 1;
            }
        }
    }
    // SAFETY: both are live and nothing droppable is live here.
    unsafe { text_finish(png_ptr, info_ptr) };
    0
}

/// Lay out and store one text entry.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live; the strings of `t` are NUL-terminated
/// or NULL.
unsafe fn store_text(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, t: &Text) -> bool {
    // SAFETY: the caller's contract.
    let key = unsafe { bytes(t.key) };
    // libpng reads the two language fields of iTXt entries only, so they
    // may be left uninitialised in a tEXt or zTXt entry.
    let (lang, lang_key) = if t.compression > 0 {
        // SAFETY: as above.
        let lang = unsafe { bytes(t.lang) };
        // SAFETY: as above.
        (lang, unsafe { bytes(t.lang_key) })
    } else {
        (&[][..], &[][..])
    };
    // SAFETY: as above.
    let body = unsafe { bytes(t.text) };
    let itxt = t.compression > 0;
    // The block's size overflowing is the allocator refusing it.
    let Some(layout) = text_layout(key.len(), lang.len(), lang_key.len(), body.len(), itxt) else {
        return false;
    };
    let compression = text_compression(t.compression, body.is_empty());
    // SAFETY: the caller's contract; `layout` needs no drop.
    unsafe {
        text_push(
            png_ptr,
            info_ptr,
            &layout,
            compression,
            itxt,
            [key, lang, lang_key, body],
        )
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `text_ptr` is NULL or
/// readable for `num_text` entries whose strings are NUL-terminated.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    text_ptr: *const Text,
    num_text: c_int,
) {
    if !guard(|| !(png_ptr.is_null() || info_ptr.is_null())) {
        return;
    }
    // SAFETY: the pointers are live; `text_ptr` is as the caller promised.
    let ret = unsafe { set_text_2(png_ptr, info_ptr, text_ptr, num_text) };
    if ret != 0 {
        fail(png_ptr, c"Insufficient memory to store text");
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; each output is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_text(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    text_ptr: *mut *mut Text,
    num_text: *mut c_int,
) -> c_int {
    guard(|| {
        // SAFETY: the caller's contract.
        if let Some((_, info)) = unsafe { pair(png_ptr, info_ptr) }
            && !info.text.is_empty()
        {
            let n = c_count(info.text.len());
            if !text_ptr.is_null() {
                // SAFETY: `text_ptr` is non-null and valid for a write.
                unsafe { text_ptr.write(info.text.ptr()) };
            }
            // SAFETY: `num_text` is NULL or valid for a write.
            unsafe { put(num_text, n) };
            return n;
        }
        // SAFETY: `num_text` is NULL or valid for a write.
        unsafe { put(num_text, 0) };
        0
    })
}

// ------------------------------------------------------------------ eXIf

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `exif` is NULL or readable
/// for `num_exif` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_eXIf_1(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    num_exif: u32,
    exif: *const u8,
) {
    let data = guard(|| {
        // SAFETY: the caller's contract.
        let (p, _) = unsafe { pair(png_ptr, info_ptr) }?;
        if p.mode & mode::WROTE_EXIF != 0 || exif.is_null() {
            return None;
        }
        let len = usize::try_from(num_exif).unwrap_or(usize::MAX);
        // SAFETY: `exif` is non-null and readable for `num_exif` bytes.
        Some(unsafe { Bytes::new(exif, len) })
    });
    let Some(data) = data else {
        return;
    };
    // The setter copies before it frees the old chunk: `exif` may point into it.
    // SAFETY: both are live and distinct; nothing droppable is live.
    if !unsafe { set_exif(png_ptr.cast_mut(), info_ptr, data) } {
        raise_warning(png_ptr, c"Insufficient memory for eXIf chunk data");
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `num_exif` is NULL or valid
/// for a write, and so is `exif`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_eXIf_1(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    num_exif: *mut u32,
    exif: *mut *mut u8,
) -> u32 {
    guard(|| {
        // SAFETY: the caller's contract.
        let Some((_, info)) = (unsafe { pair(png_ptr, info_ptr) }) else {
            return 0;
        };
        if info.valid & INFO_EXIF == 0 || exif.is_null() {
            return 0;
        }
        if info.exif.is_null() {
            return 0;
        }
        // SAFETY: `num_exif` is NULL or valid for a write.
        unsafe { put(num_exif, u32::try_from(info.exif.len).unwrap_or(u32::MAX)) };
        // SAFETY: `exif` is non-null and valid for a write.
        unsafe { exif.write(info.exif.ptr) };
        INFO_EXIF
    })
}

// ------------------------------------------------------------------ sPLT

/// What one palette of `png_set_sPLT` came to.
enum SpltStep {
    /// Stored.
    Stored,
    /// To be stored: the palette as the caller gave it.
    Store(Splt),
    /// No name or no entries: an application error.
    Invalid,
    /// An empty palette: an internal error.
    Internal,
    /// The allocator refused: stop, and report.
    Stop,
}

/// Copy one palette into the info.
///
/// # Safety
/// `png_ptr` and `info_ptr` are live; the name of `e` is NUL-terminated and
/// its entries are readable for `nentries`.
unsafe fn store_splt(png_ptr: *const PngStruct, info_ptr: *mut PngInfo, e: &Splt) -> bool {
    // SAFETY: the caller's contract.
    let name = unsafe { CStr::from_ptr(e.name) }.to_bytes_with_nul();
    let n = usize::try_from(e.nentries).unwrap_or(0);
    // SAFETY: the caller's contract.
    let table = unsafe { std::slice::from_raw_parts(e.entries, n) };
    // SAFETY: the caller's contract; nothing droppable is live.
    let stored = unsafe { splt_push(png_ptr, info_ptr, name, e.depth, table) };
    if stored {
        guard(|| {
            // SAFETY: `info_ptr` is live; the borrow ends with this closure.
            unsafe { &mut *info_ptr }.valid |= INFO_SPLT;
        });
    }
    stored
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `entries` is NULL or
/// readable for `nentries` palettes, each with a NUL-terminated name and
/// readable entries.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_sPLT(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    entries: *const Splt,
    nentries: c_int,
) {
    let usable =
        guard(|| !(png_ptr.is_null() || info_ptr.is_null() || nentries <= 0 || entries.is_null()));
    if !usable {
        return;
    }
    let count = entry_count(nentries);
    // SAFETY: both are live and nothing droppable is live here.
    let reserved = unsafe { splt_reserve(png_ptr, info_ptr, count) };
    if reserved.is_err() {
        chunk_report(png_ptr, c"too many sPLT chunks", Report::WriteError);
        return;
    }
    let mut stopped = false;
    let mut at = entries;
    // Upstream's loop does not advance past an invalid palette: it reports
    // the same one again until the count runs out.
    for _ in 0..count {
        let step = guard(|| {
            // The fields libpng reads, in its order: the depth and count
            // only of a palette with a name and entries.
            let name = read_field!(at, name);
            let entries = read_field!(at, entries);
            if name.is_null() || entries.is_null() {
                return SpltStep::Invalid;
            }
            let depth = read_field!(at, depth);
            let nentries = read_field!(at, nentries);
            if nentries <= 0 {
                return SpltStep::Internal;
            }
            SpltStep::Store(Splt {
                name,
                depth,
                pad_depth: [0; 7],
                entries,
                nentries,
                pad_end: [0; 4],
            })
        });
        let step = match step {
            SpltStep::Store(e) => {
                // SAFETY: the name is non-null and NUL-terminated and the
                // entries are readable for `nentries`, as checked above.
                if unsafe { store_splt(png_ptr, info_ptr, &e) } {
                    SpltStep::Stored
                } else {
                    SpltStep::Stop
                }
            }
            other => other,
        };
        match step {
            SpltStep::Stored | SpltStep::Store(_) => {
                // SAFETY: the next palette is inside the caller's array, or
                // one past its end when this was the last, which is not read.
                at = unsafe { at.add(1) };
            }
            SpltStep::Invalid => app_error(png_ptr, c"png_set_sPLT: invalid sPLT"),
            SpltStep::Internal => fail(png_ptr, c"internal error: array alloc"),
            SpltStep::Stop => {
                stopped = true;
                break;
            }
        }
    }
    // SAFETY: both are live and nothing droppable is live here.
    unsafe { splt_finish(png_ptr, info_ptr) };
    if stopped {
        // Upstream reports only when its loop ended early, by a failed
        // allocation; an invalid palette that a warning let continue does not.
        chunk_report(png_ptr, c"sPLT out of memory", Report::WriteError);
    }
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `spalettes` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_sPLT(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    spalettes: *mut *mut Splt,
) -> c_int {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if !spalettes.is_null() => {
                // SAFETY: `spalettes` is non-null and valid for a write.
                unsafe { spalettes.write(info.splt.ptr()) };
                c_count(info.splt.len())
            }
            _ => 0,
        }
    })
}

// ------------------------------------------------------- unknown chunks

/// `check_location`: the one place an unknown chunk is stored at.
pub(crate) fn check_location(png_ptr: *const PngStruct, location: c_int) -> u8 {
    // `unknown_location` (verified, UL1): the warning, and the location
    // from the request or, on a write struct that names none, the mode.
    let (warn, loc) = guard(|| {
        // SAFETY: `png_ptr` is a live png_struct.
        let (is_read, current) =
            unsafe { png_ptr.as_ref() }.map_or((true, 0), |p| (p.is_read(), p.mode));
        unknown_location(location, is_read, current)
    });
    if warn {
        crate::error::app_warning(
            png_ptr,
            c"png_set_unknown_chunks now expects a valid location",
        );
    }
    if loc == 0 {
        fail(png_ptr, c"invalid location in png_set_unknown_chunks");
    }
    loc
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `unknowns` is NULL or
/// readable for `num_unknowns` chunks whose data is readable for their size.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_unknown_chunks(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unknowns: *const UnknownChunk,
    num_unknowns: c_int,
) {
    let usable = guard(|| {
        !(png_ptr.is_null() || info_ptr.is_null() || num_unknowns <= 0 || unknowns.is_null())
    });
    if !usable {
        return;
    }
    let count = entry_count(num_unknowns);
    // SAFETY: both are live and nothing droppable is live here.
    let reserved = unsafe { unknown_reserve(png_ptr, info_ptr, count) };
    if reserved.is_err() {
        chunk_report(png_ptr, c"too many unknown chunks", Report::WriteError);
        return;
    }
    for i in 0..count {
        // The fields libpng reads: the data only of a chunk with a size.
        let c: UnknownChunk = guard(|| {
            // SAFETY: chunk `i` is inside the caller's array.
            let at = unsafe { unknowns.add(i) };
            let name = read_field!(at, name);
            let location = read_field!(at, location);
            let size = read_field!(at, size);
            let data = if size == 0 {
                std::ptr::null_mut()
            } else {
                read_field!(at, data)
            };
            UnknownChunk {
                pad_end: [0; 7],
                pad_name: [0; 3],
                name,
                data,
                size,
                location,
            }
        });
        let location = check_location(png_ptr, c_int::from(c.location));
        let name = [c.name[0], c.name[1], c.name[2], c.name[3]];
        if c.size > 0 && c.data.is_null() {
            // libpng copies `size` bytes from NULL and crashes; the entry is
            // skipped (ABI-003). A user chunk callback that took the data
            // and left the chunk unhandled reaches this too.
            continue;
        }
        let data: &[u8] = if c.size == 0 {
            &[]
        } else {
            // SAFETY: `data` is readable for `size` bytes, per the caller.
            unsafe { std::slice::from_raw_parts(c.data, c.size) }
        };
        // SAFETY: both are live and nothing droppable is live here.
        let refused = !unsafe { unknown_push(png_ptr, info_ptr, name, location, data) };
        if refused {
            chunk_report(png_ptr, c"unknown chunk: out of memory", Report::WriteError);
        }
    }
    // SAFETY: both are live and nothing droppable is live here.
    unsafe { unknown_finish(png_ptr, info_ptr) };
}

/// # Safety
/// `png_ptr` and `info_ptr` are NULL or live; `unknowns` is NULL or valid
/// for a write.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_unknown_chunks(
    png_ptr: *const PngStruct,
    info_ptr: *mut PngInfo,
    unknowns: *mut *mut UnknownChunk,
) -> c_int {
    guard(|| {
        // SAFETY: the caller's contract.
        match unsafe { pair(png_ptr, info_ptr) } {
            Some((_, info)) if !unknowns.is_null() => {
                // SAFETY: `unknowns` is non-null and valid for a write.
                unsafe { unknowns.write(info.unknown.ptr()) };
                c_count(info.unknown.len())
            }
            _ => 0,
        }
    })
}

/// How to treat chunks libpng does not recognise: a default and a list.
///
/// # Safety
/// `png_ptr` is NULL or live; `chunk_list` is NULL or readable for
/// `num_chunks_in` entries of 5 bytes (a name and a NUL).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_keep_unknown_chunks(
    png_ptr: *mut PngStruct,
    keep: c_int,
    chunk_list: *const u8,
    num_chunks_in: c_int,
) {
    if guard(|| png_ptr.is_null()) {
        return;
    }
    // SAFETY: `png_ptr` is live and `chunk_list` is as the caller promised;
    // nothing droppable is live.
    let refused = unsafe { crate::keep::set(png_ptr, keep, chunk_list, num_chunks_in) }.err();
    if let Some(message) = refused {
        app_error(png_ptr, message);
    }
}

/// # Safety
/// `png_ptr` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_user_chunk_ptr(png_ptr: *const PngStruct) -> *mut c_void {
    guard(|| {
        // SAFETY: the caller's contract.
        unsafe { png_ptr.as_ref() }.map_or(std::ptr::null_mut(), |p| p.user_chunk_ptr)
    })
}

/// # Safety
/// `png_ptr` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_read_user_chunk_fn(
    png_ptr: *mut PngStruct,
    user_chunk_ptr: *mut c_void,
    read_user_chunk_fn: Option<UserChunkFn>,
) {
    guard(|| {
        // SAFETY: the caller's contract.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.read_user_chunk_fn = read_user_chunk_fn.map(App::new);
            p.user_chunk_ptr = user_chunk_ptr;
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{read_struct, warnings};

    #[test]
    fn a_keep_list_past_upstreams_limit_is_refused_unread() {
        let (mut p, _src) = read_struct(Vec::new());
        p.app_errors_warn = true;
        let png_ptr: *mut PngStruct = &mut *p;
        // One 5-byte entry. A count past `UINT_MAX / 5` is refused before
        // any name is read, so the short list is never overrun.
        let list = *b"vpAg\0";
        // SAFETY: `png_ptr` is live; the list is readable for one entry.
        unsafe { png_set_keep_unknown_chunks(png_ptr, 1, list.as_ptr(), 858_993_460) };
        assert_eq!(warnings(), ["png_set_keep_unknown_chunks: too many chunks"]);
        assert_eq!(crate::keep::for_chunk(&p, *b"vpAg"), None);
        let png_ptr: *mut PngStruct = &mut *p;
        // SAFETY: as above.
        unsafe { png_set_keep_unknown_chunks(png_ptr, 1, list.as_ptr(), 1) };
        assert!(warnings().is_empty());
        assert_eq!(crate::keep::for_chunk(&p, *b"vpAg"), Some(1));
    }
}
