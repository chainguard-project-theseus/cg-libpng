//! Writing an image: `png_write_info`, `png_write_info_before_PLTE`,
//! `png_write_row`, `png_write_rows`, `png_write_end`, `png_write_chunk` and
//! `png_write_png`, and the write-side transform requests they use.
//!
//! Upstream: pngwrite.c, pngwtran.c, `png_write_start_row`,
//! `png_write_finish_row` and `png_write_filtered_row` in pngwutil.c, and
//! the `png_set_*` transform functions of pngtrans.c.
//!
//! Every function here may end in `png_error`, which jumps over the frames
//! beneath it. They hold no value that needs dropping when they call a
//! callback or raise an error: what the chunk builders return is moved into
//! the png_struct before anything is written.

// The core's chunk builders keep their warnings inline, so their error type
// is large and lives on the stack.
#![allow(clippy::result_large_err)]

use std::ffi::{CStr, c_char, c_int};

use cg_libpng_core::info::{INFO_EXIF, INFO_IDAT, INFO_SBIT, INFO_TIME};
use cg_libpng_core::interlace;
use cg_libpng_core::palette;
use cg_libpng_core::rtran::flag;
use cg_libpng_core::transform::RowInfo;
use cg_libpng_core::wset::{self, FillerRefusal, InfoChunk};
// `nul_end`: a stored name or string up to its NUL (`c_str`, verified,
// KW1; FV3).
use cg_libpng_core::wchunk::{
    self, Body, Built, Data, Fatal, Msg, TextChunk, Warnings, c_str as nul_end,
};
use cg_libpng_core::wfilter;
use cg_libpng_core::wtran;
// The row chain after the user transform (verified, WS2).
use cg_libpng_core::wsteps::{WriteSteps, write_row_steps};
use cg_libpng_core::zlib::Z_OK;

use crate::arrays::RawExt;
use crate::blobs::pcal_params;
use crate::error::{app_error, benign_error, fail, raise_warning};
use crate::guard::guard;
use crate::rows::CRowInfo;
use crate::state::{PngInfo, PngStruct, mode};
use crate::tables;
use crate::util::with as with_png;
use crate::wbuf_mem::{
    Block, Piece, Slot, detach_pieces, free_pieces, free_written, fresh_block, next_in_chain,
    push_writing,
};
use crate::wout;
use crate::zlib::{Z_FINISH, Z_NO_FLUSH};

/// `png_unknown_chunk` handling values.
const HANDLE_NEVER: i32 = 1;
const HANDLE_ALWAYS: i32 = 3;

/// The text entries `png_write_info` and `png_write_end` have written.
const TEXT_NONE_WR: c_int = -3;

/// The locations of an unknown chunk: after the IHDR, after the PLTE and
/// after the image data.
const LOC_IHDR: u8 = 1;
const LOC_PLTE: u8 = 2;
const LOC_AFTER_IDAT: u8 = 8;
const TEXT_ZTXT_WR: c_int = -2;

/// Run `f` on the png_struct. The reference lives only for the call, so none
/// is held across a callback.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> R {
    // SAFETY: the callers pass a live png_struct; `f` makes no callback.
    unsafe { with_png(png_ptr, f) }
}

/// What a chunk builder made, in plain data: nothing here needs a drop, so a
/// raise or a callback that never returns leaks nothing. The borrows are of
/// the info and the struct's own fields, which stay put until the chunk is
/// written.
#[derive(Clone, Copy)]
enum Plan<'a> {
    Nothing,
    Fail(&'static CStr),
    Data(u32, Data<'a>),
    Deflate(u32, Data<'a>, &'a [u8]),
}

/// The warnings to raise first, then what to do.
#[derive(Clone, Copy)]
struct Staged<'a> {
    warnings: Warnings,
    plan: Plan<'a>,
}

fn stage<'a>(built: Result<Built<'a>, Fatal>) -> Staged<'a> {
    match built {
        Err(f) => Staged {
            warnings: f.warnings,
            plan: Plan::Fail(f.message.text()),
        },
        Ok(b) => {
            let name = u32::from_be_bytes(b.name);
            let plan = match b.body {
                Body::Nothing => Plan::Nothing,
                Body::Data(data) => Plan::Data(name, data),
                Body::Deflate { prefix, input } => Plan::Deflate(name, prefix, input),
            };
            Staged {
                warnings: b.warnings,
                plan,
            }
        }
    }
}

/// The bytes of data that holds them already: a few built in place, or
/// bytes borrowed as they are. Those are written as they are; the others
/// (a palette, a histogram, text with its keyword) are filled into a block
/// first (ABI-016).
fn direct<'d>(data: &'d Data) -> Option<&'d [u8]> {
    match data {
        Data::Small(bytes) => Some(bytes),
        Data::Bytes(bytes) => Some(bytes),
        _ => None,
    }
}

/// The node `push_writing` gave, with `data` filled into its room: the
/// node and the bytes `fill` wrote. Raises "length exceeds PNG maximum"
/// for data whose size does not fit.
fn fill_writing(png_ptr: *mut PngStruct, data: &Data) -> (Piece, Block) {
    // A chunk is at most 2^31 - 1 bytes: refused before anything is
    // allocated, as `png_write_chunk` refuses it before writing.
    let Some(size) = guard(|| data.size()).filter(|&n| n <= 0x7fff_ffff) else {
        fail(png_ptr, c"length exceeds PNG maximum");
    };
    // SAFETY: `png_ptr` is live and nothing droppable is live.
    let node = unsafe { push_writing(png_ptr, size) };
    let mut room = node.room(size);
    // SAFETY: the room is the node's, live until `free_written`, and
    // nothing else borrows it.
    let used = guard(|| data.fill(unsafe { room.as_mut_slice() }));
    (node, Block::of(room.as_mut_ptr(), used))
}

/// Write a chunk whose data is `prefix` followed by `input` compressed.
fn write_deflated(png_ptr: *mut PngStruct, name: u32, prefix: Data, input: &[u8]) {
    // The prefix (the keyword, its NUL and the compression bytes) is built
    // in place; another kind is filled into a block first.
    let (prefix_node, prefix_ptr, prefix_len) = match direct(&prefix) {
        Some(bytes) => (None, bytes.as_ptr(), bytes.len()),
        None => {
            let (node, bytes) = fill_writing(png_ptr, &prefix);
            (Some(node), bytes.as_ptr(), bytes.len())
        }
    };
    let prefix_len32 = u32::try_from(prefix_len).unwrap_or(u32::MAX);
    // The first block of output, on the stack as upstream's: a chunk whose
    // compressed data fits takes nothing from the hooks.
    let mut first = [0u8; wout::FIRST_OUT];
    // SAFETY: `input` is the text, valid for its length.
    let ret = unsafe {
        wout::text_compress(
            png_ptr,
            name,
            input.as_ptr(),
            input.len(),
            prefix_len32,
            &mut first,
        )
    };
    if ret != Z_OK {
        // SAFETY: `png_ptr` is live.
        let message = unsafe { wout::zstream_message(png_ptr) };
        // SAFETY: `png_ptr` is live and nothing droppable is live.
        unsafe { free_pieces(png_ptr) };
        fail(png_ptr, message);
    }
    let clen = with(png_ptr, |p| p.write.compressed_len);
    let Ok(total) = u32::try_from(prefix_len + clen) else {
        // SAFETY: `png_ptr` is live and nothing droppable is live.
        unsafe { free_pieces(png_ptr) };
        fail(png_ptr, c"length exceeds PNG maximum");
    };
    // The write callback may write a compressed chunk of its own: this
    // chunk's pieces move out of its reach first.
    let (head, tail) = detach_pieces(png_ptr);
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_chunk_header(png_ptr, name, total) };
    // SAFETY: `prefix_ptr` is `prefix`'s bytes or the prefix node's, live
    // until it is freed below.
    unsafe { wout::write_chunk_data(png_ptr, prefix_ptr, prefix_len) };
    let in_first = clen.min(wout::FIRST_OUT);
    // SAFETY: `first` holds `in_first` bytes of the output.
    unsafe { wout::write_chunk_data(png_ptr, first.as_ptr(), in_first) };
    // SAFETY: `head` is NULL or the chain's first node, live until
    // `free_written`.
    let mut at = (!head.is_null()).then(|| unsafe { Piece::of(head) });
    while let Some(piece) = at {
        let data = piece.data();
        // SAFETY: the piece is a node of this chunk's chain, `len` bytes
        // used, freed only by `free_written` below or the destroy.
        unsafe { wout::write_chunk_data(png_ptr, data.as_ptr(), data.len()) };
        at = next_in_chain(piece, tail);
    }
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_chunk_end(png_ptr) };
    // The chunk is written; its pieces go back through the hooks, then the
    // prefix's node, which the pieces were in front of.
    // SAFETY: `png_ptr` is live and nothing droppable is live.
    unsafe { free_written(png_ptr, head, tail) };
    if let Some(node) = prefix_node {
        // SAFETY: as above.
        unsafe { free_written(png_ptr, node.as_ptr(), node.as_ptr()) };
    }
}

/// Raise the staged warnings, then act on the plan. Returns whether a chunk
/// was written.
fn run(png_ptr: *mut PngStruct, staged: Staged) -> bool {
    // By index: nothing that needs a drop is live while a warning, which
    // may jump, is raised.
    for i in 0..staged.warnings.len() {
        raise_warning(png_ptr, staged.warnings.get(i).as_c_str());
    }
    match staged.plan {
        Plan::Nothing => false,
        Plan::Fail(message) => fail(png_ptr, message),
        Plan::Data(name, data) => {
            if let Some(bytes) = direct(&data) {
                // SAFETY: `png_ptr` is live; `bytes` is the chunk's data,
                // borrowed for the call.
                unsafe { wout::write_complete_chunk(png_ptr, name, bytes.as_ptr(), bytes.len()) };
                return true;
            }
            let (node, bytes) = fill_writing(png_ptr, &data);
            // SAFETY: `png_ptr` is live; `bytes` is the node's, live until
            // `free_written`.
            unsafe { wout::write_complete_chunk(png_ptr, name, bytes.as_ptr(), bytes.len()) };
            // SAFETY: `png_ptr` is live and nothing droppable is live.
            unsafe { free_written(png_ptr, node.as_ptr(), node.as_ptr()) };
            true
        }
        Plan::Deflate(name, prefix, input) => {
            write_deflated(png_ptr, name, prefix, input);
            true
        }
    }
}

/// Build a chunk from the png_struct, then write it. Returns whether a chunk
/// was written.
fn put<'i>(
    png_ptr: *mut PngStruct,
    build: impl FnOnce(&PngStruct) -> Result<Built<'i>, Fatal>,
) -> bool {
    let staged = with(png_ptr, |p| stage(build(p)));
    run(png_ptr, staged)
}

/// A C string as bytes, or None for NULL.
///
/// # Safety
/// `s` is NULL or NUL-terminated and outlives the result.
unsafe fn c_bytes<'a>(s: *const c_char) -> Option<&'a [u8]> {
    if s.is_null() {
        None
    } else {
        // SAFETY: the caller's contract.
        Some(unsafe { CStr::from_ptr(s) }.to_bytes())
    }
}

// ------------------------------------------------------------ the header

/// `png_write_IHDR`.
fn write_ihdr(png_ptr: *mut PngStruct, info_ptr: *const PngInfo) {
    // The info is borrowed afresh at each use, never across a write.
    // SAFETY: `info_ptr` is live, and the writer only reads it.
    let info = || unsafe { &*info_ptr };
    let mut written = None;
    let plan = with(png_ptr, |p| {
        let have_signature = p.mode & mode::HAVE_SIGNATURE != 0;
        match wchunk::write_ihdr(
            &info().ihdr,
            p.mng_features_permitted,
            have_signature,
            p.write.do_filter,
        ) {
            Err(f) => stage(Err(f)),
            Ok(w) => {
                let ihdr = w.ihdr;
                p.write.image = Some(ihdr);
                p.write.channels = w.channels;
                p.write.pixel_depth = w.pixel_depth;
                p.write.rowbytes = w.rowbytes;
                p.write.usr_width = ihdr.width;
                p.write.usr_bit_depth = ihdr.bit_depth;
                p.write.usr_channels = w.channels;
                p.pending.interlaced = ihdr.interlace_type != 0;
                written = Some(w.do_filter);
                stage(Ok(w.built))
            }
        }
    });
    run(png_ptr, plan);
    with(png_ptr, |p| {
        if let Some(f) = written {
            p.write.do_filter = f;
        }
        // Upstream assigns, not ors: the signature flag goes.
        p.mode = mode::HAVE_IHDR;
    });
}

/// `png_write_chunk`: a whole chunk from the application's data.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct; `chunk_string` is NULL or four
/// bytes; `data` is valid for `length` bytes, or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_chunk(
    png_ptr: *mut PngStruct,
    chunk_string: *const u8,
    data: *const u8,
    length: usize,
) {
    let name = guard(|| {
        if png_ptr.is_null() || chunk_string.is_null() {
            return None;
        }
        // SAFETY: the C API gives at least four bytes of chunk name.
        Some(u32::from_be_bytes(unsafe {
            chunk_string.cast::<[u8; 4]>().read()
        }))
    });
    let Some(name) = name else {
        return;
    };
    // SAFETY: the caller's contract.
    unsafe { wout::write_complete_chunk(png_ptr, name, data, length) };
}

/// Write the unknown chunks of `info` stored for `location`.
fn write_unknown_chunks(png_ptr: *mut PngStruct, info_ptr: *const PngInfo, location: u8) {
    // The info is borrowed afresh at each use, never across a write
    // callback or a raise.
    // SAFETY: `info_ptr` is live, and the writer only reads it.
    let info = || unsafe { &*info_ptr };
    for i in 0..info().unknown.len() {
        // SAFETY: the table is the info's, `len` live entries `grow` made, none borrowed mutably.
        let Some(chunk) = (unsafe { tables::get(&info().unknown, i) }) else {
            continue;
        };
        if chunk.location & location == 0 {
            continue;
        }
        let name = [chunk.name[0], chunk.name[1], chunk.name[2], chunk.name[3]];
        let (keep, default) = with(png_ptr, |p| {
            (
                i32::from(crate::keep::for_chunk(p, name).unwrap_or(0)),
                p.keep.default,
            )
        });
        let safe_to_copy = name[3] & 0x20 != 0;
        if keep != HANDLE_NEVER
            && (safe_to_copy || keep == HANDLE_ALWAYS || (keep == 0 && default == HANDLE_ALWAYS))
        {
            if chunk.size == 0 {
                raise_warning(png_ptr, c"Writing zero-length unknown chunk");
            }
            // SAFETY: the stored data is `size` bytes.
            unsafe {
                wout::write_complete_chunk(
                    png_ptr,
                    u32::from_be_bytes(name),
                    chunk.data.cast_const(),
                    chunk.size,
                );
            }
        }
    }
}

/// # Safety
/// `png_ptr` is NULL or a live write struct; `info_ptr` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_info_before_PLTE(
    png_ptr: *mut PngStruct,
    info_ptr: *const PngInfo,
) {
    if png_ptr.is_null() || info_ptr.is_null() {
        return;
    }
    if with(png_ptr, |p| p.mode & mode::WROTE_INFO_BEFORE_PLTE != 0) {
        return;
    }
    // The info is borrowed afresh at each use, never across a write
    // callback or a raise.
    // SAFETY: `info_ptr` is live, and the writer only reads it.
    let info = || unsafe { &*info_ptr };
    // SAFETY: `png_ptr` is live.
    unsafe { wout::write_sig(png_ptr) };
    let (have_signature, permitted) = with(png_ptr, |p| {
        (p.mode & mode::HAVE_SIGNATURE != 0, p.mng_features_permitted)
    });
    let (permitted, warning) = wchunk::check_mng_features(have_signature, permitted);
    if let Some(w) = warning {
        with(png_ptr, |p| p.mng_features_permitted = permitted);
        raise_warning(png_ptr, w.as_c_str());
    }
    write_ihdr(png_ptr, info_ptr);
    write_unknown_chunks(png_ptr, info_ptr, LOC_IHDR);
    let valid = info().valid;
    let info_type = info().ihdr.color_type;
    let (color_type, usr_bit_depth) = with(png_ptr, |p| {
        p.write
            .image
            .map_or((0, 0), |i| (i.color_type, p.write.usr_bit_depth))
    });
    let mut at = 0;
    // Verified (WO1): upstream's chunks, in its order.
    while let Some((chunk, next)) =
        wset::next_info_chunk(valid, info_type, at, wset::INFO_BEFORE_PLTE)
    {
        at = next;
        match chunk {
            InfoChunk::Sbit => {
                put(png_ptr, |_| {
                    Ok(wchunk::write_sbit(
                        &info().sig_bit,
                        color_type,
                        usr_bit_depth,
                    ))
                });
            }
            InfoChunk::Clli => {
                put(png_ptr, |_| {
                    Ok(wchunk::write_clli(info().max_cll, info().max_fall))
                });
            }
            InfoChunk::Mdcv => {
                put(png_ptr, |_| Ok(wchunk::write_mdcv(&info().mastering)));
            }
            InfoChunk::Cicp => {
                put(png_ptr, |_| Ok(wchunk::write_cicp(&info().cicp)));
            }
            InfoChunk::Iccp => {
                put(png_ptr, |_| {
                    let (name, profile) = match &info().iccp {
                        Some(i) => (
                            // SAFETY: `i.name` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                            Some(unsafe { i.name.as_slice() }),
                            // SAFETY: as above, for `i.profile`.
                            Some(unsafe { i.profile.as_slice() }),
                        ),
                        None => (None, None),
                    };
                    wchunk::write_iccp(name.map(nul_end), profile)
                });
            }
            InfoChunk::Srgb => {
                put(png_ptr, |_| Ok(wchunk::write_srgb(info().rendering_intent)));
            }
            InfoChunk::Gama => {
                put(png_ptr, |_| Ok(wchunk::write_gama(info().gamma)));
            }
            InfoChunk::Chrm => {
                put(png_ptr, |_| Ok(wchunk::write_chrm(&info().chrm)));
            }
            // Not returned below `INFO_BEFORE_PLTE` (WO1).
            _ => {}
        }
    }
    with(png_ptr, |p| p.mode |= mode::WROTE_INFO_BEFORE_PLTE);
}

/// What `png_write_info` and `png_write_end` do with the text entries: write
/// each one and mark it written.
fn write_text_entries(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    // SAFETY: `info_ptr` is live.
    let count = unsafe { (*info_ptr).text.len() };
    for i in 0..count {
        // SAFETY: `info_ptr` is live; one field.
        let table = unsafe { &(*info_ptr).text };
        // SAFETY: the table is the info's, `len` live entries `grow` made,
        // none borrowed mutably; the entry is copied out.
        let Some(t) = (unsafe { tables::get(table, i) }) else {
            continue;
        };
        let kind = wchunk::text_chunk(t.compression);
        // SAFETY: the entry's strings are NULL or NUL-terminated and live as
        // long as the info.
        let key = unsafe { c_bytes(t.key) };
        // SAFETY: as above.
        let text = unsafe { c_bytes(t.text) };
        // Only an iTXt entry's language fields are read, as libpng reads them
        // (and as png_set_text stores them).
        let (lang, lang_key) = if t.compression > 0 {
            // SAFETY: as above.
            let lang = unsafe { c_bytes(t.lang) };
            // SAFETY: as above.
            (lang, unsafe { c_bytes(t.lang_key) })
        } else {
            (None, None)
        };
        let marked = match kind {
            TextChunk::Itxt => {
                put(png_ptr, |_| {
                    wchunk::write_itxt(t.compression, key, lang, lang_key, text)
                });
                Some(TEXT_ZTXT_WR)
            }
            TextChunk::Ztxt => {
                put(png_ptr, |_| wchunk::write_ztxt(key, text, t.compression));
                Some(TEXT_ZTXT_WR)
            }
            TextChunk::Text => {
                put(png_ptr, |_| wchunk::write_text(key, text));
                Some(TEXT_NONE_WR)
            }
            TextChunk::Skip => None,
        };
        if let Some(m) = marked {
            // SAFETY: `info_ptr` is live; one field.
            let table = unsafe { &mut (*info_ptr).text };
            // SAFETY: the table is the info's, `len` live entries `grow` made,
            // and no other reference to them is live.
            if let Some(t) = unsafe { tables::get_mut(table, i) } {
                t.compression = m;
            }
        }
    }
}

/// # Safety
/// `png_ptr` is NULL or a live write struct; `info_ptr` is NULL or live.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_lines)]
pub unsafe extern "C" fn png_write_info(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    if png_ptr.is_null() || info_ptr.is_null() {
        return;
    }
    // SAFETY: the pointers are live.
    unsafe { png_write_info_before_PLTE(png_ptr, info_ptr) };
    // The info is borrowed afresh at each use, never across a write
    // callback or a raise.
    // SAFETY: `info_ptr` is live, and the writer only reads it.
    let info = move || unsafe { &*info_ptr };
    let valid = info().valid;
    let (color_type, bit_depth) = with(png_ptr, |p| {
        p.write
            .image
            .map_or((0, 0), |i| (i.color_type, i.bit_depth))
    });
    let info_type = info().ihdr.color_type;
    let mut at = wset::INFO_BEFORE_PLTE;
    // Verified (WO1): upstream's chunks and the palette error, in its order.
    while let Some((chunk, next)) = wset::next_info_chunk(valid, info_type, at, wset::INFO_SLOTS) {
        at = next;
        match chunk {
            InfoChunk::Plte => {
                // SAFETY: `png_ptr` is live.
                let wrote = {
                    put(png_ptr, |p| {
                        let n = usize::from(info().num_palette).min(256);
                        // SAFETY: `info().palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        let palette = unsafe { info().palette.as_slice() }.get(..n).unwrap_or(&[]);
                        wchunk::write_plte(color_type, bit_depth, p.mng_features_permitted, palette)
                    })
                };
                if wrote {
                    with(png_ptr, |p| {
                        p.working.num_palette = info().num_palette;
                        p.mode |= mode::HAVE_PLTE;
                    });
                }
            }
            InfoChunk::NoPalette => {
                fail(png_ptr, c"Valid palette required for paletted images");
            }
            InfoChunk::Trns => {
                // `png_write_info` inverts the alpha of a palette image's tRNS when
                // asked to, in the info itself, after PLTE and its check, as
                // upstream does.
                // SAFETY: `info_ptr` is live; no reference to it is held.
                let pre_type = unsafe { (*info_ptr).ihdr.color_type };
                // SAFETY: as above.
                let pre_num_trans = unsafe { (*info_ptr).num_trans };
                // Verified (WG1): the gate; PX1: the inversion.
                if wset::invert_trns_step(pre_type, with(png_ptr, |p| p.pending.transformations)) {
                    // SAFETY: `info_ptr` is live and no reference to it is in use.
                    let alpha = unsafe { &mut (*info_ptr).trans_alpha };
                    let end = usize::from(pre_num_trans).min(256);
                    // SAFETY: `alpha` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                    palette::invert_alphas(unsafe { alpha.as_mut_slice() }, end);
                }
                {
                    put(png_ptr, |p| {
                        // SAFETY: `info().trans_alpha` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        let alpha = unsafe { info().trans_alpha.as_slice() };
                        wchunk::write_trns(
                            alpha,
                            &info().trans_color,
                            i32::from(info().num_trans),
                            info().ihdr.color_type,
                            bit_depth,
                            p.working.num_palette,
                            p.app_warnings_warn,
                        )
                    });
                }
            }
            InfoChunk::Bkgd => {
                put(png_ptr, |p| {
                    Ok(wchunk::write_bkgd(
                        &info().background,
                        info().ihdr.color_type,
                        bit_depth,
                        p.working.num_palette,
                        p.mng_features_permitted,
                    ))
                });
            }
            InfoChunk::Exif => {
                put(png_ptr, |_| {
                    // SAFETY: `info().exif` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                    Ok(wchunk::write_exif(unsafe { info().exif.as_slice() }))
                });
                with(png_ptr, |p| p.mode |= mode::WROTE_EXIF);
            }
            InfoChunk::Hist => {
                put(png_ptr, |p| {
                    let n = usize::from(info().num_palette).min(256);
                    // SAFETY: `info().hist` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                    let hist = unsafe { info().hist.as_slice() }.get(..n).unwrap_or(&[]);
                    Ok(wchunk::write_hist(hist, p.working.num_palette))
                });
            }
            InfoChunk::Offs => {
                put(png_ptr, |_| {
                    Ok(wchunk::write_offs(
                        info().x_offset,
                        info().y_offset,
                        i32::from(info().offset_unit_type),
                    ))
                });
            }
            InfoChunk::Pcal => {
                // The parameters live in a local the chunk borrows until it is
                // written.
                let (params, n) = info().pcal.as_ref().map_or(([&[][..]; 255], 0), |c| {
                    // SAFETY: `c` is the info's stored pCAL, its parameter blocks
                    // live and not borrowed mutably.
                    unsafe { pcal_params(c) }
                });
                put(png_ptr, |_| match &info().pcal {
                    Some(c) => wchunk::write_pcal(
                        // SAFETY: `c.purpose` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        Some(nul_end(unsafe { c.purpose.as_slice() })),
                        c.x0,
                        c.x1,
                        i32::from(c.kind),
                        // SAFETY: `c.units` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        nul_end(unsafe { c.units.as_slice() }),
                        &params[..n],
                    ),
                    None => Err(Fatal {
                        warnings: Warnings::new(),
                        message: Msg::NoPcalData,
                    }),
                });
            }
            InfoChunk::Scal => {
                put(png_ptr, |_| match info().scal {
                    Some(s) => Ok(wchunk::write_scal(
                        i32::from(s.unit),
                        // SAFETY: `s.width` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        nul_end(unsafe { s.width.as_slice() }),
                        // SAFETY: `s.height` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        nul_end(unsafe { s.height.as_slice() }),
                    )),
                    None => Err(Fatal {
                        warnings: Warnings::new(),
                        message: Msg::NoScalData,
                    }),
                });
            }
            InfoChunk::Phys => {
                put(png_ptr, |_| {
                    Ok(wchunk::write_phys(
                        info().x_pixels_per_unit,
                        info().y_pixels_per_unit,
                        i32::from(info().phys_unit_type),
                    ))
                });
            }
            InfoChunk::Time => {
                put(png_ptr, |_| Ok(wchunk::write_time(&info().mod_time)));
                with(png_ptr, |p| p.mode |= mode::WROTE_TIME);
            }
            InfoChunk::Splt => {
                for i in 0..info().splt.len() {
                    // SAFETY: the table is the info's, `len` live entries `grow` made,
                    // none borrowed mutably; the entry is copied out.
                    let Some(s) = (unsafe { tables::get(&info().splt, i) }) else {
                        continue;
                    };
                    // SAFETY: the palette's name and entries are the info's.
                    let name = unsafe { c_bytes(s.name) };
                    let entries: &[_] = if s.entries.is_null() {
                        &[]
                    } else {
                        // SAFETY: the palette's table holds `nentries` entries.
                        unsafe {
                            std::slice::from_raw_parts(
                                s.entries,
                                usize::try_from(s.nentries).unwrap_or(0),
                            )
                        }
                    };
                    put(png_ptr, |_| wchunk::write_splt(name, s.depth, entries));
                }
            }
            // Not returned from `INFO_BEFORE_PLTE` on (WO1).
            _ => {}
        }
    }
    write_text_entries(png_ptr, info_ptr);
    write_unknown_chunks(png_ptr, info_ptr, LOC_PLTE);
}

// ------------------------------------------------------------------ rows

/// `png_write_start_row`: the row buffers and the first pass.
fn start_row(png_ptr: *mut PngStruct) {
    let sizes = with(png_ptr, |p| {
        let image = p.write.image?;
        let w = &mut p.write;
        let usr_depth = u32::from(w.usr_channels) * u32::from(w.usr_bit_depth);
        let buf_size = interlace::rowbytes(usr_depth, image.width) + 1;
        let filters = wfilter::start_row_filters(w.do_filter, image.width, image.height);
        w.do_filter = filters;
        Some((buf_size, wfilter::needs_prev_row(filters)))
    });
    let Some((buf_size, needs_prev)) = sizes else {
        return;
    };
    // The buffers come from the hooks, outside `with`: the row, the previous
    // row when a filter needs it, and the filtered row with its filter byte.
    // SAFETY: `png_ptr` is a live write struct and nothing droppable is live.
    unsafe { fresh_block(png_ptr, Slot::Row, buf_size) };
    // SAFETY: as above.
    unsafe { fresh_block(png_ptr, Slot::Prev, if needs_prev { buf_size } else { 0 }) };
    // SAFETY: as above.
    unsafe { fresh_block(png_ptr, Slot::Filtered, buf_size) };
    with(png_ptr, |p| {
        let Some(image) = p.write.image else {
            return;
        };
        let w = &mut p.write;
        // Verified (WR1).
        (w.usr_width, w.num_rows) = interlace::write_start_dims(
            image.width,
            image.height,
            image.interlace_type != 0,
            p.pending.transformations & flag::INTERLACE != 0,
        );
        w.started = true;
    });
}

/// `png_write_finish_row`.
fn finish_row(png_ptr: *mut PngStruct) {
    let last = with(png_ptr, |p| {
        let Some(image) = p.write.image else {
            return true;
        };
        let handling = p.pending.transformations & flag::INTERLACE != 0;
        let w = &mut p.write;
        w.row_number += 1;
        if w.row_number < w.num_rows {
            return false;
        }
        if image.interlace_type != 0 {
            w.row_number = 0;
            // Verified (WR1): the next pass, skipping empty ones unless
            // the application picks the interlaced pixels.
            (w.pass, w.usr_width, w.num_rows) = interlace::write_next_pass(
                image.width,
                image.height,
                w.pass,
                w.usr_width,
                w.num_rows,
                handling,
            );
            if w.pass < 7 {
                let depth = u32::from(w.usr_channels) * u32::from(w.usr_bit_depth);
                let n = (interlace::rowbytes(depth, image.width) + 1).min(w.prev_row.len());
                // SAFETY: `w.prev_row` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                if let Some(head) = unsafe { w.prev_row.as_mut_slice() }.get_mut(..n) {
                    head.fill(0);
                }
                return false;
            }
        }
        true
    });
    if last {
        // SAFETY: a null input of length 0 is how the end is flushed.
        unsafe { wout::compress_idat(png_ptr, std::ptr::null(), 0, Z_FINISH) };
    }
}

/// `png_do_write_transformations`' first step, the application's user
/// transform, when `flags` asks for it. The built-in steps after it are
/// `wsteps::write_row_steps`'.
fn write_user_transform(png_ptr: *mut PngStruct, info: &mut RowInfo, flags: u32) {
    if flags & flag::USER_TRANSFORM != 0 {
        let (callback, row) = with(png_ptr, |p| {
            (
                p.pending.write_user_transform_fn,
                p.write.row_buf.as_mut_ptr().wrapping_add(1),
            )
        });
        let mut c = CRowInfo {
            width: info.width,
            pad_width: 0,
            rowbytes: info.rowbytes,
            color_type: info.color_type,
            bit_depth: info.bit_depth,
            channels: info.channels,
            pixel_depth: info.pixel_depth,
            pad_end: 0,
        };
        if let Some(callback) = callback {
            // SAFETY: the application's callback, called as the C API
            // defines, with the row's description and bytes.
            let c: *mut std::ffi::c_void = (&raw mut c).cast();
            // SAFETY: as above.
            unsafe { callback.call(png_ptr, c, row) };
        }
        *info = RowInfo {
            width: c.width,
            rowbytes: c.rowbytes,
            color_type: c.color_type,
            bit_depth: c.bit_depth,
            channels: c.channels,
            pixel_depth: c.pixel_depth,
        };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live write struct; `row` is valid for a row of
/// the application's pixels.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_lines)]
pub unsafe extern "C" fn png_write_row(png_ptr: *mut PngStruct, row: *const u8) {
    if png_ptr.is_null() {
        return;
    }
    // Verified (WG1): every gate of the row below but the depth check.
    if with(png_ptr, |p| {
        wset::write_row_first(p.write.row_number, p.write.pass)
    }) {
        if with(png_ptr, |p| p.mode & mode::WROTE_INFO_BEFORE_PLTE == 0) {
            fail(
                png_ptr,
                c"png_write_info was never called before png_write_row",
            );
        }
        start_row(png_ptr);
    }
    let Some((image, usr_width, pass, row_number, usr_depth, flags)) = with(png_ptr, |p| {
        p.write.image.map(|i| {
            (
                i,
                p.write.usr_width,
                p.write.pass,
                p.write.row_number,
                u32::from(p.write.usr_channels) * u32::from(p.write.usr_bit_depth),
                p.pending.transformations,
            )
        })
    }) else {
        return;
    };
    if wset::write_handling(image.interlace_type, flags)
        && interlace::skip_row(pass, row_number, image.width)
    {
        finish_row(png_ptr);
        return;
    }
    let mut info = RowInfo {
        width: usr_width,
        rowbytes: interlace::rowbytes(usr_depth, usr_width),
        color_type: image.color_type,
        bit_depth: with(png_ptr, |p| p.write.usr_bit_depth),
        channels: with(png_ptr, |p| p.write.usr_channels),
        pixel_depth: u8::try_from(usr_depth & 0xff).unwrap_or(u8::MAX),
    };
    // The application's row into the buffer, after the filter byte.
    let given: &[u8] = if row.is_null() {
        &[]
    } else {
        // SAFETY: the application's row holds `rowbytes` bytes.
        unsafe { std::slice::from_raw_parts(row, info.rowbytes) }
    };
    with(png_ptr, |p| {
        // SAFETY: `p.write.row_buf` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let room = unsafe { p.write.row_buf.as_mut_slice() }
            .get_mut(1..)
            .unwrap_or(&mut []);
        let n = given.len().min(room.len());
        if let (Some(dst), Some(src)) = (room.get_mut(..n), given.get(..n)) {
            dst.copy_from_slice(src);
        }
    });
    if wset::write_interlace_step(image.interlace_type, pass, flags) {
        let width_after = with(png_ptr, |p| {
            // SAFETY: `p.write.row_buf` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            let Some(buf) = unsafe { p.write.row_buf.as_mut_slice() }.get_mut(1..) else {
                return 0;
            };
            wtran::write_interlace(&mut info, buf, pass);
            info.width
        });
        if width_after == 0 {
            finish_row(png_ptr);
            return;
        }
    }
    write_user_transform(png_ptr, &mut info, flags);
    // Verified (WS2): the built-in transforms under their flags, the depth
    // check, MNG's intrapixel differencing and the palette index check, in
    // upstream's order.
    let depth_ok = with(png_ptr, |p| {
        let steps = WriteSteps {
            flags,
            filler_after: p.write.filler_after,
            bit_depth: image.bit_depth,
            shift: p.pending.shift,
            mng_features_permitted: p.mng_features_permitted,
            filter_method: image.filter_type,
            num_palette: p.working.num_palette,
            pixel_depth: p.write.pixel_depth,
        };
        let mut max = p.write.num_palette_max;
        // SAFETY: `p.write.row_buf` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let row = unsafe { p.write.row_buf.as_mut_slice() }
            .get_mut(1..)
            .unwrap_or(&mut []);
        let ok = write_row_steps(&mut info, row, &steps, &mut max);
        p.write.num_palette_max = max;
        ok
    });
    if !depth_ok {
        fail(png_ptr, c"internal write transform logic error");
    }
    // Find a filter, filter the row and compress it.
    let (ptr, len) = with(png_ptr, |p| {
        let w = &mut p.write;
        let end = (1 + info.rowbytes).min(w.row_buf.len());
        // SAFETY: `w.row_buf` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        let row = unsafe { w.row_buf.as_slice() }.get(1..end).unwrap_or(&[]);
        let prev = if w.prev_row.len() >= end {
            // SAFETY: `w.prev_row` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            unsafe { w.prev_row.as_slice() }.get(1..end).unwrap_or(&[])
        } else {
            &[]
        };
        let n = row.len();
        // SAFETY: `w.filtered` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        let Some(out) = unsafe { w.filtered.as_mut_slice() }.get_mut(1..=n) else {
            return (std::ptr::null(), 0);
        };
        let f = wfilter::find_filter(w.do_filter, info.pixel_depth, row, prev, out);
        // SAFETY: `w.filtered` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
        if let Some(first) = unsafe { w.filtered.as_mut_slice() }.first_mut() {
            *first = f;
        }
        (w.filtered.as_ptr(), 1 + n)
    });
    // SAFETY: `ptr` is the struct's filtered row, `len` bytes.
    unsafe { wout::compress_idat(png_ptr, ptr, len, Z_NO_FLUSH) };
    with(png_ptr, |p| {
        if !p.write.prev_row.is_empty() {
            let w = &mut p.write;
            std::mem::swap(&mut w.row_buf, &mut w.prev_row);
        }
    });
    finish_row(png_ptr);
    // The rows since the last flush, and the flush when the interval is up.
    let flush_now = with(png_ptr, |p| {
        let flush_now;
        (p.write.flush_rows, flush_now) = wset::flush_step(p.write.flush_rows, p.write.flush_dist);
        flush_now
    });
    if flush_now {
        // SAFETY: `png_ptr` is a live write struct; nothing droppable is live.
        unsafe { crate::wconfig::png_write_flush(png_ptr) };
    }
    let (callback, number, pass) = with(png_ptr, |p| {
        (p.pending.write_row_fn, p.write.row_number, p.write.pass)
    });
    if let Some(callback) = callback {
        // SAFETY: the application's callback, called as the C API defines.
        unsafe { callback.call(png_ptr, number, c_int::try_from(pass).unwrap_or(0)) };
    }
}

/// # Safety
/// `png_ptr` is NULL or a live write struct; `row` is an array of
/// `num_rows` pointers to rows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_rows(png_ptr: *mut PngStruct, row: *mut *mut u8, num_rows: u32) {
    if !guard(|| !png_ptr.is_null()) {
        return;
    }
    for i in 0..num_rows as usize {
        let r = guard(|| {
            let slot = row.wrapping_add(i);
            // SAFETY: the application's array holds `num_rows` pointers.
            unsafe { slot.read() }
        });
        // SAFETY: the rows are the application's, as the C API requires.
        unsafe { png_write_row(png_ptr, r) };
    }
}

// ------------------------------------------------------------------- end

/// # Safety
/// `png_ptr` is NULL or a live write struct; `info_ptr` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_end(png_ptr: *mut PngStruct, info_ptr: *mut PngInfo) {
    if png_ptr.is_null() {
        return;
    }
    if with(png_ptr, |p| p.mode & mode::HAVE_IDAT == 0) {
        fail(png_ptr, c"No IDATs written into file");
    }
    let too_big = with(png_ptr, |p| {
        // Verified (WG1).
        p.write.image.is_some_and(|i| {
            wset::palette_index_exceeded(
                i.color_type,
                p.write.num_palette_max,
                p.working.num_palette,
            )
        })
    });
    if too_big {
        benign_error(png_ptr, c"Wrote palette index exceeding num_palette");
    }
    if !info_ptr.is_null() {
        // SAFETY: `info_ptr` is live.
        let valid = unsafe { (*info_ptr).valid };
        // SAFETY: as above.
        let time = unsafe { (*info_ptr).mod_time };
        let wrote_time = with(png_ptr, |p| p.mode & mode::WROTE_TIME != 0);
        if valid & INFO_TIME != 0 && !wrote_time {
            put(png_ptr, |_| Ok(wchunk::write_time(&time)));
        }
        write_text_entries(png_ptr, info_ptr);
        let wrote_exif = with(png_ptr, |p| p.mode & mode::WROTE_EXIF != 0);
        if valid & INFO_EXIF != 0 && !wrote_exif {
            // The info is borrowed afresh at each use, never across a write
            // callback or a raise.
            // SAFETY: `info_ptr` is live, and the writer only reads it.
            let info = || unsafe { &*info_ptr };
            put(png_ptr, |_| {
                // SAFETY: `info().exif` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                Ok(wchunk::write_exif(unsafe { info().exif.as_slice() }))
            });
        }
        write_unknown_chunks(png_ptr, info_ptr, LOC_AFTER_IDAT);
    }
    with(png_ptr, |p| p.mode |= mode::AFTER_IDAT);
    // SAFETY: `png_ptr` is live.
    unsafe {
        wout::write_complete_chunk(png_ptr, u32::from_be_bytes(*b"IEND"), std::ptr::null(), 0)
    };
    with(png_ptr, |p| p.mode |= mode::HAVE_IEND);
}

// ------------------------------------------------------------- png_write_png

/// `PNG_TRANSFORM_*` flags `png_write_png` takes.
mod png_transform {
    pub(super) const PACKING: u32 = 0x0004;
    pub(super) const PACKSWAP: u32 = 0x0008;
    pub(super) const INVERT_MONO: u32 = 0x0020;
    pub(super) const SHIFT: u32 = 0x0040;
    pub(super) const BGR: u32 = 0x0080;
    pub(super) const SWAP_ALPHA: u32 = 0x0100;
    pub(super) const SWAP_ENDIAN: u32 = 0x0200;
    pub(super) const INVERT_ALPHA: u32 = 0x0400;
    pub(super) const STRIP_FILLER_BEFORE: u32 = 0x0800;
    pub(super) const STRIP_FILLER_AFTER: u32 = 0x1000;
}

/// The image of the write struct, for the transform requests.
fn write_image(png_ptr: *mut PngStruct) -> (u8, u8) {
    with(png_ptr, |p| {
        p.write
            .image
            .map_or((0, 0), |i| (i.color_type, i.bit_depth))
    })
}

/// `png_set_filler` on a write struct: the filler is stripped.
pub(crate) fn set_filler(png_ptr: *mut PngStruct, after: bool) {
    let (color_type, depth) = write_image(png_ptr);
    // The channels or the refusal: verified (FC1).
    match wset::write_filler_channels(color_type, depth) {
        Ok(channels) => with(png_ptr, |p| p.write.usr_channels = channels),
        Err(FillerRefusal::LowBitDepthGray) => {
            app_error(
                png_ptr,
                c"png_set_filler is invalid for low bit depth gray output",
            );
            return;
        }
        Err(FillerRefusal::ColorType) => {
            app_error(png_ptr, c"png_set_filler: inappropriate color type");
            return;
        }
    };
    with(png_ptr, |p| {
        p.pending.transformations |= flag::FILLER;
        p.write.filler_after = after;
    });
}

/// Write the whole image: the header, the rows `png_read_png` or the
/// application left in the info, and the end.
///
/// # Safety
/// `png_ptr` is NULL or a live write struct; `info_ptr` is NULL or live;
/// `params` is unused.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_write_png(
    png_ptr: *mut PngStruct,
    info_ptr: *mut PngInfo,
    transforms: c_int,
    params: *mut std::ffi::c_void,
) {
    let _ = params;
    if png_ptr.is_null() || info_ptr.is_null() {
        return;
    }
    // SAFETY: `info_ptr` is live.
    if unsafe { (*info_ptr).valid } & INFO_IDAT == 0 {
        app_error(png_ptr, c"no rows for png_write_image to write");
        return;
    }
    // SAFETY: both are live.
    unsafe { png_write_info(png_ptr, info_ptr) };
    // The bits of the int, as upstream tests them: a negative value asks
    // for every transform.
    let t = transforms.cast_unsigned();
    let depth = write_image(png_ptr).1;
    if t & png_transform::INVERT_MONO != 0 {
        with(png_ptr, |p| p.pending.transformations |= flag::INVERT_MONO);
    }
    // SAFETY: `info_ptr` is live.
    let valid = unsafe { (*info_ptr).valid };
    // SAFETY: as above.
    let sig_bit = unsafe { (*info_ptr).sig_bit };
    if t & png_transform::SHIFT != 0 && valid & INFO_SBIT != 0 {
        crate::transforms::set_shift(png_ptr, &sig_bit);
    }
    if t & png_transform::PACKING != 0 && depth < 8 {
        with(png_ptr, |p| {
            p.pending.transformations |= flag::PACK;
            p.write.usr_bit_depth = 8;
        });
    }
    if t & png_transform::SWAP_ALPHA != 0 {
        with(png_ptr, |p| p.pending.transformations |= flag::SWAP_ALPHA);
    }
    if t & (png_transform::STRIP_FILLER_AFTER | png_transform::STRIP_FILLER_BEFORE) != 0 {
        if t & png_transform::STRIP_FILLER_AFTER != 0 {
            if t & png_transform::STRIP_FILLER_BEFORE != 0 {
                app_error(
                    png_ptr,
                    c"PNG_TRANSFORM_STRIP_FILLER: BEFORE+AFTER not supported",
                );
            }
            set_filler(png_ptr, true);
        } else {
            set_filler(png_ptr, false);
        }
    }
    if t & png_transform::BGR != 0 {
        with(png_ptr, |p| p.pending.transformations |= flag::BGR);
    }
    if t & png_transform::SWAP_ENDIAN != 0 && depth == 16 {
        with(png_ptr, |p| p.pending.transformations |= flag::SWAP_BYTES);
    }
    if t & png_transform::PACKSWAP != 0 && depth < 8 {
        with(png_ptr, |p| p.pending.transformations |= flag::PACKSWAP);
    }
    if t & png_transform::INVERT_ALPHA != 0 {
        with(png_ptr, |p| p.pending.transformations |= flag::INVERT_ALPHA);
    }
    // SAFETY: `info_ptr` is live.
    let rows = unsafe { (*info_ptr).row_pointers.0 };
    // SAFETY: `png_ptr` is live; the info holds a pointer per row.
    unsafe { crate::wconfig::png_write_image(png_ptr, rows) };
    // SAFETY: both are live.
    unsafe { png_write_end(png_ptr, info_ptr) };
}
