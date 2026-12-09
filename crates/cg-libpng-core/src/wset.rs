//! The checks of the write settings: the compression window and method, the
//! compression buffer's size, the row filter method and the flush distance.
//! Upstream: `png_set_compression_window_bits`,
//! `png_set_compression_method`, their text twins,
//! `png_set_compression_buffer_size` and `png_set_filter` in pngset.c and
//! pngwrite.c, and `png_set_flush` in pngwrite.c. Also the user channels
//! `png_set_filler` (pngtrans.c) stores on a write struct, and the gates of
//! `png_write_row`, `png_write_end` and `png_write_info`'s tRNS inversion
//! (pngwrite.c), and the chunks `png_write_info_before_PLTE` and
//! `png_write_info` write, in their order.
//!
//! Every function in this file is verified (verus/theorems/WS1.md,
//! FC1.md for `write_filler_channels`, WG1.md for the write gates and WO1.md
//! for the chunk order). The
//! fence maps each value to upstream's message and raises it.

use crate::ihdr::{INTRAPIXEL_DIFFERENCING, MNG_FILTER_64, UINT_31_MAX};
use crate::rtran::{PALETTE, flag};
use vstd::prelude::*;

verus! {

/// Why `window_bits` moved the window into PNG's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WindowWarning {
    /// Above 15: "Only compression windows <= 32k supported by PNG".
    TooLarge,
    /// Below 8: "Only compression windows >= 256 supported by PNG".
    TooSmall,
}

/// The window `png_set_compression_window_bits` and
/// `png_set_text_compression_window_bits` store: `bits` brought into 8 to
/// 15, with the warning for a value outside.
///
/// Verified (verus/theorems/WS1.md): exactly that.
pub fn window_bits(bits: i32) -> (r: (i32, Option<WindowWarning>))
    ensures
        bits > 15 ==> r == (15i32, Some(WindowWarning::TooLarge)),
        bits < 8 ==> r == (8i32, Some(WindowWarning::TooSmall)),
        8 <= bits <= 15 ==> r == (bits, None::<WindowWarning>),
{
    if bits > 15 {
        (15, Some(WindowWarning::TooLarge))
    } else if bits < 8 {
        (8, Some(WindowWarning::TooSmall))
    } else {
        (bits, None)
    }
}

/// Whether `png_set_compression_method` and
/// `png_set_text_compression_method` take `method` without the warning
/// "Only compression method 8 is supported by PNG". Both store it either
/// way.
///
/// Verified (verus/theorems/WS1.md): exactly for 8, deflate.
pub fn is_deflate(method: i32) -> (r: bool)
    ensures
        r == (method == 8),
{
    method == 8
}

/// `PNG_UINT_31_MAX` (`ihdr::UINT_31_MAX`), the largest compression buffer
/// size.
pub const BUFFER_SIZE_MAX: usize = UINT_31_MAX as usize;

/// What `png_set_compression_buffer_size` does with a size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BufferSize {
    /// 0 or above `PNG_UINT_31_MAX`: the error "invalid compression buffer
    /// size".
    Invalid,
    /// A read struct: the size is its IDAT read size.
    ReadSize(u32),
    /// The compressor is in use: the warning "Compression buffer size cannot
    /// be changed because it is in use", and nothing changes.
    InUse,
    /// Below 6, where deflate can loop forever on a sync flush: the warning
    /// "Compression buffer size cannot be reduced below 6", and nothing
    /// changes.
    TooSmall,
    /// The size the buffer has: nothing changes.
    Keep,
    /// A new size: the old buffer is freed and the size stored.
    Replace,
}

/// The decision of `png_set_compression_buffer_size` for `size`, on a read
/// struct when `read`, with the compressor in use when `in_use`, and with
/// the write buffer at `current` bytes. Upstream's `ZLIB_IO_MAX` clamp
/// never applies: it is `(uInt)-1`, above every size that passes the first
/// test.
///
/// Verified (verus/theorems/WS1.md): the tests in upstream's order.
pub fn buffer_size(size: usize, read: bool, in_use: bool, current: usize) -> (r: BufferSize)
    ensures
        size == 0 || size > BUFFER_SIZE_MAX ==> r == BufferSize::Invalid,
        1 <= size <= BUFFER_SIZE_MAX ==> {
            &&& read ==> r == BufferSize::ReadSize(size as u32)
            &&& !read && in_use ==> r == BufferSize::InUse
            &&& !read && !in_use && size < 6 ==> r == BufferSize::TooSmall
            &&& !read && !in_use && size >= 6 && size == current ==> r == BufferSize::Keep
            &&& !read && !in_use && size >= 6 && size != current ==> r == BufferSize::Replace
        },
{
    if size == 0 || size > BUFFER_SIZE_MAX {
        BufferSize::Invalid
    } else if read {
        #[allow(clippy::cast_possible_truncation)]  // at most PNG_UINT_31_MAX here
        BufferSize::ReadSize(size as u32)
    } else if in_use {
        BufferSize::InUse
    } else if size < 6 {
        BufferSize::TooSmall
    } else if size == current {
        BufferSize::Keep
    } else {
        BufferSize::Replace
    }
}

/// Whether `png_set_filter` takes `method` under the MNG features
/// `mng_features` permits, rather than raising "Unknown custom filter
/// method": method 0, or the intrapixel method 64 when
/// `PNG_FLAG_MNG_FILTER_64` is permitted, which upstream turns into 0.
///
/// Verified (verus/theorems/WS1.md): exactly those.
pub fn filter_method_ok(mng_features: u32, method: i32) -> (r: bool)
    ensures
        r == (method == 0 || (mng_features & MNG_FILTER_64 != 0 && method == 64)),
{
    method == 0 || (mng_features & MNG_FILTER_64 != 0 && method == INTRAPIXEL_DIFFERENCING as i32)
}

/// The rows between flushes `png_set_flush` stores: `nrows`, or 0 (no
/// flushing) for 0 or less.
///
/// Verified (verus/theorems/WS1.md): exactly that.
pub fn flush_dist(nrows: i32) -> (r: u32)
    ensures
        nrows <= 0 ==> r == 0,
        nrows > 0 ==> r == nrows,
{
    if nrows <= 0 {
        0
    } else {
        #[allow(clippy::cast_sign_loss)]  // positive here
        let r = nrows as u32;
        r
    }
}

/// Why `png_set_filler` refuses a write struct's image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FillerRefusal {
    /// Gray below 8 bits: "png_set_filler is invalid for low bit depth gray
    /// output".
    LowBitDepthGray,
    /// Neither RGB nor gray: "png_set_filler: inappropriate color type".
    ColorType,
}

/// The user channels `png_set_filler` stores on a write struct: 4 for an
/// RGB image (`color_type` 2), 2 for a gray one (0) of 8 bits or more, or
/// the refusal upstream raises (the caller stores nothing then).
///
/// Verified (verus/theorems/FC1.md): exactly pngtrans.c's switch.
pub fn write_filler_channels(color_type: u8, bit_depth: u8) -> (r: Result<u8, FillerRefusal>)
    ensures
        r == (if color_type == 2 {
            Ok::<u8, FillerRefusal>(4)
        } else if color_type == 0 && bit_depth >= 8 {
            Ok(2)
        } else if color_type == 0 {
            Err(FillerRefusal::LowBitDepthGray)
        } else {
            Err(FillerRefusal::ColorType)
        }),
{
    if color_type == 2 {
        Ok(4)
    } else if color_type == 0 {
        if bit_depth >= 8 {
            Ok(2)
        } else {
            Err(FillerRefusal::LowBitDepthGray)
        }
    } else {
        Err(FillerRefusal::ColorType)
    }
}

/// Whether `png_write_row` starts the rows (`png_write_start_row`): its
/// first call, at row 0 of pass 0.
///
/// Verified (verus/theorems/WG1.md): exactly that.
pub fn write_row_first(row_number: u32, pass: usize) -> (r: bool)
    ensures
        r == (row_number == 0 && pass == 0),
{
    row_number == 0 && pass == 0
}

/// Whether the library picks an interlaced image's pixels for each pass
/// (`png_ptr->interlaced` with `PNG_INTERLACE`): `png_write_row` then skips
/// the rows a pass does not hold.
///
/// Verified (verus/theorems/WG1.md): an interlaced image
/// (`interlace_type != 0`) and `PNG_INTERLACE` (0x0002).
pub fn write_handling(interlace_type: u8, flags: u32) -> (r: bool)
    ensures
        r == (interlace_type != 0 && flags & 0x0002u32 != 0),
{
    interlace_type != 0 && flags & flag::INTERLACE != 0
}

/// Whether `png_write_row` runs `png_do_write_interlace` on the row of
/// pass `pass`: as `write_handling`, before the last pass (pass 6 holds
/// every column of its rows).
///
/// Verified (verus/theorems/WG1.md): an interlaced image, `pass < 6` and
/// `PNG_INTERLACE` (0x0002).
pub fn write_interlace_step(interlace_type: u8, pass: usize, flags: u32) -> (r: bool)
    ensures
        r == (interlace_type != 0 && pass < 6 && flags & 0x0002u32 != 0),
{
    write_handling(interlace_type, flags) && pass < 6
}

/// Whether `png_write_row` checks a row's palette indexes: a palette row
/// (`color_type` 3) while `num_palette_max` is not negative (negative
/// disables the check).
///
/// Verified (verus/theorems/WG1.md): exactly that.
pub fn write_palette_check(color_type: u8, num_palette_max: i32) -> (r: bool)
    ensures
        r == (color_type == 3 && num_palette_max >= 0),
{
    color_type == PALETTE && num_palette_max >= 0
}

/// Whether `png_write_end` raises "Wrote palette index exceeding
/// num_palette": a palette image (`color_type` 3) whose largest index
/// written is at least `num_palette`.
///
/// Verified (verus/theorems/WG1.md): exactly that.
pub fn palette_index_exceeded(color_type: u8, num_palette_max: i32, num_palette: u16) -> (r:
    bool)
    ensures
        r == (color_type == 3 && num_palette_max >= num_palette as i32),
{
    color_type == PALETTE && num_palette_max >= i32::from(num_palette)
}

/// The rows since the last flush once `png_write_row` wrote one more, and
/// whether it flushes now: `flush_rows` plus one, and a flush when a
/// distance is set (`flush_dist > 0`) and the count reached it.
///
/// Verified (verus/theorems/WG1.md): exactly that. The count stays at
/// `u32::MAX` where upstream's `png_uint_32` would wrap to 0.
pub fn flush_step(flush_rows: u32, flush_dist: u32) -> (r: (u32, bool))
    ensures
        r.0 == (if flush_rows < 0xffff_ffffu32 {
            (flush_rows + 1) as u32
        } else {
            flush_rows
        }),
        r.1 == (flush_dist > 0 && r.0 >= flush_dist),
{
    let rows = if flush_rows < u32::MAX {
        flush_rows + 1
    } else {
        flush_rows
    };
    (rows, flush_dist > 0 && rows >= flush_dist)
}

/// Whether `png_write_info` inverts the tRNS alphas in the info before it
/// writes tRNS: a palette image (`color_type` 3) with `PNG_INVERT_ALPHA`.
///
/// Verified (verus/theorems/WG1.md): `color_type` 3 and
/// `PNG_INVERT_ALPHA` (0x8_0000).
pub fn invert_trns_step(color_type: u8, flags: u32) -> (r: bool)
    ensures
        r == (color_type == 3 && flags & 0x8_0000u32 != 0),
{
    color_type == PALETTE && flags & flag::INVERT_ALPHA != 0
}

/// A chunk `png_write_info_before_PLTE` or `png_write_info` writes when the
/// info holds it, or the palette error between them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InfoChunk {
    Sbit,
    Clli,
    Mdcv,
    Cicp,
    Iccp,
    Srgb,
    Gama,
    Chrm,
    Plte,
    /// A palette image without PLTE: the error "Valid palette required for
    /// paletted images".
    NoPalette,
    Trns,
    Bkgd,
    Exif,
    Hist,
    Offs,
    Pcal,
    Scal,
    Phys,
    Time,
    Splt,
}

/// The positions of the chunks `png_write_info_before_PLTE` writes:
/// `0..INFO_BEFORE_PLTE`.
pub const INFO_BEFORE_PLTE: usize = 8;

/// The positions of every chunk the two write: `0..INFO_SLOTS`; those of
/// `png_write_info` after `png_write_info_before_PLTE` are
/// `INFO_BEFORE_PLTE..INFO_SLOTS`.
pub const INFO_SLOTS: usize = 19;

/// The `PNG_INFO_*` bit (`info::INFO_*`) of position `k` in upstream's
/// order (pngwrite.c, libpng 1.6.59): sBIT, cLLI, mDCV, cICP, iCCP, sRGB,
/// gAMA, cHRM, then PLTE, tRNS, bKGD, eXIf, hIST, oFFs, pCAL, sCAL, pHYs,
/// tIME, sPLT; 0 past the end.
pub open spec fn spec_info_bit(k: int) -> u32 {
    if k == 0 {
        0x0002u32
    } else if k == 1 {
        0x4_0000u32
    } else if k == 2 {
        0x8_0000u32
    } else if k == 3 {
        0x2_0000u32
    } else if k == 4 {
        0x1000u32
    } else if k == 5 {
        0x0800u32
    } else if k == 6 {
        0x0001u32
    } else if k == 7 {
        0x0004u32
    } else if k == 8 {
        0x0008u32
    } else if k == 9 {
        0x0010u32
    } else if k == 10 {
        0x0020u32
    } else if k == 11 {
        0x1_0000u32
    } else if k == 12 {
        0x0040u32
    } else if k == 13 {
        0x0100u32
    } else if k == 14 {
        0x0400u32
    } else if k == 15 {
        0x4000u32
    } else if k == 16 {
        0x0080u32
    } else if k == 17 {
        0x0200u32
    } else if k == 18 {
        0x2000u32
    } else {
        0u32
    }
}

/// The chunk of position `k`, in the order of `spec_info_bit`.
pub open spec fn spec_info_kind(k: int) -> InfoChunk {
    if k == 0 {
        InfoChunk::Sbit
    } else if k == 1 {
        InfoChunk::Clli
    } else if k == 2 {
        InfoChunk::Mdcv
    } else if k == 3 {
        InfoChunk::Cicp
    } else if k == 4 {
        InfoChunk::Iccp
    } else if k == 5 {
        InfoChunk::Srgb
    } else if k == 6 {
        InfoChunk::Gama
    } else if k == 7 {
        InfoChunk::Chrm
    } else if k == 8 {
        InfoChunk::Plte
    } else if k == 9 {
        InfoChunk::Trns
    } else if k == 10 {
        InfoChunk::Bkgd
    } else if k == 11 {
        InfoChunk::Exif
    } else if k == 12 {
        InfoChunk::Hist
    } else if k == 13 {
        InfoChunk::Offs
    } else if k == 14 {
        InfoChunk::Pcal
    } else if k == 15 {
        InfoChunk::Scal
    } else if k == 16 {
        InfoChunk::Phys
    } else if k == 17 {
        InfoChunk::Time
    } else {
        InfoChunk::Splt
    }
}

/// What upstream does at position `k` for an info with `valid` bits and
/// colour type `color_type`: the chunk when its bit is set; at PLTE's
/// position without PLTE, the palette error for a palette image
/// (`color_type` 3); nothing otherwise.
pub open spec fn spec_info_step(valid: u32, color_type: u8, k: int) -> Option<InfoChunk> {
    if valid & spec_info_bit(k) != 0 {
        Some(spec_info_kind(k))
    } else if k == 8 && color_type == 3 {
        Some(InfoChunk::NoPalette)
    } else {
        None
    }
}

/// Position `k`'s bit and chunk, `(0, Splt)` past the end.
fn info_slot(k: usize) -> (r: (u32, InfoChunk))
    ensures
        r.0 == spec_info_bit(k as int),
        k < 19 ==> r.1 == spec_info_kind(k as int),
{
    match k {
        0 => (0x0002, InfoChunk::Sbit),
        1 => (0x4_0000, InfoChunk::Clli),
        2 => (0x8_0000, InfoChunk::Mdcv),
        3 => (0x2_0000, InfoChunk::Cicp),
        4 => (0x1000, InfoChunk::Iccp),
        5 => (0x0800, InfoChunk::Srgb),
        6 => (0x0001, InfoChunk::Gama),
        7 => (0x0004, InfoChunk::Chrm),
        8 => (0x0008, InfoChunk::Plte),
        9 => (0x0010, InfoChunk::Trns),
        10 => (0x0020, InfoChunk::Bkgd),
        11 => (0x1_0000, InfoChunk::Exif),
        12 => (0x0040, InfoChunk::Hist),
        13 => (0x0100, InfoChunk::Offs),
        14 => (0x0400, InfoChunk::Pcal),
        15 => (0x4000, InfoChunk::Scal),
        16 => (0x0080, InfoChunk::Phys),
        17 => (0x0200, InfoChunk::Time),
        18 => (0x2000, InfoChunk::Splt),
        _ => (0, InfoChunk::Splt),
    }
}

/// The next thing `png_write_info_before_PLTE` or `png_write_info` does at
/// or after position `from` and before `end`, for an info with `valid` bits
/// and colour type `color_type`: the chunk (or the palette error) and the
/// position after it, or `None` when nothing is left. The fence starts at
/// 0 with `end` `INFO_BEFORE_PLTE`, then at `INFO_BEFORE_PLTE` with `end`
/// `INFO_SLOTS`, and resumes at the position returned, so it does exactly
/// `spec_info_step`'s steps in order.
///
/// Verified (verus/theorems/WO1.md): the result is the first position at
/// or after `from` and before `end` where `spec_info_step` does something,
/// and every position skipped does nothing; positions from `INFO_SLOTS` on
/// do nothing.
pub fn next_info_chunk(valid: u32, color_type: u8, from: usize, end: usize) -> (r: Option<
    (InfoChunk, usize),
>)
    ensures
        match r {
            None => forall|k: int|
                from <= k < end ==> spec_info_step(valid, color_type, k).is_none(),
            Some((c, next)) => {
                &&& from < next <= end
                &&& next <= 19
                &&& spec_info_step(valid, color_type, next - 1) == Some(c)
                &&& forall|k: int|
                    from <= k < next - 1 ==> spec_info_step(valid, color_type, k).is_none()
            },
        },
{
    let stop = if end < INFO_SLOTS {
        end
    } else {
        INFO_SLOTS
    };
    let mut k = from;
    while k < stop
        invariant
            stop <= 19,
            stop <= end,
            from <= k,
            forall|j: int| from <= j < k ==> spec_info_step(valid, color_type, j).is_none(),
        decreases stop - k,
    {
        let (bit, kind) = info_slot(k);
        if valid & bit != 0 {
            return Some((kind, k + 1));
        }
        if k == 8 && color_type == PALETTE {
            return Some((InfoChunk::NoPalette, k + 1));
        }
        k += 1;
    }
    proof {
        assert forall|j: int| from <= j < end implies spec_info_step(valid, color_type, j).is_none() by {
            if j >= k {
                assert(j >= 19);
                assert(spec_info_bit(j) == 0u32);
                assert(valid & 0u32 == 0u32) by (bit_vector);
            }
        }
    }
    None
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn window_bits_clamps_to_8_to_15_with_its_warning() {
        assert_eq!(window_bits(16), (15, Some(WindowWarning::TooLarge)));
        assert_eq!(window_bits(i32::MAX), (15, Some(WindowWarning::TooLarge)));
        assert_eq!(window_bits(7), (8, Some(WindowWarning::TooSmall)));
        assert_eq!(window_bits(-15), (8, Some(WindowWarning::TooSmall)));
        assert_eq!(window_bits(i32::MIN), (8, Some(WindowWarning::TooSmall)));
        for bits in 8..=15 {
            assert_eq!(window_bits(bits), (bits, None));
        }
    }

    #[test]
    fn only_method_8_is_deflate() {
        assert!(is_deflate(8));
        for method in [-8, 0, 7, 9, 64, i32::MIN, i32::MAX] {
            assert!(!is_deflate(method));
        }
    }

    #[test]
    fn buffer_size_tests_in_upstreams_order() {
        // The range test comes first, even on a read struct in use.
        assert_eq!(buffer_size(0, true, true, 0), BufferSize::Invalid);
        assert_eq!(
            buffer_size(BUFFER_SIZE_MAX + 1, true, true, 0),
            BufferSize::Invalid
        );
        assert_eq!(
            buffer_size(usize::MAX, false, false, 0),
            BufferSize::Invalid
        );
        // A read struct takes any size in range, even below 6.
        assert_eq!(buffer_size(1, true, true, 1), BufferSize::ReadSize(1));
        assert_eq!(
            buffer_size(BUFFER_SIZE_MAX, true, false, 0),
            BufferSize::ReadSize(0x7fff_ffff)
        );
        // In use comes before too small.
        assert_eq!(buffer_size(5, false, true, 8192), BufferSize::InUse);
        assert_eq!(buffer_size(5, false, false, 8192), BufferSize::TooSmall);
        assert_eq!(buffer_size(5, false, false, 5), BufferSize::TooSmall);
        assert_eq!(buffer_size(6, false, false, 8192), BufferSize::Replace);
        assert_eq!(buffer_size(8192, false, false, 8192), BufferSize::Keep);
        assert_eq!(
            buffer_size(BUFFER_SIZE_MAX, false, false, 8192),
            BufferSize::Replace
        );
    }

    #[test]
    fn filter_method_64_needs_the_mng_feature() {
        assert!(filter_method_ok(0, 0));
        assert!(filter_method_ok(MNG_FILTER_64, 0));
        assert!(filter_method_ok(MNG_FILTER_64, 64));
        assert!(filter_method_ok(0xffff_ffff, 64));
        assert!(!filter_method_ok(0, 64));
        assert!(!filter_method_ok(!MNG_FILTER_64, 64));
        assert!(!filter_method_ok(MNG_FILTER_64, 1));
        assert!(!filter_method_ok(MNG_FILTER_64, -1));
        assert!(!filter_method_ok(MNG_FILTER_64, 63));
    }

    #[test]
    fn flush_dist_is_0_for_no_rows() {
        assert_eq!(flush_dist(0), 0);
        assert_eq!(flush_dist(-1), 0);
        assert_eq!(flush_dist(i32::MIN), 0);
        assert_eq!(flush_dist(1), 1);
        assert_eq!(flush_dist(i32::MAX), 0x7fff_ffff);
    }

    #[test]
    fn write_filler_channels_follow_png_set_filler() {
        for color_type in 0..=u8::MAX {
            for bit_depth in 0..=u8::MAX {
                let want = match color_type {
                    2 => Ok(4),
                    0 if bit_depth >= 8 => Ok(2),
                    0 => Err(FillerRefusal::LowBitDepthGray),
                    _ => Err(FillerRefusal::ColorType),
                };
                assert_eq!(write_filler_channels(color_type, bit_depth), want);
            }
        }
    }

    #[test]
    fn write_gates_match_pngwrite() {
        // pngpriv.h's values.
        assert_eq!(flag::INTERLACE, 0x0002);
        assert_eq!(flag::INVERT_ALPHA, 0x8_0000);
        assert!(write_row_first(0, 0));
        assert!(!write_row_first(1, 0));
        assert!(!write_row_first(0, 1));
        assert!(write_handling(1, flag::INTERLACE));
        assert!(!write_handling(0, flag::INTERLACE));
        assert!(!write_handling(1, !flag::INTERLACE));
        assert!(write_interlace_step(1, 5, flag::INTERLACE));
        assert!(!write_interlace_step(1, 6, flag::INTERLACE));
        assert!(!write_interlace_step(0, 0, flag::INTERLACE));
        assert!(!write_interlace_step(1, 0, !flag::INTERLACE));
        assert!(write_palette_check(3, 0));
        assert!(!write_palette_check(3, -1));
        assert!(!write_palette_check(2, 0));
        assert!(palette_index_exceeded(3, 4, 4));
        assert!(!palette_index_exceeded(3, 3, 4));
        assert!(!palette_index_exceeded(2, 4, 4));
        assert!(!palette_index_exceeded(3, -1, 0));
        assert!(palette_index_exceeded(3, 0, 0));
        assert_eq!(flush_step(0, 0), (1, false));
        assert_eq!(flush_step(0, 1), (1, true));
        assert_eq!(flush_step(1, 3), (2, false));
        assert_eq!(flush_step(2, 3), (3, true));
        assert_eq!(flush_step(5, 3), (6, true));
        assert_eq!(flush_step(u32::MAX, 0), (u32::MAX, false));
        assert_eq!(flush_step(u32::MAX, u32::MAX), (u32::MAX, true));
        assert!(invert_trns_step(3, flag::INVERT_ALPHA));
        assert!(!invert_trns_step(4, flag::INVERT_ALPHA));
        assert!(!invert_trns_step(3, !flag::INVERT_ALPHA));
    }

    /// The chunks of a walk from `from` to `end`, as the fence walks them.
    fn walk(valid: u32, color_type: u8, from: usize, end: usize) -> Vec<InfoChunk> {
        let mut out = Vec::new();
        let mut at = from;
        while let Some((c, next)) = next_info_chunk(valid, color_type, at, end) {
            assert!(next > at && next <= end);
            out.push(c);
            at = next;
        }
        out
    }

    #[test]
    fn info_chunks_follow_pngwrite() {
        use crate::info::{
            INFO_BKGD, INFO_CHRM, INFO_CICP, INFO_CLLI, INFO_EXIF, INFO_GAMA, INFO_HIST, INFO_ICCP,
            INFO_IDAT, INFO_MDCV, INFO_OFFS, INFO_PCAL, INFO_PHYS, INFO_PLTE, INFO_SBIT, INFO_SCAL,
            INFO_SPLT, INFO_SRGB, INFO_TIME, INFO_TRNS,
        };
        use InfoChunk as C;
        // pngwrite.c's order, libpng 1.6.59.
        let before = [
            (INFO_SBIT, C::Sbit),
            (INFO_CLLI, C::Clli),
            (INFO_MDCV, C::Mdcv),
            (INFO_CICP, C::Cicp),
            (INFO_ICCP, C::Iccp),
            (INFO_SRGB, C::Srgb),
            (INFO_GAMA, C::Gama),
            (INFO_CHRM, C::Chrm),
        ];
        let after = [
            (INFO_TRNS, C::Trns),
            (INFO_BKGD, C::Bkgd),
            (INFO_EXIF, C::Exif),
            (INFO_HIST, C::Hist),
            (INFO_OFFS, C::Offs),
            (INFO_PCAL, C::Pcal),
            (INFO_SCAL, C::Scal),
            (INFO_PHYS, C::Phys),
            (INFO_TIME, C::Time),
            (INFO_SPLT, C::Splt),
        ];
        let all: u32 = before.iter().chain(&after).map(|b| b.0).sum::<u32>() | INFO_PLTE;
        // Every single bit, every set but one, everything, and a pseudo-random spread.
        let mut cases: Vec<u32> = vec![0, all, u32::MAX, INFO_IDAT];
        for i in 0..32 {
            cases.push(1 << i);
            cases.push(all & !(1 << i));
        }
        let mut x: u32 = 0x9e37_79b9;
        for _ in 0..2000 {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            cases.push(x);
        }
        for valid in cases {
            for color_type in [0, 2, 3, 4, 6, 7] {
                let want_before: Vec<_> = before
                    .iter()
                    .filter(|b| valid & b.0 != 0)
                    .map(|b| b.1)
                    .collect();
                let mut want_after = Vec::new();
                if valid & INFO_PLTE != 0 {
                    want_after.push(C::Plte);
                } else if color_type == 3 {
                    want_after.push(C::NoPalette);
                }
                want_after.extend(after.iter().filter(|b| valid & b.0 != 0).map(|b| b.1));
                assert_eq!(
                    walk(valid, color_type, 0, INFO_BEFORE_PLTE),
                    want_before,
                    "{valid:#x} {color_type}"
                );
                assert_eq!(
                    walk(valid, color_type, INFO_BEFORE_PLTE, INFO_SLOTS),
                    want_after,
                    "{valid:#x} {color_type}"
                );
            }
        }
        // Past the end, nothing.
        assert_eq!(next_info_chunk(u32::MAX, 3, INFO_SLOTS, usize::MAX), None);
        assert_eq!(next_info_chunk(u32::MAX, 3, 5, 5), None);
        assert_eq!(next_info_chunk(u32::MAX, 3, 7, 3), None);
    }
}
