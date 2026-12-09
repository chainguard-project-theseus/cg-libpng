//! The row bookkeeping of the sequential reader: which pass and row is next,
//! whether a row is needed from the stream, and what happens to a row once
//! its bytes are in.
//!
//! The reader does no I/O. The fence fills the first `fill_len()` bytes of
//! `row_buf` with a row's filter byte and bytes (from the decompressed IDAT
//! data), then asks this module to reverse the filter and advance.
//!
//! The decisions and buffer work are verified functions over the reader's
//! fields (verus/theorems/RD1.md); `RowReader`'s methods only pass its
//! fields to them and store what they return. `start` sizes the buffers so
//! that each holds a whole row of the image and its filter byte, and keeps
//! the first pass no wider than the image (`spec_sized`); `advance` keeps
//! every later pass no wider; `fill_len`, `unfilter_row` and `clear_row`
//! never reach past a buffer whatever the public fields hold, and touch
//! exactly upstream's bytes when `spec_sized` holds.
//!
//! Upstream: `png_read_start_row`, `png_read_finish_row` and the row logic
//! of `png_read_row` (pngrutil.c, pngread.c).

use vstd::prelude::*;

use crate::filter;
#[cfg(verus_keep_ghost)]
use crate::interlace::{
    lemma_count, spec_col_inc, spec_count, spec_row_inc, spec_rowbytes, spec_start_col,
    spec_start_row,
};
use crate::interlace::{pass_rows, pass_width, rowbytes};

verus! {

/// Why `RowReader::new` could not set up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StartError {
    /// The allocator refused the row buffers, or their size does not fit in
    /// `usize`.
    OutOfMemory,
}

/// What `png_read_row` does with the row it is at.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowPlan {
    /// The row is in the pass: its bytes come from the stream.
    Read,
    /// The row is not in the pass. With `interlace_handling` the
    /// application's display row, if it gave one, is still filled from the
    /// rows read so far; `display` says whether this row needs that.
    Skip { display: bool },
}

/// How far `finish_row` got.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Advance {
    /// Another row, perhaps of the next pass, is due.
    More,
    /// That was the last row of the last pass: finish the IDAT data.
    EndOfImage,
}

/// The unfiltering failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadFilter;

/// A row whose pixel depth after the transforms is not what the sizes were
/// set up for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepthError {
    /// The first row is wider than the buffers were sized for.
    Overflow,
    /// A later row's depth differs from the first row's.
    Changed,
}

/// Where a reader is: its pass, its row in the pass, the rows the pass has
/// and the pixels in each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    pub pass: usize,
    pub row_number: u32,
    pub num_rows: u32,
    pub iwidth: u32,
}

/// Where `png_read_start_row` puts a reader, and the bytes of each row
/// buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Start {
    pub at: Position,
    pub size: usize,
}

/// A buffer of `len` bytes holds a whole row of an image `width` pixels
/// wide at `pixel_depth`, and its filter byte, and the pass is no wider
/// than the image: the row of the pass and its filter byte are then inside
/// the buffer.
pub open spec fn spec_sized(pixel_depth: u32, width: u32, iwidth: u32, len: int) -> bool {
    iwidth <= width && spec_rowbytes(pixel_depth as int, width as int) < len
}

/// `PNG_ROWBYTES` grows with the depth and with the width.
pub(crate) proof fn lemma_rowbytes_monotone(d1: int, w1: int, d2: int, w2: int)
    requires
        0 <= d1 <= d2,
        0 <= w1 <= w2,
    ensures
        spec_rowbytes(d1, w1) <= spec_rowbytes(d2, w2),
{
    if d1 >= 8 {
        vstd::arithmetic::div_mod::lemma_div_is_ordered(d1, d2, 8);
        assert(w1 * (d1 / 8) <= w2 * (d2 / 8)) by (nonlinear_arith)
            requires
                0 <= w1 <= w2,
                0 <= d1 / 8 <= d2 / 8,
        ;
    } else if d2 >= 8 {
        assert(w1 * d1 + 7 < 8 * (w1 + 1)) by (nonlinear_arith)
            requires
                0 <= w1,
                0 <= d1 < 8,
        ;
        vstd::arithmetic::div_mod::lemma_div_by_multiple(w1 + 1, 8);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(w1 * d1 + 7, 8 * (w1 + 1), 8);
        assert(w2 <= w2 * (d2 / 8)) by (nonlinear_arith)
            requires
                0 <= w2,
                d2 / 8 >= 1,
        ;
    } else {
        assert(w1 * d1 <= w2 * d2) by (nonlinear_arith)
            requires
                0 <= d1 <= d2,
                0 <= w1 <= w2,
        ;
        vstd::arithmetic::div_mod::lemma_div_is_ordered(w1 * d1 + 7, w2 * d2 + 7, 8);
    }
}

/// A pass holds at most every pixel of the row.
proof fn lemma_pass_width_le(width: u32, pass: int)
    requires
        0 <= pass < 7,
    ensures
        spec_count(width as int, spec_start_col()[pass], spec_col_inc()[pass]) <= width,
{
    let w = width as int;
    if pass == 0 {
        lemma_count(w, 0, 8);
    } else if pass == 1 {
        lemma_count(w, 4, 8);
    } else if pass == 2 {
        lemma_count(w, 0, 4);
    } else if pass == 3 {
        lemma_count(w, 2, 4);
    } else if pass == 4 {
        lemma_count(w, 0, 2);
    } else if pass == 5 {
        lemma_count(w, 1, 2);
    } else {
        lemma_count(w, 0, 1);
    }
}

/// The row of a sized buffer's pass, and its filter byte, are inside it.
proof fn lemma_row_fits(pixel_depth: u32, width: u32, iwidth: u32, len: int)
    requires
        spec_sized(pixel_depth, width, iwidth, len),
    ensures
        spec_rowbytes(pixel_depth as int, iwidth as int) < len,
{
    lemma_rowbytes_monotone(pixel_depth as int, iwidth as int, pixel_depth as int, width as int);
}

/// Upstream's row buffer size: `PNG_ROWBYTES` of the width rounded up to 8
/// pixels, plus the filter byte and one whole pixel.
pub open spec fn spec_buffer_size(width: u32, depth: u32) -> int {
    spec_rowbytes(depth as int, (width as int + 7) / 8 * 8) + 1 + (depth as int + 7) / 8
}

/// A row of `width` pixels at any depth up to `depth` fits a row buffer of
/// `spec_buffer_size(width, depth)` bytes after its filter byte (#757): the
/// row the transforms are handed is that buffer less its first byte.
pub proof fn lemma_buffer_holds_row(width: u32, depth: u32, d: u32)
    requires
        d <= depth,
    ensures
        spec_rowbytes(d as int, width as int) + 1 <= spec_buffer_size(width, depth),
{
    let w = width as int;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w + 7, 8);
    assert(w <= (w + 7) / 8 * 8);
    lemma_rowbytes_monotone(d as int, w, depth as int, (w + 7) / 8 * 8);
    assert(0 <= (depth as int + 7) / 8);
}

/// The bytes of each row buffer: the width rounded up to 8 pixels, for
/// interlacing, at `depth`, and room for a whole pixel and the filter byte,
/// as upstream sizes it; `None` where that does not fit in `usize`.
fn buffer_size(width: u32, depth: u32) -> (r: Option<usize>)
    ensures
        r matches Some(n) ==> n == spec_buffer_size(width, depth) && spec_rowbytes(
            depth as int,
            width as int,
        ) < n,
        r is None <==> width > u32::MAX - 7 || spec_buffer_size(width, depth) >= usize::MAX,
{
    if width > u32::MAX - 7 {
        return None;
    }
    #[allow(clippy::manual_div_ceil)]  // Verus has no `div_ceil` spec
    let aligned = (width + 7) / 8 * 8;
    let rb = rowbytes(depth, aligned);
    let extra = filter::bytes_per_pixel(depth);
    proof {
        lemma_rowbytes_monotone(depth as int, width as int, depth as int, aligned as int);
    }
    if rb >= usize::MAX - 1 - extra {
        None
    } else {
        Some(rb + 1 + extra)
    }
}

/// `png_read_start_row`'s position and buffer size for an image `width` by
/// `height` stored at `pixel_depth`, the buffers sized for the wider of
/// that and `max_pixel_depth`; `None` where the size does not fit in
/// `usize`. Buffers of `size` bytes are sized for the first pass.
pub fn start(
    width: u32,
    height: u32,
    pixel_depth: u32,
    interlaced: bool,
    interlace_handling: bool,
    max_pixel_depth: u32,
) -> (r: Option<Start>)
    ensures
        r matches Some(s) ==> {
            &&& spec_sized(pixel_depth, width, s.at.iwidth, s.size as int)
            &&& s.size == spec_buffer_size(
                width,
                if pixel_depth > max_pixel_depth {
                    pixel_depth
                } else {
                    max_pixel_depth
                },
            )
            &&& s.at.pass == 0
            &&& s.at.row_number == 0
            &&& interlaced ==> s.at.iwidth == spec_count(
                width as int,
                spec_start_col()[0],
                spec_col_inc()[0],
            )
            &&& !interlaced ==> s.at.iwidth == width && s.at.num_rows == height
        },
{
    let (num_rows, iwidth) = if interlaced {
        let rows = if interlace_handling {
            height
        } else {
            pass_rows(height, 0)
        };
        (rows, pass_width(width, 0))
    } else {
        (height, width)
    };
    proof {
        lemma_pass_width_le(width, 0);
    }
    let depth = if pixel_depth > max_pixel_depth {
        pixel_depth
    } else {
        max_pixel_depth
    };
    let size = buffer_size(width, depth)?;
    proof {
        lemma_rowbytes_monotone(pixel_depth as int, width as int, depth as int, width as int);
    }
    Some(Start { at: Position { pass: 0, row_number: 0, num_rows, iwidth }, size })
}

/// How many bytes the decompressor writes at the start of a row buffer of
/// `len` bytes: the filter byte and a row of `iwidth` pixels at
/// `pixel_depth`, never more than `len`.
pub fn fill_len(pixel_depth: u32, iwidth: u32, len: usize) -> (r: usize)
    ensures
        r <= len,
        spec_rowbytes(pixel_depth as int, iwidth as int) < len ==> r == spec_rowbytes(
            pixel_depth as int,
            iwidth as int,
        ) + 1,
{
    let n = rowbytes(pixel_depth, iwidth);
    if n < len {
        n + 1
    } else {
        len
    }
}

/// Reverse the filter named by `row[0]` on the `iwidth` pixels after it and
/// keep the result, filter byte first, as the previous row. Buffers that do
/// not both hold that row are refused as a bad filter, with nothing changed.
pub fn unfilter_row(pixel_depth: u32, iwidth: u32, row: &mut [u8], prev: &mut [u8]) -> (r: Result<
    (),
    BadFilter,
>)
    ensures
        final(row)@.len() == old(row)@.len(),
        final(prev)@.len() == old(prev)@.len(),
        spec_rowbytes(pixel_depth as int, iwidth as int) < old(row)@.len() && spec_rowbytes(
            pixel_depth as int,
            iwidth as int,
        ) < old(prev)@.len() ==> (r is Ok <==> old(row)@[0] < filter::LAST),
        r is Ok ==> spec_rowbytes(pixel_depth as int, iwidth as int) < old(row)@.len(),
        r is Err ==> final(row)@ == old(row)@ && final(prev)@ == old(prev)@,
        r is Ok ==> forall|j: int|
            0 <= j <= spec_rowbytes(pixel_depth as int, iwidth as int)
                ==> #[trigger] final(prev)@[j] == final(row)@[j],
        r is Ok ==> final(row)@[0] == old(row)@[0],
        r is Ok ==> forall|k: int|
            1 <= k <= spec_rowbytes(pixel_depth as int, iwidth as int) ==> #[trigger] final(row)@[k]
                == if filter::spec_reverses(old(row)@[0]) {
                filter::spec_unfiltered(
                    old(row)@[0],
                    ((pixel_depth as int + 7) / 8) as nat,
                    old(row)@.subrange(1, spec_rowbytes(pixel_depth as int, iwidth as int) + 1),
                    old(prev)@.subrange(1, spec_rowbytes(pixel_depth as int, iwidth as int) + 1),
                    k - 1,
                )
            } else {
                old(row)@[k]
            },
        forall|j: int|
            spec_rowbytes(pixel_depth as int, iwidth as int) < j < old(row)@.len()
                ==> #[trigger] final(row)@[j] == old(row)@[j],
        forall|j: int|
            spec_rowbytes(pixel_depth as int, iwidth as int) < j < old(prev)@.len()
                ==> #[trigger] final(prev)@[j] == old(prev)@[j],
{
    let n = rowbytes(pixel_depth, iwidth);
    if n >= row.len() || n >= prev.len() {
        return Err(BadFilter);
    }
    let kind = row[0];
    if kind > filter::NONE {
        if kind >= filter::LAST {
            return Err(BadFilter);
        }
        let bpp = filter::bytes_per_pixel(pixel_depth);
        filter::unfilter(kind, bpp, &mut row[1..n + 1], &prev[1..n + 1]);
    }
    prev[..n + 1].copy_from_slice(&row[..n + 1]);
    Ok(())
}

/// Zero the first `iwidth` pixels' bytes and the filter byte of `prev`, as
/// much of them as it holds.
pub fn clear_row(pixel_depth: u32, iwidth: u32, prev: &mut [u8])
    ensures
        final(prev)@.len() == old(prev)@.len(),
        forall|j: int|
            0 <= j < old(prev)@.len() ==> #[trigger] final(prev)@[j] == if j <= spec_rowbytes(
                pixel_depth as int,
                iwidth as int,
            ) {
                0u8
            } else {
                old(prev)@[j]
            },
{
    let n = rowbytes(pixel_depth, iwidth);
    let end = if n < prev.len() {
        n + 1
    } else {
        prev.len()
    };
    zero(&mut prev[..end]);
}

/// Zero every byte of `buf`. The loop runs to `buf.len()`, so it compiles
/// to a `memset`.
fn zero(buf: &mut [u8])
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|j: int| 0 <= j < old(buf)@.len() ==> #[trigger] final(buf)@[j] == 0u8,
{
    let mut i = 0;
    while i < buf.len()
        invariant
            buf@.len() == old(buf)@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] buf@[j] == 0u8,
        decreases buf@.len() - i,
    {
        buf[i] = 0;
        i += 1;
    }
}

/// Whether the row `png_read_row` is at comes from the stream: with
/// interlace handling, exactly the rows of the pass (Adam7's row pattern)
/// in a pass that has pixels in a row of the image.
pub fn plan(interlaced: bool, interlace_handling: bool, pass: usize, row: u32, width: u32) -> (r:
    RowPlan)
    ensures
        !(interlaced && interlace_handling) ==> r == RowPlan::Read,
        interlaced && interlace_handling && pass < 7 ==> (r == RowPlan::Read <==> (row as int)
            % spec_row_inc()[pass as int] == spec_start_row()[pass as int] && (spec_start_col()[pass as int]
            == 0 || width > spec_start_col()[pass as int])),
{
    proof {
        assert(row & 7 == row % 8) by (bit_vector);
        assert(row & 3 == row % 4) by (bit_vector);
        assert(row & 1 == row % 2) by (bit_vector);
    }
    if !(interlaced && interlace_handling) {
        return RowPlan::Read;
    }
    if pass == 0 {
        if row & 7 != 0 {
            return RowPlan::Skip { display: true };
        }
    } else if pass == 1 {
        if row & 7 != 0 || width < 5 {
            return RowPlan::Skip { display: true };
        }
    } else if pass == 2 {
        if row & 7 != 4 {
            return RowPlan::Skip { display: row & 4 != 0 };
        }
    } else if pass == 3 {
        if row & 3 != 0 || width < 3 {
            return RowPlan::Skip { display: true };
        }
    } else if pass == 4 {
        if row & 3 != 2 {
            return RowPlan::Skip { display: row & 2 != 0 };
        }
    } else if pass == 5 {
        if row & 1 != 0 || width < 2 {
            return RowPlan::Skip { display: true };
        }
    } else if row & 1 == 0 {
        return RowPlan::Skip { display: false };
    }
    RowPlan::Read
}

/// The check `png_read_row` makes after the transforms: the first row (a
/// `transformed` of 0) sets the transformed pixel depth, which may not
/// exceed `max`, the widest the buffers were sized for, and the rows after
/// it keep it. Returns the transformed depth to keep.
pub fn note_depth(transformed: u32, max: u32, depth: u32) -> (r: (u32, Result<(), DepthError>))
    ensures
        r.0 == if transformed == 0 {
            depth
        } else {
            transformed
        },
        r.1 is Ok <==> (if transformed == 0 {
            depth <= max
        } else {
            depth == transformed
        }),
{
    if transformed == 0 {
        if depth > max {
            return (depth, Err(DepthError::Overflow));
        }
        (depth, Ok(()))
    } else if transformed != depth {
        (transformed, Err(DepthError::Changed))
    } else {
        (transformed, Ok(()))
    }
}

/// Why the application's row may not be taken as the `n` bytes of a row
/// of `depth` bits a pixel.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowSizeError {
    /// "internal row size calculation error": `png_read_update_info`
    /// reported another row size.
    Size,
    /// "sequential row overflow": the pixel is deeper than the transforms
    /// were planned for.
    Overflow,
}

/// The check before a row is combined into the application's row. The C
/// API promises a row of the size `png_read_update_info` reported
/// (`info_rowbytes`, 0 when it was not called), holding a pixel no deeper
/// than the widest the transforms were planned for (`maximum_pixel_depth`).
/// A read user transform can report a deeper pixel: the first such row
/// fails in `note_depth`, but a caller that recovers from that error reads
/// on at the same depth. A depth of 0 is left to `combine_row`, which
/// refuses it.
///
/// Verified (verus/theorems/RS1.md): no refusal for a depth of 0; else
/// `Size` exactly when a reported size differs from `n`; else `Overflow`
/// exactly when `depth` exceeds `maximum_pixel_depth`; else none.
pub fn row_size_check(depth: u32, n: usize, maximum_pixel_depth: u32, info_rowbytes: usize) -> (r:
    Option<RowSizeError>)
    ensures
        r == if depth == 0 {
            None
        } else if info_rowbytes != 0 && info_rowbytes != n {
            Some(RowSizeError::Size)
        } else if depth > maximum_pixel_depth {
            Some(RowSizeError::Overflow)
        } else {
            None
        },
{
    if depth == 0 {
        None
    } else if info_rowbytes != 0 && info_rowbytes != n {
        Some(RowSizeError::Size)
    } else if depth > maximum_pixel_depth {
        Some(RowSizeError::Overflow)
    } else {
        None
    }
}

/// `png_read_finish_row`: move to the next row, and to the next pass after
/// the last row of one; the `bool` says a pass ended, so the previous row
/// is to be cleared. The pass width stays at most `width`; after `More` in
/// a new pass, the pass is below 7 and its width is the pass's.
pub fn advance(
    at: Position,
    width: u32,
    height: u32,
    interlaced: bool,
    interlace_handling: bool,
) -> (r: (Position, Advance, bool))
    ensures
        at.iwidth <= width ==> r.0.iwidth <= width,
        !r.2 ==> r.0.iwidth == at.iwidth && r.0.pass == at.pass,
        r.2 ==> interlaced && r.0.row_number == 0,
        !r.2 ==> r.0.num_rows == at.num_rows && r.0.row_number == if at.row_number < u32::MAX {
            at.row_number + 1
        } else {
            at.row_number as int
        } && (r.1 == Advance::More <==> r.0.row_number < at.num_rows),
        r.2 && at.pass < 7 ==> r.0.pass > at.pass,
        r.2 && r.1 == Advance::EndOfImage ==> r.0.pass == 7,
        r.2 && r.1 == Advance::More ==> r.0.pass < 7 && r.0.iwidth == spec_count(
            width as int,
            spec_start_col()[r.0.pass as int],
            spec_col_inc()[r.0.pass as int],
        ),
        r.2 && r.1 == Advance::More && interlace_handling ==> r.0.num_rows == at.num_rows,
        r.2 && r.1 == Advance::More && !interlace_handling ==> r.0.num_rows != 0 && r.0.iwidth
            != 0 && r.0.num_rows == spec_count(
            height as int,
            spec_start_row()[r.0.pass as int],
            spec_row_inc()[r.0.pass as int],
        ),
{
    let mut pos = at;
    pos.row_number = pos.row_number.saturating_add(1);
    if pos.row_number < pos.num_rows {
        return (pos, Advance::More, false);
    }
    if !interlaced {
        return (pos, Advance::EndOfImage, false);
    }
    pos.row_number = 0;
    while pos.pass < 6
        invariant
            interlaced,
            pos.row_number == 0,
            pos.pass >= at.pass,
            interlace_handling ==> pos.num_rows == at.num_rows,
            at.iwidth <= width ==> pos.iwidth <= width,
        decreases 6 - pos.pass,
    {
        pos.pass += 1;
        pos.iwidth = pass_width(width, pos.pass);
        proof {
            lemma_pass_width_le(width, pos.pass as int);
        }
        if interlace_handling {
            return (pos, Advance::More, true);
        }
        pos.num_rows = pass_rows(height, pos.pass);
        if pos.num_rows != 0 && pos.iwidth != 0 {
            return (pos, Advance::More, true);
        }
    }
    pos.pass = 7;
    (pos, Advance::EndOfImage, true)
}

} // verus!

impl BadFilter {
    pub const MESSAGE: &'static std::ffi::CStr = c"bad adaptive filter value";
}

impl DepthError {
    /// Upstream's error message, for the sequential reader or, with
    /// `progressive`, the progressive one.
    pub fn message(self, progressive: bool) -> &'static std::ffi::CStr {
        match (self, progressive) {
            (DepthError::Overflow, false) => c"sequential row overflow",
            (DepthError::Overflow, true) => c"progressive row overflow",
            (DepthError::Changed, false) => c"internal sequential row size calculation error",
            (DepthError::Changed, true) => c"internal progressive row size calculation error",
        }
    }
}

impl RowSizeError {
    /// Upstream's error message.
    pub fn message(self) -> &'static std::ffi::CStr {
        match self {
            RowSizeError::Size => c"internal row size calculation error",
            RowSizeError::Overflow => c"sequential row overflow",
        }
    }
}

verus! {

/// The state `png_struct` keeps for reading rows.
#[derive(Debug)]
pub struct RowReader {
    pub width: u32,
    pub height: u32,
    /// Bits per pixel of the image as stored in the file.
    pub pixel_depth: u32,
    pub interlaced: bool,
    /// `png_set_interlace_handling` was called: rows are delivered over the
    /// full width, every pass.
    pub interlace_handling: bool,
    pub pass: usize,
    pub row_number: u32,
    /// Rows in the current pass, as the reader counts them.
    pub num_rows: u32,
    /// Pixels in a row of the current pass.
    pub iwidth: u32,
    /// The length of the two row buffers the fence allocates for this
    /// reader (design 5.5): the current row, the filter byte first, large
    /// enough for the widest row any transform produces, and the previous row
    /// of the pass in the same layout. The fence passes the buffers in; the
    /// core allocates nothing.
    pub buffer_len: usize,
    /// The widest pixel any transform will produce, in bits.
    pub maximum_pixel_depth: u32,
    /// The pixel depth of the first row after the transforms, 0 until one
    /// has been read; every later row must match it.
    pub transformed_pixel_depth: u32,
    /// The reader is the progressive one, whose depth errors read
    /// "progressive" where the sequential one's read "sequential".
    pub progressive: bool,
}

impl RowReader {
    /// `png_read_start_row` without the transform bookkeeping:
    /// `max_pixel_depth` is the widest pixel the transforms will produce.
    /// The buffers the fence allocates get `start`'s size; Err when that
    /// size does not fit a `usize`.
    pub fn new(
        width: u32,
        height: u32,
        pixel_depth: u32,
        interlaced: bool,
        interlace_handling: bool,
        max_pixel_depth: u32,
    ) -> (r: Result<RowReader, StartError>)
        ensures
            r matches Ok(rr) ==> spec_sized(pixel_depth, width, rr.iwidth, rr.buffer_len as int)
                && rr.width == width && rr.pixel_depth == pixel_depth && rr.pass == 0
                && rr.row_number == 0 && rr.maximum_pixel_depth == max_pixel_depth
                && rr.buffer_len == spec_buffer_size(
                width,
                if pixel_depth > max_pixel_depth {
                    pixel_depth
                } else {
                    max_pixel_depth
                },
            ),
    {
        let s = start(
            width,
            height,
            pixel_depth,
            interlaced,
            interlace_handling,
            max_pixel_depth,
        )
        .ok_or(StartError::OutOfMemory)?;
        Ok(RowReader {
            width,
            height,
            pixel_depth,
            interlaced,
            interlace_handling,
            pass: s.at.pass,
            row_number: s.at.row_number,
            num_rows: s.at.num_rows,
            iwidth: s.at.iwidth,
            buffer_len: s.size,
            maximum_pixel_depth: max_pixel_depth,
            transformed_pixel_depth: 0,
            progressive: false,
        })
    }

    /// The bytes of a row of the current pass, without the filter byte.
    pub fn row_bytes(&self) -> (r: usize)
        ensures
            r == if spec_rowbytes(self.pixel_depth as int, self.iwidth as int) > usize::MAX {
                usize::MAX as int
            } else {
                spec_rowbytes(self.pixel_depth as int, self.iwidth as int)
            },
    {
        rowbytes(self.pixel_depth, self.iwidth)
    }

    /// How many bytes of a row buffer of `len` bytes the decompressor
    /// fills: the filter byte and a row of the current pass, never more
    /// than the buffer holds.
    pub fn fill_len(&self, len: usize) -> (r: usize)
        ensures
            r <= len,
            spec_rowbytes(self.pixel_depth as int, self.iwidth as int) < len ==> r == spec_rowbytes(
                self.pixel_depth as int,
                self.iwidth as int,
            ) + 1,
    {
        fill_len(self.pixel_depth, self.iwidth, len)
    }

    /// Whether the row `png_read_row` is at comes from the stream.
    pub fn plan(&self) -> RowPlan {
        plan(
            self.interlaced,
            self.interlace_handling,
            self.pass,
            self.row_number,
            self.width,
        )
    }

    /// Reverse the filter named by `row_buf[0]` and keep the result in
    /// `prev_row`. The bytes are `row_bytes()` long after the filter byte;
    /// both buffers are `buffer_len` long.
    pub fn unfilter(&self, row_buf: &mut [u8], prev_row: &mut [u8]) -> (r: Result<(), BadFilter>)
        ensures
            final(row_buf)@.len() == old(row_buf)@.len(),
            final(prev_row)@.len() == old(prev_row)@.len(),
            r is Err ==> final(row_buf)@ == old(row_buf)@ && final(prev_row)@ == old(prev_row)@,
    {
        unfilter_row(self.pixel_depth, self.iwidth, row_buf, prev_row)
    }

    /// The check `png_read_row` makes after the transforms: the first row
    /// sets the transformed pixel depth, which may not exceed the widest the
    /// buffers were sized for, and the rows after it keep it.
    pub fn note_depth(&mut self, depth: u32) -> Result<(), DepthError> {
        let (kept, r) = note_depth(
            self.transformed_pixel_depth,
            self.maximum_pixel_depth,
            depth,
        );
        self.transformed_pixel_depth = kept;
        r
    }

    /// `png_read_finish_row`: move to the next row, and to the next pass
    /// after the last row of one.
    pub fn finish_row(&mut self, prev_row: &mut [u8]) -> (r: Advance)
        ensures
            final(prev_row)@.len() == old(prev_row)@.len(),
    {
        let at = Position {
            pass: self.pass,
            row_number: self.row_number,
            num_rows: self.num_rows,
            iwidth: self.iwidth,
        };
        let (at, step, pass_ended) = advance(
            at,
            self.width,
            self.height,
            self.interlaced,
            self.interlace_handling,
        );
        if pass_ended {
            clear_row(self.pixel_depth, self.iwidth, prev_row);
        }
        self.pass = at.pass;
        self.row_number = at.row_number;
        self.num_rows = at.num_rows;
        self.iwidth = at.iwidth;
        step
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    fn reader(w: u32, h: u32, depth: u32, interlaced: bool, handling: bool) -> RowReader {
        RowReader::new(w, h, depth, interlaced, handling, depth).unwrap()
    }

    /// Drive a reader through the whole image; return the rows it asked the
    /// stream for, per pass, and the rows it visited in all.
    fn drive(mut r: RowReader) -> ([u32; 7], u32) {
        let mut prev = vec![0u8; r.buffer_len];
        let mut reads = [0u32; 7];
        let mut visited = 0;
        loop {
            visited += 1;
            if r.plan() == RowPlan::Read {
                reads[r.pass] += 1;
                assert_eq!(r.fill_len(r.buffer_len), r.row_bytes() + 1);
            }
            if r.finish_row(&mut prev) == Advance::EndOfImage {
                return (reads, visited);
            }
            assert!(visited < 100_000, "the reader does not finish");
        }
    }

    #[test]
    fn a_plain_image_reads_every_row_once() {
        let (reads, visited) = drive(reader(5, 9, 8, false, false));
        assert_eq!(reads[0], 9);
        assert_eq!(visited, 9);
        // Interlace handling does nothing to a plain image.
        assert_eq!(drive(reader(5, 9, 8, false, true)), (reads, visited));
    }

    #[test]
    fn an_interlaced_image_reads_each_pass_in_turn() {
        for w in 1..=20u32 {
            for h in 1..=20u32 {
                let (reads, visited) = drive(reader(w, h, 24, true, false));
                let mut rows = 0;
                for (pass, &got) in reads.iter().enumerate() {
                    let want = if pass_width(w, pass) == 0 {
                        0
                    } else {
                        pass_rows(h, pass)
                    };
                    assert_eq!(got, want, "{w}x{h} pass {pass}");
                    rows += want;
                }
                assert_eq!(visited, rows, "{w}x{h}");
            }
        }
    }

    #[test]
    fn interlace_handling_visits_every_row_of_every_pass() {
        for w in 1..=20u32 {
            for h in 1..=20u32 {
                let (reads, visited) = drive(reader(w, h, 8, true, true));
                assert_eq!(visited, 7 * h, "{w}x{h}");
                for (pass, &got) in reads.iter().enumerate() {
                    let want = if pass_width(w, pass) == 0 {
                        0
                    } else {
                        pass_rows(h, pass)
                    };
                    assert_eq!(got, want, "{w}x{h} pass {pass}");
                }
            }
        }
    }

    #[test]
    fn skipped_rows_say_whether_the_display_row_changes() {
        let mut r = reader(16, 16, 8, true, true);
        // Pass 2, rows 0..8: row 4 is read; rows 5-7 and 0-3 are skipped,
        // and those with bit 2 set (4..7) are the ones displayed.
        r.pass = 2;
        for (row, want) in [
            (0, RowPlan::Skip { display: false }),
            (3, RowPlan::Skip { display: false }),
            (4, RowPlan::Read),
            (5, RowPlan::Skip { display: true }),
            (7, RowPlan::Skip { display: true }),
            (8, RowPlan::Skip { display: false }),
            (12, RowPlan::Read),
        ] {
            r.row_number = row;
            assert_eq!(r.plan(), want, "pass 2 row {row}");
        }
        r.pass = 6;
        r.row_number = 4;
        assert_eq!(r.plan(), RowPlan::Skip { display: false });
        r.row_number = 5;
        assert_eq!(r.plan(), RowPlan::Read);
    }

    #[test]
    fn narrow_images_skip_the_passes_with_no_pixels() {
        // A 3-wide image has no pixels in pass 1 (columns 4 and up).
        let mut r = reader(3, 16, 8, true, true);
        r.pass = 1;
        r.row_number = 0;
        assert_eq!(r.plan(), RowPlan::Skip { display: true });
        let mut r = reader(5, 16, 8, true, true);
        r.pass = 1;
        assert_eq!(r.plan(), RowPlan::Read);
    }

    /// The two buffers the fence gives `r`.
    fn bufs(r: &RowReader) -> (Vec<u8>, Vec<u8>) {
        (vec![0; r.buffer_len], vec![0; r.buffer_len])
    }

    #[test]
    fn unfilter_keeps_the_previous_row() {
        let r = reader(4, 3, 8, false, false);
        let (mut row, mut prev) = bufs(&r);
        row[..5].copy_from_slice(&[filter::NONE, 10, 20, 30, 40]);
        r.unfilter(&mut row, &mut prev).unwrap();
        assert_eq!(&prev[..5], &[0, 10, 20, 30, 40]);
        row[..5].copy_from_slice(&[filter::UP, 1, 2, 3, 4]);
        r.unfilter(&mut row, &mut prev).unwrap();
        assert_eq!(&row[1..5], &[11, 22, 33, 44]);
        assert_eq!(&prev[..5], &[filter::UP, 11, 22, 33, 44]);
        row[..5].copy_from_slice(&[filter::SUB, 1, 1, 1, 1]);
        r.unfilter(&mut row, &mut prev).unwrap();
        assert_eq!(&row[1..5], &[1, 2, 3, 4]);
    }

    #[test]
    fn a_filter_byte_past_paeth_is_refused() {
        let r = reader(4, 3, 8, false, false);
        let (mut row, mut prev) = bufs(&r);
        for bad in [filter::LAST, 6, 255] {
            row[0] = bad;
            assert_eq!(r.unfilter(&mut row, &mut prev), Err(BadFilter));
        }
    }

    #[test]
    fn the_previous_row_is_cleared_between_passes() {
        let mut r = reader(8, 8, 8, true, false);
        let (mut row, mut prev) = bufs(&r);
        row[..2].copy_from_slice(&[filter::NONE, 77]);
        r.unfilter(&mut row, &mut prev).unwrap();
        assert_eq!(prev[1], 77);
        // Pass 0 of an 8x8 image has one row.
        assert_eq!(r.finish_row(&mut prev), Advance::More);
        assert_eq!(r.pass, 1);
        assert_eq!(prev[1], 0);
    }

    #[test]
    fn the_first_row_fixes_the_transformed_depth() {
        let mut r = RowReader::new(4, 4, 8, false, false, 16).unwrap();
        assert_eq!(r.transformed_pixel_depth, 0);
        assert_eq!(r.note_depth(16), Ok(()));
        assert_eq!(r.note_depth(16), Ok(()));
        assert_eq!(r.note_depth(8), Err(DepthError::Changed));
        assert_eq!(
            DepthError::Changed.message(false),
            c"internal sequential row size calculation error"
        );
        assert_eq!(
            DepthError::Changed.message(true),
            c"internal progressive row size calculation error"
        );
        let mut r = RowReader::new(4, 4, 8, false, false, 16).unwrap();
        assert_eq!(r.note_depth(24), Err(DepthError::Overflow));
        assert_eq!(r.transformed_pixel_depth, 24);
        assert_eq!(
            DepthError::Overflow.message(false),
            c"sequential row overflow"
        );
        assert_eq!(
            DepthError::Overflow.message(true),
            c"progressive row overflow"
        );
    }

    #[test]
    fn rows_deeper_than_promised_are_refused_before_the_slice() {
        for width in [1u32, 7, 33, 4096] {
            for planned in [1u32, 2, 4, 8, 16, 24, 32, 48, 64] {
                let promised = rowbytes(planned, width);
                for depth in [1u32, 2, 4, 8, 16, 24, 32, 48, 64] {
                    let n = rowbytes(depth, width);
                    let ctx = format!("width {width} planned {planned} depth {depth}");
                    // After png_read_update_info: only its size is taken.
                    let got = row_size_check(depth, n, 64, promised);
                    let want = (n != promised).then_some(RowSizeError::Size);
                    assert_eq!(got, want, "{ctx}");
                    // Without it: a depth past the planned maximum, as a
                    // caller that recovered from "sequential row overflow"
                    // reads it, is refused.
                    let got = row_size_check(depth, n, planned, 0);
                    let want = (depth > planned).then_some(RowSizeError::Overflow);
                    assert_eq!(got, want, "{ctx}");
                }
            }
        }
        // A depth of 0 is combine_row's to refuse; a wrong size is refused
        // before an overflow.
        assert_eq!(row_size_check(0, 0, 8, 5), None);
        assert_eq!(row_size_check(16, 2, 8, 1), Some(RowSizeError::Size));
        // Upstream's texts, which the fence returns.
        assert_eq!(
            RowSizeError::Size.message(),
            c"internal row size calculation error"
        );
        assert_eq!(RowSizeError::Overflow.message(), c"sequential row overflow");
    }

    #[test]
    fn the_buffers_hold_the_widest_row() {
        let r = reader(5, 5, 8, true, true);
        // Width rounded up to 8, plus the filter byte and a pixel.
        assert_eq!(r.buffer_len, 8 + 1 + 1);
        let r = RowReader::new(5, 5, 8, true, true, 64).unwrap();
        assert_eq!(r.buffer_len, 8 * 8 + 1 + 8);
        // A transform depth below the stored one still sizes for the row.
        let r = RowReader::new(5, 5, 16, false, false, 8).unwrap();
        assert_eq!(r.buffer_len, 8 * 2 + 1 + 2);
    }

    #[test]
    fn a_width_past_the_rounding_is_out_of_memory() {
        assert_eq!(
            RowReader::new(u32::MAX - 6, 1, 8, false, false, 8).err(),
            Some(StartError::OutOfMemory)
        );
    }

    /// CVE-2015-0973 class: whatever the public fields hold, the bytes the
    /// decompressor is given and the bytes `unfilter` and `finish_row`
    /// touch stay inside the buffers.
    #[test]
    fn a_reader_whose_fields_outgrow_its_buffers_stays_inside_them() {
        let mut r = reader(4, 4, 8, true, false);
        let (mut row_buf, mut prev_row) = bufs(&r);
        r.iwidth = 1000;
        assert_eq!(r.fill_len(row_buf.len()), row_buf.len());
        for (b, i) in row_buf.iter_mut().zip((0..=u8::MAX).cycle()) {
            *b = i.wrapping_mul(7).wrapping_add(3);
        }
        for (b, i) in prev_row.iter_mut().zip((0..=u8::MAX).cycle()) {
            *b = i.wrapping_mul(13).wrapping_add(5);
        }
        row_buf[0] = filter::UP;
        let (row, prev) = (row_buf.clone(), prev_row.clone());
        assert_eq!(r.unfilter(&mut row_buf, &mut prev_row), Err(BadFilter));
        assert_eq!(row_buf, row);
        assert_eq!(prev_row, prev);
        r.row_number = u32::MAX;
        r.num_rows = 0;
        assert_eq!(r.finish_row(&mut prev_row), Advance::More);
        r.pass = usize::MAX;
        r.row_number = 0;
        r.num_rows = 0;
        assert_eq!(r.finish_row(&mut prev_row), Advance::EndOfImage);
        assert_eq!(r.pass, 7);
    }
}
