//! Adam7 interlacing: the geometry of the seven passes, spreading a pass's
//! pixels across a row, and combining a row of one pass with the rows
//! before it.
//!
//! Upstream: the `png_pass_*` tables and `PNG_PASS_*` macros in pngpriv.h,
//! `png_do_read_interlace` and `png_combine_row` in pngrutil.c.
//!
//! `rowbytes`, `pass_width` and `pass_rows` are verified
//! (verus/theorems/IL1.md), and so are `spread_pass_row`
//! (verus/theorems/DZ2.md) and `combine_row` (verus/theorems/CB1.md).

use vstd::prelude::*;

verus! {

/// The column of a row's first pixel in each pass.
pub const PASS_START_COL: [u32; 7] = [0, 4, 0, 2, 0, 1, 0];
/// The distance between a pass's pixels in a row.
pub const PASS_COL_INC: [u32; 7] = [8, 8, 4, 4, 2, 2, 1];
/// The first row of each pass.
pub const PASS_START_ROW: [u32; 7] = [0, 0, 4, 0, 2, 0, 1];
/// The distance between a pass's rows.
pub const PASS_ROW_INC: [u32; 7] = [8, 8, 8, 4, 4, 2, 2];

/// Adam7 (PNG specification, section 8.2): the first column, column
/// step, first row and row step of each pass.
pub open spec fn spec_start_col() -> Seq<int> {
    seq![0, 4, 0, 2, 0, 1, 0]
}

pub open spec fn spec_col_inc() -> Seq<int> {
    seq![8, 8, 4, 4, 2, 2, 1]
}

pub open spec fn spec_start_row() -> Seq<int> {
    seq![0, 0, 4, 0, 2, 0, 1]
}

pub open spec fn spec_row_inc() -> Seq<int> {
    seq![8, 8, 8, 4, 4, 2, 2]
}

/// How many of `0..n` are `start` modulo `inc`: the columns (or rows) of
/// an image `n` wide (or high) that a pass holds.
pub open spec fn spec_count(n: int, start: int, inc: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_count(n - 1, start, inc) + if (n - 1) % inc == start {
            1int
        } else {
            0int
        }
    }
}

/// `PNG_ROWBYTES`: whole bytes per pixel from 8 bits up, else the bits
/// rounded up to a byte.
pub open spec fn spec_rowbytes(depth: int, width: int) -> int {
    if depth >= 8 {
        width * (depth / 8)
    } else {
        (width * depth + 7) / 8
    }
}

/// The count has the closed form the code computes, and is at most `n`.
pub(crate) proof fn lemma_count(n: int, start: int, inc: int)
    requires
        inc == 1 || inc == 2 || inc == 4 || inc == 8,
        0 <= start < inc,
        n >= 0,
    ensures
        spec_count(n, start, inc) == (n + inc - 1 - start) / inc,
        spec_count(n, start, inc) <= n,
    decreases n,
{
    if n > 0 {
        lemma_count(n - 1, start, inc);
        if inc == 1 {
        } else if inc == 2 {
        } else if inc == 4 {
        } else {
        }
    }
}

/// `PNG_PASS_COLS` and `PNG_PASS_ROWS` over `u64`, where the sum cannot
/// overflow.
fn pass_count(n: u32, start: u32, inc: u32) -> (r: u32)
    requires
        inc == 1 || inc == 2 || inc == 4 || inc == 8,
        start < inc,
    ensures
        r == spec_count(n as int, start as int, inc as int),
{
    proof {
        lemma_count(n as int, start as int, inc as int);
    }
    #[allow(clippy::cast_possible_truncation)]  // the count is at most n
    let count = ((n as u64 + inc as u64 - 1 - start as u64) / inc as u64) as u32;
    count
}

/// `PNG_ROWBYTES`: the bytes in a row of `width` pixels, or `usize::MAX`
/// where that does not fit.
pub fn rowbytes(pixel_depth: u32, width: u32) -> (r: usize)
    ensures
        r == if spec_rowbytes(pixel_depth as int, width as int) > usize::MAX {
            usize::MAX as int
        } else {
            spec_rowbytes(pixel_depth as int, width as int)
        },
        pixel_depth < 8 || pixel_depth % 8 == 0 ==> spec_rowbytes(pixel_depth as int, width as int)
            == (width * pixel_depth + 7) / 8,
{
    let depth = pixel_depth as u64;
    let width = width as u64;
    proof {
        assert(width * (depth / 8) <= 0xffff_ffff * 0x2000_0000) by (nonlinear_arith)
            requires
                width <= 0xffff_ffff,
                depth <= 0xffff_ffff,
        ;
        assert(depth < 8 ==> width * depth <= 0xffff_ffff * 7) by (nonlinear_arith)
            requires
                width <= 0xffff_ffff,
        ;
        assert(depth % 8 == 0 ==> width * (depth / 8) == (width * depth + 7) / 8)
            by (nonlinear_arith)
        ;
        lemma_shr3(depth);
        if depth < 8 {
            lemma_shr3((width * depth + 7) as u64);
        }
    }
    let bytes = if depth >= 8 {
        width * (depth >> 3)
    } else {
        (width * depth + 7) >> 3
    };
    if bytes > usize::MAX as u64 {
        usize::MAX
    } else {
        #[allow(clippy::cast_possible_truncation)]  // bytes fits, tested above
        let fits = bytes as usize;
        fits
    }
}

/// Shifting right by 3 divides by 8.
proof fn lemma_shr3(x: u64)
    ensures
        x >> 3u64 == x / 8,
{
    assert(x >> 3u64 == x / 8u64) by (bit_vector);
}

/// The pixels in a row of `pass`, in an image `width` pixels wide.
pub fn pass_width(width: u32, pass: usize) -> (r: u32)
    requires
        pass < 7,
    ensures
        r == spec_count(width as int, spec_start_col()[pass as int], spec_col_inc()[pass as int]),
{
    pass_count(width, PASS_START_COL[pass], PASS_COL_INC[pass])
}

/// The rows of `pass`, in an image `height` pixels high.
pub fn pass_rows(height: u32, pass: usize) -> (r: u32)
    requires
        pass < 7,
    ensures
        r == spec_count(height as int, spec_start_row()[pass as int], spec_row_inc()[pass as int]),
{
    pass_count(height, PASS_START_ROW[pass], PASS_ROW_INC[pass])
}

/// Whether `spread_pass_row` spreads a row of `len` bytes: a pass of 0 to
/// 6, a new width that fits in `u32`, a pixel of at most 8 bytes, and a row
/// that holds the new width's bytes.
pub open spec fn spec_pass_spreads(len: int, width: int, depth: int, pass: int) -> bool {
    0 <= pass < 7 && width * spec_col_inc()[pass] <= u32::MAX && depth / 8 <= 8 && spec_rowbytes(
        depth,
        width * spec_col_inc()[pass],
    ) < usize::MAX && spec_rowbytes(depth, width * spec_col_inc()[pass]) <= len
}

/// `png_do_read_interlace`: spread the `width` pixels of a pass's row over
/// the row, each repeated `PASS_COL_INC[pass]` times, so pixel `i` of the
/// pass fills columns `i * inc ..`. The pixels are read from the front of
/// `row` and written from the back, in place. Returns the new width.
///
/// Returns `None` and leaves the row alone unless `pass` is below 7, the
/// new width fits in `u32`, a pixel is at most 8 bytes, and `row` holds
/// `rowbytes(pixel_depth, new width)` bytes. A depth under 8 bits other
/// than 1, 2 and 4 moves nothing, as upstream. `packswap` is
/// `PNG_PACKSWAP`: the pixels of a byte run from its low bits.
pub fn spread_pass_row(
    row: &mut [u8],
    width: u32,
    pixel_depth: u32,
    pass: usize,
    packswap: bool,
) -> (r: Option<u32>)
    ensures
        final(row)@.len() == old(row)@.len(),
        r.is_some() == spec_pass_spreads(
            old(row)@.len() as int,
            width as int,
            pixel_depth as int,
            pass as int,
        ),
        r.is_none() ==> final(row)@ == old(row)@,
        r matches Some(w) ==> w == width * spec_col_inc()[pass as int],
{
    if pass >= 7 || pixel_depth / 8 > 8 {
        return None;
    }
    let inc = PASS_COL_INC[pass];
    proof {
        assert(inc == spec_col_inc()[pass as int]);
        assert(1 <= inc <= 8) by {
            if pass == 0 {
            } else if pass == 1 {
            } else if pass == 2 {
            } else if pass == 3 {
            } else if pass == 4 {
            } else if pass == 5 {
            } else {
            }
        }
        assert(width * inc <= 0xffff_ffffu64 * 8) by (nonlinear_arith)
            requires
                inc <= 8,
                width <= 0xffff_ffff,
        ;
    }
    if width as u64 * inc as u64 > 0xffff_ffff {
        return None;
    }
    let final_width = width * inc;
    let need = rowbytes(pixel_depth, final_width);
    if need == usize::MAX || row.len() < need {
        return None;
    }
    if width == 0 {
        return Some(final_width);
    }
    if pixel_depth == 1 || pixel_depth == 2 || pixel_depth == 4 {
        // Pass 6 (`inc` 1) puts each pixel where it is.
        if inc != 1 {
            proof {
                assert(inc == 2 || inc == 4 || inc == 8) by {
                    if pass == 0 {
                    } else if pass == 1 {
                    } else if pass == 2 {
                    } else if pass == 3 {
                    } else if pass == 4 {
                    } else if pass == 5 {
                    } else {
                    }
                }
            }
            spread_low_bytes(row, final_width, pixel_depth, inc, packswap);
        }
    } else if pixel_depth >= 8 {
        #[allow(clippy::cast_possible_truncation)]  // at most 8
        let pixel_bytes = (pixel_depth / 8) as usize;
        spread_bytes(row, width, final_width, pixel_bytes, inc);
    }
    Some(final_width)
}

/// The cases of `spread_pass_row` of whole bytes a pixel.
fn spread_bytes(row: &mut [u8], width: u32, final_width: u32, pixel_bytes: usize, inc: u32)
    requires
        0 < width,
        1 <= inc <= 8,
        final_width == width * inc,
        1 <= pixel_bytes <= 8,
        final_width * pixel_bytes <= old(row)@.len() <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
{
    let ghost len = row@.len();
    let ghost mut s: int = width - 1;
    let ghost mut d: int = final_width - 1;
    proof {
        assert(width * pixel_bytes <= final_width * pixel_bytes && (width - 1) * pixel_bytes
            < width * pixel_bytes && (final_width - 1) * pixel_bytes < final_width * pixel_bytes)
            by (nonlinear_arith)
            requires
                final_width == width * inc,
                1 <= inc,
                0 < width,
                1 <= pixel_bytes,
        ;
        assert(d + 1 == (s + 1) * inc);
    }
    let mut sp = (width as usize - 1) * pixel_bytes;
    let mut dp = (final_width as usize - 1) * pixel_bytes;
    // `_k` counts the pixels read; only the proof reads it.
    for _k in 0..width
        invariant
            row@.len() == len,
            0 < width,
            1 <= inc <= 8,
            final_width == width * inc,
            1 <= pixel_bytes <= 8,
            final_width * pixel_bytes <= len <= usize::MAX,
            s == width - 1 - _k,
            d + 1 == (s + 1) * inc,
            s >= 0 ==> sp == s * pixel_bytes,
            d >= 0 ==> dp == d * pixel_bytes,
    {
        proof {
            assert(s * pixel_bytes + pixel_bytes <= final_width * pixel_bytes && 0 <= s
                * pixel_bytes) by (nonlinear_arith)
                requires
                    0 <= s < width,
                    final_width == width * inc,
                    1 <= inc,
                    1 <= pixel_bytes,
            ;
        }
        // Pixel `s` is read once, before any of its copies is written: the
        // last copy can be itself (#633).
        let mut px = [0u8; 8];
        let mut b: usize = 0;
        while b < pixel_bytes
            invariant
                row@.len() == len,
                1 <= pixel_bytes <= 8,
                sp + pixel_bytes <= len <= usize::MAX,
                b <= pixel_bytes,
            decreases pixel_bytes - b,
        {
            px[b] = row[sp + b];
            b += 1;
        }
        for _j in 0..inc
            invariant
                row@.len() == len,
                0 <= s < width,
                1 <= inc <= 8,
                final_width == width * inc,
                1 <= pixel_bytes <= 8,
                final_width * pixel_bytes <= len <= usize::MAX,
                sp == s * pixel_bytes,
                sp + pixel_bytes <= len,
                d + 1 + _j == (s + 1) * inc,
                d >= 0 ==> dp == d * pixel_bytes,
        {
            proof {
                assert(d >= 0 && d + 1 <= final_width) by (nonlinear_arith)
                    requires
                        d + 1 + _j == (s + 1) * inc,
                        0 <= _j < inc,
                        0 <= s < width,
                        final_width == width * inc,
                ;
                assert(d * pixel_bytes + pixel_bytes <= final_width * pixel_bytes && (d >= 1
                    ==> d * pixel_bytes >= pixel_bytes && d * pixel_bytes - pixel_bytes == (d - 1)
                    * pixel_bytes)) by (nonlinear_arith)
                    requires
                        0 <= d,
                        d + 1 <= final_width,
                        1 <= pixel_bytes,
                ;
            }
            let mut b: usize = 0;
            while b < pixel_bytes
                invariant
                    row@.len() == len,
                    1 <= pixel_bytes <= 8,
                    dp + pixel_bytes <= len <= usize::MAX,
                    b <= pixel_bytes,
                decreases pixel_bytes - b,
            {
                row[dp + b] = px[b];
                b += 1;
            }
            dp = dp.wrapping_sub(pixel_bytes);
            proof {
                d = d - 1;
            }
        }
        proof {
            assert(d + 1 == s * inc) by (nonlinear_arith)
                requires
                    d + 1 + inc == (s + 1) * inc,
            ;
            assert(s >= 1 ==> sp >= pixel_bytes && sp - pixel_bytes == (s - 1) * pixel_bytes)
                by (nonlinear_arith)
                requires
                    sp == s * pixel_bytes,
                    1 <= pixel_bytes,
            ;
        }
        sp = sp.wrapping_sub(pixel_bytes);
        proof {
            s = s - 1;
        }
    }
}

/// Where a pixel's bits sit in its byte: pixel `x`, of `depth` bits with
/// `per` to a byte, from the high bits down, or from the low bits up with
/// `packswap`.
pub open spec fn spec_shift(x: int, per: int, depth: int, packswap: bool) -> int {
    if packswap {
        (x % per) * depth
    } else {
        (per - 1 - x % per) * depth
    }
}

/// The shift of a byte's first pixel.
pub open spec fn spec_first(per: int, depth: int, packswap: bool) -> int {
    if packswap {
        0
    } else {
        (per - 1) * depth
    }
}

/// The shift of a byte's last pixel.
pub open spec fn spec_last(per: int, depth: int, packswap: bool) -> int {
    if packswap {
        (per - 1) * depth
    } else {
        0
    }
}

/// A pixel's shift fits in its byte, is the byte's first exactly at a
/// multiple of `per`, and steps to the pixel before by `depth` within a
/// byte or to the last shift of the byte before.
proof fn lemma_pixel(x: int, per: int, depth: int, packswap: bool)
    requires
        per * depth == 8,
        0 < depth,
        0 <= x,
    ensures
        0 < per,
        0 <= spec_shift(x, per, depth, packswap) <= 8 - depth,
        spec_shift(x, per, depth, packswap) == spec_first(per, depth, packswap) <==> x % per == 0,
        0 < x && x % per == 0 ==> (x - 1) / per == x / per - 1 && spec_shift(
            x - 1,
            per,
            depth,
            packswap,
        ) == spec_last(per, depth, packswap),
        0 < x && x % per != 0 ==> (x - 1) / per == x / per && spec_shift(x - 1, per, depth, packswap)
            == if packswap {
            spec_shift(x, per, depth, packswap) - depth
        } else {
            spec_shift(x, per, depth, packswap) + depth
        },
{
    assert(0 < per) by (nonlinear_arith)
        requires
            per * depth == 8,
            0 < depth,
    ;
    vstd::arithmetic::div_mod::lemma_mod_bound(x, per);
    let r = x % per;
    crate::transform::lemma_shift_fits(per, depth, r);
    assert(0 <= r * depth <= 8 - depth && (r * depth == 0 <==> r == 0) && (r > 0 ==> (r - 1)
        * depth == r * depth - depth) && (per - 1) * depth == 8 - depth) by (nonlinear_arith)
        requires
            per * depth == 8,
            0 < depth,
            0 <= r < per,
    ;
    if x > 0 {
        crate::transform::lemma_prev(x, per);
    }
}

/// A pixel's shift, `spec_shift`.
#[inline(always)]
fn shift_of(x: u32, per_byte: u32, depth: u32, packswap: bool) -> (r: u32)
    requires
        per_byte * depth == 8,
        0 < depth,
    ensures
        r == spec_shift(x as int, per_byte as int, depth as int, packswap),
        r <= 8 - depth,
{
    proof {
        lemma_pixel(x as int, per_byte as int, depth as int, packswap);
    }
    let k = x % per_byte;
    if packswap {
        k * depth
    } else {
        (per_byte - 1 - k) * depth
    }
}

/// The 1, 2 and 4 bit cases of `spread_pass_row`, a destination byte at a
/// time from the row's end (#633): each byte is worked out from the source
/// byte that holds its pixels, which is never one a later step writes.
fn spread_low_bytes(row: &mut [u8], final_width: u32, depth: u32, inc: u32, packswap: bool)
    requires
        inc == 2 || inc == 4 || inc == 8,
        depth == 1 || depth == 2 || depth == 4,
        spec_rowbytes(depth as int, final_width as int) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
{
    let ghost len = row@.len();
    proof {
        assert(final_width * depth <= 0xffff_ffffu64 * 4) by (nonlinear_arith)
            requires
                depth <= 4,
                final_width <= 0xffff_ffff,
        ;
    }
    let bits = final_width as u64 * depth as u64;
    // The bytes of the spread row, and the bits of its last byte when the
    // row ends inside it.
    #[allow(clippy::manual_div_ceil)]  // Verus has no `div_ceil` spec
    let n = ((bits + 7) / 8) as usize;
    let end = (bits % 8) as u32;
    proof {
        assert(n == spec_rowbytes(depth as int, final_width as int));
    }
    let wide = inc * depth >= 8;
    // The pixels in a byte, a pixel's bits, and the byte a pixel value
    // fills when one pixel covers it.
    let (per_byte, mask, fill): (u32, u32, u32) = match depth {
        1 => (8, 1, 0xff),
        2 => (4, 3, 0x55),
        _ => (2, 15, 0x11),
    };
    // Narrow: pixels of `depth` bits each repeated `inc` times, where a
    // pass's pixels take less than a byte (`inc * depth` below 8): the
    // source bits (`8 / inc` of them) to the byte they fill. 1 bit pixels
    // twice (16 entries), 1 bit four times (the first 4), then 2 bit pixels
    // twice (16). The order of the pixels within a byte does not matter:
    // each field becomes `inc` copies of itself where it is.
    let spread_bits: [u8; 48] = [
        0x00, 0x03, 0x0c, 0x0f, 0x30, 0x33, 0x3c, 0x3f, 0xc0, 0xc3, 0xcc, 0xcf, 0xf0, 0xf3, 0xfc,
        0xff, 0x00, 0x0f, 0xf0, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x00, 0x05, 0x0a, 0x0f,
        0x50, 0x55, 0x5a, 0x5f, 0xa0, 0xa5, 0xaa, 0xaf, 0xf0, 0xf5, 0xfa, 0xff,
    ];
    // The source bits a destination byte takes, and its table.
    let group = 8 / inc;
    let group_mask: u32 = if inc == 2 {
        0xf
    } else {
        0x3
    };
    let table: usize = if depth == 2 {
        32
    } else if inc == 4 {
        16
    } else {
        0
    };
    // Wide: the destination bytes one pixel fills.
    let span = if wide {
        (inc * depth / 8) as usize
    } else {
        1
    };
    let mut ob = n;
    while ob > 0
        invariant
            row@.len() == len,
            ob <= n,
            n <= len,
            depth == 1 || depth == 2 || depth == 4,
            per_byte * depth == 8,
            inc == 2 || inc == 4 || inc == 8,
            group * inc == 8,
            depth == 1 ==> per_byte == 8 && mask == 1 && fill == 0xff,
            depth == 2 ==> per_byte == 4 && mask == 3 && fill == 0x55,
            depth == 4 ==> per_byte == 2 && mask == 15 && fill == 0x11,
            table == 0 || table == 16 || table == 32,
            group_mask <= 15,
            group == 1 || group == 2 || group == 4,
            span == (if wide { (inc * depth / 8) as usize } else { 1usize }),
            wide == (inc * depth >= 8),
            1 <= span <= 4,
            end < 8,
        decreases ob,
    {
        ob -= 1;
        let value: u32 = if wide {
            let p = ob / span;
            let sb = p / per_byte as usize;
            proof {
                vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(ob as int, 1, span as int);
                vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(p as int, 1, per_byte as int);
            }
            #[allow(clippy::cast_possible_truncation)]  // below per_byte
            let k = (p % per_byte as usize) as u32;
            // Pixel `p`'s shift, which is pixel `k`'s.
            let shift = shift_of(k, per_byte, depth, packswap);
            let src = row[sb] as u32;
            let v = (src >> shift) & mask;
            proof {
                assert(v <= mask) by (bit_vector)
                    requires
                        v == (src >> shift) & mask,
                ;
                assert(v * fill <= 0xff) by (nonlinear_arith)
                    requires
                        v <= mask,
                        depth == 1 ==> mask == 1 && fill == 0xff,
                        depth == 2 ==> mask == 3 && fill == 0x55,
                        depth == 4 ==> mask == 15 && fill == 0x11,
                        depth == 1 || depth == 2 || depth == 4,
                ;
            }
            v * fill
        } else {
            let sb = ob / inc as usize;
            proof {
                vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(ob as int, 1, inc as int);
            }
            #[allow(clippy::cast_possible_truncation)]  // below inc
            let at = (ob % inc as usize) as u32;
            let shift = if packswap {
                at * group
            } else {
                8 - (at + 1) * group
            };
            proof {
                assert(shift <= 7 && at * group + group <= 8) by (nonlinear_arith)
                    requires
                        at < inc,
                        group * inc == 8,
                        1 <= group,
                        shift == if packswap { at * group } else { 8 - (at + 1) * group },
                ;
            }
            let src = row[sb] as u32;
            let x = (src >> shift) & group_mask;
            proof {
                assert(x <= 15) by (bit_vector)
                    requires
                        x == (src >> shift) & group_mask,
                        group_mask <= 15,
                ;
            }
            spread_bits[table + x as usize] as u32
        };
        // The last byte keeps its bits past the row.
        let byte = if ob + 1 == n && end != 0 {
            let covered: u32 = if packswap {
                0xffu32 >> (8 - end)
            } else {
                (0xff00u32 >> end) & 0xff
            };
            (value & covered) | (row[ob] as u32 & !covered)
        } else {
            value
        };
        #[allow(clippy::cast_possible_truncation)]  // masked to a byte
        let b = (byte & 0xff) as u8;
        row[ob] = b;
    }
}

/// How a row of one pass is placed into the destination row.
#[derive(Clone, Copy, Debug)]
pub struct Combine {
    /// The pixel depth after transforms.
    pub pixel_depth: u32,
    /// The width of the whole image in pixels.
    pub width: u32,
    pub pass: usize,
    /// `display`: fill the pixels around a pass's pixels too (the block
    /// method), as `png_read_rows`' second row buffer asks.
    pub display: bool,
    /// The image is interlaced and `png_set_interlace_handling` was called,
    /// so rows arrive spread over the full width.
    pub interlace_handling: bool,
    pub packswap: bool,
    /// The row size `png_read_update_info` reported, if it did.
    pub info_rowbytes: usize,
}

/// A refusal `png_combine_row` raises as an error; [`CombineError::message`]
/// gives its text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CombineError {
    /// "internal row logic error"
    Logic,
    /// "internal row size calculation error"
    Size,
    /// "internal row width error"
    Width,
    /// "invalid user transform pixel depth"
    Depth,
}

/// The bits of a byte `S_COPY` and `B_COPY` mark, per pass.
fn copy_bit(table_low: u32, table_high: u32, pass: u32, x: u32) -> (r: u32)
    requires
        pass < 6,
        x < 8,
    ensures
        r <= 1,
{
    let v = if pass < 4 {
        table_low >> ((3 - pass) * 8 + (7 - x))
    } else {
        table_high >> ((7 - pass) * 8 + (7 - x))
    };
    proof {
        assert(v & 1 <= 1) by (bit_vector);
    }
    v & 1
}

/// The 32-bit mask `S_MASK` or `B_MASK` build: the bytes it holds are the
/// per-byte masks of the pixels to copy, the first byte in the low bits.
fn row_mask(pass: u32, depth: u32, display: bool, png_order: bool) -> u32
    requires
        pass < 6,
        depth == 1 || depth == 2 || depth == 4,
{
    let (low, high) = if display {
        (0xff0f_ff33, 0xff55_ff00)
    } else {
        (0x8008_8822, 0xaa55_ff00)
    };
    let mut sum = 0u32;
    for x in 0..8u32
        invariant
            pass < 6,
            depth == 1 || depth == 2 || depth == 4,
    {
        if copy_bit(low, high, pass, x) != 0 {
            proof {
                // Spelled out: the solver missed it now and then (#633).
                assert(x * depth <= 28) by (nonlinear_arith)
                    requires
                        x < 8,
                        depth <= 4,
                ;
            }
            let at = x * depth;
            let flip = if png_order {
                8 - depth
            } else {
                0
            };
            let shift = at ^ flip;
            proof {
                assert(shift < 32) by (bit_vector)
                    requires
                        at < 32,
                        flip < 32,
                        shift == at ^ flip,
                ;
                assert(1u32 << depth >= 1) by (bit_vector)
                    requires
                        depth <= 4,
                ;
            }
            sum = sum.wrapping_add(((1u32 << depth) - 1) << shift);
        }
    }
    let expand = match depth {
        1 => 0x0101_0101u32,
        2 => 0x0001_0001,
        _ => 1,
    };
    sum.wrapping_mul(expand)
}

/// Whether `combine_row` spreads the pass's pixels over the row: passes 0
/// to 5 with interlace handling, odd passes only for display rows.
pub open spec fn spec_spreads_pass(c: Combine) -> bool {
    c.interlace_handling && c.pass < 6 && (!c.display || c.pass % 2 == 1)
}

/// The refusal `png_combine_row` makes before it writes anything, in its
/// order, or none: a zero pixel depth; an `info_rowbytes` that is not the
/// row's; a zero width; and, where the row is spread and reaches the
/// pass's first column, a pixel depth that is neither whole bytes nor 1, 2
/// or 4 bits (ABI-014).
pub open spec fn spec_combine_refusal(c: Combine) -> Option<CombineError> {
    let n = spec_rowbytes(c.pixel_depth as int, c.width as int);
    let sat = if n > usize::MAX {
        usize::MAX as int
    } else {
        n
    };
    if c.pixel_depth == 0 {
        Some(CombineError::Logic)
    } else if c.info_rowbytes != 0 && c.info_rowbytes != sat {
        Some(CombineError::Size)
    } else if c.width == 0 {
        Some(CombineError::Width)
    } else if spec_spreads_pass(c) && c.width > spec_start_col()[c.pass as int] && !(
    c.pixel_depth % 8 == 0 || 8u32 % c.pixel_depth == 0) {
        Some(CombineError::Depth)
    } else {
        None
    }
}

/// The errors `png_combine_row` raises before it writes anything, in its
/// order. `combine_row` makes them first; the C API makes them too before
/// it forms the destination slice, so that a row the application hands
/// back from the row callback, which is never copied, is refused alike.
///
/// Verified (verus/theorems/CB1.md): `Err` exactly of
/// `spec_combine_refusal`, for every input.
pub fn check_combine(c: &Combine) -> (r: Result<(), CombineError>)
    ensures
        r is Ok <==> spec_combine_refusal(*c) is None,
        r matches Err(e) ==> spec_combine_refusal(*c) == Some(e),
{
    if c.pixel_depth == 0 {
        return Err(CombineError::Logic);
    }
    if c.info_rowbytes != 0 && c.info_rowbytes != rowbytes(c.pixel_depth, c.width) {
        return Err(CombineError::Size);
    }
    if c.width == 0 {
        return Err(CombineError::Width);
    }
    let spread = c.interlace_handling && c.pass < 6 && (!c.display || c.pass % 2 == 1);
    if spread {
        let start = PASS_START_COL[c.pass];
        assert(start as int == spec_start_col()[c.pass as int]);
        let packs = c.pixel_depth.is_multiple_of(8) || 8u32.is_multiple_of(c.pixel_depth);
        if c.width > start && !packs {
            return Err(CombineError::Depth);
        }
    }
    Ok(())
}

/// `png_combine_row`: copy the pixels of `src` (the pass's row, spread over
/// the full width) that belong to the pass into `dst`, or the whole row when
/// the image is not interlaced or the application did not ask for
/// interlace handling. `dst` and `src` hold `rowbytes(pixel_depth, width)`
/// bytes; shorter rows are refused.
///
/// Verified (verus/theorems/CB1.md): for every input it returns without
/// panicking; a refusal leaves `dst` alone, and nothing past the row's
/// `rowbytes` is written.
pub fn combine_row(dst: &mut [u8], src: &[u8], c: &Combine) -> (r: Result<(), CombineError>)
    ensures
        final(dst)@.len() == old(dst)@.len(),
        r is Err ==> final(dst)@ == old(dst)@,
        r is Ok ==> spec_rowbytes(c.pixel_depth as int, c.width as int) <= old(dst)@.len(),
        forall|i: int|
            spec_rowbytes(c.pixel_depth as int, c.width as int) <= i < old(dst)@.len()
                ==> final(dst)@[i] == old(dst)@[i],
{
    check_combine(c)?;
    let mut pixel_depth = c.pixel_depth;
    let row_width = c.width;
    let pass = c.pass;
    let n = rowbytes(pixel_depth, row_width);
    // The C API sizes both rows to `n`; anything shorter would be read or
    // written past its end.
    if n == usize::MAX || dst.len() < n || src.len() < n {
        return Err(CombineError::Size);
    }
    proof {
        lemma_rowbytes_positive(pixel_depth as int, row_width as int);
    }
    // The last byte keeps the bits of the destination that this row does not
    // cover.
    let bits = pixel_depth.wrapping_mul(row_width);
    let mut end_mask = bits & 7;
    let partial = end_mask != 0;
    let mut end_byte = 0u8;
    if partial {
        end_byte = dst[n - 1];
        proof {
            assert(end_mask < 8) by (bit_vector)
                requires
                    end_mask == bits & 7,
            ;
        }
        end_mask = if c.packswap {
            0xff << end_mask
        } else {
            0xff >> end_mask
        };
    }
    let spread = c.interlace_handling && pass < 6 && (!c.display || pass % 2 == 1);
    if spread {
        let start = PASS_START_COL[pass];
        let inc = PASS_COL_INC[pass];
        proof {
            assert(start <= 4 && 1 <= inc <= 8) by {
                if pass == 0 {
                } else if pass == 1 {
                } else if pass == 2 {
                } else if pass == 3 {
                } else if pass == 4 {
                } else {
                }
            }
        }
        if row_width <= start {
            return Ok(());
        }
        // A pixel is whole bytes or packs evenly into one (1, 2 or 4 bits):
        // `check_combine` refused 3, 5, 6 and 7 here (ABI-014). A read user
        // transform can report any `bit_depth * channels`; for those depths
        // upstream spreads with the 4-bit masks and walks
        // `width / (8 / depth)` bytes, past the row.
        assert(pixel_depth % 8 == 0 || 8u32 % pixel_depth == 0);
        #[allow(clippy::cast_possible_truncation)]  // below 6
        let pass32 = pass as u32;
        if pixel_depth < 8 {
            proof {
                assert(pixel_depth == 1 || pixel_depth == 2 || pixel_depth == 4) by {
                    assert(0 < pixel_depth < 8);
                    if pixel_depth == 3 {
                        assert(8u32 % 3 == 2 && 3u32 % 8 == 3);
                    } else if pixel_depth == 5 {
                        assert(8u32 % 5 == 3 && 5u32 % 8 == 5);
                    } else if pixel_depth == 6 {
                        assert(8u32 % 6 == 2 && 6u32 % 8 == 6);
                    } else if pixel_depth == 7 {
                        assert(8u32 % 7 == 1 && 7u32 % 8 == 7);
                    }
                }
            }
            let mask = row_mask(pass32, pixel_depth, c.display, !c.packswap);
            combine_low_depth(dst, src, Ghost(n as int), row_width, pixel_depth, mask);
        } else {
            proof {
                assert(pixel_depth >> 3 == pixel_depth / 8) by (bit_vector);
            }
            pixel_depth >>= 3;
            let pixel_bytes = pixel_depth as usize;
            proof {
                assert((start as int) * (pixel_bytes as int) < (c.width as int) * (
                pixel_bytes as int))
                    by (nonlinear_arith)
                    requires
                        start < c.width,
                        pixel_bytes >= 1,
                ;
                assert(inc as int * pixel_bytes as int <= 8 * 0x1fff_ffff) by (nonlinear_arith)
                    requires
                        inc <= 8,
                        pixel_bytes <= 0x1fff_ffff,
                ;
                assert(inc as int * pixel_bytes as int >= 1) by (nonlinear_arith)
                    requires
                        inc >= 1,
                        pixel_bytes >= 1,
                ;
            }
            let offset = start as usize * pixel_bytes;
            let to_copy = if c.display {
                let left = 6 - pass32;
                let block_shift = left >> 1;
                proof {
                    assert(block_shift <= 3) by (bit_vector)
                        requires
                            left <= 6,
                            block_shift == left >> 1,
                    ;
                }
                let block = 1u32 << block_shift;
                proof {
                    assert(1 <= block <= 8) by (bit_vector)
                        requires
                            block_shift <= 3,
                            block == 1u32 << block_shift,
                    ;
                    assert(block as int * pixel_bytes as int <= 8 * 0x1fff_ffff) by (nonlinear_arith)
                        requires
                            block <= 8,
                            pixel_bytes <= 0x1fff_ffff,
                    ;
                }
                block as usize * pixel_bytes
            } else {
                pixel_bytes
            };
            combine_bytes(dst, src, n, offset, to_copy, inc as usize * pixel_bytes);
            // Whole-byte pixels leave no partial last byte.
            return Ok(());
        }
    } else {
        dst[..n].copy_from_slice(&src[..n]);
    }
    if partial {
        let keep = end_mask;
        let b = (end_byte as u32) & keep | (dst[n - 1] as u32) & !keep;
        proof {
            assert(b & 0xff <= 0xff) by (bit_vector);
        }
        #[allow(clippy::cast_possible_truncation)]  // masked to a byte
        let byte = (b & 0xff) as u8;
        dst[n - 1] = byte;
    }
    Ok(())
}

/// One step of a row combine, for the C API to apply to the application's row: with `mask` 0xffff_ffff, the `len` bytes at `at` are copied from the source row; otherwise byte `i` of them (counted from the row's start) takes the bits byte `i % 4` of `mask` sets from the source row and keeps its others. A mask of four equal bytes treats every byte alike.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Piece {
    pub at: usize,
    pub len: usize,
    pub mask: u32,
}

/// `Piece::mask` for a copy.
pub const COPY: u32 = 0xffff_ffff;

/// `Piece::mask` with every byte `m`: each byte of the piece takes the bits `m` sets.
#[inline(always)]
pub fn every_byte(m: u8) -> u32 {
    let x = m as u32;
    x | (x << 8) | (x << 16) | (x << 24)
}

/// A piece inside a row of `n` bytes, and not empty.
pub open spec fn spec_piece_in_row(p: Piece, n: int) -> bool {
    1 <= p.len && p.at + p.len <= n
}

/// What `combine_row` does to the destination row, as pieces (`combine_plan`, CB1 item 6). The C API applies them in C, so that no Rust reference to the application's row, which may be uninitialised, is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    /// Nothing changes: a spread row that holds no pixel of the pass.
    Nothing,
    /// The first `copy` of the row's `n` bytes are copied; with `end`, the row's last byte then takes those bits.
    Whole { n: usize, copy: usize, end: Option<u8> },
    /// Byte `k` of the `n` takes the bits of byte `k % 4` of `mask`; the last byte only those `last` also sets. Two pieces (one when `n` is 1): the bytes before the last, and the last.
    Bits { n: usize, mask: u32, last: u8 },
    /// `to_copy` bytes at `offset` and every `jump` bytes after it are copied, each run cut at `n`.
    Bytes { n: usize, offset: usize, to_copy: usize, jump: usize },
}

impl Plan {
    /// The row size the pieces are inside; 0 for `Nothing`.
    pub open spec fn spec_n(self) -> int {
        match self {
            Plan::Nothing => 0,
            Plan::Whole { n, .. } => n as int,
            Plan::Bits { n, .. } => n as int,
            Plan::Bytes { n, .. } => n as int,
        }
    }

    /// The fields agree with one another, as `combine_plan` makes them.
    pub open spec fn wf(self) -> bool {
        match self {
            Plan::Nothing => true,
            Plan::Whole { n, copy, end } => 1 <= n && (if end is Some {
                copy + 1 == n
            } else {
                copy == n
            }),
            Plan::Bits { n, .. } => 1 <= n,
            Plan::Bytes { n, offset, to_copy, jump } => offset < n && 1 <= to_copy && 1 <= jump,
        }
    }

    /// The number of pieces: those `piece` gives for 0 up to it.
    pub open spec fn spec_count(self) -> int {
        if !self.wf() {
            0
        } else {
            match self {
                Plan::Nothing => 0,
                Plan::Whole { copy, end, .. } => (if copy > 0 {
                    1int
                } else {
                    0
                }) + (if end is Some {
                    1int
                } else {
                    0
                }),
                Plan::Bits { n, .. } => if n > 1 {
                    2int
                } else {
                    1int
                },
                Plan::Bytes { n, offset, jump, .. } => (n - offset - 1) / (jump as int) + 1,
            }
        }
    }

    /// The number of pieces.
    pub fn count(&self) -> (r: usize)
        ensures
            r as int == self.spec_count(),
            r as int <= self.spec_n(),
    {
        match *self {
            Plan::Nothing => 0,
            Plan::Whole { n, copy, end } => {
                if n < 1 {
                    return 0;
                }
                match end {
                    Some(_) => {
                        if copy != n - 1 {
                            return 0;
                        }
                        if copy > 0 {
                            2
                        } else {
                            1
                        }
                    },
                    None => {
                        if copy != n {
                            return 0;
                        }
                        1
                    },
                }
            },
            Plan::Bits { n, .. } => {
                if n < 1 {
                    0
                } else if n > 1 {
                    2
                } else {
                    1
                }
            },
            Plan::Bytes { n, offset, to_copy, jump } => {
                if !(offset < n && 1 <= to_copy && 1 <= jump) {
                    return 0;
                }
                let r = (n - offset - 1) / jump + 1;
                proof {
                    let x = (n - offset - 1) as int;
                    assert(x / (jump as int) <= x) by {
                        vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(x, 1, jump as int);
                    }
                }
                r
            },
        }
    }

    /// Piece `k`, for `k` below `count()`; `None` past it.
    pub fn piece(&self, k: usize) -> (r: Option<Piece>)
        ensures
            r matches Some(p) ==> spec_piece_in_row(p, self.spec_n()),
            r is Some <==> (k as int) < self.spec_count(),
    {
        self.piece_in(k, self.count())
    }

    /// `piece`, given the plan's `count()`, so that `fill` works it out
    /// once a batch and not once a piece (#622).
    #[inline(always)]
    fn piece_in(&self, k: usize, count: usize) -> (r: Option<Piece>)
        requires
            count as int == self.spec_count(),
        ensures
            r matches Some(p) ==> spec_piece_in_row(p, self.spec_n()),
            r is Some <==> (k as int) < self.spec_count(),
    {
        if k >= count {
            return None;
        }
        match *self {
            Plan::Nothing => None,
            Plan::Whole { n, copy, end } => {
                let last_piece = match end {
                    Some(m) => Piece { at: n - 1, len: 1, mask: every_byte(m) },
                    None => Piece { at: 0, len: copy, mask: COPY },
                };
                if k == 0 && copy > 0 {
                    Some(Piece { at: 0, len: copy, mask: COPY })
                } else {
                    Some(last_piece)
                }
            },
            Plan::Bits { n, mask, last } => {
                // All the bytes but the last as one piece, then the last,
                // whose bits only `last` also sets.
                if k == 0 && n > 1 {
                    Some(Piece { at: 0, len: n - 1, mask })
                } else {
                    Some(Piece { at: n - 1, len: 1, mask: mask & every_byte(last) })
                }
            },
            Plan::Bytes { n, offset, to_copy, jump } => {
                proof {
                    let x = (n - offset - 1) as int;
                    let q = x / (jump as int);
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, jump as int);
                    assert(0 <= x % (jump as int));
                    assert(k as int <= q);
                    assert((k as int) * (jump as int) <= q * (jump as int)) by (nonlinear_arith)
                        requires
                            k as int <= q,
                            jump >= 1,
                    ;
                    assert(q * (jump as int) == (jump as int) * q) by (nonlinear_arith);
                }
                let at = offset + k * jump;
                let room = n - at;
                let len = if to_copy < room {
                    to_copy
                } else {
                    room
                };
                Some(Piece { at, len, mask: COPY })
            },
        }
    }

    /// Pieces `k` onwards, as many as `batch` holds, for the C API to apply
    /// a batch at a time; the number written, 0 at or past `count()`.
    ///
    /// Verified (verus/theorems/CB2.md): the number is
    /// `min(PIECES, count - k)`, and each piece written is inside the row,
    /// as `piece` gives it.
    pub fn fill(&self, k: usize, batch: &mut [Piece; PIECES]) -> (r: usize)
        ensures
            r <= PIECES,
            (k as int) < self.spec_count() ==> r as int == if self.spec_count() - k > PIECES {
                PIECES as int
            } else {
                self.spec_count() - k
            },
            (k as int) >= self.spec_count() ==> r == 0,
            forall|j: int| 0 <= j < r ==> spec_piece_in_row(#[trigger] final(batch)[j], self.spec_n()),
    {
        let count = self.count();
        if k >= count {
            return 0;
        }
        let room = count - k;
        let want = if room < PIECES {
            room
        } else {
            PIECES
        };
        let mut filled: usize = 0;
        while filled < want
            invariant
                filled <= want,
                want <= PIECES,
                want <= room,
                room == count - k,
                count as int == self.spec_count(),
                forall|j: int| 0 <= j < filled ==> spec_piece_in_row(#[trigger] batch[j], self.spec_n()),
            decreases want - filled,
        {
            match self.piece_in(k + filled, count) {
                Some(p) => batch[filled] = p,
                None => return filled,
            }
            filled += 1;
        }
        filled
    }
}

/// The pieces the C API applies at a time (`Plan::fill`).
pub const PIECES: usize = 64;

/// Whether a row of `n` bytes at address `dst` overlaps the bytes from
/// address `src_start` up to `src_end`, over the integers.
pub open spec fn spec_rows_overlap(dst: usize, n: usize, src_start: usize, src_end: usize) -> bool {
    dst < src_end && src_start < dst + n
}

/// Whether the application's row (`n` bytes at address `dst`) overlaps the
/// row buffer (addresses `src_start` up to `src_end`).
///
/// Verified (verus/theorems/CB2.md): `spec_rows_overlap`, with no wrap, for
/// every argument.
pub fn rows_overlap(dst: usize, n: usize, src_start: usize, src_end: usize) -> (r: bool)
    ensures
        r == spec_rows_overlap(dst, n, src_start, src_end),
{
    dst < src_end && (src_start < dst || src_start - dst < n)
}

/// `combine_row`'s plan for `c`, with a source row of `src_len` bytes: the same refusals, in the same order, as `combine_row` with a destination of `rowbytes` bytes, and otherwise the pieces that change the destination as `combine_row` does (the unit test `the_plan_does_what_combine_row_does` compares them).
///
/// Verified (verus/theorems/CB1.md, item 6): for every input it returns without panicking; a plan is well formed, and its row is the `rowbytes` of `c`, at most `src_len`.
pub fn combine_plan(c: &Combine, src_len: usize) -> (r: Result<Plan, CombineError>)
    ensures
        r is Ok ==> spec_combine_refusal(*c) is None,
        r matches Err(e) ==> spec_combine_refusal(*c) == Some(e) || e == CombineError::Size,
        r matches Ok(p) ==> p.wf() && (p is Nothing || p.spec_n() == spec_rowbytes(
            c.pixel_depth as int,
            c.width as int,
        )) && spec_rowbytes(c.pixel_depth as int, c.width as int) <= src_len,
{
    check_combine(c)?;
    let pixel_depth = c.pixel_depth;
    let row_width = c.width;
    let pass = c.pass;
    let n = rowbytes(pixel_depth, row_width);
    if n == usize::MAX || src_len < n {
        return Err(CombineError::Size);
    }
    proof {
        lemma_rowbytes_positive(pixel_depth as int, row_width as int);
    }
    // The bits of the last byte the row covers, when it ends inside one.
    let bits = pixel_depth.wrapping_mul(row_width);
    let end = bits & 7;
    let partial = end != 0;
    let mut last = 0xffu8;
    if partial {
        proof {
            assert(end < 8) by (bit_vector)
                requires
                    end == bits & 7,
            ;
        }
        let keep: u32 = if c.packswap {
            0xff << end
        } else {
            0xff >> end
        };
        let covered = !keep & 0xff;
        proof {
            assert(covered <= 0xff) by (bit_vector)
                requires
                    covered == !keep & 0xff,
            ;
        }
        #[allow(clippy::cast_possible_truncation)]  // at most 0xff
        let covered8 = covered as u8;
        last = covered8;
    }
    let spread = c.interlace_handling && pass < 6 && (!c.display || pass % 2 == 1);
    if !spread {
        if partial {
            return Ok(Plan::Whole { n, copy: n - 1, end: Some(last) });
        }
        return Ok(Plan::Whole { n, copy: n, end: None });
    }
    let start = PASS_START_COL[pass];
    let inc = PASS_COL_INC[pass];
    proof {
        assert(start <= 4 && 1 <= inc <= 8) by {
            if pass == 0 {
            } else if pass == 1 {
            } else if pass == 2 {
            } else if pass == 3 {
            } else if pass == 4 {
            } else {
            }
        }
    }
    if row_width <= start {
        return Ok(Plan::Nothing);
    }
    assert(pixel_depth % 8 == 0 || 8u32 % pixel_depth == 0);
    #[allow(clippy::cast_possible_truncation)]  // below 6
    let pass32 = pass as u32;
    if pixel_depth < 8 {
        proof {
            assert(pixel_depth == 1 || pixel_depth == 2 || pixel_depth == 4) by {
                assert(0 < pixel_depth < 8);
                if pixel_depth == 3 {
                    assert(8u32 % 3 == 2 && 3u32 % 8 == 3);
                } else if pixel_depth == 5 {
                    assert(8u32 % 5 == 3 && 5u32 % 8 == 5);
                } else if pixel_depth == 6 {
                    assert(8u32 % 6 == 2 && 6u32 % 8 == 6);
                } else if pixel_depth == 7 {
                    assert(8u32 % 7 == 1 && 7u32 % 8 == 7);
                }
            }
        }
        let mask = row_mask(pass32, pixel_depth, c.display, !c.packswap);
        return Ok(Plan::Bits { n, mask, last });
    }
    proof {
        assert(pixel_depth >> 3 == pixel_depth / 8) by (bit_vector);
    }
    let pixel_bytes = (pixel_depth >> 3) as usize;
    proof {
        assert((start as int) * (pixel_bytes as int) < (c.width as int) * (pixel_bytes as int))
            by (nonlinear_arith)
            requires
                start < c.width,
                pixel_bytes >= 1,
        ;
        assert(inc as int * pixel_bytes as int <= 8 * 0x1fff_ffff) by (nonlinear_arith)
            requires
                inc <= 8,
                pixel_bytes <= 0x1fff_ffff,
        ;
        assert(inc as int * pixel_bytes as int >= 1) by (nonlinear_arith)
            requires
                inc >= 1,
                pixel_bytes >= 1,
        ;
    }
    let offset = start as usize * pixel_bytes;
    let to_copy = if c.display {
        let left = 6 - pass32;
        let block_shift = left >> 1;
        proof {
            assert(block_shift <= 3) by (bit_vector)
                requires
                    left <= 6,
                    block_shift == left >> 1,
            ;
        }
        let block = 1u32 << block_shift;
        proof {
            assert(1 <= block <= 8) by (bit_vector)
                requires
                    block_shift <= 3,
                    block == 1u32 << block_shift,
            ;
            assert(block as int * pixel_bytes as int <= 8 * 0x1fff_ffff) by (nonlinear_arith)
                requires
                    block <= 8,
                    pixel_bytes <= 0x1fff_ffff,
            ;
            assert(block as int * pixel_bytes as int >= 1) by (nonlinear_arith)
                requires
                    block >= 1,
                    pixel_bytes >= 1,
            ;
        }
        block as usize * pixel_bytes
    } else {
        pixel_bytes
    };
    Ok(Plan::Bytes { n, offset, to_copy, jump: inc as usize * pixel_bytes })
}

/// The spread case of `combine_row` for pixels of 1, 2 or 4 bits: each byte
/// of the row takes from `src` the bits the low byte of `mask` picks, and
/// `mask` turns a byte for the next.
fn combine_low_depth(
    dst: &mut [u8],
    src: &[u8],
    Ghost(n): Ghost<int>,
    width: u32,
    depth: u32,
    mask: u32,
)
    requires
        depth == 1 || depth == 2 || depth == 4,
        1 <= width,
        n == (width * depth + 7) / 8,
        n <= old(dst)@.len(),
        n <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|i: int| n <= i < old(dst)@.len() ==> final(dst)@[i] == old(dst)@[i],
{
    let pixels_per_byte = 8 / depth;
    let mut mask = mask;
    let mut row_width = width;
    let (mut dp, mut sp) = (0usize, 0usize);
    proof {
        assert(dp as int * pixels_per_byte as int == 0);
    }
    loop
        invariant
            depth == 1 || depth == 2 || depth == 4,
            pixels_per_byte * depth == 8,
            1 <= row_width <= width,
            dp == sp,
            dp as int * pixels_per_byte as int + row_width as int == width as int,
            n == (width * depth + 7) / 8,
            n <= src@.len(),
            n <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            forall|i: int| n <= i < old(dst)@.len() ==> dst@[i] == old(dst)@[i],
        decreases row_width,
    {
        let m = mask & 0xff;
        proof {
            assert(m <= 0xff) by (bit_vector)
                requires
                    m == mask & 0xff,
            ;
            lemma_byte_in_row(
                dp as int,
                pixels_per_byte as int,
                depth as int,
                row_width as int,
                width as int,
            );
        }
        // `rotate_right(8)`, spelled out: vstd specifies the shifts but not
        // `rotate_right`.
        #[allow(clippy::manual_rotate)]
        {
            mask = (mask >> 8) | (mask << 24);
        }
        if m != 0 {
            #[allow(clippy::cast_possible_truncation)]  // at most 0xff
            let m8 = m as u8;
            let byte = if m == 0xff {
                src[sp]
            } else {
                (dst[dp] & !m8) | (src[sp] & m8)
            };
            dst[dp] = byte;
        }
        if row_width <= pixels_per_byte {
            break;
        }
        proof {
            assert((dp as int + 1) * (pixels_per_byte as int) == dp as int * pixels_per_byte as int
                + pixels_per_byte as int) by (nonlinear_arith);
        }
        row_width -= pixels_per_byte;
        dp += 1;
        sp += 1;
    }
}

/// The spread case of `combine_row` for pixels of whole bytes: copy
/// `to_copy` bytes at `offset` and every `jump` bytes after it, each copy cut
/// at the row's end `n`.
fn combine_bytes(
    dst: &mut [u8],
    src: &[u8],
    n: usize,
    offset: usize,
    to_copy: usize,
    jump: usize,
)
    requires
        offset < n,
        1 <= jump,
        n <= old(dst)@.len(),
        n <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|i: int| n <= i < old(dst)@.len() ==> final(dst)@[i] == old(dst)@[i],
{
    let mut remaining = n - offset;
    let mut pos = offset;
    let mut to_copy = to_copy;
    if to_copy > remaining {
        to_copy = remaining;
    }
    loop
        invariant
            pos + remaining == n,
            to_copy <= remaining,
            1 <= jump,
            n <= src@.len(),
            n <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            forall|i: int| n <= i < old(dst)@.len() ==> dst@[i] == old(dst)@[i],
        decreases remaining,
    {
        dst[pos..pos + to_copy].copy_from_slice(&src[pos..pos + to_copy]);
        if remaining <= jump {
            return;
        }
        pos += jump;
        remaining -= jump;
        if to_copy > remaining {
            to_copy = remaining;
        }
    }
}

/// A pixel-depth `rowbytes` of at least one pixel is at least one byte.
proof fn lemma_rowbytes_positive(depth: int, width: int)
    requires
        depth >= 1,
        width >= 1,
    ensures
        spec_rowbytes(depth, width) >= 1,
{
    if depth >= 8 {
        assert(width * (depth / 8) >= 1) by (nonlinear_arith)
            requires
                depth >= 8,
                width >= 1,
        ;
    } else {
        assert(width * depth + 7 >= 8) by (nonlinear_arith)
            requires
                depth >= 1,
                width >= 1,
        ;
    }
}

/// Byte `k` of a row of `width` pixels packed `per` to a byte, with `rest`
/// pixels (at least one) from byte `k` on, is inside the row.
proof fn lemma_byte_in_row(k: int, per: int, depth: int, rest: int, width: int)
    requires
        0 <= k,
        1 <= rest,
        1 <= depth,
        k * per + rest == width,
        per * depth == 8,
    ensures
        k < (width * depth + 7) / 8,
{
    assert((k + 1) * 8 <= width * depth + 7) by (nonlinear_arith)
        requires
            0 <= k,
            1 <= rest,
            1 <= depth,
            k * per + rest == width,
            per * depth == 8,
    ;
    vstd::arithmetic::div_mod::lemma_div_by_multiple(k + 1, 8);
    vstd::arithmetic::div_mod::lemma_div_is_ordered((k + 1) * 8, width * depth + 7, 8);
}

} // verus!

verus! {

/// Whether `png_write_row` skips row `row` of `pass` in an image `width`
/// pixels wide, when libpng picks the interlaced pixels itself: a row the
/// pass does not hold, or a pass with no pixels (pass 1 needs 5 columns,
/// pass 3 needs 3, pass 5 needs 2). No row is skipped for a pass past 6.
///
/// Verified (verus/theorems/FV1.md): for a pass of 0 to 6, a row is kept
/// exactly when it is one of the pass's rows (`row % PASS_ROW_INC[pass] ==
/// PASS_START_ROW[pass]`) and, for a pass whose first column is not 0, the
/// image is wider than that column.
pub fn skip_row(pass: usize, row: u32, width: u32) -> (r: bool)
    ensures
        pass < 7 ==> r == !(row as int % spec_row_inc()[pass as int] == spec_start_row()[
            pass as int] && (spec_start_col()[pass as int] == 0 || width
            > spec_start_col()[pass as int])),
        pass >= 7 ==> !r,
{
    assert(row & 7 == row % 8 && row & 3 == row % 4 && row & 1 == row % 2) by (bit_vector);
    if pass == 0 {
        row & 7 != 0
    } else if pass == 1 {
        row & 7 != 0 || width < 5
    } else if pass == 2 {
        row & 7 != 4
    } else if pass == 3 {
        row & 3 != 0 || width < 3
    } else if pass == 4 {
        row & 3 != 2
    } else if pass == 5 {
        row & 1 != 0 || width < 2
    } else if pass == 6 {
        row & 1 == 0
    } else {
        false
    }
}

/// The columns of `pass` in an image `width` pixels wide (`pass_width`).
pub open spec fn spec_pass_width(width: u32, pass: int) -> int {
    spec_count(width as int, spec_start_col()[pass], spec_col_inc()[pass])
}

/// The rows of `pass` in an image `height` pixels high (`pass_rows`).
pub open spec fn spec_pass_rows(height: u32, pass: int) -> int {
    spec_count(height as int, spec_start_row()[pass], spec_row_inc()[pass])
}

/// `png_write_start_row`'s first row width and row count: pass 0's columns
/// and rows for an interlaced image when libpng does not pick the
/// interlaced pixels (`handling`, `PNG_INTERLACE`, clear), else the
/// image's width and height.
///
/// Verified (verus/theorems/WR1.md).
pub fn write_start_dims(width: u32, height: u32, interlaced: bool, handling: bool) -> (r: (
    u32,
    u32,
))
    ensures
        interlaced && !handling ==> r.0 == spec_pass_width(width, 0) && r.1 == spec_pass_rows(
            height,
            0,
        ),
        !(interlaced && !handling) ==> r == (width, height),
{
    if interlaced && !handling {
        (pass_width(width, 0), pass_rows(height, 0))
    } else {
        (width, height)
    }
}

/// `png_write_finish_row`'s step to the next pass of an interlaced image,
/// from `pass` with its row width `usr_width` and row count `num_rows`:
/// the new pass, row width and row count. With `handling`
/// (`PNG_INTERLACE`) the next pass, the width and count kept; without it
/// the next pass with both columns and rows, or 7 when none is left.
///
/// Verified (verus/theorems/WR1.md): for a pass of 0 to 6 without
/// `handling`, the result is a later pass of at most 7, every pass skipped
/// is empty, a pass below 7 is not and comes with its width and rows, and
/// 7 comes with pass 6's (the last computed; the given ones when `pass`
/// is 6). A pass of 7 or more (rows written past the end) steps by one,
/// as with `handling`; `usize::MAX` stays.
pub fn write_next_pass(
    width: u32,
    height: u32,
    pass: usize,
    usr_width: u32,
    num_rows: u32,
    handling: bool,
) -> (r: (usize, u32, u32))
    ensures
        handling || pass >= 7 ==> r == (if pass < usize::MAX {
            (pass + 1) as usize
        } else {
            pass
        }, usr_width, num_rows),
        !handling && pass < 7 ==> {
            &&& pass < r.0 <= 7
            &&& forall|q: int|
                pass < q < r.0 ==> spec_pass_width(width, q) == 0 || spec_pass_rows(height, q) == 0
            &&& r.0 < 7 ==> r.1 == spec_pass_width(width, r.0 as int) && r.2 == spec_pass_rows(
                height,
                r.0 as int,
            ) && r.1 != 0 && r.2 != 0
            &&& r.0 == 7 && pass == 6 ==> r.1 == usr_width && r.2 == num_rows
            &&& r.0 == 7 && pass < 6 ==> r.1 == spec_pass_width(width, 6) && r.2
                == spec_pass_rows(height, 6)
        },
{
    if handling || pass >= 7 {
        let next = if pass < usize::MAX {
            pass + 1
        } else {
            pass
        };
        return (next, usr_width, num_rows);
    }
    let mut p = pass + 1;
    let mut uw = usr_width;
    let mut nr = num_rows;
    let mut done = false;
    while !done && p < 7
        invariant
            pass < 7,
            pass < p <= 7,
            done ==> p < 7 && uw == spec_pass_width(width, p as int) && nr == spec_pass_rows(
                height,
                p as int,
            ) && uw != 0 && nr != 0,
            forall|q: int|
                pass < q < p ==> spec_pass_width(width, q) == 0 || spec_pass_rows(height, q) == 0,
            !done && p == pass + 1 ==> uw == usr_width && nr == num_rows,
            !done && p > pass + 1 ==> uw == spec_pass_width(width, p - 1) && nr
                == spec_pass_rows(height, p - 1),
        decreases (7 - p) * 2 + if done {
            0int
        } else {
            1int
        },
    {
        uw = pass_width(width, p);
        nr = pass_rows(height, p);
        if uw != 0 && nr != 0 {
            done = true;
        } else {
            p += 1;
        }
    }
    (p, uw, nr)
}

/// Whether the progressive reader skips `pass` of an image `width` pixels
/// wide without looking at it: pass 1 under 5 pixels, pass 3 under 3, pass
/// 5 under 2 (`png_read_push_finish_row`).
pub open spec fn spec_push_skips(width: u32, pass: int) -> bool {
    (pass == 1 && width < 5) || (pass == 3 && width < 3) || (pass == 5 && width < 2)
}

/// `png_read_push_finish_row`'s step to the next pass of an interlaced
/// image, from `pass` with its row width `iwidth` and row count
/// `num_rows`: the new pass, row width and row count. With `handling`
/// (`PNG_INTERLACE`) the next pass, past pass 1, 3 or 5 when the image is
/// too narrow to have any of its columns, with its width and the row count
/// kept; without it the next pass with both columns and rows, or 7 when
/// none is left. A pass of 7 or more stays.
///
/// Verified (verus/theorems/PN1.md): with `handling`, the result is the
/// pass after `pass`, or the one after that when the narrow-image rule
/// skips it, which then has no columns; it comes with its width below 7
/// and the given width at 7. Without `handling`, the properties of
/// `write_next_pass`.
pub fn push_next_pass(
    width: u32,
    height: u32,
    pass: usize,
    iwidth: u32,
    num_rows: u32,
    handling: bool,
) -> (r: (usize, u32, u32))
    ensures
        pass >= 7 ==> r == (pass, iwidth, num_rows),
        handling && pass < 7 ==> {
            &&& r.0 == if spec_push_skips(width, pass + 1) {
                pass + 2
            } else {
                pass + 1
            }
            &&& r.0 <= 7
            &&& r.0 == pass + 2 ==> spec_pass_width(width, pass + 1) == 0
            &&& r.0 < 7 ==> r.1 == spec_pass_width(width, r.0 as int)
            &&& r.0 == 7 ==> r.1 == iwidth
            &&& r.2 == num_rows
        },
        !handling && pass < 7 ==> {
            &&& pass < r.0 <= 7
            &&& forall|q: int|
                pass < q < r.0 ==> spec_pass_width(width, q) == 0 || spec_pass_rows(height, q) == 0
            &&& r.0 < 7 ==> r.1 == spec_pass_width(width, r.0 as int) && r.2 == spec_pass_rows(
                height,
                r.0 as int,
            ) && r.1 != 0 && r.2 != 0
            &&& r.0 == 7 && pass == 6 ==> r.1 == iwidth && r.2 == num_rows
            &&& r.0 == 7 && pass < 6 ==> r.1 == spec_pass_width(width, 6) && r.2
                == spec_pass_rows(height, 6)
        },
{
    if pass >= 7 {
        return (pass, iwidth, num_rows);
    }
    if !handling {
        // The narrow-image skip only passes over passes with no columns,
        // which the walk passes over too.
        return write_next_pass(width, height, pass, iwidth, num_rows, false);
    }
    let mut next = pass + 1;
    if (next == 1 && width < 5) || (next == 3 && width < 3) || (next == 5 && width < 2) {
        proof {
            lemma_count(width as int, spec_start_col()[next as int], spec_col_inc()[next as int]);
        }
        next += 1;
    }
    if next >= 7 {
        (next, iwidth, num_rows)
    } else {
        (next, pass_width(width, next), num_rows)
    }
}

/// `png_process_IDAT_data`'s test for the end of the image (pngpread.c,
/// libpng 1.6.59): every row of the pass is read, or the pass walk is past
/// pass 6.
pub open spec fn spec_push_past_image(row_number: u32, num_rows: u32, pass: usize) -> bool {
    row_number >= num_rows || pass > 6
}

/// Whether the progressive reader at row `row_number` of the `num_rows`
/// of pass `pass` has read the whole image, so that zlib's output is extra
/// data. Verified (verus/theorems/PI1.md): upstream's
/// `png_ptr->row_number >= png_ptr->num_rows || png_ptr->pass > 6`.
pub fn push_past_image(row_number: u32, num_rows: u32, pass: usize) -> (r: bool)
    ensures
        r == (row_number >= num_rows || pass > 6),
        r == spec_push_past_image(row_number, num_rows, pass),
{
    row_number >= num_rows || pass > 6
}

/// PI1 with PN1: the pass walk from pass 6 or later is past pass 6, so
/// once the last pass ends the test holds for every row number and row
/// count, and from a pass past 6 the walk stays where it is.
pub proof fn lemma_push_past_image_stays(
    width: u32,
    height: u32,
    pass: usize,
    iwidth: u32,
    num_rows: u32,
    handling: bool,
    r: (usize, u32, u32),
    row_number: u32,
)
    requires
        pass >= 6,
        call_ensures(push_next_pass, (width, height, pass, iwidth, num_rows, handling), r),
    ensures
        r.0 > 6,
        pass > 6 ==> r == (pass, iwidth, num_rows),
        spec_push_past_image(row_number, r.2, r.0),
{
}

/// One run of `png_push_process_row`: up to `count` rows handed to the row
/// callback while the reader is still in pass `pass`, with the row's data
/// when `real`, else NULL (a row the expansion generates).
pub type PushRun = (usize, u32, bool);

/// `png_push_process_row`'s plan for the row zlib completed in `pass` of an
/// image `height` rows high, when `expand` (an interlaced image read with
/// `PNG_INTERLACE`) or not: whether the row is spread to full width first,
/// and the runs that follow, in order (upstream's `switch`). A run with a
/// count of 0 does nothing. Without `expand` the row goes to the callback
/// as it is, once.
///
/// Verified (verus/theorems/PR1.md): the result is exactly upstream's
/// spread gate (passes 0 to 5) and, per pass, its loops' passes, counts and
/// rows, with the 4 row height limit of pass 0's later runs.
pub fn push_row_runs(expand: bool, pass: usize, height: u32) -> (r: (bool, [PushRun; 4]))
    ensures
        r.0 == (expand && pass < 6),
        !expand ==> r.1@ == seq![(pass, 1u32, true), (pass, 0u32, false), (pass, 0u32, false), (pass, 0u32, false)],
        expand && pass == 0 ==> r.1@ == seq![
            (0usize, 8u32, true),
            (2usize, 4u32, false),
            (4usize, if height <= 4 { 2u32 } else { 0u32 }, false),
            (6usize, if height <= 4 { 1u32 } else { 0u32 }, false),
        ],
        expand && pass == 1 ==> r.1@ == seq![(1usize, 8u32, true), (2usize, 4u32, false), (2usize, 0u32, false), (2usize, 0u32, false)],
        expand && pass == 2 ==> r.1@ == seq![(2usize, 4u32, true), (2usize, 4u32, false), (4usize, 2u32, false), (4usize, 0u32, false)],
        expand && pass == 3 ==> r.1@ == seq![(3usize, 4u32, true), (4usize, 2u32, false), (4usize, 0u32, false), (4usize, 0u32, false)],
        expand && pass == 4 ==> r.1@ == seq![(4usize, 2u32, true), (4usize, 2u32, false), (6usize, 1u32, false), (6usize, 0u32, false)],
        expand && pass == 5 ==> r.1@ == seq![(5usize, 2u32, true), (6usize, 1u32, false), (6usize, 0u32, false), (6usize, 0u32, false)],
        expand && pass >= 6 ==> r.1@ == seq![(pass, 1u32, true), (6usize, 1u32, false), (6usize, 0u32, false), (6usize, 0u32, false)],
{
    let spread = expand && pass < 6;
    if !expand {
        return (spread, [(pass, 1, true), (pass, 0, false), (pass, 0, false), (pass, 0, false)]);
    }
    let runs = match pass {
        0 => {
            let late = if height <= 4 {
                1
            } else {
                0
            };
            [(0, 8, true), (2, 4, false), (4, 2 * late, false), (6, late, false)]
        },
        1 => [(1, 8, true), (2, 4, false), (2, 0, false), (2, 0, false)],
        2 => [(2, 4, true), (2, 4, false), (4, 2, false), (4, 0, false)],
        3 => [(3, 4, true), (4, 2, false), (4, 0, false), (4, 0, false)],
        4 => [(4, 2, true), (4, 2, false), (6, 1, false), (6, 0, false)],
        5 => [(5, 2, true), (6, 1, false), (6, 0, false), (6, 0, false)],
        _ => [(pass, 1, true), (6, 1, false), (6, 0, false), (6, 0, false)],
    };
    (spread, runs)
}

} // verus!

impl CombineError {
    /// The error upstream raises for it.
    pub fn message(self) -> &'static std::ffi::CStr {
        match self {
            CombineError::Logic => c"internal row logic error",
            CombineError::Size => c"internal row size calculation error",
            CombineError::Width => c"internal row width error",
            CombineError::Depth => c"invalid user transform pixel depth",
        }
    }
}

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// `png_write_start_row` and `png_write_finish_row`'s pass walk, as
    /// upstream writes it.
    #[test]
    fn write_pass_walk_is_pngwutil() {
        let col =
            |w: u32, p: usize| (w + PASS_COL_INC[p] - 1 - PASS_START_COL[p]) / PASS_COL_INC[p];
        let row =
            |h: u32, p: usize| (h + PASS_ROW_INC[p] - 1 - PASS_START_ROW[p]) / PASS_ROW_INC[p];
        for w in [1u32, 2, 3, 4, 5, 8, 9, 33, 1000] {
            for h in [1u32, 2, 3, 4, 5, 8, 9, 33, 1000] {
                assert_eq!(write_start_dims(w, h, true, false), (col(w, 0), row(h, 0)));
                assert_eq!(write_start_dims(w, h, true, true), (w, h));
                assert_eq!(write_start_dims(w, h, false, false), (w, h));
                for pass in 0..9usize {
                    assert_eq!(write_next_pass(w, h, pass, 7, 9, true), (pass + 1, 7, 9));
                    let (mut p, mut uw, mut nr) = (pass, 7u32, 9u32);
                    loop {
                        p += 1;
                        if p >= 7 {
                            break;
                        }
                        uw = col(w, p);
                        nr = row(h, p);
                        if uw != 0 && nr != 0 {
                            break;
                        }
                    }
                    assert_eq!(
                        write_next_pass(w, h, pass, 7, 9, false),
                        (p, uw, nr),
                        "{w}x{h} pass {pass}"
                    );
                }
            }
        }
        assert_eq!(
            write_next_pass(1, 1, usize::MAX, 1, 1, true),
            (usize::MAX, 1, 1)
        );
        // A 1 x 1 image has only pass 0's pixel: pass 0 goes straight to 7.
        assert_eq!(write_next_pass(1, 1, 0, 1, 1, false), (7, 1, 0));
    }

    /// `png_process_IDAT_data`'s end-of-image test, as the fence wrote it
    /// before PI1, and the walk from the last pass on keeps it true.
    #[test]
    fn push_past_image_is_pngpread() {
        const ROWS: [u32; 7] = [0, 1, 2, 7, 8, 0xffff_fffe, u32::MAX];
        for row_number in ROWS {
            for num_rows in ROWS {
                for pass in [0usize, 1, 5, 6, 7, 8, 255, usize::MAX] {
                    // The fence's earlier closure, over the same fields.
                    let earlier = !(row_number < num_rows && pass < 7);
                    assert_eq!(
                        push_past_image(row_number, num_rows, pass),
                        earlier,
                        "row {row_number} of {num_rows} pass {pass}"
                    );
                }
            }
        }
        for w in [1u32, 2, 3, 4, 5, 8, 33] {
            for h in [1u32, 2, 8, 33] {
                for pass in [6usize, 7, 8, usize::MAX] {
                    for handling in [false, true] {
                        let (next, _, rows) = push_next_pass(w, h, pass, 3, 9, handling);
                        for row_number in ROWS {
                            assert!(push_past_image(row_number, rows, next));
                        }
                    }
                }
            }
        }
        // Past the image no row is asked for, and errors only warn.
        use crate::zlib::{PushIdat, push_idat_outcome};
        for ret in [0, 1, 2, -2, -3, -4, -5] {
            for have in [0usize, 1, 9, usize::MAX] {
                for need in [0usize, 1, 9, usize::MAX] {
                    let o = push_idat_outcome(ret, true, have, need);
                    assert!(matches!(
                        o,
                        PushIdat::Truncated | PushIdat::Extra | PushIdat::More
                    ));
                }
            }
        }
    }

    /// `png_read_push_finish_row`'s pass walk, as the fence wrote it before
    /// PN1 (upstream's `do ... while` loop).
    #[test]
    fn push_pass_walk_is_pngpread() {
        let walk = |w: u32, h: u32, pass: usize, handling: bool| {
            let (mut p, mut iw, mut nr) = (pass, 7u32, 9u32);
            loop {
                p += 1;
                if (p == 1 && w < 5) || (p == 3 && w < 3) || (p == 5 && w < 2) {
                    p += 1;
                }
                if p > 7 {
                    p -= 1;
                }
                if p >= 7 {
                    break;
                }
                iw = pass_width(w, p);
                if handling {
                    break;
                }
                nr = pass_rows(h, p);
                if iw != 0 && nr != 0 {
                    break;
                }
            }
            (p, iw, nr)
        };
        for w in [1u32, 2, 3, 4, 5, 6, 8, 9, 33, 1000] {
            for h in [1u32, 2, 3, 4, 5, 8, 9, 33, 1000] {
                for pass in 0..10usize {
                    for handling in [false, true] {
                        assert_eq!(
                            push_next_pass(w, h, pass, 7, 9, handling),
                            walk(w, h, pass, handling),
                            "{w}x{h} pass {pass} handling {handling}"
                        );
                    }
                }
            }
        }
        assert_eq!(
            push_next_pass(1, 1, usize::MAX, 1, 1, true),
            (usize::MAX, 1, 1)
        );
        // A 4 pixel wide image skips pass 1 with handling.
        assert_eq!(push_next_pass(4, 9, 0, 1, 2, true), (2, 1, 2));
    }

    /// The progressive reader's row state as the fence keeps it: pass, row
    /// number and row count, with each `png_push_have_row` recorded.
    #[derive(Clone)]
    struct PushRows {
        width: u32,
        height: u32,
        interlaced: bool,
        handling: bool,
        pass: usize,
        row: u32,
        num_rows: u32,
        seen: Vec<(usize, u32, bool)>,
    }

    impl PushRows {
        fn have_and_finish(&mut self, data: bool) {
            self.seen.push((self.pass, self.row, data));
            self.row += 1;
            if self.row < self.num_rows || !self.interlaced {
                return;
            }
            self.row = 0;
            (self.pass, _, self.num_rows) = push_next_pass(
                self.width,
                self.height,
                self.pass,
                7,
                self.num_rows,
                self.handling,
            );
        }

        /// `png_push_process_row`'s `switch`, as upstream writes it.
        fn upstream(&mut self) {
            let pass = self.pass;
            let height = self.height;
            let run = |s: &mut Self, p: usize, n: u32, data: bool| {
                for _ in 0..n {
                    if s.pass != p {
                        break;
                    }
                    s.have_and_finish(data);
                }
            };
            if !(self.interlaced && self.handling) {
                self.have_and_finish(true);
                return;
            }
            match pass {
                0 => {
                    run(self, 0, 8, true);
                    if self.pass == 2 {
                        run(self, 2, 4, false);
                    }
                    if self.pass == 4 && height <= 4 {
                        run(self, 4, 2, false);
                    }
                    if self.pass == 6 && height <= 4 {
                        self.have_and_finish(false);
                    }
                }
                1 => {
                    run(self, 1, 8, true);
                    if self.pass == 2 {
                        run(self, 2, 4, false);
                    }
                }
                2 => {
                    run(self, 2, 4, true);
                    run(self, 2, 4, false);
                    if self.pass == 4 {
                        run(self, 4, 2, false);
                    }
                }
                3 => {
                    run(self, 3, 4, true);
                    if self.pass == 4 {
                        run(self, 4, 2, false);
                    }
                }
                4 => {
                    run(self, 4, 2, true);
                    run(self, 4, 2, false);
                    if self.pass == 6 {
                        self.have_and_finish(false);
                    }
                }
                5 => {
                    run(self, 5, 2, true);
                    if self.pass == 6 {
                        self.have_and_finish(false);
                    }
                }
                _ => {
                    self.have_and_finish(true);
                    if self.pass == 6 {
                        self.have_and_finish(false);
                    }
                }
            }
        }

        /// The fence's walk of `push_row_runs`.
        fn planned(&mut self) -> bool {
            let (spread, runs) =
                push_row_runs(self.interlaced && self.handling, self.pass, self.height);
            for (p, n, data) in runs {
                for _ in 0..n {
                    if self.pass != p {
                        break;
                    }
                    self.have_and_finish(data);
                }
            }
            spread
        }
    }

    /// The plan does what upstream's `switch` does, row by row, over whole
    /// images read progressively (and from every pass of a few states).
    #[test]
    fn push_row_runs_are_pngpreads_switch() {
        let sizes = [1u32, 2, 3, 4, 5, 6, 7, 8, 9, 12, 16, 17, 33];
        for width in sizes {
            for height in sizes {
                for (interlaced, handling) in
                    [(true, true), (true, false), (false, true), (false, false)]
                {
                    let mut a = PushRows {
                        width,
                        height,
                        interlaced,
                        handling,
                        pass: 0,
                        row: 0,
                        num_rows: if interlaced && !handling {
                            pass_rows(height, 0)
                        } else {
                            height
                        },
                        seen: Vec::new(),
                    };
                    let mut b = a.clone();
                    let mut steps = 0;
                    while a.pass < 7 && (interlaced || a.row < a.num_rows) {
                        let pass = a.pass;
                        a.upstream();
                        let spread = b.planned();
                        assert_eq!(spread, interlaced && handling && pass < 6);
                        assert_eq!(a.seen, b.seen, "{width}x{height} {interlaced} {handling}");
                        assert_eq!((a.pass, a.row, a.num_rows), (b.pass, b.row, b.num_rows));
                        steps += 1;
                        assert!(steps < 10_000);
                    }
                }
            }
        }
        // From every pass, including past 6, with rows left in each.
        for pass in 0..9usize {
            for height in [1u32, 4, 5, 9] {
                for row in [0u32, 1, 3] {
                    let mut a = PushRows {
                        width: 9,
                        height,
                        interlaced: true,
                        handling: true,
                        pass,
                        row,
                        num_rows: 9,
                        seen: Vec::new(),
                    };
                    let mut b = a.clone();
                    a.upstream();
                    b.planned();
                    assert_eq!(a.seen, b.seen, "pass {pass} height {height} row {row}");
                    assert_eq!((a.pass, a.row), (b.pass, b.row));
                }
            }
        }
    }

    /// `png_write_row`'s switch, as upstream writes it.
    #[test]
    fn skip_row_is_png_write_rows_switch() {
        let upstream = |pass: usize, row: u32, width: u32| match pass {
            0 => row & 7 != 0,
            1 => row & 7 != 0 || width < 5,
            2 => row & 7 != 4,
            3 => row & 3 != 0 || width < 3,
            4 => row & 3 != 2,
            5 => row & 1 != 0 || width < 2,
            6 => row & 1 == 0,
            _ => false,
        };
        for pass in 0..9 {
            for row in (0..40).chain(u32::MAX - 8..=u32::MAX) {
                for width in [0, 1, 2, 3, 4, 5, 6, u32::MAX] {
                    assert_eq!(
                        skip_row(pass, row, width),
                        upstream(pass, row, width),
                        "{pass} {row} {width}"
                    );
                }
            }
        }
    }

    /// The pass each pixel of an 8 by 8 block belongs to, from the Adam7
    /// pattern in the PNG specification.
    const PATTERN: [[usize; 8]; 8] = [
        [0, 5, 3, 5, 1, 5, 3, 5],
        [6, 6, 6, 6, 6, 6, 6, 6],
        [4, 5, 4, 5, 4, 5, 4, 5],
        [6, 6, 6, 6, 6, 6, 6, 6],
        [2, 5, 3, 5, 2, 5, 3, 5],
        [6, 6, 6, 6, 6, 6, 6, 6],
        [4, 5, 4, 5, 4, 5, 4, 5],
        [6, 6, 6, 6, 6, 6, 6, 6],
    ];

    #[test]
    fn the_tables_agree_with_the_pattern() {
        for pass in 0..7 {
            for y in 0..8u32 {
                for x in 0..8u32 {
                    let in_pass = y >= PASS_START_ROW[pass]
                        && (y - PASS_START_ROW[pass]).is_multiple_of(PASS_ROW_INC[pass])
                        && x >= PASS_START_COL[pass]
                        && (x - PASS_START_COL[pass]).is_multiple_of(PASS_COL_INC[pass]);
                    assert_eq!(in_pass, PATTERN[y as usize][x as usize] == pass);
                }
            }
        }
    }

    #[test]
    fn pass_sizes_count_the_pixels_of_the_pattern() {
        for w in 1..=40u32 {
            for h in 1..=40u32 {
                for pass in 0..7 {
                    let mut n = 0;
                    for y in 0..h {
                        for x in 0..w {
                            if PATTERN[(y % 8) as usize][(x % 8) as usize] == pass {
                                n += 1;
                            }
                        }
                    }
                    assert_eq!(
                        pass_width(w, pass) * pass_rows(h, pass),
                        n,
                        "{w}x{h} pass {pass}"
                    );
                }
            }
        }
    }

    #[test]
    fn pass_sizes_count_columns_and_rows_one_by_one() {
        for n in 0..=70u32 {
            for pass in 0..7 {
                let cols = (0..n)
                    .filter(|c| c % PASS_COL_INC[pass] == PASS_START_COL[pass])
                    .count();
                let rows = (0..n)
                    .filter(|r| r % PASS_ROW_INC[pass] == PASS_START_ROW[pass])
                    .count();
                assert_eq!(pass_width(n, pass) as usize, cols, "{n} pass {pass}");
                assert_eq!(pass_rows(n, pass) as usize, rows, "{n} pass {pass}");
            }
        }
    }

    #[test]
    fn pass_sizes_do_not_overflow_near_u32_max() {
        // The old `width + inc - 1` wrapped within 7 of u32::MAX.
        let m = u32::MAX;
        assert_eq!(pass_width(m, 0), m / 8 + 1);
        assert_eq!(pass_width(m, 1), (m - 4) / 8 + 1);
        assert_eq!(pass_width(m, 6), m);
        assert_eq!(pass_rows(m, 2), (m - 4) / 8 + 1);
        assert_eq!(pass_rows(m, 6), (m - 2) / 2 + 1);
    }

    #[test]
    fn rowbytes_does_not_overflow() {
        assert_eq!(
            rowbytes(u32::MAX, u32::MAX),
            usize::try_from(u64::from(u32::MAX) * u64::from(u32::MAX / 8)).unwrap_or(usize::MAX)
        );
        assert_eq!(
            rowbytes(4, u32::MAX),
            usize::try_from((u64::from(u32::MAX) * 4).div_ceil(8)).unwrap_or(usize::MAX)
        );
    }

    #[test]
    fn a_narrow_image_has_empty_passes() {
        assert_eq!(pass_width(1, 1), 0);
        assert_eq!(pass_width(4, 1), 0);
        assert_eq!(pass_width(5, 1), 1);
        assert_eq!(pass_rows(1, 2), 0);
        assert_eq!(pass_rows(5, 2), 1);
    }

    #[test]
    fn rowbytes_rounds_up_below_a_byte() {
        assert_eq!(rowbytes(1, 1), 1);
        assert_eq!(rowbytes(1, 8), 1);
        assert_eq!(rowbytes(1, 9), 2);
        assert_eq!(rowbytes(2, 5), 2);
        assert_eq!(rowbytes(4, 3), 2);
        assert_eq!(rowbytes(24, 5), 15);
        assert_eq!(rowbytes(64, 3), 24);
    }

    /// Pixel `i` of a packed row, in PNG order or packswapped.
    fn get(row: &[u8], i: usize, depth: usize, swap: bool) -> u8 {
        let per = 8 / depth;
        let k = i % per;
        let shift = if swap {
            k * depth
        } else {
            (per - 1 - k) * depth
        };
        (row[i / per] >> shift) & ((1u8 << depth) - 1)
    }

    fn set(row: &mut [u8], i: usize, depth: usize, swap: bool, v: u8) {
        let per = 8 / depth;
        let k = i % per;
        let shift = if swap {
            k * depth
        } else {
            (per - 1 - k) * depth
        };
        let m = ((1u8 << depth) - 1) << shift;
        row[i / per] = (row[i / per] & !m) | (v << shift);
    }

    /// Over rows full of other bytes: every pixel of the spread row is its
    /// source pixel, and every bit past the spread row is as it was (#633).
    #[test]
    fn spreading_keeps_every_bit_past_the_row() {
        let mut seed = 0x6d2b_79f5_u32;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed.to_le_bytes()[0]
        };
        for depth in [1usize, 2, 4, 8, 16, 24, 64] {
            for (pass, &inc) in PASS_COL_INC.iter().enumerate().take(6) {
                for width in 1..=70u32 {
                    for swap in [false, true] {
                        let depth32 = u32::try_from(depth).unwrap();
                        let fw = width * inc;
                        let need = rowbytes(depth32, fw);
                        let before: Vec<u8> = (0..need + 3).map(|_| next()).collect();
                        let mut row = before.clone();
                        assert_eq!(
                            spread_pass_row(&mut row, width, depth32, pass, swap),
                            Some(fw)
                        );
                        let at = format!("depth {depth} pass {pass} width {width} swap {swap}");
                        if depth < 8 {
                            for x in 0..fw as usize {
                                let src = get(&before, x / inc as usize, depth, swap);
                                assert_eq!(get(&row, x, depth, swap), src, "{at} x {x}");
                            }
                            let per = 8 / depth;
                            for x in fw as usize..need * per {
                                assert_eq!(
                                    get(&row, x, depth, swap),
                                    get(&before, x, depth, swap),
                                    "{at} x {x}"
                                );
                            }
                        } else {
                            let nb = depth / 8;
                            for x in 0..fw as usize {
                                let i = x / inc as usize;
                                assert_eq!(
                                    &row[x * nb..(x + 1) * nb],
                                    &before[i * nb..(i + 1) * nb],
                                    "{at} x {x}"
                                );
                            }
                        }
                        assert_eq!(&row[need..], &before[need..], "{at}");
                    }
                }
            }
        }
    }

    #[test]
    fn spreading_repeats_each_pixel_for_every_depth() {
        for depth in [1usize, 2, 4, 8, 16, 24, 32, 48, 64] {
            for (pass, &inc) in PASS_COL_INC.iter().enumerate().take(6) {
                for width in 1..=13u32 {
                    for swap in [false, true] {
                        if swap && depth >= 8 {
                            continue;
                        }
                        let fw = width * inc;
                        let depth32 = u32::try_from(depth).unwrap();
                        let need = rowbytes(depth32, fw);
                        let mut row = vec![0u8; need + 4];
                        // Distinct pixel values, in pixel order.
                        let mut px: Vec<Vec<u8>> = Vec::new();
                        for i in 0..width as usize {
                            if depth < 8 {
                                let v = u8::try_from((i * 5 + 1) % (1 << depth)).unwrap();
                                set(&mut row, i, depth, swap, v);
                                px.push(vec![v]);
                            } else {
                                let nb = depth / 8;
                                let v: Vec<u8> = (0..nb)
                                    .map(|b| u8::try_from((i * 31 + b * 7 + 3) % 251).unwrap())
                                    .collect();
                                row[i * nb..(i + 1) * nb].copy_from_slice(&v);
                                px.push(v);
                            }
                        }
                        let got = spread_pass_row(&mut row, width, depth32, pass, swap);
                        assert_eq!(got, Some(fw));
                        for x in 0..fw as usize {
                            let i = x / inc as usize;
                            if depth < 8 {
                                assert_eq!(
                                    get(&row, x, depth, swap),
                                    px[i][0],
                                    "depth {depth} pass {pass} width {width} swap {swap} x {x}"
                                );
                            } else {
                                let nb = depth / 8;
                                assert_eq!(&row[x * nb..(x + 1) * nb], &px[i][..], "x {x}");
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn spreading_refuses_what_it_cannot_do_and_leaves_the_row() {
        let before: Vec<u8> = (0..64u8).collect();
        // A pass past 6, a pixel of 9 bytes, a new width past `u32::MAX`, a
        // row one byte short.
        for (width, depth, pass, len) in [
            (2u32, 8u32, 7usize, 64usize),
            (2, 72, 1, 64),
            (u32::MAX / 2, 8, 1, 64),
            (2, 8, 1, 15),
            (3, 4, 3, 5),
        ] {
            let mut row = before[..len].to_vec();
            assert_eq!(spread_pass_row(&mut row, width, depth, pass, false), None);
            assert_eq!(row, before[..len], "{width} {depth} {pass} {len}");
        }
        // A depth under 8 bits other than 1, 2 and 4 moves nothing.
        let mut row = before.clone();
        assert_eq!(spread_pass_row(&mut row, 4, 3, 1, false), Some(32));
        assert_eq!(row, before);
        // A width of 0 is spread to 0.
        assert_eq!(spread_pass_row(&mut row, 0, 8, 0, false), Some(0));
    }

    fn params(depth: u32, width: u32, pass: usize) -> Combine {
        Combine {
            pixel_depth: depth,
            width,
            pass,
            display: false,
            interlace_handling: true,
            packswap: false,
            info_rowbytes: 0,
        }
    }

    /// Whether column `x` is one a pass's row holds.
    fn in_pass_col(x: u32, pass: usize) -> bool {
        x >= PASS_START_COL[pass] && (x - PASS_START_COL[pass]).is_multiple_of(PASS_COL_INC[pass])
    }

    #[test]
    fn sparkle_copies_only_the_pass_columns() {
        for depth in [1u32, 2, 4, 8, 16, 24, 32, 64] {
            for pass in 0..6 {
                for width in 1..=21u32 {
                    for swap in [false, true] {
                        if swap && depth >= 8 {
                            continue;
                        }
                        let n = rowbytes(depth, width);
                        let src: Vec<u8> = (0..n)
                            .map(|i| u8::try_from(i * 3 % 250 + 1).unwrap())
                            .collect();
                        let mut dst = vec![0xa5u8; n];
                        let mut c = params(depth, width, pass);
                        c.packswap = swap;
                        combine_row(&mut dst, &src, &c).unwrap();
                        for x in 0..width {
                            if depth < 8 {
                                let d = depth as usize;
                                let want = if in_pass_col(x, pass) {
                                    get(&src, x as usize, d, swap)
                                } else {
                                    get(&[0xa5], (x as usize) % (8 / d), d, swap)
                                };
                                assert_eq!(
                                    get(&dst, x as usize, d, swap),
                                    want,
                                    "d{depth} p{pass} w{width} x{x}"
                                );
                            } else {
                                let nb = (depth / 8) as usize;
                                let r = x as usize * nb..(x as usize + 1) * nb;
                                if in_pass_col(x, pass) {
                                    assert_eq!(
                                        &dst[r.clone()],
                                        &src[r],
                                        "d{depth} p{pass} w{width} x{x}"
                                    );
                                } else {
                                    assert!(
                                        dst[r].iter().all(|&b| b == 0xa5),
                                        "d{depth} p{pass} w{width} x{x}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn display_fills_the_block_at_every_depth() {
        for depth in [1u32, 2, 4, 8, 16, 24, 48] {
            for pass in 0..6usize {
                for width in 1..=21u32 {
                    for swap in [false, true] {
                        if swap && depth >= 8 {
                            continue;
                        }
                        let n = rowbytes(depth, width);
                        let src: Vec<u8> = (0..n)
                            .map(|i| u8::try_from(i * 5 % 250 + 1).unwrap())
                            .collect();
                        let mut dst = vec![0u8; n];
                        let mut c = params(depth, width, pass);
                        c.display = true;
                        c.packswap = swap;
                        combine_row(&mut dst, &src, &c).unwrap();
                        let block = if pass % 2 == 1 {
                            1u32 << ((6 - pass) >> 1)
                        } else {
                            8
                        };
                        for x in 0..width {
                            // Even passes copy the whole row; odd ones the
                            // block that starts at each pass column.
                            let copied = pass % 2 == 0
                                || (x >= PASS_START_COL[pass]
                                    && (x - PASS_START_COL[pass]) % PASS_COL_INC[pass] < block);
                            let (got, want) = if depth < 8 {
                                let d = depth as usize;
                                let x = x as usize;
                                let zero = if copied { get(&src, x, d, swap) } else { 0 };
                                (get(&dst, x, d, swap), zero)
                            } else {
                                let nb = (depth / 8) as usize;
                                let r = x as usize * nb..(x as usize + 1) * nb;
                                let same = dst[r.clone()] == src[r.clone()];
                                (u8::from(same), u8::from(copied))
                            };
                            assert_eq!(got, want, "d{depth} p{pass} w{width} x{x} swap {swap}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn the_whole_row_is_copied_when_not_interlaced() {
        let src = [1, 2, 3, 4, 5, 6, 7, 8, 9];
        let mut dst = [0u8; 9];
        let mut c = params(24, 3, 0);
        c.interlace_handling = false;
        combine_row(&mut dst, &src, &c).unwrap();
        assert_eq!(dst, src);
    }

    #[test]
    fn the_last_pass_copies_the_whole_row() {
        let src = [1, 2, 3, 4];
        let mut dst = [0u8; 4];
        combine_row(&mut dst, &src, &params(8, 4, 6)).unwrap();
        assert_eq!(dst, src);
    }

    #[test]
    fn a_partial_last_byte_keeps_the_rest_of_the_destination() {
        // Three 2-bit pixels use 6 bits of the byte.
        let src = [0b1110_0100];
        let mut dst = [0b0000_0011];
        let mut c = params(2, 3, 6);
        c.interlace_handling = false;
        combine_row(&mut dst, &src, &c).unwrap();
        assert_eq!(dst, [0b1110_0111]);
        // Packswapped, the unused bits are the high ones.
        let mut dst = [0b1100_0000];
        c.packswap = true;
        combine_row(&mut dst, &[0b0001_1011], &c).unwrap();
        assert_eq!(dst, [0b1101_1011]);
    }

    #[test]
    fn display_fills_a_block_around_each_pass_pixel() {
        // Pass 3 (start column 2, step 4): a block is 2 pixels wide.
        let src: Vec<u8> = (1..=10).collect();
        let mut dst = vec![0u8; 10];
        let mut c = params(8, 10, 3);
        c.display = true;
        combine_row(&mut dst, &src, &c).unwrap();
        assert_eq!(dst, [0, 0, 3, 4, 0, 0, 7, 8, 0, 0]);
        // Pass 4 is even: display copies the whole row.
        let mut dst = vec![0u8; 10];
        c.pass = 4;
        combine_row(&mut dst, &src, &c).unwrap();
        assert_eq!(dst, src);
        // The block is cut off at the end of the row.
        let mut dst = vec![0u8; 7];
        let mut c = params(8, 7, 1);
        c.display = true;
        combine_row(&mut dst, &src[..7], &c).unwrap();
        assert_eq!(dst, [0, 0, 0, 0, 5, 6, 7]);
    }

    #[test]
    fn narrow_rows_with_no_pass_pixels_are_left_alone() {
        let mut dst = [7u8; 2];
        combine_row(&mut dst, &[1, 2], &params(8, 2, 1)).unwrap();
        assert_eq!(dst, [7, 7]);
    }

    #[test]
    fn inconsistent_arguments_are_refused() {
        let mut dst = [0u8; 4];
        let src = [0u8; 4];
        assert_eq!(
            combine_row(&mut dst, &src, &params(0, 4, 0)),
            Err(CombineError::Logic)
        );
        assert_eq!(
            combine_row(&mut dst, &src, &params(8, 0, 0)),
            Err(CombineError::Width)
        );
        let mut c = params(8, 4, 0);
        c.info_rowbytes = 3;
        assert_eq!(combine_row(&mut dst, &src, &c), Err(CombineError::Size));
        let mut dst12 = [0u8; 12];
        assert_eq!(
            combine_row(&mut dst12, &[0u8; 12], &params(12, 8, 1)),
            Err(CombineError::Depth)
        );
    }

    #[test]
    fn refusals_carry_upstream_messages() {
        for (e, want) in [
            (CombineError::Logic, c"internal row logic error"),
            (CombineError::Size, c"internal row size calculation error"),
            (CombineError::Width, c"internal row width error"),
            (CombineError::Depth, c"invalid user transform pixel depth"),
        ] {
            assert_eq!(e.message(), want);
        }
    }

    /// A row shorter than `rowbytes` is refused, for every depth, pass and
    /// mode, and neither row is touched.
    #[test]
    fn short_rows_are_refused_and_left_alone() {
        for depth in [1u32, 2, 4, 8, 16, 24, 32, 48, 64] {
            for width in [1u32, 7, 9, 33] {
                for pass in 0..7usize {
                    for display in [false, true] {
                        for handling in [false, true] {
                            let n = rowbytes(depth, width);
                            let mut c = params(depth, width, pass);
                            c.display = display;
                            c.interlace_handling = handling;
                            let mut short = vec![0x5au8; n - 1];
                            assert_eq!(
                                combine_row(&mut short, &vec![0xa5u8; n], &c),
                                Err(CombineError::Size)
                            );
                            assert_eq!(short, vec![0x5au8; n - 1]);
                            let mut dst = vec![0x5au8; n];
                            assert_eq!(
                                combine_row(&mut dst, &vec![0xa5u8; n - 1], &c),
                                Err(CombineError::Size)
                            );
                            assert_eq!(dst, vec![0x5au8; n]);
                        }
                    }
                }
            }
        }
    }

    /// A read user transform can report any `bit_depth * channels`. Below 8
    /// bits only 1, 2 and 4 pack whole pixels into a byte; the others are
    /// refused when spreading, for every pass, width and mode, instead of
    /// shifting a mask by 32 bits or more or walking past the row.
    #[test]
    fn odd_depths_below_8_bits_are_refused_when_spreading() {
        for depth in [5u32, 3, 6, 7] {
            for width in [16u32, 1, 2, 7, 8, 9, 33] {
                for pass in [5usize, 0, 1, 2, 3, 4] {
                    for display in [false, true] {
                        for packswap in [false, true] {
                            let n = rowbytes(depth, width);
                            let mut dst = vec![0x5au8; n];
                            let src = vec![0xa5u8; n];
                            let mut c = params(depth, width, pass);
                            c.display = display;
                            c.packswap = packswap;
                            let spread = !display || pass & 1 != 0;
                            let got = combine_row(&mut dst, &src, &c);
                            if spread && width > PASS_START_COL[pass] {
                                assert_eq!(
                                    got,
                                    Err(CombineError::Depth),
                                    "depth {depth} width {width} pass {pass} display {display}"
                                );
                                assert_eq!(dst, vec![0x5au8; n]);
                            } else {
                                assert_eq!(got, Ok(()));
                            }
                        }
                    }
                }
            }
        }
    }
    /// The pieces of a plan applied as the C API applies them (`csrc/safe_execute.c`, `pngrs_combine`).
    fn apply(dst: &mut [u8], src: &[u8], plan: &Plan) {
        let count = plan.count();
        for k in 0..count {
            let p = plan.piece(k).unwrap();
            let r = p.at..p.at + p.len;
            if p.mask == COPY {
                dst[r.clone()].copy_from_slice(&src[r]);
            } else {
                for i in r {
                    let m = p.mask.to_le_bytes()[i % 4];
                    dst[i] = (dst[i] & !m) | (src[i] & m);
                }
            }
        }
        assert_eq!(plan.piece(count), None);
    }

    #[test]
    fn the_plan_does_what_combine_row_does() {
        let mut seed = 0x9e37_79b9_u32;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            u8::try_from(seed & 0xff).unwrap()
        };
        let mut compared = 0;
        for depth in [1u32, 2, 3, 4, 5, 6, 7, 8, 16, 24, 32, 48, 64] {
            for pass in 0..7 {
                for width in 1..=33u32 {
                    for flags in 0..8u32 {
                        let mut c = params(depth, width, pass);
                        c.display = flags & 1 != 0;
                        c.interlace_handling = flags & 2 != 0;
                        c.packswap = flags & 4 != 0;
                        let n = rowbytes(depth, width);
                        let src: Vec<u8> = (0..n).map(|_| next()).collect();
                        let before: Vec<u8> = (0..n).map(|_| next()).collect();
                        for short in [false, true] {
                            let src = if short { &src[..n - 1] } else { &src[..] };
                            let mut want = before.clone();
                            let row = combine_row(&mut want, src, &c);
                            let plan = combine_plan(&c, src.len());
                            let mut got = before.clone();
                            match (row, plan) {
                                (Ok(()), Ok(plan)) => {
                                    apply(&mut got, src, &plan);
                                    compared += 1;
                                }
                                (Err(a), Err(b)) => assert_eq!(a, b, "{c:?} short {short}"),
                                (a, b) => panic!("{c:?} short {short}: {a:?} and {b:?}"),
                            }
                            assert_eq!(got, want, "{c:?} short {short}");
                        }
                    }
                }
            }
        }
        assert!(compared > 10_000, "{compared}");
    }

    /// The batches the fence's loop made before CB2: pieces from `piece`,
    /// up to `PIECES` at a time, until `count`.
    fn fence_batches(plan: &Plan) -> Vec<Vec<Piece>> {
        let count = plan.count();
        let mut out = Vec::new();
        let mut k = 0;
        while k < count {
            let mut batch = Vec::new();
            while batch.len() < PIECES {
                let Some(piece) = plan.piece(k + batch.len()) else {
                    break;
                };
                batch.push(piece);
            }
            let filled = batch.len();
            out.push(batch);
            if filled == 0 {
                break;
            }
            k += filled;
        }
        out
    }

    /// The batches `fill` makes, as the fence now loops over it.
    fn fill_batches(plan: &Plan) -> Vec<Vec<Piece>> {
        let blank = Piece {
            at: 0,
            len: 0,
            mask: 0,
        };
        let mut batch = [blank; PIECES];
        let mut out = Vec::new();
        let mut k = 0;
        loop {
            let filled = plan.fill(k, &mut batch);
            if filled == 0 {
                break;
            }
            out.push(batch[..filled].to_vec());
            k += filled;
        }
        out
    }

    #[test]
    fn fill_is_the_fences_loop() {
        let mut plans = vec![
            Plan::Nothing,
            Plan::Whole {
                n: 5,
                copy: 4,
                end: Some(0xf0),
            },
            Plan::Whole {
                n: 1,
                copy: 0,
                end: Some(0x0f),
            },
            Plan::Whole {
                n: 300,
                copy: 300,
                end: None,
            },
            // Malformed: no pieces.
            Plan::Whole {
                n: 5,
                copy: 2,
                end: None,
            },
            Plan::Bits {
                n: 200,
                mask: 0x1234_5678,
                last: 0xc0,
            },
            Plan::Bits {
                n: 64,
                mask: 0xffff_ffff,
                last: 0xff,
            },
            Plan::Bits {
                n: 65,
                mask: 0x0f0f_0f0f,
                last: 0x80,
            },
            Plan::Bytes {
                n: 1000,
                offset: 3,
                to_copy: 2,
                jump: 5,
            },
            Plan::Bytes {
                n: 10,
                offset: 10,
                to_copy: 1,
                jump: 1,
            },
        ];
        for depth in [1u32, 2, 4, 8, 16, 24, 64] {
            for pass in 0..7 {
                for width in [1u32, 7, 63, 64, 65, 130, 513, 1000] {
                    for flags in 0..4u32 {
                        let mut c = params(depth, width, pass);
                        c.display = flags & 1 != 0;
                        c.interlace_handling = flags & 2 != 0;
                        let n = rowbytes(depth, width);
                        if let Ok(plan) = combine_plan(&c, n) {
                            plans.push(plan);
                        }
                    }
                }
            }
        }
        let mut long = 0;
        for plan in &plans {
            let got = fill_batches(plan);
            assert_eq!(got, fence_batches(plan), "{plan:?}");
            let total: usize = got.iter().map(Vec::len).sum();
            assert_eq!(total, plan.count(), "{plan:?}");
            if got.len() > 1 {
                long += 1;
            }
            // Past the count, nothing.
            let mut batch = [Piece {
                at: 0,
                len: 0,
                mask: 0,
            }; PIECES];
            assert_eq!(plan.fill(plan.count(), &mut batch), 0);
            assert_eq!(plan.fill(usize::MAX, &mut batch), 0);
        }
        assert!(long > 10, "{long}");
    }

    #[test]
    fn rows_overlap_is_the_fences_test() {
        // The fence's test before CB2, on addresses that do not wrap.
        let fence = |dst: usize, n: usize, s: usize, e: usize| dst < e && s < dst + n;
        for dst in 0..40usize {
            for n in 0..12usize {
                for s in 0..30usize {
                    for e in s..32usize {
                        assert_eq!(
                            rows_overlap(dst, n, s, e),
                            fence(dst, n, s, e),
                            "{dst} {n} {s} {e}"
                        );
                    }
                }
            }
        }
        // Where `dst + n` passes `usize::MAX` the fence's `wrapping_add`
        // wrapped; the address test does not.
        let top = usize::MAX - 4;
        assert!(rows_overlap(top - 2, 8, top, usize::MAX));
        assert!(!rows_overlap(top, 8, 0, 100));
        assert!(rows_overlap(10, usize::MAX, 20, 30));
        assert!(!rows_overlap(30, 5, 20, 30));
        assert!(!rows_overlap(10, 10, 20, 30));
        assert!(rows_overlap(10, 11, 20, 30));
    }
}

#[cfg(test)]
mod odd_depth_tests {
    use super::{Combine, CombineError, PASS_START_COL, check_combine};

    /// `check_combine` refuses the depths `combine_row` cannot spread exactly
    /// where `combine_row` would spread: passes 0 to 5 with interlace
    /// handling, odd passes only for display rows, and only when the row
    /// reaches the pass's first column.
    #[test]
    fn sub_byte_depths_other_than_1_2_4_are_refused_where_spread() {
        for depth in 1..8u32 {
            for width in [1u32, 2, 5, 13] {
                for (pass, &start) in PASS_START_COL.iter().enumerate() {
                    for display in [false, true] {
                        for handling in [false, true] {
                            let c = Combine {
                                pixel_depth: depth,
                                width,
                                pass,
                                display,
                                interlace_handling: handling,
                                packswap: false,
                                info_rowbytes: 0,
                            };
                            let spread = handling
                                && pass < 6
                                && (!display || pass & 1 != 0)
                                && width > start;
                            let want = if spread && ![1, 2, 4].contains(&depth) {
                                Err(CombineError::Depth)
                            } else {
                                Ok(())
                            };
                            assert_eq!(
                                check_combine(&c),
                                want,
                                "depth {depth} width {width} pass {pass} display {display} handling {handling}"
                            );
                        }
                    }
                }
            }
        }
    }
}
