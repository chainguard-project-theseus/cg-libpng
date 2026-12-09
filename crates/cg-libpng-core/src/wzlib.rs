//! The decisions the writer makes around zlib: how big the image is, which
//! window the compressor needs and what its zlib header says.
//!
//! Upstream: `png_image_size`, `optimize_cmf`, the parameter part of
//! `png_deflate_claim` and the length checks of `png_text_compress` in
//! pngwutil.c.
//!
//! Every function in this file is verified (verus/theorems/WZ1.md; the
//! length checks, verus/theorems/TL1.md; the claim's parameters and the
//! written image's size, verus/theorems/DC1.md).

use crate::ihdr::{Ihdr, UINT_31_MAX};
use crate::interlace::{pass_rows, pass_width, rowbytes};
#[cfg(verus_keep_ghost)]
use crate::interlace::{
    spec_col_inc, spec_count, spec_row_inc, spec_rowbytes, spec_start_col, spec_start_row,
};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{
    lemma_pow2_strictly_increases, lemma_pow2_unfold, lemma2_to64, pow2,
};
#[cfg(verus_keep_ghost)]
use vstd::bits::{lemma_u64_shl_is_mul, lemma_u64_shr_is_div};
use vstd::prelude::*;

verus! {

/// zlib's `Z_FILTERED`, the strategy `PNG_Z_DEFAULT_STRATEGY` names.
pub const Z_FILTERED: i32 = 1;
/// zlib's `Z_DEFAULT_STRATEGY`.
pub const Z_DEFAULT_STRATEGY: i32 = 0;

/// The `deflateInit2` arguments of one compression run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub level: i32,
    pub method: i32,
    pub window_bits: i32,
    pub mem_level: i32,
    pub strategy: i32,
}

/// One compressor's settings as the application set them: the image
/// data's (`png_set_compression_*`) or the text's
/// (`png_set_text_compression_*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    pub level: i32,
    pub method: i32,
    pub window_bits: i32,
    pub mem_level: i32,
}

} // verus!

verus! {

/// `PNG_ROWBYTES` as `interlace::rowbytes` gives it: saturating at
/// `usize::MAX`, which only a 32 bit target reaches here.
pub open spec fn spec_sat_rowbytes(depth: int, width: int) -> int {
    if spec_rowbytes(depth, width) > usize::MAX {
        usize::MAX as int
    } else {
        spec_rowbytes(depth, width)
    }
}

/// The bytes pass `pass` of an Adam7 image adds: one filter byte and the
/// pass width's `PNG_ROWBYTES` for each of its rows, nothing for a pass
/// with no columns.
pub open spec fn spec_pass_bytes(width: int, height: int, depth: int, pass: int) -> int {
    let pw = spec_count(width, spec_start_col()[pass], spec_col_inc()[pass]);
    if pw > 0 {
        (spec_sat_rowbytes(depth, pw) + 1) * spec_count(
            height,
            spec_start_row()[pass],
            spec_row_inc()[pass],
        )
    } else {
        0
    }
}

/// The bytes of the first `passes` Adam7 passes.
pub open spec fn spec_interlaced_size(width: int, height: int, depth: int, passes: int) -> int
    decreases passes,
{
    if passes <= 0 {
        0
    } else {
        spec_interlaced_size(width, height, depth, passes - 1) + spec_pass_bytes(
            width,
            height,
            depth,
            passes - 1,
        )
    }
}

/// `png_image_size`: `0xffff_ffff` for a row of 32768 bytes or more or
/// 32768 rows or more; otherwise the filtered image's bytes, each pass's
/// rows counted separately when interlaced.
pub open spec fn spec_image_size(
    width: u32,
    height: u32,
    row_bytes: usize,
    pixel_depth: u8,
    interlaced: bool,
) -> int {
    if row_bytes >= 32768 || height >= 32768 {
        0xffff_ffff
    } else if !interlaced {
        (row_bytes + 1) * height
    } else {
        spec_interlaced_size(width as int, height as int, pixel_depth as int, 7)
    }
}

/// The Adam7 tables at `pass`: each start is below its step, and each step
/// is 1, 2, 4 or 8.
proof fn lemma_pass_tables(pass: int)
    requires
        0 <= pass < 7,
    ensures
        0 <= spec_start_col()[pass] < spec_col_inc()[pass],
        0 <= spec_start_row()[pass] < spec_row_inc()[pass],
        spec_col_inc()[pass] == 1 || spec_col_inc()[pass] == 2 || spec_col_inc()[pass] == 4
            || spec_col_inc()[pass] == 8,
        spec_row_inc()[pass] == 1 || spec_row_inc()[pass] == 2 || spec_row_inc()[pass] == 4
            || spec_row_inc()[pass] == 8,
{
}

/// `png_image_size`: the size of the image data before compression, where
/// that decides the window size (below 16384 bytes); larger images give
/// `0xffff_ffff`.
///
/// Verified (verus/theorems/WZ1.md): the result is `spec_image_size`, for
/// every input, with no overflow.
pub fn image_size(
    width: u32,
    height: u32,
    row_bytes: usize,
    pixel_depth: u8,
    interlaced: bool,
) -> (r: u64)
    ensures
        r == spec_image_size(width, height, row_bytes, pixel_depth, interlaced),
{
    if row_bytes >= 32768 || height >= 32768 {
        return 0xffff_ffff;
    }
    let row_bytes = row_bytes as u64;
    if !interlaced {
        assert((row_bytes + 1) * height <= 32768 * 32768) by (nonlinear_arith)
            requires
                row_bytes < 32768,
                height < 32768,
        ;
        return (row_bytes + 1) * height as u64;
    }
    // Interlacing makes the image larger: the filter byte and the padding to
    // a byte boundary are repeated in each pass.
    let mut total = 0u64;
    let mut pass = 0usize;
    while pass < 7
        invariant
            pass <= 7,
            height < 32768,
            total == spec_interlaced_size(width as int, height as int, pixel_depth as int, pass as int),
            total <= pass * 0x10_0000_0000_0000,
        decreases 7 - pass,
    {
        proof {
            lemma_pass_tables(pass as int);
        }
        let pw = pass_width(width, pass);
        if pw > 0 {
            let rows = pass_rows(height, pass);
            proof {
                crate::interlace::lemma_count(
                    height as int,
                    spec_start_row()[pass as int],
                    spec_row_inc()[pass as int],
                );
                // A row of at most 31 bytes a pixel: under 2^37 bytes.
                if pixel_depth >= 8 {
                    assert(pw * (pixel_depth / 8) <= 0xffff_ffff * 31) by (nonlinear_arith)
                        requires
                            pw <= 0xffff_ffff,
                            pixel_depth / 8 <= 31,
                    ;
                } else {
                    assert(pw * pixel_depth + 7 <= 0xffff_ffff * 7 + 7) by (nonlinear_arith)
                        requires
                            pw <= 0xffff_ffff,
                            pixel_depth < 8,
                    ;
                }
            }
            let bytes = rowbytes(pixel_depth as u32, pw) as u64;
            assert(bytes == spec_sat_rowbytes(pixel_depth as int, pw as int));
            assert(bytes < 0x20_0000_0000);
            assert((bytes + 1) * rows <= 0x20_0000_0000 * 32768) by (nonlinear_arith)
                requires
                    bytes < 0x20_0000_0000,
                    rows < 32768,
            ;
            total += (bytes + 1) * rows as u64;
        }
        assert(spec_interlaced_size(width as int, height as int, pixel_depth as int, pass + 1)
            == spec_interlaced_size(width as int, height as int, pixel_depth as int, pass as int)
            + spec_pass_bytes(width as int, height as int, pixel_depth as int, pass as int));
        pass += 1;
    }
    total
}

/// The window size `png_deflate_claim` asks zlib for: `window_bits` brought
/// down while the data, with the 262 bytes zlib needs beyond it, fits in half
/// the window. Pass `0xffff_ffff` as `data_size` to keep `window_bits`.
///
/// Verified (verus/theorems/WZ1.md): the result is never above
/// `window_bits`, and is `window_bits` when `data_size` is over 16384 or
/// `window_bits` is below 10. For `window_bits` from 1 to 32 and
/// `data_size` at most 16384, the result `r` is the smallest the halving
/// reaches: half its window, `2^(r - 1)`, is less than `data_size + 262`,
/// and, when the window came down, its whole window, `2^r`, is at least
/// that (so it is at least 9).
pub fn window_bits_for(window_bits: i32, data_size: u64) -> (r: i32)
    ensures
        r <= window_bits,
        data_size > 16384 || window_bits < 10 ==> r == window_bits,
        1 <= window_bits <= 32 && data_size <= 16384 ==> {
            &&& 1 <= r
            &&& data_size + 262 > pow2((r - 1) as nat)
            &&& r < window_bits ==> 9 <= r && data_size + 262 <= pow2(r as nat)
        },
{
    let mut bits = window_bits;
    if data_size <= 16384 {
        // `1U << (windowBits - 1)`
        #[allow(clippy::cast_sign_loss)]  // bits - 1 is 0 to 31 there
        let s: u64 = if bits < 1 {
            0
        } else if bits > 32 {
            31
        } else {
            (bits - 1) as u64
        };
        proof {
            lemma2_to64();
            lemma_u64_shl_is_mul(1, s);
        }
        let mut half = 1u64 << s;
        let ghost mut e: nat = s as nat;
        while data_size + 262 <= half
            invariant
                data_size <= 16384,
                half == pow2(e),
                e <= 31,
                bits <= window_bits,
                e > 0 ==> bits >= e + 1,
                1 <= window_bits <= 32 ==> bits == e + 1,
                bits < window_bits ==> data_size + 262 <= pow2(e + 1),
                window_bits < 10 ==> bits == window_bits && e <= 8,
            decreases half,
        {
            proof {
                lemma2_to64();
                if e < 8 {
                    lemma_pow2_strictly_increases(e, 8);
                }
                assert(e >= 9);
                lemma_pow2_unfold(e);
                lemma_u64_shr_is_div(half, 1);
            }
            half >>= 1;
            bits -= 1;
            proof {
                e = (e - 1) as nat;
            }
        }
    }
    bits
}

/// The strategy `png_deflate_claim` gives the compressor: for the image
/// data, the application's when it set one, else `Z_FILTERED` when row
/// filters are on and `Z_DEFAULT_STRATEGY` when not; for text, the text
/// strategy.
///
/// Verified (verus/theorems/WZ1.md): exactly that.
pub fn strategy_for(
    is_image: bool,
    custom: Option<i32>,
    filters_on: bool,
    text_strategy: i32,
) -> (r: i32)
    ensures
        r == if !is_image {
            text_strategy
        } else {
            match custom {
                Some(s) => s,
                None => if filters_on {
                    1i32
                } else {
                    0i32
                },
            }
        },
{
    if !is_image {
        return text_strategy;
    }
    match custom {
        Some(s) => s,
        None => if filters_on {
            Z_FILTERED
        } else {
            Z_DEFAULT_STRATEGY
        },
    }
}

/// Whether `optimize_cmf` rewrites the header of a stream starting with
/// `data`: at most 16384 bytes of data and a deflate header (`CM` 8) whose
/// window field (`CINFO`) is 1 to 7 and holds the data.
pub open spec fn spec_cmf_rewrites(data: Seq<u8>, data_size: u64) -> bool {
    &&& data_size <= 16384
    &&& data.len() >= 2
    &&& data[0] & 0x0f == 8
    &&& 1 <= data[0] >> 4 <= 7
    &&& data_size <= pow2(((data[0] >> 4) + 7) as nat)
}

/// `optimize_cmf`: rewrite the first two bytes of a zlib stream so that the
/// window it names is the smallest that holds `data_size` bytes of
/// uncompressed data. `data` is the start of the compressed stream.
///
/// Verified (verus/theorems/WZ1.md): only the first two bytes change, and
/// only when `spec_cmf_rewrites`; then the new header is a valid zlib
/// header (`CMF * 256 + FLG` a multiple of 31) with `CM` 8, `FLG`'s level
/// and dictionary bits kept, and a window field `c` below the old one
/// whose window, `2^(c + 8)`, holds the data, while the next smaller one,
/// `2^(c + 7)`, does not (or `c` is 0).
pub fn optimize_cmf(data: &mut [u8], data_size: u64)
    ensures
        final(data)@.len() == old(data)@.len(),
        !spec_cmf_rewrites(old(data)@, data_size) ==> final(data)@ == old(data)@,
        spec_cmf_rewrites(old(data)@, data_size) ==> {
            let c = (final(data)@[0] >> 4) as int;
            &&& forall|i: int| 2 <= i < old(data)@.len() ==> final(data)@[i] == old(data)@[i]
            &&& final(data)@[0] & 0x0f == 8
            &&& 0 <= c < old(data)@[0] >> 4
            &&& data_size <= pow2((c + 8) as nat)
            &&& (c == 0 || data_size > pow2((c + 7) as nat))
            &&& (final(data)@[0] as int * 256 + final(data)@[1] as int) % 31 == 0
            &&& final(data)@[1] & 0xe0 == old(data)@[1] & 0xe0
        },
{
    if data_size > 16384 {
        return;
    }
    if data.len() < 2 {
        return;
    }
    let cmf = data[0];
    let flg = data[1];
    let mut z_cmf = cmf as u32;
    if (z_cmf & 0x0f) != 8 || (z_cmf & 0xf0) > 0x70 {
        assert(cmf & 0x0f != 8 || cmf >> 4 > 7) by (bit_vector)
            requires
                z_cmf == cmf as u32,
                (z_cmf & 0x0f) != 8 || (z_cmf & 0xf0) > 0x70,
        ;
        return;
    }
    let mut z_cinfo = z_cmf >> 4;
    assert(z_cinfo == (cmf >> 4) as u32 && z_cinfo <= 7 && cmf & 0x0f == 8) by (bit_vector)
        requires
            z_cmf == cmf as u32,
            z_cinfo == z_cmf >> 4,
            (z_cmf & 0x0f) == 8,
            (z_cmf & 0xf0) <= 0x70,
    ;
    // A window field of 0 (zlib never writes one) would wrap the count
    // below in C; it is left alone here.
    if z_cinfo == 0 {
        return;
    }
    proof {
        lemma2_to64();
        lemma_u64_shl_is_mul(1, (z_cinfo + 7) as u64);
    }
    let mut half = 1u64 << (z_cinfo + 7) as u64;
    if data_size > half {
        return;
    }
    let ghost c0 = z_cinfo;
    // Upstream's `do { ... } while (z_cinfo > 0 && data_size <= half)`.
    proof {
        lemma_pow2_unfold((z_cinfo + 7) as nat);
        lemma_u64_shr_is_div(half, 1);
    }
    half >>= 1;
    z_cinfo -= 1;
    while z_cinfo > 0 && data_size <= half
        invariant
            data_size <= 16384,
            0 <= z_cinfo < c0 <= 7,
            half == pow2((z_cinfo + 7) as nat),
            data_size <= pow2((z_cinfo + 8) as nat),
        decreases z_cinfo,
    {
        proof {
            lemma2_to64();
            lemma_pow2_unfold((z_cinfo + 7) as nat);
            lemma_u64_shr_is_div(half, 1);
        }
        half >>= 1;
        z_cinfo -= 1;
    }
    let ghost c = z_cinfo;
    let low = z_cmf & 0x0f;
    z_cmf = low | (z_cinfo << 4);
    proof {
        assert(z_cmf < 256 && (z_cmf << 8) == z_cmf * 256 && z_cmf >> 4 == c && z_cmf & 0x0f
            == 8) by (bit_vector)
            requires
                c < 7,
                low == 8,
                z_cmf == (low | (c << 4u32)),
        ;
    }
    let f = flg as u32 & 0xe0;
    proof {
        assert(f <= 0xe0 && f & 0x1f == 0) by (bit_vector)
            requires
                f == flg as u32 & 0xe0,
        ;
    }
    let tmp = f + 0x1f - ((z_cmf << 8) + f) % 0x1f;
    proof {
        let x = z_cmf as int * 256 + f as int;
        assert(0 <= x % 31 < 31);
        assert((x + 31 - x % 31) % 31 == 0) by {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, 31);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(x / 31 + 1, 31);
            assert(x + 31 - x % 31 == 31 * (x / 31 + 1));
        }
        let d = (31 - x % 31) as u32;
        assert(1 <= d <= 31);
        assert(tmp == f + d);
        assert(tmp & 0xe0 == f && tmp <= 0xff) by (bit_vector)
            requires
                f <= 0xe0,
                f & 0x1f == 0,
                1 <= d <= 31,
                tmp == f + d,
        ;
        assert(f == flg & 0xe0) by (bit_vector)
            requires
                f == flg as u32 & 0xe0,
        ;
    }
    data[0] = (z_cmf & 0xff) as u8;
    data[1] = (tmp & 0xff) as u8;
    proof {
        assert((z_cmf & 0xff) as u8 >> 4 == c && (z_cmf & 0xff) as u8 & 0x0f == 8
            && (z_cmf & 0xff) == z_cmf) by (bit_vector)
            requires
                z_cmf >> 4 == c,
                z_cmf & 0x0f == 8,
                z_cmf < 256,
        ;
        assert((tmp & 0xff) == tmp) by (bit_vector)
            requires
                tmp <= 0xff,
        ;
    }
}

} // verus!

verus! {

/// Whether `prefix_len` bytes of chunk data and `total` bytes deflated so
/// far are past `PNG_UINT_31_MAX`: `png_text_compress` stops deflating
/// then.
///
/// Verified (verus/theorems/TL1.md): exactly `prefix_len + total >
/// 2^31 - 1`, for every input, with no overflow.
pub fn compressed_over(prefix_len: u32, total: u64) -> (r: bool)
    ensures
        r == (prefix_len + total > UINT_31_MAX),
{
    let max = UINT_31_MAX as u64;
    total > max || prefix_len as u64 > max - total
}

/// Whether `prefix_len` bytes of chunk data and the `total` bytes of the
/// deflated input fit a chunk: `png_text_compress` fails with "compressed
/// data too long" otherwise.
///
/// Verified (verus/theorems/TL1.md): exactly `prefix_len + total <
/// 2^31 - 1`, for every input, with no overflow.
pub fn compressed_fits(prefix_len: u32, total: u64) -> (r: bool)
    ensures
        r == (prefix_len + total < UINT_31_MAX),
{
    let max = UINT_31_MAX as u64;
    total < max && (prefix_len as u64) < max - total
}

} // verus!

verus! {

/// What `window_bits_for` (WZ1) says of its result `r` for `window_bits`
/// and `data_size`: never above `window_bits`; `window_bits` when the data
/// is over 16384 bytes or `window_bits` is below 10; and, for
/// `window_bits` from 1 to 32 and at most 16384 bytes, the smallest window
/// the halving reaches.
pub open spec fn spec_window_bits(window_bits: i32, data_size: u64, r: i32) -> bool {
    &&& r <= window_bits
    &&& data_size > 16384 || window_bits < 10 ==> r == window_bits
    &&& 1 <= window_bits <= 32 && data_size <= 16384 ==> {
        &&& 1 <= r
        &&& data_size + 262 > pow2((r - 1) as nat)
        &&& r < window_bits ==> 9 <= r && data_size + 262 <= pow2(r as nat)
    }
}

/// The parameters `png_deflate_claim` gives zlib for `data_size` bytes of
/// the image data (`is_image`, the IDAT owner) or of anything else: that
/// owner's settings, the window brought down to the data (`window_bits_for`)
/// and the strategy `strategy_for` picks. `custom` is the application's
/// image strategy, `filters_on` whether `do_filter` is not
/// `PNG_FILTER_NONE`, `text_strategy` the text strategy.
///
/// Verified (verus/theorems/DC1.md): level, method and memory level are
/// the chosen settings', the window satisfies WZ1's bound for the chosen
/// window bits, and the strategy is WZ1's, for every input.
pub fn claim_params(
    is_image: bool,
    image: Settings,
    text: Settings,
    custom: Option<i32>,
    filters_on: bool,
    text_strategy: i32,
    data_size: u64,
) -> (r: Params)
    ensures
        ({
            let s = if is_image {
                image
            } else {
                text
            };
            &&& r.level == s.level
            &&& r.method == s.method
            &&& r.mem_level == s.mem_level
            &&& spec_window_bits(s.window_bits, data_size, r.window_bits)
        }),
        r.strategy == if !is_image {
            text_strategy
        } else {
            match custom {
                Some(s) => s,
                None => if filters_on {
                    1i32
                } else {
                    0i32
                },
            }
        },
{
    let s = if is_image {
        image
    } else {
        text
    };
    Params {
        level: s.level,
        method: s.method,
        window_bits: window_bits_for(s.window_bits, data_size),
        mem_level: s.mem_level,
        strategy: strategy_for(is_image, custom, filters_on, text_strategy),
    }
}

/// `png_image_size` of the image being written: 0 before its IHDR is set,
/// else `image_size` of its width, height and interlacing with the
/// writer's row bytes and pixel depth.
///
/// Verified (verus/theorems/DC1.md): exactly that, for every input.
pub fn written_image_size(image: Option<Ihdr>, row_bytes: usize, pixel_depth: u8) -> (r: u64)
    ensures
        r == match image {
            None => 0,
            Some(i) => spec_image_size(
                i.width,
                i.height,
                row_bytes,
                pixel_depth,
                i.interlace_type != 0,
            ),
        },
{
    match image {
        None => 0,
        Some(i) => image_size(i.width, i.height, row_bytes, pixel_depth, i.interlace_type != 0),
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compressed_length_limits() {
        let max = u64::from(UINT_31_MAX);
        for (prefix_len, total) in [
            (0, 0),
            (10, max - 11),
            (10, max - 10),
            (10, max - 9),
            (0, max),
            (0, max + 1),
            (UINT_31_MAX, 0),
            (UINT_31_MAX, 1),
            (u32::MAX, 0),
            (u32::MAX, u64::MAX),
            (0, u64::MAX),
        ] {
            let sum = u128::from(prefix_len) + u128::from(total);
            let limit = u128::from(UINT_31_MAX);
            assert_eq!(compressed_over(prefix_len, total), sum > limit);
            assert_eq!(compressed_fits(prefix_len, total), sum < limit);
        }
    }

    #[test]
    fn image_size_plain_and_large() {
        assert_eq!(image_size(10, 4, 10, 8, false), 11 * 4);
        assert_eq!(image_size(40000, 4, 40000, 8, false), 0xffff_ffff);
        assert_eq!(image_size(10, 32768, 10, 8, false), 0xffff_ffff);
        assert_eq!(image_size(10, 32767, 10, 8, false), 11 * 32767);
    }

    #[test]
    fn image_size_interlaced_counts_every_pass() {
        // 5x5 8-bit gray, by hand from the Adam7 tables: pass widths
        // 1,1,2,1,3,2,5 and rows 1,1,1,2,1,3,2, each row one byte longer.
        let want = 2 + 2 + 3 + 2 * 2 + 4 + 3 * 3 + 2 * 6;
        assert_eq!(want, 36);
        assert_eq!(image_size(5, 5, 5, 8, true), 36);
        // A 1-wide image has only passes whose width is not 0.
        assert_eq!(image_size(1, 1, 1, 8, true), 2);
    }

    #[test]
    fn window_bits_shrink_to_the_data() {
        assert_eq!(window_bits_for(15, 0xffff_ffff), 15);
        assert_eq!(window_bits_for(15, 16384), 15);
        // The window comes down while data_size + 262 fits in half of it.
        assert_eq!(window_bits_for(15, 100), 9);
        assert_eq!(window_bits_for(15, 16123), 15);
        assert_eq!(window_bits_for(15, 16122), 14);
        assert_eq!(window_bits_for(15, 7930), 13);
        assert_eq!(window_bits_for(15, 7931), 14);
        assert_eq!(window_bits_for(15, 0), 9);
        assert_eq!(window_bits_for(9, 0), 9);
    }

    #[test]
    fn window_bits_edges() {
        assert_eq!(window_bits_for(15, 250), 9);
        assert_eq!(window_bits_for(15, 251), 10);
        assert_eq!(window_bits_for(15, 16385), 15);
        assert_eq!(window_bits_for(12, 3834), 12);
        assert_eq!(window_bits_for(12, 1786), 11);
        assert_eq!(window_bits_for(0, 1), 0);
        assert_eq!(window_bits_for(-5, 1), -5);
    }

    #[test]
    fn cmf_golden_headers() {
        let fix = |h: [u8; 2], n: u64| {
            let mut b = h;
            optimize_cmf(&mut b, n);
            b
        };
        assert_eq!(fix([0x78, 0x9c], 100), [0x08, 0x99]);
        assert_eq!(fix([0x78, 0x9c], 300), [0x18, 0x95]);
        assert_eq!(fix([0x78, 0x9c], 16384), [0x68, 0x81]);
        assert_eq!(fix([0x78, 0xda], 128), [0x08, 0xd7]);
        assert_eq!(fix([0x78, 0x01], 129), [0x08, 0x1d]);
        // The level and preset dictionary bits of FLG are kept.
        assert_eq!(fix([0x78, 0xbb], 100), [0x08, 0xb8]);
        // A window field of 0 stays.
        assert_eq!(fix([0x08, 0x1d], 100), [0x08, 0x1d]);
        assert_eq!(fix([0x18, 0x95], 300), [0x18, 0x95]);
        assert_eq!(fix([0x28, 0x91], 2000), [0x28, 0x91]);
    }

    #[test]
    fn strategy_follows_the_filters() {
        assert_eq!(strategy_for(true, None, true, 0), Z_FILTERED);
        assert_eq!(strategy_for(true, None, false, 1), Z_DEFAULT_STRATEGY);
        assert_eq!(strategy_for(true, Some(2), true, 0), 2);
        assert_eq!(strategy_for(false, Some(2), true, 3), 3);
    }

    #[test]
    fn claim_takes_the_owners_settings() {
        // pngwutil.c's defaults: level -1 (Z_DEFAULT_COMPRESSION), method 8,
        // window 15, memory level 8, for both; here they differ per field so
        // that a swapped field shows.
        let image = Settings {
            level: 6,
            method: 8,
            window_bits: 15,
            mem_level: 9,
        };
        let text = Settings {
            level: 2,
            method: 7,
            window_bits: 10,
            mem_level: 4,
        };
        let claim = |is_image, size| claim_params(is_image, image, text, None, true, 3, size);
        assert_eq!(
            claim(true, 0xffff_ffff),
            Params {
                level: 6,
                method: 8,
                window_bits: 15,
                mem_level: 9,
                strategy: Z_FILTERED
            }
        );
        assert_eq!(
            claim(false, 0xffff_ffff),
            Params {
                level: 2,
                method: 7,
                window_bits: 10,
                mem_level: 4,
                strategy: 3
            }
        );
        // The window comes down from the owner's window bits.
        assert_eq!(claim(true, 1786).window_bits, window_bits_for(15, 1786));
        // 1786 + 262 is 2048: window 15 halves down to 11, window 10 stays.
        assert_eq!(claim(true, 1786).window_bits, 11);
        assert_eq!(claim(false, 1786).window_bits, 10);
        assert_eq!(claim(false, 100).window_bits, 9);
        // The strategy is strategy_for's.
        assert_eq!(
            claim_params(true, image, text, Some(2), true, 3, 0).strategy,
            2
        );
        assert_eq!(
            claim_params(true, image, text, None, false, 3, 0).strategy,
            0
        );
    }

    #[test]
    fn written_image_size_needs_a_header() {
        assert_eq!(written_image_size(None, 10, 8), 0);
        let ihdr = |w, h, interlace_type| Ihdr {
            width: w,
            height: h,
            bit_depth: 8,
            color_type: 0,
            interlace_type,
            compression_type: 0,
            filter_type: 0,
        };
        assert_eq!(written_image_size(Some(ihdr(10, 4, 0)), 10, 8), 11 * 4);
        assert_eq!(written_image_size(Some(ihdr(5, 5, 1)), 5, 8), 36);
        assert_eq!(
            written_image_size(Some(ihdr(10, 32768, 0)), 10, 8),
            0xffff_ffff
        );
    }

    #[test]
    fn cmf_shrinks_and_keeps_the_check_bits_valid() {
        // 78 9c: window 32K. For 100 bytes of data the loop runs down to
        // cinfo 0, a 256-byte window.
        let mut hdr = [0x78, 0x9c];
        optimize_cmf(&mut hdr, 100);
        assert_eq!(hdr[0] >> 4, 0);
        assert_eq!(hdr[0] & 0x0f, 8);
        assert_eq!(((u32::from(hdr[0]) << 8) | u32::from(hdr[1])) % 31, 0);
        // Larger than 16384: unchanged.
        let mut hdr = [0x78, 0x9c];
        optimize_cmf(&mut hdr, 16385);
        assert_eq!(hdr, [0x78, 0x9c]);
        // Not deflate, or a window above 32K: unchanged.
        let mut hdr = [0x79, 0x9c];
        optimize_cmf(&mut hdr, 10);
        assert_eq!(hdr, [0x79, 0x9c]);
        let mut hdr = [0x88, 0x9c];
        optimize_cmf(&mut hdr, 10);
        assert_eq!(hdr, [0x88, 0x9c]);
        // 16384 bytes still go into a 16K window (cinfo 6).
        let mut hdr = [0x78, 0x9c];
        optimize_cmf(&mut hdr, 16384);
        assert_eq!(hdr[0] >> 4, 6);
        // A window already small enough for the data stays.
        let mut hdr = [0x58, 0x85];
        optimize_cmf(&mut hdr, 5000);
        assert_eq!(hdr, [0x58, 0x85]);
        // Too short to hold a header.
        let mut hdr = [0x78];
        optimize_cmf(&mut hdr, 10);
        assert_eq!(hdr, [0x78]);
    }
}
