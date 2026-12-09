//! The per-row pixel transforms of the write side, each working in place on
//! one row's bytes (without the filter byte), and the Adam7 pixel picker.
//!
//! Upstream: `png_do_pack`, `png_do_shift`, `png_do_write_swap_alpha`,
//! `png_do_write_invert_alpha` and the `PNG_FILLER` step of
//! `png_do_write_transformations` in pngwtran.c; `png_do_write_interlace` in
//! pngwutil.c. The other write transforms (`png_do_strip_channel`,
//! `png_do_packswap`, `png_do_swap`, `png_do_bgr`, `png_do_invert`) are shared
//! with the read side and live in [`crate::transform`].
//!
//! None of these functions widens a row. A row too short for what upstream
//! would read or write is left unchanged, and so is its [`RowInfo`].
//!
//! Every function in this file is verified: `pack` and `write_interlace`
//! (verus/theorems/WI1.md), `shift_row` (verus/theorems/SH1.md),
//! `strip_filler` (verus/theorems/RT3.md), and `shift`,
//! `write_swap_alpha` and `write_invert_alpha` (verus/theorems/WT2.md).

use crate::info::Color8;
use crate::interlace::{PASS_COL_INC, PASS_START_COL, pass_width};
#[cfg(verus_keep_ghost)]
use crate::interlace::{spec_col_inc, spec_count, spec_rowbytes, spec_start_col};
use crate::transform::{RowInfo, row_bytes, strip_channel, ux};
#[cfg(verus_keep_ghost)]
use crate::transform::{
    spec_alpha_inverted, spec_alpha_pixel, spec_mask, spec_per_byte, spec_row_bytes, spec_sample,
    spec_sample_bytes, spec_strip_count, spec_strip_kept, spec_strip_pixel, spec_stripped,
    spec_strips,
};
use vstd::prelude::*;

verus! {

const PALETTE: u8 = 3;
const GRAY_ALPHA: u8 = 4;
const RGB_ALPHA: u8 = 6;
/// `PNG_COLOR_MASK_COLOR`.
const MASK_COLOR: u8 = 2;
/// `PNG_COLOR_MASK_ALPHA`.
const MASK_ALPHA: u8 = 4;

/// The `PNG_FILLER` step of `png_do_write_transformations`: drops the filler
/// channel `png_set_filler` describes, the last of each pixel when
/// `filler_after` (`PNG_FILLER_AFTER`) and the first otherwise. This is
/// [`strip_channel`] with `at_start = !filler_after`, and updates `info` as
/// it does.
///
/// Verified (verus/theorems/RT3.md): the row keeps its length, each byte is
/// the one [`strip_channel`]'s theorem names, and `info` gets the values
/// that theorem gives it.
pub fn strip_filler(info: &mut RowInfo, row: &mut [u8], filler_after: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        !spec_strips(*old(info), old(row)@.len() as int) ==> *final(info) == *old(info)
            && final(row)@ == old(row)@,
        spec_strips(*old(info), old(row)@.len() as int) ==> ({
            let px = spec_strip_pixel(old(info).channels, old(info).bit_depth);
            let kept = spec_strip_kept(old(info).channels, old(info).bit_depth);
            let m = spec_strip_count(old(info).rowbytes as int, px, kept, !filler_after);
            &&& forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_stripped(
                    old(row)@,
                    px,
                    kept,
                    !filler_after,
                    m,
                    j,
                )
            &&& final(info).rowbytes == m * kept
            &&& final(info).channels == old(info).channels - 1
            &&& final(info).pixel_depth == old(info).bit_depth * final(info).channels
            &&& final(info).color_type == if old(info).color_type == 4 && old(info).channels
                == 2 {
                0
            } else if old(info).color_type == 6 && old(info).channels == 4 {
                2
            } else {
                old(info).color_type
            }
            &&& final(info).width == old(info).width
            &&& final(info).bit_depth == old(info).bit_depth
        }),
{
    strip_channel(info, row, !filler_after);
}

/// What [`pack`] keeps of one sample byte `s` at `bits` bits: 1 for any
/// non-zero byte at 1 bit, else its low `bits` bits.
pub open spec fn spec_packed(s: u8, bits: u8) -> u8 {
    if bits == 1 {
        if s != 0 {
            1
        } else {
            0
        }
    } else {
        s & spec_mask(bits)
    }
}

/// Bits `sh .. sh + bits` of `v`, as [`spec_sample`] reads a sample.
pub open spec fn spec_field(v: u8, sh: usize, bits: u8) -> u8 {
    (v >> sh) & spec_mask(bits)
}

/// The shift of the sample `m` places from the first in its byte: the
/// first sample sits in the high bits.
pub open spec fn spec_sample_shift(m: int, bits: u8) -> int {
    8 - bits * (m + 1)
}

/// Or-ing a sample in below bits `shm ..` leaves those bits alone.
proof fn lemma_or_below(v: u8, s: u8, sh: usize, shm: usize, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        s <= spec_mask(bits),
        sh + bits <= shm,
        shm + bits <= 8,
    ensures
        spec_field(v | (s << sh), shm, bits) == spec_field(v, shm, bits),
{
    let mask = spec_mask(bits);
    assert(mask == (1u8 << bits) - 1) by (bit_vector)
        requires
            mask == (if bits == 1 {
                1u8
            } else if bits == 2 {
                3u8
            } else {
                15u8
            }),
            bits == 1 || bits == 2 || bits == 4,
    ;
    assert(((v | (s << sh)) >> shm) & mask == (v >> shm) & mask) by (bit_vector)
        requires
            mask == (1u8 << bits) - 1,
            bits == 1 || bits == 2 || bits == 4,
            s <= mask,
            sh + bits <= shm,
            shm + bits <= 8,
    ;
}

/// Or-ing a sample in at `sh`, below every bit `v` has set, puts it there
/// and keeps every bit `v` has below `sh` clear.
proof fn lemma_or_at(v: u8, s: u8, sh: usize, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        s <= spec_mask(bits),
        sh + bits <= 8,
        v == 0 || (sh + bits < 8 && (v >> (sh + bits)) << (sh + bits) == v),
    ensures
        spec_field(v | (s << sh), sh, bits) == s,
        ((v | (s << sh)) >> sh) << sh == v | (s << sh),
{
    let mask = spec_mask(bits);
    assert(mask == (1u8 << bits) - 1) by (bit_vector)
        requires
            mask == (if bits == 1 {
                1u8
            } else if bits == 2 {
                3u8
            } else {
                15u8
            }),
            bits == 1 || bits == 2 || bits == 4,
    ;
    assert(((v | (s << sh)) >> sh) & mask == s && ((v | (s << sh)) >> sh) << sh == v | (s << sh))
        by (bit_vector)
        requires
            mask == (1u8 << bits) - 1,
            bits == 1 || bits == 2 || bits == 4,
            s <= mask,
            sh + bits <= 8,
            v == 0 || (sh + bits < 8 && (v >> (sh + bits)) << (sh + bits) == v),
    ;
}

/// `png_do_pack`: an 8 bit, one channel row of one sample per byte becomes
/// `bit_depth` bits per sample, most significant first, the padding bits of
/// a last partial byte zero. At 1 bit any non-zero byte is a 1; at 2 and 4
/// bits the high bits of each byte are dropped.
///
/// For any other `bit_depth` the bytes are left alone but `info` is still
/// updated as though they were packed (so a `bit_depth` of 16 makes
/// `rowbytes` twice the bytes the row holds). Updates `bit_depth`,
/// `pixel_depth` and `rowbytes`. A row that is not 8 bit with one channel is
/// left alone, and so is a row of 1, 2 or 4 bits shorter than `width`.
///
/// Verified (verus/theorems/WI1.md): no division by zero and no panic for
/// every input; packed sample `j` is `spec_packed` of byte `j`, for every
/// `j` below `width`; no byte at or past the packed row's `rowbytes`
/// changes.
pub fn pack(info: &mut RowInfo, row: &mut [u8], bit_depth: u8)
    ensures
        final(row)@.len() == old(row)@.len(),
        !(old(info).bit_depth == 8 && old(info).channels == 1) || ((bit_depth == 1 || bit_depth == 2
            || bit_depth == 4) && old(row)@.len() < old(info).width) ==> *final(info) == *old(info)
            && final(row)@ == old(row)@,
        old(info).bit_depth == 8 && old(info).channels == 1 && !((bit_depth == 1 || bit_depth == 2
            || bit_depth == 4) && old(row)@.len() < old(info).width) ==> final(info).width
            == old(info).width && final(info).color_type == old(info).color_type
            && final(info).channels == 1 && final(info).bit_depth == bit_depth
            && final(info).pixel_depth == bit_depth && final(info).rowbytes == spec_row_bytes(
            bit_depth as int,
            old(info).width as int,
        ),
        !(bit_depth == 1 || bit_depth == 2 || bit_depth == 4) ==> final(row)@ == old(row)@,
        forall|i: int|
            spec_rowbytes(bit_depth as int, old(info).width as int) <= i < old(row)@.len()
                ==> #[trigger] final(row)@[i] == old(row)@[i],
        old(info).bit_depth == 8 && old(info).channels == 1 && (bit_depth == 1 || bit_depth == 2
            || bit_depth == 4) && old(info).width <= old(row)@.len() ==> forall|j: int|
            0 <= j < old(info).width ==> #[trigger] spec_sample(final(row)@, j, bit_depth)
                == spec_packed(old(row)@[j], bit_depth),
{
    if info.bit_depth != 8 || info.channels != 1 {
        return;
    }
    if bit_depth == 1 || bit_depth == 2 || bit_depth == 4 {
        let width = info.width as usize;
        if width > row.len() {
            return;
        }
        pack_low_depth(row, width, bit_depth);
    }
    info.bit_depth = bit_depth;
    info.pixel_depth = bit_depth;
    info.rowbytes = row_bytes(bit_depth, info.width);
}

/// [`pack`]'s loop: the first `width` bytes become `bits` bits each, eight
/// over `bits` to a byte.
fn pack_low_depth(row: &mut [u8], width: usize, bits: u8)
    requires
        width <= old(row)@.len(),
        bits == 1 || bits == 2 || bits == 4,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            spec_rowbytes(bits as int, width as int) <= i < old(row)@.len()
                ==> #[trigger] final(row)@[i] == old(row)@[i],
        forall|j: int|
            0 <= j < width ==> #[trigger] spec_sample(final(row)@, j, bits) == spec_packed(
                old(row)@[j],
                bits,
            ),
{
    let ghost f = row@;
    let bits_wide = bits as usize;
    let per_byte = 8 / bits_wide;
    proof {
        assert(1u8 << bits >= 1 && (1u8 << bits) - 1 == spec_mask(bits)) by (bit_vector)
            requires
                bits == 1 || bits == 2 || bits == 4,
        ;
        lemma_per(bits);
        assert(per_byte * bits_wide == 8 && per_byte == spec_per_byte(bits));
    }
    let mask = (1u8 << bits) - 1;
    let mut start = 0usize;
    let mut dp = 0usize;
    while start < width
        invariant
            width <= f.len(),
            row@.len() == f.len(),
            bits == 1 || bits == 2 || bits == 4,
            bits_wide == bits,
            per_byte == spec_per_byte(bits),
            per_byte * bits_wide == 8,
            mask == spec_mask(bits),
            start <= width,
            dp <= start,
            start < width ==> start == dp * per_byte,
            start <= dp * per_byte < start + per_byte || (start == 0 && dp == 0),
            forall|k: int| dp <= k < f.len() ==> #[trigger] row@[k] == f[k],
            forall|j: int|
                0 <= j < start ==> #[trigger] spec_sample(row@, j, bits) == spec_packed(f[j], bits),
        decreases width - start,
    {
        let take = if width - start < per_byte {
            width - start
        } else {
            per_byte
        };
        let mut v = 0u8;
        let mut n = 0usize;
        while n < take
            invariant
                width <= f.len(),
                row@.len() == f.len(),
                bits == 1 || bits == 2 || bits == 4,
                bits_wide == bits,
                per_byte == spec_per_byte(bits),
                per_byte * bits_wide == 8,
                mask == spec_mask(bits),
                start < width,
                start + take <= width,
                0 < take <= per_byte,
                n <= take,
                dp <= start,
                forall|k: int| dp <= k < f.len() ==> #[trigger] row@[k] == f[k],
                v == 0 || (n > 0 && (8 - bits * n) < 8 && (v >> ((8 - bits * n) as usize)) << ((8
                    - bits * n) as usize) == v),
                n == 0 ==> v == 0,
                forall|m: int|
                    0 <= m < n ==> #[trigger] spec_field(
                        v,
                        spec_sample_shift(m, bits) as usize,
                        bits,
                    ) == spec_packed(f[start + m], bits),
            decreases take - n,
        {
            let s = row[start + n];
            let sample = if bits == 1 {
                if s != 0 {
                    1u8
                } else {
                    0u8
                }
            } else {
                s & mask
            };
            proof {
                assert(s & mask <= mask) by (bit_vector);
                assert(sample == spec_packed(f[start + n], bits));
                assert(bits * (n + 1) <= 8) by (nonlinear_arith)
                    requires
                        n < per_byte,
                        per_byte * bits == 8,
                ;
            }
            let sh = 8 - bits_wide * (n + 1);
            proof {
                assert forall|m: int| 0 <= m < n implies #[trigger] spec_field(
                    v | (sample << sh),
                    spec_sample_shift(m, bits) as usize,
                    bits,
                ) == spec_field(v, spec_sample_shift(m, bits) as usize, bits) by {
                    assert(sh + bits <= spec_sample_shift(m, bits)) by (nonlinear_arith)
                        requires
                            sh == 8 - bits * (n + 1),
                            m < n,
                            bits > 0,
                    ;
                    assert(spec_sample_shift(m, bits) + bits <= 8) by (nonlinear_arith)
                        requires
                            m >= 0,
                            bits > 0,
                    ;
                    lemma_or_below(v, sample, sh, spec_sample_shift(m, bits) as usize, bits);
                }
                if v != 0 {
                    assert(sh + bits == 8 - bits * n);
                }
                lemma_or_at(v, sample, sh, bits);
            }
            v |= sample << sh;
            n += 1;
            proof {
                assert(spec_field(v, spec_sample_shift((n - 1) as int, bits) as usize, bits)
                    == spec_packed(f[start + n - 1], bits));
                assert(v == 0 || ((8 - bits * n) < 8 && (v >> ((8 - bits * n) as usize)) << ((8
                    - bits * n) as usize) == v)) by {
                    assert(sh == 8 - bits * n);
                    assert(bits * n >= 1) by (nonlinear_arith)
                        requires
                            n >= 1,
                            bits >= 1,
                    ;
                }
            }
        }
        let ghost before = row@;
        // dp <= start: every byte from start on is still unread.
        row[dp] = v;
        proof {
            assert forall|j: int| 0 <= j < start + take implies #[trigger] spec_sample(
                row@,
                j,
                bits,
            ) == spec_packed(f[j], bits) by {
                lemma_pack_index(j, start as int, dp as int, per_byte as int, take as int, bits);
                if j < start {
                    assert(spec_sample(before, j, bits) == spec_packed(f[j], bits));
                    assert(row@[j / per_byte as int] == before[j / per_byte as int]);
                } else {
                    let m = j - start;
                    assert(spec_field(v, spec_sample_shift(m, bits) as usize, bits) == spec_packed(
                        f[start + m],
                        bits,
                    ));
                }
            }
        }
        dp += 1;
        start += take;
        proof {
            assert(start <= dp * per_byte < start + per_byte) by (nonlinear_arith)
                requires
                    start == (start - take) + take,
                    (start - take) as int == (dp - 1) * per_byte,
                    0 < take <= per_byte,
            ;
            if start < width {
                assert(take == per_byte);
                assert(start == dp * per_byte) by (nonlinear_arith)
                    requires
                        (start - take) as int == (dp - 1) * per_byte,
                        take == per_byte,
                ;
            }
        }
    }
    proof {
        lemma_pack_len(width as int, dp as int, per_byte as int, bits);
    }
}

/// The byte and bit of sample `j` in [`pack_low_depth`]'s loop: below
/// `start` it is in a byte before `dp`; from `start` on it is in byte `dp`,
/// `j - start` samples from its first.
proof fn lemma_pack_index(j: int, start: int, dp: int, per: int, take: int, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        per == spec_per_byte(bits),
        start == dp * per,
        0 <= dp,
        0 < take <= per,
        0 <= j < start + take,
    ensures
        j < start ==> j / per < dp,
        j >= start ==> j / per == dp && j % per == j - start,
        j >= start ==> ((per - 1 - j % per) * bits) as usize == spec_sample_shift(j - start, bits)
            as usize,
{
    lemma_per(bits);
    if j < start {
        assert(j / per < dp) by (nonlinear_arith)
            requires
                j < dp * per,
                0 <= j,
                per > 0,
        ;
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(j, per, dp, j - start);
        assert((per - 1 - (j - start)) * bits == 8 - bits * (j - start + 1)) by (nonlinear_arith)
            requires
                per * bits == 8,
        ;
    }
}

/// The loop ends with `dp` the packed row's `rowbytes`.
proof fn lemma_pack_len(width: int, dp: int, per: int, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        per == spec_per_byte(bits),
        width <= dp * per < width + per || (width == 0 && dp == 0),
    ensures
        dp == spec_rowbytes(bits as int, width),
{
    lemma_per(bits);
    let b = bits as int;
    assert(dp == (width * b + 7) / 8) by (nonlinear_arith)
        requires
            b == 1 || b == 2 || b == 4,
            per * b == 8,
            width <= dp * per < width + per || (width == 0 && dp == 0),
    ;
}

/// Eight, four or two samples to a byte, at 1, 2 or 4 bits.
proof fn lemma_per(bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
    ensures
        bits == 1 ==> spec_per_byte(bits) == 8,
        bits == 2 ==> spec_per_byte(bits) == 4,
        bits == 4 ==> spec_per_byte(bits) == 2,
        spec_per_byte(bits) * bits == 8,
{
    if bits == 1 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(8, 1, 8, 0);
    } else if bits == 2 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(8, 2, 4, 0);
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(8, 4, 2, 0);
    }
}

} // verus!

verus! {

/// One sample of `png_do_shift`: `v` shifted left by `start`, then by
/// `start - dec`, `start - 2 * dec` and so on while the shift is more than
/// `-dec`, the pieces or'ed together (a negative shift shifts right and is
/// masked by `mask`). A shift of 32 or more gives 0, where upstream's C is
/// undefined. A `dec` of 0 or less gives 0: upstream's loop would then run
/// not at all (`start <= 0`) or forever, which [`shift`] rules out first.
///
/// Verified (verus/theorems/SH1.md): the loop ends and the result is
/// [`spec_replicate`].
fn replicate(v: u32, start: i32, dec: i32, mask: u32) -> (out: u32)
    requires
        -1024 <= start <= 1024,
        dec <= 1024,
    ensures
        out == spec_replicate(v, start as int, dec as int, mask),
{
    if dec <= 0 {
        return 0;
    }
    let mut out = 0u32;
    let mut j = start;
    proof {
        lemma_or_zero(spec_replicate(v, start as int, dec as int, mask));
    }
    while j > -dec
        invariant
            0 < dec <= 1024,
            -2048 <= j <= 1024,
            out | spec_replicate(v, j as int, dec as int, mask) == spec_replicate(
                v,
                start as int,
                dec as int,
                mask,
            ),
        decreases j as int + 2048,
    {
        #[allow(clippy::cast_sign_loss)]  // each shift is in 0..32, tested first
        let piece = if j > 0 {
            if j < 32 {
                v << (j as u32)
            } else {
                0
            }
        } else if j > -32 {
            (v >> ((-j) as u32)) & mask
        } else {
            0
        };
        assert(piece == spec_piece(v, j as int, mask));
        proof {
            lemma_or_assoc(out, piece, spec_replicate(v, (j - dec) as int, dec as int, mask));
        }
        out |= piece;
        j -= dec;
    }
    proof {
        lemma_or_zero_right(out);
    }
    out
}

/// One piece of [`replicate`]: `v` shifted left by `j`, or right by `-j`
/// and masked, or 0 for a shift of 32 or more.
spec fn spec_piece(v: u32, j: int, mask: u32) -> u32 {
    if j > 0 {
        if j < 32 {
            v << (j as u32)
        } else {
            0
        }
    } else if j > -32 {
        (v >> ((-j) as u32)) & mask
    } else {
        0
    }
}

/// `png_do_shift`'s loop for one sample, as a recursion that ends: the
/// pieces at `j`, `j - dec`, `j - 2 * dec` and so on while the shift is
/// more than `-dec`, or'ed together; 0 for a `dec` of 0 or less.
spec fn spec_replicate(v: u32, j: int, dec: int, mask: u32) -> u32
    decreases (if j + dec > 0 {
        j + dec
    } else {
        0
    }),
{
    if dec <= 0 || j <= -dec {
        0
    } else {
        spec_piece(v, j, mask) | spec_replicate(v, j - dec, dec, mask)
    }
}

proof fn lemma_or_assoc(a: u32, b: u32, c: u32)
    ensures
        (a | b) | c == a | (b | c),
{
    assert((a | b) | c == a | (b | c)) by (bit_vector);
}

proof fn lemma_or_zero(a: u32)
    ensures
        0u32 | a == a,
{
    assert(0u32 | a == a) by (bit_vector);
}

proof fn lemma_or_zero_right(a: u32)
    ensures
        a | 0u32 == a,
{
    assert(a | 0u32 == a) by (bit_vector);
}

/// `png_do_shift` (`png_set_shift`): scales samples of `sig_bit`'s
/// significant bits per channel up to the row's bit depth, by repeating the
/// sample's bits from the top down (so a 3 bit 5 in a 4 bit row becomes
/// `0b1010 | 0b1` = 11). A palette row is left alone. Updates nothing in
/// `info`.
///
/// Rows under 8 bit are taken to be gray: every byte of `rowbytes`, padding
/// included, is shifted whole by the first channel's amounts (gray's, or
/// red's in a colour row), and the bits shifted right are masked to 0x55 when
/// `sig_bit.gray` is 1 in a 2 bit row and to 0x11 when it is 3 in a 4 bit
/// row. An 8 bit row shifts each of `width * channels` bytes by its
/// channel's amounts, channels counted from the colour type; any other depth
/// is taken to be 16 bit.
///
/// A significant bit count of 0 on a channel the row uses, at a positive
/// bit depth, would loop forever upstream (`png_set_shift` refuses it); the
/// row is left alone instead.
///
/// Verified (verus/theorems/WT2.md): `shift_row`'s theorem (SH1), on
/// `info`'s fields and `sig_bit`'s counts.
pub fn shift(info: &RowInfo, row: &mut [u8], sig_bit: &Color8)
    ensures
        final(row)@.len() == old(row)@.len(),
        info.color_type == 3 ==> final(row)@ == old(row)@,
        info.bit_depth > 0 && spec_refused(info.color_type, info.bit_depth, spec_sig(*sig_bit))
            ==> final(row)@ == old(row)@,
        forall|i: int|
            spec_handled(
                info.color_type,
                info.bit_depth,
                info.width,
                info.rowbytes,
                old(row)@.len() as int,
            ) <= i < old(row)@.len() ==> final(row)@[i] == old(row)@[i],
{
    let sig = [sig_bit.red, sig_bit.green, sig_bit.blue, sig_bit.gray, sig_bit.alpha];
    assert(sig@ == spec_sig(*sig_bit));
    shift_row(info.color_type, info.bit_depth, info.width, info.rowbytes, row, &sig);
}

/// `sig_bit`'s counts in the order [`shift_row`] takes them: red, green,
/// blue, gray, alpha.
pub open spec fn spec_sig(sig_bit: Color8) -> Seq<u8> {
    seq![sig_bit.red, sig_bit.green, sig_bit.blue, sig_bit.gray, sig_bit.alpha]
}

/// [`shift_row`]'s loop for a long row below 8 bits: each of the 256 byte
/// values is replicated once, not each byte of the row (#96). Every byte
/// of the row holds whole samples of the same depth under the same mask,
/// so its result depends on its value alone. A lookup costs about a
/// quarter of a replicate, so the table pays for itself from about 350
/// bytes; at 1 bit the replicate is a single step and the table never
/// pays. Out of line, so that `shift_row`'s other loops compile as before.
#[inline(never)]
fn shift_by_table(row: &mut [u8], rowbytes: usize, depth: i32, d: i32, mask: u32)
    requires
        rowbytes <= old(row)@.len(),
        0 <= d <= 255,
        0 <= depth <= 255,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|k: int| rowbytes <= k < old(row)@.len() ==> final(row)@[k] == old(row)@[k],
{
    let mut table = [0u8; 256];
    let mut b: u32 = 0;
    while b < 256
        invariant
            b <= 256,
            0 <= d <= 255,
            0 <= depth <= 255,
        decreases 256 - b,
    {
        let s = replicate(b, depth - d, d, mask);
        table[b as usize] = (s & 0xff) as u8;
        b += 1;
    }
    let ghost r0 = row@;
    let mut i = 0;
    while i < rowbytes
        invariant
            i <= rowbytes,
            rowbytes <= row@.len(),
            row@.len() == r0.len(),
            forall|k: int| i <= k < r0.len() ==> #[trigger] row@[k] == r0[k],
        decreases rowbytes - i,
    {
        row[i] = table[row[i] as usize];
        i += 1;
    }
}

/// [`shift`] on the row's fields, with `sig` the significant bit counts in
/// the order red, green, blue, gray, alpha.
///
/// Verified (verus/theorems/SH1.md): every loop ends and nothing panics,
/// for every input; the row keeps its length; a palette row, and a row
/// whose used channel has 0 significant bits at a positive bit depth, are
/// left unchanged; and only the bytes [`shift`]'s doc names change.
fn shift_row(
    color_type: u8,
    bit_depth: u8,
    width: u32,
    rowbytes: usize,
    row: &mut [u8],
    sig: &[u8; 5],
)
    ensures
        final(row)@.len() == old(row)@.len(),
        color_type == PALETTE ==> final(row)@ == old(row)@,
        bit_depth > 0 && spec_refused(color_type, bit_depth, sig@) ==> final(row)@ == old(row)@,
        forall|i: int|
            spec_handled(color_type, bit_depth, width, rowbytes, old(row)@.len() as int) <= i
                < old(row)@.len() ==> final(row)@[i] == old(row)@[i],
{
    if color_type == PALETTE {
        return;
    }
    let depth = bit_depth as i32;
    let mut dec = [0i32; 4];
    let mut channels: usize = if color_type & MASK_COLOR != 0 {
        dec[0] = sig[0] as i32;
        dec[1] = sig[1] as i32;
        dec[2] = sig[2] as i32;
        3
    } else {
        dec[0] = sig[3] as i32;
        1
    };
    if color_type & MASK_ALPHA != 0 {
        dec[channels] = sig[4] as i32;
        channels += 1;
    }
    assert(channels == spec_channels(color_type));
    assert(forall|c: int|
        0 <= c < channels ==> #[trigger] dec@[c] == spec_dec(color_type, sig@, c) as i32);
    if depth > 0 {
        if bit_depth < 8 {
            if dec[0] == 0 {
                return;
            }
        } else {
            let mut c = 0;
            while c < channels
                invariant
                    1 <= channels <= 4,
                    channels == spec_channels(color_type),
                    forall|k: int|
                        0 <= k < channels ==> #[trigger] dec@[k] == spec_dec(color_type, sig@, k)
                            as i32,
                    forall|k: int| 0 <= k < c ==> #[trigger] spec_dec(color_type, sig@, k) != 0,
                decreases channels - c,
            {
                if dec[c] == 0 {
                    return;
                }
                c += 1;
            }
        }
    }
    assert(depth == 0 || !spec_refused(color_type, bit_depth, sig@));
    // At most 4 * u32::MAX: no overflow in a u64.
    assert(width as u64 * channels as u64 <= 4 * 0xffff_ffffu64) by (nonlinear_arith)
        requires
            channels <= 4,
    ;
    let wide = width as u64 * channels as u64;
    assert(wide as int == width as int * spec_channels(color_type));
    let ghost r0 = row@;
    if bit_depth < 8 {
        if rowbytes > row.len() {
            return;
        }
        let mask: u32 = if sig[3] == 1 && bit_depth == 2 {
            0x55
        } else if bit_depth == 4 && sig[3] == 3 {
            0x11
        } else {
            0xff
        };
        let d = dec[0];
        if bit_depth > 1 && rowbytes > 512 {
            shift_by_table(row, rowbytes, depth, d, mask);
        } else {
            let mut i = 0;
            while i < rowbytes
                invariant
                    i <= rowbytes,
                    rowbytes <= row@.len(),
                    row@.len() == r0.len(),
                    0 <= d <= 255,
                    0 <= depth <= 255,
                    forall|k: int| i <= k < r0.len() ==> #[trigger] row@[k] == r0[k],
                decreases rowbytes - i,
            {
                let s = replicate(row[i] as u32, depth - d, d, mask);
                row[i] = (s & 0xff) as u8;
                i += 1;
            }
        }
        assert(spec_handled(color_type, bit_depth, width, rowbytes, r0.len() as int) == rowbytes);
    } else if bit_depth == 8 {
        if wide > row.len() as u64 {
            return;
        }
        #[allow(clippy::cast_possible_truncation)]  // wide fits: it is at most row.len()
        let samples = wide as usize;
        let mut i = 0;
        while i < samples
            invariant
                i <= samples,
                samples <= row@.len(),
                samples == wide,
                row@.len() == r0.len(),
                1 <= channels <= 4,
                0 <= depth <= 255,
                forall|k: int| 0 <= k < channels ==> 0 <= #[trigger] dec@[k] <= 255,
                forall|k: int| i <= k < r0.len() ==> #[trigger] row@[k] == r0[k],
            decreases samples - i,
        {
            let d = dec[i % channels];
            let s = replicate(row[i] as u32, depth - d, d, 0xffff_ffff);
            row[i] = (s & 0xff) as u8;
            i += 1;
        }
        assert(spec_handled(color_type, bit_depth, width, rowbytes, r0.len() as int) == i);
    } else {
        if wide > (row.len() / 2) as u64 {
            assert(2 * wide > row@.len());
            return;
        }
        assert(2 * wide <= row@.len());
        #[allow(clippy::cast_possible_truncation)]  // wide fits: it is at most row.len() / 2
        let samples = wide as usize;
        let n = 2 * samples;
        // Never true (the test above), but it shows the compiler that every
        // index below `n` is in the row, so the loop has no bounds checks.
        if n > row.len() {
            return;
        }
        let mut i = 0;
        let mut at = 0;
        while at + 1 < n
            invariant
                at == 2 * i,
                at <= n,
                n == 2 * samples,
                n <= row@.len(),
                samples == wide,
                row@.len() == r0.len(),
                1 <= channels <= 4,
                0 <= depth <= 255,
                forall|k: int| 0 <= k < channels ==> 0 <= #[trigger] dec@[k] <= 255,
                forall|k: int| at <= k < r0.len() ==> #[trigger] row@[k] == r0[k],
            decreases n - at,
        {
            let d = dec[i % channels];
            let v = row[at] as u32 * 256 + row[at + 1] as u32;
            let s = replicate(v, depth - d, d, 0xffff_ffff);
            row[at] = ((s >> 8u32) & 0xff) as u8;
            row[at + 1] = (s & 0xff) as u8;
            i += 1;
            at += 2;
        }
        assert(spec_handled(color_type, bit_depth, width, rowbytes, r0.len() as int) == at);
    }
}

/// The channels [`shift`] counts from the colour type: three for colour
/// or one for gray, and one more for alpha (`PNG_COLOR_MASK_COLOR` is 2,
/// `PNG_COLOR_MASK_ALPHA` 4).
pub open spec fn spec_channels(color_type: u8) -> int {
    (if color_type & 2 != 0 {
        3int
    } else {
        1int
    }) + (if color_type & 4 != 0 {
        1int
    } else {
        0int
    })
}

/// The significant bit count of channel `c`: red, green and blue (or gray),
/// then alpha.
pub open spec fn spec_dec(color_type: u8, sig: Seq<u8>, c: int) -> u8 {
    if color_type & 2 != 0 {
        if c < 3 {
            sig[c]
        } else {
            sig[4]
        }
    } else if c < 1 {
        sig[3]
    } else {
        sig[4]
    }
}

/// A channel the row uses has 0 significant bits: the first channel below
/// 8 bit, any channel from 8 bit up.
pub open spec fn spec_refused(color_type: u8, bit_depth: u8, sig: Seq<u8>) -> bool {
    if bit_depth < 8 {
        spec_dec(color_type, sig, 0) == 0
    } else {
        exists|c: int| 0 <= c < spec_channels(color_type) && spec_dec(color_type, sig, c) == 0
    }
}

/// How many leading bytes [`shift`] may change: `rowbytes` below 8 bit,
/// `width * channels` samples of one or two bytes from 8 bit up, and none
/// when that is more than the row holds.
pub open spec fn spec_handled(
    color_type: u8,
    bit_depth: u8,
    width: u32,
    rowbytes: usize,
    len: int,
) -> int {
    let n = if bit_depth < 8 {
        rowbytes as int
    } else if bit_depth == 8 {
        width * spec_channels(color_type)
    } else {
        2 * (width * spec_channels(color_type))
    };
    if n <= len {
        n
    } else {
        0
    }
}

/// The pixels the write side's alpha transforms change in a row of `len`
/// bytes: all `width` of them when `width` pixels of `px` bytes fit, and
/// none otherwise.
pub open spec fn spec_write_alpha_pixels(width: u32, len: int, px: int) -> int {
    if width * px <= len {
        width as int
    } else {
        0
    }
}

/// `w <= len / n` exactly when `w` blocks of `n` bytes fit in `len` bytes.
proof fn lemma_fits(w: int, len: int, n: int)
    requires
        0 < n,
        0 <= len,
        0 <= w,
    ensures
        (w <= len / n) == (w * n <= len),
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, n);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(len, n);
    assert((len / n) * n == n * (len / n)) by (nonlinear_arith);
    if w <= len / n {
        assert(w * n <= (len / n) * n) by (nonlinear_arith)
            requires
                w <= len / n,
                0 < n,
        ;
    } else {
        assert(w * n >= (len / n) * n + n) by (nonlinear_arith)
            requires
                w >= len / n + 1,
                0 < n,
        ;
    }
}

/// The alpha rows `png_do_write_swap_alpha` and `png_do_write_invert_alpha`
/// handle, in a row of `len` bytes: the pixels to change, the bytes of a
/// pixel and the bytes of one sample. Anything that is not 8 bit is taken to
/// be 16 bit, as upstream does.
///
/// Verified (verus/theorems/WT2.md): `None` for any colour type but GA and
/// RGBA; otherwise the pixel and sample bytes `spec_alpha_pixel` and
/// `spec_sample_bytes` give, and `spec_write_alpha_pixels` pixels, which fit
/// in `len`.
fn alpha_pixels(info: &RowInfo, len: usize) -> (r: Option<(usize, usize, usize)>)
    ensures
        spec_alpha_pixel(info.color_type, info.bit_depth) == 0 <==> r is None,
        r matches Some((m, px, sb)) ==> {
            &&& px == spec_alpha_pixel(info.color_type, info.bit_depth)
            &&& sb == spec_sample_bytes(info.bit_depth)
            &&& px == 2 && sb == 1 || px == 4 || px == 8 && sb == 2
            &&& m == spec_write_alpha_pixels(info.width, len as int, px as int)
            &&& m * px <= len
        },
{
    let samples: usize = if info.color_type == RGB_ALPHA {
        4
    } else if info.color_type == GRAY_ALPHA {
        2
    } else {
        return None;
    };
    let sb: usize = if info.bit_depth == 8 {
        1
    } else {
        2
    };
    let px = samples * sb;
    let width = ux(info.width);
    proof {
        lemma_fits(width as int, len as int, px as int);
    }
    let m = if width <= len / px {
        assert(width * px <= len);
        width
    } else {
        assert(0 * px == 0);
        0
    };
    Some((m, px, sb))
}

/// Byte `i` of a row `f` whose first `m` pixels of `px` bytes are rotated
/// left by `sb` bytes (`rotate_left(sb)`).
pub open spec fn spec_rotated_left(f: Seq<u8>, px: int, sb: int, m: int, i: int) -> u8 {
    if i < m * px {
        if i % px >= px - sb {
            f[i - (px - sb)]
        } else {
            f[i + sb]
        }
    } else {
        f[i]
    }
}

/// `png_do_write_swap_alpha`: ARGB becomes RGBA and AG becomes GA (16 bit
/// samples move whole), for the first `width` pixels. Any other colour type,
/// and a row too short for `width` pixels, is left alone. Updates nothing in
/// `info`.
///
/// Verified (verus/theorems/WT2.md): each of the first
/// `spec_write_alpha_pixels` pixels is rotated left by one sample, and
/// nothing else changes.
pub fn write_swap_alpha(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_alpha_pixel(info.color_type, info.bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_alpha_pixel(info.color_type, info.bit_depth) != 0 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_rotated_left(
                old(row)@,
                spec_alpha_pixel(info.color_type, info.bit_depth),
                spec_sample_bytes(info.bit_depth),
                spec_write_alpha_pixels(
                    info.width,
                    old(row)@.len() as int,
                    spec_alpha_pixel(info.color_type, info.bit_depth),
                ),
                i,
            ),
{
    let (m, px, sb) = match alpha_pixels(info, row.len()) {
        Some(r) => r,
        None => return ,
    };
    let ghost f = row@;
    let mut q = 0usize;
    while q < m
        invariant
            px == spec_alpha_pixel(info.color_type, info.bit_depth),
            px == 2 && sb == 1 || px == 4 || px == 8 && sb == 2,
            sb == spec_sample_bytes(info.bit_depth),
            m == spec_write_alpha_pixels(info.width, f.len() as int, px as int),
            m * px <= f.len() <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            q <= m,
            forall|i: int|
                0 <= i < f.len() ==> #[trigger] row@[i] == if i < q * px {
                    spec_rotated_left(f, px as int, sb as int, m as int, i)
                } else {
                    f[i]
                },
        decreases m - q,
    {
        proof {
            assert((q + 1) * px <= m * px) by (nonlinear_arith)
                requires
                    q < m,
            ;
            assert((q + 1) * px == q * px + px) by (nonlinear_arith);
        }
        let base = q * px;
        // `rotate_left`, spelled out: vstd does not specify it.
        if px == 2 {
            row.swap(base + 1, base);
        } else if px == 4 && sb == 1 {
            let a = row[base];
            row[base] = row[base + 1];
            row[base + 1] = row[base + 2];
            row[base + 2] = row[base + 3];
            row[base + 3] = a;
        } else if px == 4 {
            row.swap(base + 3, base + 1);
            row.swap(base + 2, base);
        } else {
            let a0 = row[base];
            let a1 = row[base + 1];
            row[base] = row[base + 2];
            row[base + 1] = row[base + 3];
            row[base + 2] = row[base + 4];
            row[base + 3] = row[base + 5];
            row[base + 4] = row[base + 6];
            row[base + 5] = row[base + 7];
            row[base + 6] = a0;
            row[base + 7] = a1;
        }
        proof {
            assert forall|i: int| 0 <= i < f.len() implies #[trigger] row@[i] == if i < (q + 1)
                * px {
                spec_rotated_left(f, px as int, sb as int, m as int, i)
            } else {
                f[i]
            } by {
                if base <= i < base + px {
                    crate::transform::lemma_block(i, q as int, px as int);
                }
            }
        }
        q += 1;
    }
}

/// `png_do_write_invert_alpha`: the alpha channel of RGBA and GA becomes
/// `255 - byte` for each of its bytes (so `65535 - V` at 16 bit), for the
/// first `width` pixels. Any other colour type, and a row too short for
/// `width` pixels, is left alone. Updates nothing in `info`.
///
/// Verified (verus/theorems/WT2.md): the alpha bytes of the first
/// `spec_write_alpha_pixels` pixels are complemented, and nothing else
/// changes.
pub fn write_invert_alpha(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_alpha_pixel(info.color_type, info.bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_alpha_pixel(info.color_type, info.bit_depth) != 0 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_alpha_inverted(
                old(row)@,
                spec_alpha_pixel(info.color_type, info.bit_depth),
                spec_sample_bytes(info.bit_depth),
                spec_write_alpha_pixels(
                    info.width,
                    old(row)@.len() as int,
                    spec_alpha_pixel(info.color_type, info.bit_depth),
                ),
                i,
            ),
{
    let (m, px, sb) = match alpha_pixels(info, row.len()) {
        Some(r) => r,
        None => return ,
    };
    let ghost f = row@;
    let mut q = 0usize;
    while q < m
        invariant
            px == spec_alpha_pixel(info.color_type, info.bit_depth),
            px == 2 && sb == 1 || px == 4 || px == 8 && sb == 2,
            sb == spec_sample_bytes(info.bit_depth),
            m == spec_write_alpha_pixels(info.width, f.len() as int, px as int),
            m * px <= f.len() <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            q <= m,
            forall|i: int|
                0 <= i < f.len() ==> #[trigger] row@[i] == if i < q * px {
                    spec_alpha_inverted(f, px as int, sb as int, m as int, i)
                } else {
                    f[i]
                },
        decreases m - q,
    {
        proof {
            assert((q + 1) * px <= m * px) by (nonlinear_arith)
                requires
                    q < m,
            ;
            assert((q + 1) * px == q * px + px) by (nonlinear_arith);
        }
        let last = q * px + px - 1;
        row[last] = 255 - row[last];
        if sb == 2 {
            row[last - 1] = 255 - row[last - 1];
        }
        proof {
            assert forall|i: int| 0 <= i < f.len() implies #[trigger] row@[i] == if i < (q + 1)
                * px {
                spec_alpha_inverted(f, px as int, sb as int, m as int, i)
            } else {
                f[i]
            } by {
                if q * px <= i < q * px + px {
                    crate::transform::lemma_block(i, q as int, px as int);
                }
            }
        }
        q += 1;
    }
}

/// `png_do_write_interlace`: keeps the pixels of a full row that belong to
/// Adam7 `pass` (columns `PASS_START_COL[pass]`, stepping by
/// `PASS_COL_INC[pass]`), packed at the front of `row`. Updates `width` to
/// the pass's width and `rowbytes`. Pass 6 and above leave row and `info`
/// unchanged.
///
/// Pixels of 1, 2 or 4 bits are repacked, the padding bits of a last partial
/// byte zero; any other depth moves `pixel_depth / 8` bytes per pixel, so a
/// depth under 8 that is not 1, 2 or 4 moves nothing but still updates
/// `info`. The width wraps as upstream's 32 bit arithmetic does. A row that
/// does not hold the pass's last pixel is left alone, and so is `info`.
///
/// Verified (verus/theorems/WI1.md): no division by zero and no panic for
/// every row, `info` and `pass`; no byte at or past the pass row's
/// `rowbytes` changes; `info` is updated exactly as above, and the new width
/// is the pass's width whenever the old one is at most `u32::MAX - 7`.
pub fn write_interlace(info: &mut RowInfo, row: &mut [u8], pass: usize)
    ensures
        final(row)@.len() == old(row)@.len(),
        pass >= 6 ==> *final(info) == *old(info) && final(row)@ == old(row)@,
        pass < 6 && !spec_interlace_fits(
            old(row)@.len() as int,
            old(info).width,
            old(info).pixel_depth,
            pass,
        ) ==> *final(info) == *old(info) && final(row)@ == old(row)@,
        pass < 6 ==> forall|i: int|
            spec_rowbytes(old(info).pixel_depth as int, spec_pass_cols(old(info).width, pass)) <= i
                < old(row)@.len() ==> #[trigger] final(row)@[i] == old(row)@[i],
        pass < 6 && spec_interlace_fits(
            old(row)@.len() as int,
            old(info).width,
            old(info).pixel_depth,
            pass,
        ) ==> final(info).width == spec_interlace_width(old(info).width, pass)
            && final(info).rowbytes == spec_row_bytes(
            old(info).pixel_depth as int,
            final(info).width as int,
        ) && final(info).color_type == old(info).color_type && final(info).bit_depth == old(
            info,
        ).bit_depth && final(info).channels == old(info).channels && final(info).pixel_depth == old(
            info,
        ).pixel_depth,
        pass < 6 && spec_interlace_fits(
            old(row)@.len() as int,
            old(info).width,
            old(info).pixel_depth,
            pass,
        ) && old(info).width <= u32::MAX - 7 ==> final(info).width == spec_pass_cols(
            old(info).width,
            pass,
        ),
{
    if pass >= 6 {
        return;
    }
    let start32 = PASS_START_COL[pass];
    let inc32 = PASS_COL_INC[pass];
    proof {
        assert(start32 == spec_start_col()[pass as int] && inc32 == spec_col_inc()[pass as int]);
        assert((inc32 == 2 || inc32 == 4 || inc32 == 8) && start32 < inc32) by {
            if pass == 0 {
            } else if pass == 1 {
            } else if pass == 2 {
            } else if pass == 3 {
            } else if pass == 4 {
            } else {
            }
        }
    }
    let width = info.width;
    let depth = info.pixel_depth;
    let picked = pass_width(width, pass) as usize;
    let start = start32 as usize;
    let inc = inc32 as usize;
    proof {
        lemma_pass_last(width as int, start as int, inc as int, picked as int);
    }
    let last = if picked > 0 {
        start + (picked - 1) * inc
    } else {
        start
    };
    if depth == 1 || depth == 2 || depth == 4 {
        let per_byte = 8 / depth as usize;
        proof {
            lemma_per(depth);
            assert(per_byte == spec_per_byte(depth) && per_byte >= 2);
        }
        if picked > 0 && row.len() <= last / per_byte {
            return;
        }
        interlace_low_depth(row, picked, start, inc, depth);
    } else {
        let pixel_bytes = (depth >> 3) as usize;
        proof {
            assert(depth >> 3u8 <= 31 && depth >> 3u8 == depth / 8) by (bit_vector);
        }
        proof {
            assert((last as u64 + 1) * pixel_bytes as u64 <= 0x1_0000_0000u64 * 31) by (
            nonlinear_arith)
                requires
                    last <= 0xffff_ffff,
                    pixel_bytes <= 31,
            ;
        }
        if picked > 0 && (last as u64 + 1) * pixel_bytes as u64 > row.len() as u64 {
            return;
        }
        // A pixel of no bytes moves nothing.
        if pixel_bytes > 0 {
            interlace_bytes(row, picked, start, inc, pixel_bytes);
        }
    }
    info.width = interlace_width(width, start32, inc32);
    info.rowbytes = row_bytes(depth, info.width);
}

/// Upstream's new width for a pass starting at `start` and stepping by
/// `inc`, wrapping as its 32 bit arithmetic does.
fn interlace_width(width: u32, start: u32, inc: u32) -> (r: u32)
    requires
        inc == 2 || inc == 4 || inc == 8,
        start < inc,
    ensures
        r == ((width + inc - 1 - start) % 0x1_0000_0000) / inc as int,
        width <= u32::MAX - 7 ==> r == spec_count(width as int, start as int, inc as int),
{
    proof {
        lemma_interlace_width(width as int, start as int, inc as int);
    }
    width.wrapping_add(inc).wrapping_sub(1).wrapping_sub(start) / inc
}

/// The pixels of a row `width` wide in `pass` ([`crate::interlace::pass_width`]).
pub open spec fn spec_pass_cols(width: u32, pass: usize) -> int {
    spec_count(width as int, spec_start_col()[pass as int], spec_col_inc()[pass as int])
}

/// The column of the pass's last pixel.
pub open spec fn spec_pass_last(width: u32, pass: usize) -> int {
    spec_start_col()[pass as int] + (spec_pass_cols(width, pass) - 1) * spec_col_inc()[pass as int]
}

/// Whether [`write_interlace`] moves pixels in a row of `len` bytes: the
/// pass has no pixels, or the row holds the byte of its last pixel (all of
/// it, from 8 bits up). A depth under 8 bits other than 1, 2 and 4 always
/// fits: it moves nothing.
pub open spec fn spec_interlace_fits(len: int, width: u32, depth: u8, pass: usize) -> bool {
    spec_pass_cols(width, pass) == 0 || if depth == 1 || depth == 2 || depth == 4 {
        spec_pass_last(width, pass) / spec_per_byte(depth) < len
    } else {
        (spec_pass_last(width, pass) + 1) * (depth / 8) as int <= len
    }
}

/// Upstream's new width, `(width + inc - 1 - start) / inc` in wrapping
/// 32 bit arithmetic.
pub open spec fn spec_interlace_width(width: u32, pass: usize) -> int {
    ((width + spec_col_inc()[pass as int] - 1 - spec_start_col()[pass as int]) % 0x1_0000_0000)
        / spec_col_inc()[pass as int]
}

/// The pass's last pixel is in the row: no more pixels than columns, and
/// `start + (picked - 1) * inc` at most `width - 1`.
proof fn lemma_pass_last(width: int, start: int, inc: int, picked: int)
    requires
        inc == 2 || inc == 4 || inc == 8,
        0 <= start < inc,
        0 <= width <= u32::MAX,
        picked == spec_count(width, start, inc),
    ensures
        0 <= picked <= width,
        picked > 0 ==> start + (picked - 1) * inc <= width - 1,
        picked > 0 ==> picked - 1 <= start + (picked - 1) * inc,
{
    crate::interlace::lemma_count(width, start, inc);
    assert(picked > 0 ==> start + (picked - 1) * inc <= width - 1) by (nonlinear_arith)
        requires
            picked == (width + inc - 1 - start) / inc,
            inc > 0,
            0 <= start < inc,
    ;
    assert(picked > 0 ==> picked - 1 <= start + (picked - 1) * inc) by (nonlinear_arith)
        requires
            inc >= 1,
            start >= 0,
    ;
}

/// The wrapping width is the pass's width when nothing wraps.
proof fn lemma_interlace_width(width: int, start: int, inc: int)
    requires
        inc == 2 || inc == 4 || inc == 8,
        0 <= start < inc,
        0 <= width <= u32::MAX,
    ensures
        width <= u32::MAX - 7 ==> ((width + inc - 1 - start) % 0x1_0000_0000) / inc == spec_count(
            width,
            start,
            inc,
        ),
{
    crate::interlace::lemma_count(width, start, inc);
}

/// [`write_interlace`]'s 1, 2 and 4 bit loop: pixel `start + k * inc`
/// becomes pixel `k`, `picked` of them, repacked from the front of the
/// row.
fn interlace_low_depth(row: &mut [u8], picked: usize, start: usize, inc: usize, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        inc == 2 || inc == 4 || inc == 8,
        start < inc,
        picked > 0 ==> start + (picked - 1) * inc <= u32::MAX,
        picked > 0 ==> picked - 1 <= start + (picked - 1) * inc,
        picked > 0 ==> (start + (picked - 1) * inc) / spec_per_byte(bits) < old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            spec_rowbytes(bits as int, picked as int) <= i < old(row)@.len()
                ==> #[trigger] final(row)@[i] == old(row)@[i],
{
    let ghost f = row@;
    let bits_wide = bits as usize;
    let per_byte = 8 / bits_wide;
    proof {
        assert(1u8 << bits >= 1 && (1u8 << bits) - 1 == spec_mask(bits)) by (bit_vector)
            requires
                bits == 1 || bits == 2 || bits == 4,
        ;
        lemma_per(bits);
    }
    let mask = (1u8 << bits) - 1;
    let ghost last: int = start + (picked - 1) * inc;
    let mut d = 0u8;
    let mut n = 0usize;
    let mut dp = 0usize;
    let mut k = 0usize;
    while k < picked
        invariant
            bits == 1 || bits == 2 || bits == 4,
            bits_wide == bits,
            per_byte == spec_per_byte(bits),
            per_byte * bits_wide == 8,
            inc == 2 || inc == 4 || inc == 8,
            start < inc,
            picked > 0 ==> last == start + (picked - 1) * inc,
            picked > 0 ==> last <= u32::MAX,
            picked > 0 ==> last / (per_byte as int) < f.len(),
            k <= picked,
            n < per_byte,
            k == dp * per_byte + n,
            row@.len() == f.len(),
            forall|i: int|
                spec_rowbytes(bits as int, picked as int) <= i < f.len() ==> #[trigger] row@[i]
                    == f[i],
        decreases picked - k,
    {
        proof {
            assert(start + k * inc <= last) by (nonlinear_arith)
                requires
                    k < picked,
                    last == start + (picked - 1) * inc,
                    inc > 0,
            ;
            assert(k <= start + k * inc) by (nonlinear_arith)
                requires
                    inc >= 1,
            ;
        }
        let i = start + k * inc;
        proof {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(i as int, last as int, per_byte as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(i as int, per_byte as int);
            assert(bits * (i % per_byte + 1) <= 8) by (nonlinear_arith)
                requires
                    i % per_byte < per_byte,
                    per_byte * bits == 8,
            ;
            assert(bits * (n + 1) <= 8) by (nonlinear_arith)
                requires
                    n < per_byte,
                    per_byte * bits == 8,
            ;
        }
        let src_shift = 8 - bits_wide * (i % per_byte + 1);
        let value = (row[i / per_byte] >> src_shift) & mask;
        n += 1;
        d |= value << (8 - bits_wide * n);
        if n == per_byte {
            proof {
                lemma_interlace_dp(
                    k as int,
                    dp as int,
                    per_byte as int,
                    picked as int,
                    i as int,
                    bits,
                );
            }
            row[dp] = d;
            proof {
                assert((dp + 1) * per_byte == dp * per_byte + per_byte) by (nonlinear_arith);
            }
            dp += 1;
            d = 0;
            n = 0;
        }
        k += 1;
    }
    if n != 0 {
        proof {
            lemma_interlace_dp(
                (picked - 1) as int,
                dp as int,
                per_byte as int,
                picked as int,
                last,
                bits,
            );
        }
        row[dp] = d;
    }
}

/// The byte `dp` that [`interlace_low_depth`] writes is in the row and
/// before the pass row's `rowbytes`.
proof fn lemma_interlace_dp(k: int, dp: int, per: int, picked: int, i: int, bits: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        per == spec_per_byte(bits),
        0 <= dp,
        dp * per <= k < picked,
        k <= i,
    ensures
        dp <= i / per,
        dp < spec_rowbytes(bits as int, picked),
{
    lemma_per(bits);
    let b = bits as int;
    assert(dp <= i / per) by (nonlinear_arith)
        requires
            dp * per <= i,
            per > 0,
    ;
    assert(dp < (picked * b + 7) / 8) by (nonlinear_arith)
        requires
            b == 1 || b == 2 || b == 4,
            per * b == 8,
            dp * per < picked,
    ;
}

/// [`write_interlace`]'s loop for whole-byte pixels: the `pixel_bytes`
/// bytes of pixel `start + k * inc` move to pixel `k`, `picked` of them,
/// front to back. Pixel `k` moves to or below where pixel `k + 1` is read
/// from, so a byte is read before it is overwritten.
fn interlace_bytes(row: &mut [u8], picked: usize, start: usize, inc: usize, pixel_bytes: usize)
    requires
        inc == 2 || inc == 4 || inc == 8,
        start < inc,
        pixel_bytes <= 31,
        picked > 0 ==> start + (picked - 1) * inc <= u32::MAX,
        picked > 0 ==> picked - 1 <= start + (picked - 1) * inc,
        picked > 0 ==> (start + (picked - 1) * inc + 1) * pixel_bytes <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            picked * pixel_bytes <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == old(
                row,
            )@[i],
{
    let ghost f = row@;
    let ghost last: int = start + (picked - 1) * inc;
    let mut k = 0usize;
    while k < picked
        invariant
            inc == 2 || inc == 4 || inc == 8,
            start < inc,
            pixel_bytes <= 31,
            picked > 0 ==> last == start + (picked - 1) * inc,
            picked > 0 ==> last <= u32::MAX,
            picked > 0 ==> picked - 1 <= last,
            picked > 0 ==> (last + 1) * pixel_bytes <= f.len(),
            k <= picked,
            row@.len() == f.len(),
            forall|i: int|
                picked * pixel_bytes <= i < f.len() ==> #[trigger] row@[i] == f[i],
        decreases picked - k,
    {
        proof {
            assert(start + k * inc <= last) by (nonlinear_arith)
                requires
                    k < picked,
                    last == start + (picked - 1) * inc,
                    inc > 0,
            ;
            assert((start + k * inc + 1) * pixel_bytes <= (last + 1) * pixel_bytes)
                by (nonlinear_arith)
                requires
                    start + k * inc <= last,
            ;
            assert((k + 1) * pixel_bytes <= picked * pixel_bytes) by (nonlinear_arith)
                requires
                    k < picked,
            ;
            assert(picked * pixel_bytes <= (last + 1) * pixel_bytes) by (nonlinear_arith)
                requires
                    picked - 1 <= last,
            ;
            assert(row.len() <= usize::MAX);
            assert((start + k * inc) * pixel_bytes <= (start + k * inc + 1) * pixel_bytes)
                by (nonlinear_arith)
            ;
            assert(k * pixel_bytes <= (k + 1) * pixel_bytes) by (nonlinear_arith);
        }
        let sp = (start + k * inc) * pixel_bytes;
        let dp = k * pixel_bytes;
        proof {
            assert(sp + pixel_bytes == (start + k * inc + 1) * pixel_bytes) by (nonlinear_arith)
                requires
                    sp == (start + k * inc) * pixel_bytes,
            ;
            assert(dp + pixel_bytes == (k + 1) * pixel_bytes) by (nonlinear_arith)
                requires
                    dp == k * pixel_bytes,
            ;
        }
        let ghost before = row@;
        row.copy_within(sp..sp + pixel_bytes, dp);
        proof {
            assert forall|i: int| picked * pixel_bytes <= i < f.len() implies #[trigger] row@[i]
                == f[i] by {
                assert(row@[i] == before[i]);
            }
        }
        k += 1;
    }
}

/// A significant bit count `png_set_shift` accepts for an image of
/// `bit_depth`: 1 to the bit depth.
pub open spec fn spec_shift_bits_ok(v: u8, bit_depth: u8) -> bool {
    1 <= v <= bit_depth
}

/// `png_set_shift`'s check of `true_bits` for an image of `color_type` and
/// `bit_depth`: every channel the image uses (red, green and blue for a
/// colour type with bit 2, else gray; alpha for one with bit 4) is 1 to
/// the bit depth.
///
/// Verified (verus/theorems/SS1.md): true exactly then.
pub fn shift_valid(color_type: u8, bit_depth: u8, true_bits: &Color8) -> (r: bool)
    ensures
        r == ((if color_type & 2 != 0 {
            spec_shift_bits_ok(true_bits.red, bit_depth) && spec_shift_bits_ok(
                true_bits.green,
                bit_depth,
            ) && spec_shift_bits_ok(true_bits.blue, bit_depth)
        } else {
            spec_shift_bits_ok(true_bits.gray, bit_depth)
        }) && (color_type & 4 != 0 ==> spec_shift_bits_ok(true_bits.alpha, bit_depth))),
{
    let ok = |v: u8| -> (r: bool)
        ensures
            r == spec_shift_bits_ok(v, bit_depth),
        { v != 0 && v <= bit_depth };
    let colour = if color_type & 2 != 0 {
        ok(true_bits.red) && ok(true_bits.green) && ok(true_bits.blue)
    } else {
        ok(true_bits.gray)
    };
    colour && (color_type & 4 == 0 || ok(true_bits.alpha))
}

} // verus!

#[cfg(test)]
#[allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    // The upstream transcriptions keep C's pointer walks.
    clippy::explicit_counter_loop
)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;
    use crate::transform::{read_invert_alpha, read_swap_alpha, unpack, unshift};

    const GRAY: u8 = 0;
    const RGB: u8 = 2;
    const POISON: u8 = 0xA5;

    struct Rng(u64);

    impl Rng {
        fn new(seed: u64) -> Self {
            Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
        }
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, n: u32) -> u32 {
            ((self.next() >> 16) % u64::from(n)) as u32
        }
        fn byte(&mut self) -> u8 {
            (self.next() >> 24) as u8
        }
        fn bytes(&mut self, n: usize) -> Vec<u8> {
            (0..n).map(|_| self.byte()).collect()
        }
        /// Half the time from a tiny alphabet, so zeros and repeats are
        /// common.
        fn row(&mut self, n: usize) -> Vec<u8> {
            if self.byte() & 1 == 1 {
                (0..n).map(|_| self.below(3) as u8).collect()
            } else {
                self.bytes(n)
            }
        }
    }

    fn channels_of(color_type: u8) -> u8 {
        match color_type {
            0 | 3 => 1,
            2 => 3,
            4 => 2,
            _ => 4,
        }
    }

    /// The shape of a row, from first principles (not `row_bytes`).
    fn shape(width: u32, color_type: u8, bit_depth: u8) -> RowInfo {
        shape_ch(width, color_type, bit_depth, channels_of(color_type))
    }

    fn shape_ch(width: u32, color_type: u8, bit_depth: u8, channels: u8) -> RowInfo {
        let pixel_depth = channels.wrapping_mul(bit_depth);
        RowInfo {
            width,
            rowbytes: (width as usize * usize::from(pixel_depth)).div_ceil(8),
            color_type,
            bit_depth,
            channels,
            pixel_depth,
        }
    }

    const WIDTHS: std::ops::RangeInclusive<u32> = 1..=33;

    /// `PNG_ROWBYTES`, transcribed.
    fn rowbytes_macro(pixel_bits: u8, width: u32) -> usize {
        if pixel_bits >= 8 {
            width as usize * (pixel_bits as usize >> 3)
        } else {
            (width as usize * pixel_bits as usize + 7) >> 3
        }
    }

    // ---- Upstream, transcribed statement by statement (libpng 1.6.59). ----

    /// pngwtran.c `png_do_pack`.
    fn c_pack(row_info: &mut RowInfo, row: &mut [u8], bit_depth: u32) {
        if row_info.bit_depth == 8 && row_info.channels == 1 {
            match bit_depth as i32 {
                1 => {
                    let row_width = row_info.width;
                    let mut sp = 0usize;
                    let mut dp = 0usize;
                    let mut mask: i32 = 0x80;
                    let mut v: i32 = 0;
                    for _i in 0..row_width {
                        if row[sp] != 0 {
                            v |= mask;
                        }
                        sp += 1;
                        if mask > 1 {
                            mask >>= 1;
                        } else {
                            mask = 0x80;
                            row[dp] = v as u8;
                            dp += 1;
                            v = 0;
                        }
                    }
                    if mask != 0x80 {
                        row[dp] = v as u8;
                    }
                }
                2 => {
                    let row_width = row_info.width;
                    let mut sp = 0usize;
                    let mut dp = 0usize;
                    let mut shift: u32 = 6;
                    let mut v: i32 = 0;
                    for _i in 0..row_width {
                        let value = row[sp] & 0x03;
                        v |= i32::from(value) << shift;
                        if shift == 0 {
                            shift = 6;
                            row[dp] = v as u8;
                            dp += 1;
                            v = 0;
                        } else {
                            shift -= 2;
                        }
                        sp += 1;
                    }
                    if shift != 6 {
                        row[dp] = v as u8;
                    }
                }
                4 => {
                    let row_width = row_info.width;
                    let mut sp = 0usize;
                    let mut dp = 0usize;
                    let mut shift: u32 = 4;
                    let mut v: i32 = 0;
                    for _i in 0..row_width {
                        let value = row[sp] & 0x0f;
                        v |= i32::from(value) << shift;
                        if shift == 0 {
                            shift = 4;
                            row[dp] = v as u8;
                            dp += 1;
                            v = 0;
                        } else {
                            shift -= 4;
                        }
                        sp += 1;
                    }
                    if shift != 4 {
                        row[dp] = v as u8;
                    }
                }
                _ => {}
            }
            row_info.bit_depth = bit_depth as u8;
            row_info.pixel_depth = (bit_depth * u32::from(row_info.channels)) as u8;
            row_info.rowbytes = rowbytes_macro(row_info.pixel_depth, row_info.width);
        }
    }

    /// pngwtran.c `png_do_shift`. Callers keep every shift under 32.
    fn c_shift(row_info: &RowInfo, row: &mut [u8], bit_depth: &Color8) {
        if row_info.color_type != 3 {
            let mut shift_start = [0i32; 4];
            let mut shift_dec = [0i32; 4];
            let mut channels = 0usize;
            let bd = i32::from(row_info.bit_depth);
            if row_info.color_type & 2 != 0 {
                shift_start[channels] = bd - i32::from(bit_depth.red);
                shift_dec[channels] = i32::from(bit_depth.red);
                channels += 1;
                shift_start[channels] = bd - i32::from(bit_depth.green);
                shift_dec[channels] = i32::from(bit_depth.green);
                channels += 1;
                shift_start[channels] = bd - i32::from(bit_depth.blue);
                shift_dec[channels] = i32::from(bit_depth.blue);
                channels += 1;
            } else {
                shift_start[channels] = bd - i32::from(bit_depth.gray);
                shift_dec[channels] = i32::from(bit_depth.gray);
                channels += 1;
            }
            if row_info.color_type & 4 != 0 {
                shift_start[channels] = bd - i32::from(bit_depth.alpha);
                shift_dec[channels] = i32::from(bit_depth.alpha);
                channels += 1;
            }
            if row_info.bit_depth < 8 {
                let mut bp = 0usize;
                let row_bytes = row_info.rowbytes;
                let mask: u32 = if bit_depth.gray == 1 && row_info.bit_depth == 2 {
                    0x55
                } else if row_info.bit_depth == 4 && bit_depth.gray == 3 {
                    0x11
                } else {
                    0xff
                };
                for _i in 0..row_bytes {
                    let v = u32::from(row[bp]);
                    let mut out = 0u32;
                    let mut j = shift_start[0];
                    while j > -shift_dec[0] {
                        if j > 0 {
                            out |= v << j;
                        } else {
                            out |= (v >> (-j)) & mask;
                        }
                        j -= shift_dec[0];
                    }
                    row[bp] = (out & 0xff) as u8;
                    bp += 1;
                }
            } else if row_info.bit_depth == 8 {
                let mut bp = 0usize;
                let istop = (channels as u32).wrapping_mul(row_info.width);
                for i in 0..istop {
                    let c = (i % channels as u32) as usize;
                    let v = u32::from(row[bp]);
                    let mut out = 0u32;
                    let mut j = shift_start[c];
                    while j > -shift_dec[c] {
                        if j > 0 {
                            out |= v << j;
                        } else {
                            out |= v >> (-j);
                        }
                        j -= shift_dec[c];
                    }
                    row[bp] = (out & 0xff) as u8;
                    bp += 1;
                }
            } else {
                let mut bp = 0usize;
                let istop = (channels as u32).wrapping_mul(row_info.width);
                for i in 0..istop {
                    let c = (i % channels as u32) as usize;
                    let v = (u32::from(row[bp]) << 8) | u32::from(row[bp + 1]);
                    let mut value = 0u32;
                    let mut j = shift_start[c];
                    while j > -shift_dec[c] {
                        if j > 0 {
                            value |= v << j;
                        } else {
                            value |= v >> (-j);
                        }
                        j -= shift_dec[c];
                    }
                    row[bp] = ((value >> 8) & 0xff) as u8;
                    bp += 1;
                    row[bp] = (value & 0xff) as u8;
                    bp += 1;
                }
            }
        }
    }

    /// pngwtran.c `png_do_write_swap_alpha`.
    fn c_write_swap_alpha(row_info: &RowInfo, row: &mut [u8]) {
        let row_width = row_info.width;
        let (mut sp, mut dp) = (0usize, 0usize);
        if row_info.color_type == 6 {
            if row_info.bit_depth == 8 {
                for _i in 0..row_width {
                    let save = row[sp];
                    sp += 1;
                    for _ in 0..3 {
                        row[dp] = row[sp];
                        dp += 1;
                        sp += 1;
                    }
                    row[dp] = save;
                    dp += 1;
                }
            } else {
                for _i in 0..row_width {
                    let save = [row[sp], row[sp + 1]];
                    sp += 2;
                    for _ in 0..6 {
                        row[dp] = row[sp];
                        dp += 1;
                        sp += 1;
                    }
                    row[dp] = save[0];
                    dp += 1;
                    row[dp] = save[1];
                    dp += 1;
                }
            }
        } else if row_info.color_type == 4 {
            if row_info.bit_depth == 8 {
                for _i in 0..row_width {
                    let save = row[sp];
                    sp += 1;
                    row[dp] = row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = save;
                    dp += 1;
                }
            } else {
                for _i in 0..row_width {
                    let save = [row[sp], row[sp + 1]];
                    sp += 2;
                    row[dp] = row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = save[0];
                    dp += 1;
                    row[dp] = save[1];
                    dp += 1;
                }
            }
        }
    }

    /// pngwtran.c `png_do_write_invert_alpha`.
    fn c_write_invert_alpha(row_info: &RowInfo, row: &mut [u8]) {
        let row_width = row_info.width;
        let mut sp = 0usize;
        if row_info.color_type == 6 {
            if row_info.bit_depth == 8 {
                for _i in 0..row_width {
                    sp += 3;
                    let dp = sp;
                    row[dp] = 255 - row[sp];
                    sp += 1;
                }
            } else {
                for _i in 0..row_width {
                    sp += 6;
                    let mut dp = sp;
                    row[dp] = 255 - row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = 255 - row[sp];
                    sp += 1;
                }
            }
        } else if row_info.color_type == 4 {
            if row_info.bit_depth == 8 {
                let mut dp = 0usize;
                for _i in 0..row_width {
                    row[dp] = row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = 255 - row[sp];
                    dp += 1;
                    sp += 1;
                }
            } else {
                for _i in 0..row_width {
                    sp += 2;
                    let mut dp = sp;
                    row[dp] = 255 - row[sp];
                    dp += 1;
                    sp += 1;
                    row[dp] = 255 - row[sp];
                    sp += 1;
                }
            }
        }
    }

    const C_PASS_START: [u32; 7] = [0, 4, 0, 2, 0, 1, 0];
    const C_PASS_INC: [u32; 7] = [8, 8, 4, 4, 2, 2, 1];

    /// pngwutil.c `png_do_write_interlace`.
    fn c_write_interlace(row_info: &mut RowInfo, row: &mut [u8], pass: i32) {
        if pass < 6 {
            let p = pass as usize;
            let row_width = row_info.width;
            match row_info.pixel_depth {
                1 => {
                    let mut dp = 0usize;
                    let mut d: i32 = 0;
                    let mut shift: u32 = 7;
                    let mut i = C_PASS_START[p];
                    while i < row_width {
                        let sp = (i >> 3) as usize;
                        let value = (i32::from(row[sp]) >> (7 - (i & 0x07) as i32)) & 0x01;
                        d |= value << shift;
                        if shift == 0 {
                            shift = 7;
                            row[dp] = d as u8;
                            dp += 1;
                            d = 0;
                        } else {
                            shift -= 1;
                        }
                        i += C_PASS_INC[p];
                    }
                    if shift != 7 {
                        row[dp] = d as u8;
                    }
                }
                2 => {
                    let mut dp = 0usize;
                    let mut shift: u32 = 6;
                    let mut d: i32 = 0;
                    let mut i = C_PASS_START[p];
                    while i < row_width {
                        let sp = (i >> 2) as usize;
                        let value = (i32::from(row[sp]) >> ((3 - (i & 0x03) as i32) << 1)) & 0x03;
                        d |= value << shift;
                        if shift == 0 {
                            shift = 6;
                            row[dp] = d as u8;
                            dp += 1;
                            d = 0;
                        } else {
                            shift -= 2;
                        }
                        i += C_PASS_INC[p];
                    }
                    if shift != 6 {
                        row[dp] = d as u8;
                    }
                }
                4 => {
                    let mut dp = 0usize;
                    let mut shift: u32 = 4;
                    let mut d: i32 = 0;
                    let mut i = C_PASS_START[p];
                    while i < row_width {
                        let sp = (i >> 1) as usize;
                        let value = (i32::from(row[sp]) >> ((1 - (i & 0x01) as i32) << 2)) & 0x0f;
                        d |= value << shift;
                        if shift == 0 {
                            shift = 4;
                            row[dp] = d as u8;
                            dp += 1;
                            d = 0;
                        } else {
                            shift -= 4;
                        }
                        i += C_PASS_INC[p];
                    }
                    if shift != 4 {
                        row[dp] = d as u8;
                    }
                }
                _ => {
                    let mut dp = 0usize;
                    let pixel_bytes = (row_info.pixel_depth >> 3) as usize;
                    let mut i = C_PASS_START[p];
                    while i < row_width {
                        let sp = i as usize * pixel_bytes;
                        if dp != sp {
                            row.copy_within(sp..sp + pixel_bytes, dp);
                        }
                        dp += pixel_bytes;
                        i += C_PASS_INC[p];
                    }
                }
            }
            row_info.width = (row_info.width + C_PASS_INC[p] - 1 - C_PASS_START[p]) / C_PASS_INC[p];
            row_info.rowbytes = rowbytes_macro(row_info.pixel_depth, row_info.width);
        }
    }

    // ---- The harness. ----

    /// Runs `ours` and `theirs` on copies of `input` followed by poison, and
    /// checks they agree on the info and on every byte, and that nothing
    /// past `input` was written.
    fn agree(
        ctx: &str,
        info: RowInfo,
        input: &[u8],
        ours: impl FnOnce(&mut RowInfo, &mut [u8]),
        theirs: impl FnOnce(&mut RowInfo, &mut [u8]),
    ) {
        let mut buf = input.to_vec();
        buf.extend([POISON; 5]);
        let mut want = buf.clone();
        let mut want_info = info;
        theirs(&mut want_info, &mut want);
        let mut got_info = info;
        ours(&mut got_info, &mut buf);
        assert_eq!(got_info, want_info, "{ctx}: row info");
        assert_eq!(buf, want, "{ctx}: row bytes");
        assert!(
            buf[input.len()..].iter().all(|&b| b == POISON),
            "{ctx}: bytes past the row written"
        );
    }

    /// The row and the info come back as they went in, given `input` and 64
    /// more bytes of room.
    fn unchanged(ctx: &str, info: RowInfo, input: &[u8], f: impl FnOnce(&mut RowInfo, &mut [u8])) {
        let mut buf = input.to_vec();
        buf.extend([POISON; 64]);
        let before = buf.clone();
        let mut got = info;
        f(&mut got, &mut buf);
        assert_eq!(got, info, "{ctx}: row info");
        assert_eq!(buf, before, "{ctx}: row bytes");
    }

    // ---- pack ----

    #[test]
    fn pack_matches_upstream() {
        let mut rng = Rng::new(101);
        for ct in [GRAY, PALETTE] {
            for bd in [1u8, 2, 4] {
                for w in WIDTHS.chain([64, 100, 257]) {
                    for _ in 0..6 {
                        let info = shape(w, ct, 8);
                        let input = rng.row(w as usize);
                        agree(
                            &format!("ct {ct} bd {bd} w {w}"),
                            info,
                            &input,
                            |i, r| pack(i, r, bd),
                            |i, r| c_pack(i, r, u32::from(bd)),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn pack_then_unpack_gives_back_the_masked_samples() {
        let mut rng = Rng::new(102);
        for bd in [1u8, 2, 4] {
            for w in 1..=17u32 {
                let input = rng.row(w as usize);
                let mut row = input.clone();
                let mut info = shape(w, GRAY, 8);
                pack(&mut info, &mut row, bd);
                assert_eq!(info, shape(w, GRAY, bd), "bd {bd} w {w}");
                // The padding bits of the last byte are zero.
                let used = (w as usize * usize::from(bd)) % 8;
                if used != 0 {
                    let last = row[info.rowbytes - 1];
                    assert_eq!(last & (0xff >> used), 0, "bd {bd} w {w} padding");
                }
                unpack(&mut info, &mut row);
                let want: Vec<u8> = input
                    .iter()
                    .map(|&s| {
                        if bd == 1 {
                            u8::from(s != 0)
                        } else {
                            s & ((1 << bd) - 1)
                        }
                    })
                    .collect();
                assert_eq!(&row[..w as usize], &want[..], "bd {bd} w {w}");
            }
        }
    }

    #[test]
    fn pack_to_another_depth_only_relabels_the_row() {
        let mut rng = Rng::new(103);
        for bd in [0u8, 3, 5, 6, 7, 8, 9, 16, 32, 255] {
            for w in [1u32, 2, 7, 8, 9, 17] {
                let info = shape(w, GRAY, 8);
                let input = rng.bytes(w as usize);
                agree(
                    &format!("bd {bd} w {w}"),
                    info,
                    &input,
                    |i, r| pack(i, r, bd),
                    |i, r| c_pack(i, r, u32::from(bd)),
                );
                let mut row = input.clone();
                let mut got = info;
                pack(&mut got, &mut row, bd);
                assert_eq!(row, input);
                assert_eq!(got.bit_depth, bd);
                assert_eq!(got.pixel_depth, bd);
                assert_eq!(got.rowbytes, rowbytes_macro(bd, w));
            }
        }
    }

    #[test]
    fn pack_leaves_other_rows_alone() {
        let mut rng = Rng::new(104);
        for (ct, bd, ch) in [
            (GRAY, 16u8, 1u8),
            (GRAY, 4, 1),
            (GRAY, 1, 1),
            (GRAY_ALPHA, 8, 2),
            (RGB, 8, 3),
            (RGB_ALPHA, 8, 4),
            (GRAY, 8, 2),
        ] {
            for target in [1u8, 2, 4] {
                let info = shape_ch(9, ct, bd, ch);
                let input = rng.bytes(info.rowbytes);
                unchanged(&format!("ct {ct} bd {bd} ch {ch}"), info, &input, |i, r| {
                    pack(i, r, target);
                });
            }
        }
        // A row shorter than its width.
        for target in [1u8, 2, 4] {
            let info = shape(9, GRAY, 8);
            let input = rng.bytes(9);
            let mut row = input.clone();
            let mut got = info;
            pack(&mut got, &mut row[..8], target);
            assert_eq!((got, &row), (info, &input), "short, target {target}");
        }
    }

    // ---- shift ----

    /// Significant bits from 1 to the depth plus 3, so shifts of both signs
    /// occur and none reaches 32.
    fn sig_for(rng: &mut Rng, bd: u8) -> Color8 {
        let mut s = || 1 + rng.below(u32::from(bd) + 3) as u8;
        Color8 {
            red: s(),
            green: s(),
            blue: s(),
            gray: s(),
            alpha: s(),
        }
    }

    #[test]
    fn shift_matches_upstream() {
        let mut rng = Rng::new(105);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA, 1, 5, 7] {
            for bd in [1u8, 2, 3, 4, 8, 10, 12, 16] {
                for w in WIDTHS {
                    for round in 0..6 {
                        let info = if bd < 8 {
                            // Upstream's low-depth path is written for gray.
                            shape_ch(w, ct, bd, 1)
                        } else {
                            shape(w, ct, bd)
                        };
                        let mut sig = sig_for(&mut rng, bd);
                        // The special masks.
                        if round == 0 && bd == 2 {
                            sig.gray = 1;
                        }
                        if round == 0 && bd == 4 {
                            sig.gray = 3;
                        }
                        let n = if bd >= 8 {
                            w as usize * usize::from(channels_of(ct)) * usize::from(bd).div_ceil(8)
                        } else {
                            info.rowbytes
                        };
                        let input = rng.row(n);
                        agree(
                            &format!("ct {ct} bd {bd} w {w} sig {sig:?}"),
                            info,
                            &input,
                            |i, r| shift(i, r, &sig),
                            |i, r| c_shift(i, r, &sig),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn shift_of_long_low_depth_rows_matches_upstream() {
        // Rows past 512 bytes take shift_by_table (#96): every significant
        // bit count from 1 to the depth plus 3, around the threshold.
        let mut rng = Rng::new(96);
        for bd in [1u8, 2, 3, 4] {
            for w in [1023u32, 1024, 1025, 1366, 2048, 2049, 2052, 4096, 8191] {
                for gray in 1..=bd + 3 {
                    let info = shape_ch(w, GRAY, bd, 1);
                    let sig = Color8 {
                        red: 1,
                        green: 1,
                        blue: 1,
                        gray,
                        alpha: 1,
                    };
                    let input = rng.row(info.rowbytes);
                    agree(
                        &format!("bd {bd} w {w} sig {gray}"),
                        info,
                        &input,
                        |i, r| shift(i, r, &sig),
                        |i, r| c_shift(i, r, &sig),
                    );
                }
            }
        }
    }

    #[test]
    fn shift_of_a_zero_depth_row_clears_every_byte() {
        let mut rng = Rng::new(106);
        let info = RowInfo {
            rowbytes: 7,
            ..shape_ch(9, GRAY, 0, 1)
        };
        let sig = sig_for(&mut rng, 4);
        let input = rng.bytes(7);
        agree(
            "bd 0",
            info,
            &input,
            |i, r| shift(i, r, &sig),
            |i, r| c_shift(i, r, &sig),
        );
        let mut row = input.clone();
        shift(&info, &mut row, &sig);
        assert_eq!(row, vec![0; 7]);
        // With no significant bits too: upstream's loop never runs.
        let none = Color8::default();
        let mut row = input;
        shift(&info, &mut row, &none);
        assert_eq!(row, vec![0; 7]);
    }

    #[test]
    fn shift_spreads_the_significant_bits_over_the_sample() {
        // 3 significant bits of 5 (0b101) in 4, 8 and 16 bit rows.
        let sig = Color8 {
            gray: 3,
            ..Color8::default()
        };
        let mut row = vec![0x55];
        shift(&shape(2, GRAY, 4), &mut row, &sig);
        assert_eq!(row, [0xbb]);
        let mut row = vec![5];
        shift(&shape(1, GRAY, 8), &mut row, &sig);
        assert_eq!(row, [0b1011_0110]);
        let mut row = vec![0, 5];
        shift(&shape(1, GRAY, 16), &mut row, &sig);
        assert_eq!(row, [0b1011_0110, 0b1101_1011]);
        // 1 significant bit of a 2 bit row: 0b01 becomes 0b11.
        let sig = Color8 {
            gray: 1,
            ..Color8::default()
        };
        let mut row = vec![0x55];
        shift(&shape(4, GRAY, 2), &mut row, &sig);
        assert_eq!(row, [0xff]);
    }

    #[test]
    fn shift_then_unshift_gives_back_the_samples() {
        let mut rng = Rng::new(107);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for bd in [8u8, 16] {
                for w in 1..=17u32 {
                    let info = shape(w, ct, bd);
                    let mut s = || 1 + rng.below(u32::from(bd)) as u8;
                    let sig = Color8 {
                        red: s(),
                        green: s(),
                        blue: s(),
                        gray: s(),
                        alpha: s(),
                    };
                    let per: Vec<u8> = match ct {
                        GRAY => vec![sig.gray],
                        RGB => vec![sig.red, sig.green, sig.blue],
                        GRAY_ALPHA => vec![sig.gray, sig.alpha],
                        _ => vec![sig.red, sig.green, sig.blue, sig.alpha],
                    };
                    let count = w as usize * per.len();
                    let samples: Vec<u32> = (0..count)
                        .map(|k| rng.below(1 << per[k % per.len()]))
                        .collect();
                    let mut row: Vec<u8> = samples
                        .iter()
                        .flat_map(|&v| {
                            if bd == 8 {
                                vec![v as u8]
                            } else {
                                (v as u16).to_be_bytes().to_vec()
                            }
                        })
                        .collect();
                    shift(&info, &mut row, &sig);
                    unshift(&info, &mut row, &sig);
                    let back: Vec<u32> = if bd == 8 {
                        row.iter().map(|&b| u32::from(b)).collect()
                    } else {
                        row.chunks(2)
                            .map(|p| u32::from(u16::from_be_bytes([p[0], p[1]])))
                            .collect()
                    };
                    assert_eq!(back, samples, "ct {ct} bd {bd} w {w} sig {sig:?}");
                }
            }
        }
    }

    #[test]
    fn shift_with_no_significant_bits_leaves_the_row_alone() {
        let mut rng = Rng::new(108);
        for (ct, bd) in [
            (GRAY, 8u8),
            (GRAY, 16),
            (GRAY, 4),
            (RGB, 8),
            (RGB_ALPHA, 16),
            (GRAY_ALPHA, 8),
            (RGB, 4),
            (GRAY_ALPHA, 4),
        ] {
            for zero in 0..5 {
                let mut sig = Color8 {
                    red: 1,
                    green: 1,
                    blue: 1,
                    gray: 1,
                    alpha: 1,
                };
                match zero {
                    0 => sig.red = 0,
                    1 => sig.green = 0,
                    2 => sig.blue = 0,
                    3 => sig.gray = 0,
                    _ => sig.alpha = 0,
                }
                // Under 8 bit only the first channel is used.
                let used = match ct {
                    GRAY => zero == 3,
                    RGB if bd < 8 => zero == 0,
                    RGB => zero < 3,
                    GRAY_ALPHA if bd < 8 => zero == 3,
                    GRAY_ALPHA => zero >= 3,
                    _ => zero != 3,
                };
                let info = if bd < 8 {
                    shape_ch(9, ct, bd, 1)
                } else {
                    shape(9, ct, bd)
                };
                let input = rng.bytes(info.rowbytes);
                let ctx = format!("ct {ct} bd {bd} zero {zero}");
                if used {
                    unchanged(&ctx, info, &input, |i, r| shift(i, r, &sig));
                } else {
                    agree(
                        &ctx,
                        info,
                        &input,
                        |i, r| shift(i, r, &sig),
                        |i, r| c_shift(i, r, &sig),
                    );
                    let mut row = input.clone();
                    shift(&info, &mut row, &sig);
                    assert_ne!(row, input, "{ctx}: not shifted");
                }
            }
        }
    }

    #[test]
    fn replicate_handles_shifts_of_32_or_more_and_the_edges() {
        // A 255 bit "depth" takes the 16 bit path; 1 significant bit makes
        // the first shift 254. Shifts 254 to 32 give 0, 31 to 1 the high
        // bits, and the shift of 0 the low one.
        assert_eq!(replicate(1, 254, 1, u32::MAX), 0xffff_ffff);
        assert_eq!(replicate(1, 254, 2, u32::MAX), 0x5555_5555);
        // Shifts of 40 left and 38 right both lose every bit; 1 left keeps it.
        assert_eq!(replicate(4, 40, 39, u32::MAX), 8);
        assert_eq!(replicate(0x8000_0000, 1, 34, u32::MAX), 0);
        // No step at all: nothing, rather than a loop without end.
        assert_eq!(replicate(3, 5, 0, u32::MAX), 0);
        assert_eq!(replicate(3, 5, -1, u32::MAX), 0);
        assert_eq!(replicate(0x8000_0000, -40, 50, u32::MAX), 0);
        assert_eq!(replicate(0x8000_0000, -31, 50, u32::MAX), 1);
        assert_eq!(replicate(3, 0, 0, u32::MAX), 0);
        assert_eq!(replicate(0xff, -1, 3, 0x11), 0x11);
        assert_eq!(replicate(0x0f, 3, 2, 0xff), 0x7f);
    }

    #[test]
    fn shift_leaves_palette_and_short_rows_alone() {
        let mut rng = Rng::new(109);
        let sig = Color8 {
            red: 1,
            green: 1,
            blue: 1,
            gray: 1,
            alpha: 1,
        };
        for bd in [1u8, 2, 4, 8] {
            let info = shape(9, PALETTE, bd);
            let input = rng.bytes(info.rowbytes);
            unchanged("palette", info, &input, |i, r| shift(i, r, &sig));
        }
        for (ct, bd) in [
            (GRAY, 2u8),
            (GRAY, 8),
            (RGB, 8),
            (RGB_ALPHA, 16),
            (GRAY, 16),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            let mut row = input.clone();
            shift(&info, &mut row[..input.len() - 1], &sig);
            assert_eq!(row, input, "ct {ct} bd {bd}");
        }
    }

    // ---- swap and invert alpha ----

    #[test]
    fn alpha_transforms_match_upstream() {
        let mut rng = Rng::new(110);
        for ct in [GRAY, RGB, PALETTE, GRAY_ALPHA, RGB_ALPHA, 1, 5, 7] {
            for bd in [1u8, 2, 4, 8, 16] {
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    // Room for the widest reading: 8 bytes a pixel.
                    let input = rng.bytes(w as usize * 8);
                    let ctx = format!("ct {ct} bd {bd} w {w}");
                    agree(
                        &ctx,
                        info,
                        &input,
                        |i, r| write_swap_alpha(i, r),
                        |i, r| c_write_swap_alpha(i, r),
                    );
                    agree(
                        &ctx,
                        info,
                        &input,
                        |i, r| write_invert_alpha(i, r),
                        |i, r| c_write_invert_alpha(i, r),
                    );
                }
            }
        }
    }

    #[test]
    fn alpha_transforms_undo_the_read_side() {
        let mut rng = Rng::new(111);
        for ct in [GRAY_ALPHA, RGB_ALPHA] {
            for bd in [8u8, 16] {
                for w in 1..=17u32 {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let mut row = input.clone();
                    read_swap_alpha(&info, &mut row);
                    assert_ne!(row, input, "ct {ct} bd {bd} w {w}: no swap");
                    write_swap_alpha(&info, &mut row);
                    assert_eq!(row, input, "ct {ct} bd {bd} w {w} swap");
                    read_invert_alpha(&info, &mut row);
                    write_invert_alpha(&info, &mut row);
                    assert_eq!(row, input, "ct {ct} bd {bd} w {w} invert");
                    // Only the alpha bytes change, to their complement.
                    write_invert_alpha(&info, &mut row);
                    let px = usize::from(info.pixel_depth / 8);
                    let sb = usize::from(bd / 8);
                    for (k, (&a, &b)) in row.iter().zip(&input).enumerate() {
                        let want = if k % px >= px - sb { 255 - b } else { b };
                        assert_eq!(a, want, "ct {ct} bd {bd} w {w} byte {k}");
                    }
                }
            }
        }
    }

    #[test]
    fn alpha_transforms_leave_short_rows_alone() {
        let mut rng = Rng::new(112);
        for ct in [GRAY_ALPHA, RGB_ALPHA] {
            for bd in [8u8, 16] {
                let info = shape(9, ct, bd);
                let input = rng.bytes(info.rowbytes);
                let mut row = input.clone();
                write_swap_alpha(&info, &mut row[..input.len() - 1]);
                assert_eq!(row, input, "swap ct {ct} bd {bd}");
                write_invert_alpha(&info, &mut row[..input.len() - 1]);
                assert_eq!(row, input, "invert ct {ct} bd {bd}");
            }
        }
        let huge = RowInfo {
            width: u32::MAX,
            ..shape(1, RGB_ALPHA, 16)
        };
        let mut row = vec![1u8; 16];
        write_swap_alpha(&huge, &mut row);
        write_invert_alpha(&huge, &mut row);
        assert_eq!(row, vec![1u8; 16]);
    }

    // ---- filler ----

    #[test]
    fn strip_filler_drops_the_filler_side() {
        let mut rng = Rng::new(113);
        for (ct, ch) in [(GRAY, 2u8), (RGB, 4)] {
            for bd in [8u8, 16] {
                for w in 1..=17u32 {
                    for after in [true, false] {
                        let info = shape_ch(w, ct, bd, ch);
                        let input = rng.bytes(info.rowbytes);
                        let mut got = input.clone();
                        let mut got_info = info;
                        strip_filler(&mut got_info, &mut got, after);
                        // From first principles: the kept samples.
                        let sb = usize::from(bd / 8);
                        let px = usize::from(ch) * sb;
                        let kept: Vec<u8> = input
                            .chunks(px)
                            .flat_map(|p| {
                                if after {
                                    p[..px - sb].to_vec()
                                } else {
                                    p[sb..].to_vec()
                                }
                            })
                            .collect();
                        let ctx = format!("ct {ct} bd {bd} w {w} after {after}");
                        assert_eq!(&got[..kept.len()], &kept[..], "{ctx}");
                        assert_eq!(got_info, shape_ch(w, ct, bd, ch - 1), "{ctx}");
                    }
                }
            }
        }
    }

    // ---- interlace ----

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
    fn write_interlace_matches_upstream() {
        let mut rng = Rng::new(114);
        for depth in [1u8, 2, 4, 8, 16, 24, 32, 48, 64, 0, 3, 5, 12, 20] {
            for pass in 0..8usize {
                for w in (0..=40u32).chain([63, 64, 65, 129]) {
                    for _ in 0..3 {
                        let info = RowInfo {
                            width: w,
                            rowbytes: rowbytes_macro(depth, w),
                            color_type: GRAY,
                            bit_depth: depth,
                            channels: 1,
                            pixel_depth: depth,
                        };
                        let n = rowbytes_macro(depth.max(8), w);
                        let input = rng.bytes(n);
                        agree(
                            &format!("depth {depth} pass {pass} w {w}"),
                            info,
                            &input,
                            |i, r| write_interlace(i, r, pass),
                            |i, r| c_write_interlace(i, r, pass as i32),
                        );
                    }
                }
            }
        }
    }

    /// Pixel `i` of a packed row of `depth` bits.
    fn pixel(row: &[u8], i: usize, depth: usize) -> Vec<u8> {
        if depth >= 8 {
            let n = depth / 8;
            row[i * n..(i + 1) * n].to_vec()
        } else {
            let at = i * depth;
            vec![(row[at / 8] >> (8 - depth - at % 8)) & ((1 << depth) - 1)]
        }
    }

    #[test]
    fn write_interlace_keeps_the_pixels_of_the_pass() {
        let mut rng = Rng::new(115);
        for depth in [1u8, 2, 4, 8, 24, 64] {
            let d = usize::from(depth);
            for pass in 0..6usize {
                for w in 1..=25u32 {
                    let info = shape_ch(w, GRAY, depth, 1);
                    let input = rng.bytes(info.rowbytes);
                    let want: Vec<Vec<u8>> = (0..w as usize)
                        .filter(|&x| (0..8).any(|y| PATTERN[y][x % 8] == pass))
                        .map(|x| pixel(&input, x, d))
                        .collect();
                    let mut row = input.clone();
                    let mut got = info;
                    write_interlace(&mut got, &mut row, pass);
                    let ctx = format!("depth {depth} pass {pass} w {w}");
                    assert_eq!(got.width as usize, want.len(), "{ctx}");
                    assert_eq!(got.width, crate::interlace::pass_width(w, pass), "{ctx}");
                    assert_eq!(got.rowbytes, rowbytes_macro(depth, got.width), "{ctx}");
                    for (k, px) in want.iter().enumerate() {
                        assert_eq!(&pixel(&row, k, d), px, "{ctx} pixel {k}");
                    }
                    let used = (want.len() * d) % 8;
                    if d < 8 && used != 0 {
                        assert_eq!(row[got.rowbytes - 1] & (0xff >> used), 0, "{ctx} padding");
                    }
                }
            }
        }
    }

    #[test]
    fn write_interlace_leaves_the_last_pass_and_short_rows_alone() {
        let mut rng = Rng::new(116);
        for depth in [1u8, 2, 4, 8, 32] {
            let info = shape_ch(19, GRAY, depth, 1);
            let input = rng.bytes(info.rowbytes);
            for pass in [6usize, 7, usize::MAX] {
                unchanged(
                    &format!("depth {depth} pass {pass}"),
                    info,
                    &input,
                    |i, r| {
                        write_interlace(i, r, pass);
                    },
                );
            }
        }
        for depth in [1u8, 2, 4, 8, 32] {
            for w in 1..=19u32 {
                let info = shape_ch(w, GRAY, depth, 1);
                let input = rng.bytes(info.rowbytes);
                for pass in 0..6usize {
                    let start = PASS_START_COL[pass] as usize;
                    let inc = PASS_COL_INC[pass] as usize;
                    if start >= w as usize {
                        continue;
                    }
                    // The last pixel of the pass, and the bytes up to it.
                    let last = w as usize - 1 - (w as usize - 1 - start) % inc;
                    let need = if depth < 8 {
                        last * usize::from(depth) / 8 + 1
                    } else {
                        (last + 1) * usize::from(depth / 8)
                    };
                    let ctx = format!("depth {depth} w {w} pass {pass}");
                    let mut row = input.clone();
                    let mut got = info;
                    write_interlace(&mut got, &mut row[..need - 1], pass);
                    assert_eq!((got, &row), (info, &input), "{ctx}");
                    // Exactly enough is enough.
                    let mut row = input.clone();
                    let mut got = info;
                    write_interlace(&mut got, &mut row[..need], pass);
                    assert_eq!(got.width, crate::interlace::pass_width(w, pass), "{ctx}");
                }
            }
        }
    }

    #[test]
    fn write_interlace_of_a_row_with_no_pass_pixels_only_sets_the_width() {
        for depth in [1u8, 2, 4, 8, 24] {
            for pass in [1usize, 3, 5] {
                let w = PASS_START_COL[pass];
                let info = shape_ch(w, GRAY, depth, 1);
                let mut row: Vec<u8> = Vec::new();
                let mut got = info;
                write_interlace(&mut got, &mut row, pass);
                assert_eq!(got.width, 0, "depth {depth} pass {pass}");
                assert_eq!(got.rowbytes, 0, "depth {depth} pass {pass}");
            }
        }
        // The width wraps as upstream's 32 bit arithmetic does.
        let mut got = shape_ch(u32::MAX, GRAY, 0, 1);
        write_interlace(&mut got, &mut [], 0);
        assert_eq!(got.width, 0);
    }

    #[test]
    fn write_interlace_at_the_largest_widths() {
        let mut rng = Rng::new(117);
        for w in u32::MAX - 9..=u32::MAX {
            for pass in 0..6usize {
                let start = PASS_START_COL[pass];
                let inc = PASS_COL_INC[pass];
                let ctx = format!("w {w} pass {pass}");
                // A depth that moves nothing: only the width changes.
                let mut got = shape_ch(w, GRAY, 0, 1);
                write_interlace(&mut got, &mut [], pass);
                let upstream = w.wrapping_add(inc).wrapping_sub(1).wrapping_sub(start) / inc;
                assert_eq!(got.width, upstream, "{ctx}");
                if w <= u32::MAX - 7 {
                    assert_eq!(got.width, crate::interlace::pass_width(w, pass), "{ctx}");
                }
                // A row far short of the last pixel is left alone.
                for depth in [1u8, 2, 4, 8, 64] {
                    let info = shape_ch(w, GRAY, depth, 1);
                    let input = rng.bytes(64);
                    let mut row = input.clone();
                    let mut got = info;
                    write_interlace(&mut got, &mut row, pass);
                    assert_eq!((got, &row), (info, &input), "{ctx} depth {depth}");
                }
            }
        }
    }

    #[test]
    fn shift_valid_is_the_fences() {
        // The fence's earlier check in set_shift.
        let c_invalid = |color_type: u8, depth: u8, t: &Color8| {
            let bad = |v: u8| v == 0 || v > depth;
            let mut invalid = if color_type & 2 != 0 {
                bad(t.red) || bad(t.green) || bad(t.blue)
            } else {
                bad(t.gray)
            };
            if color_type & 4 != 0 && bad(t.alpha) {
                invalid = true;
            }
            invalid
        };
        let mut checked = 0;
        for color_type in [0u8, 2, 3, 4, 6, 7] {
            for depth in [0u8, 1, 2, 4, 8, 16] {
                let values = [
                    0u8,
                    1,
                    depth.saturating_sub(1),
                    depth,
                    depth + 1,
                    8,
                    16,
                    17,
                    255,
                ];
                for &red in &values {
                    for &green in &values {
                        for &blue in &values {
                            for &gray in &values {
                                for &alpha in &values {
                                    let t = Color8 {
                                        red,
                                        green,
                                        blue,
                                        gray,
                                        alpha,
                                    };
                                    assert_eq!(
                                        shift_valid(color_type, depth, &t),
                                        !c_invalid(color_type, depth, &t),
                                        "{color_type} {depth} {t:?}"
                                    );
                                    checked += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(checked, 36 * 9 * 9 * 9 * 9 * 9);
    }
}
