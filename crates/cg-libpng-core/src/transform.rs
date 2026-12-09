//! The per-row pixel transforms of the read side, each working in place on
//! one row's bytes (without the filter byte).
//!
//! Upstream: `png_do_unpack`, `png_do_unshift`, `png_do_scale_16_to_8`,
//! `png_do_chop`, `png_do_read_swap_alpha`, `png_do_read_invert_alpha`,
//! `png_do_gray_to_rgb`, `png_do_expand_palette`, `png_do_expand`,
//! `png_do_expand_16`, `png_do_read_filler` and `png_do_read_intrapixel` in
//! pngrtran.c; `png_do_invert`, `png_do_swap`, `png_do_packswap`,
//! `png_do_strip_channel` and `png_do_bgr` in pngtrans.c;
//! `png_do_write_intrapixel` in pngwrite.c.
//!
//! The functions that widen a row (`unpack`, `expand*`, `gray_to_rgb`) work
//! from the last pixel to the first, so `row` must be as long as the widest
//! result, as libpng's row buffer is. A row too short for what upstream would
//! write is left unchanged.
//!
//! `spread`, `widen`, `unpack`, `row_bytes` and `ux` are verified
//! (verus/theorems/DZ1.md), and so are `expand_palette` and its table
//! lookups (verus/theorems/TB1.md), `scale_16_to_8`, `chop`,
//! `expand_16`, `invert`, `swap` and `packswap` (verus/theorems/RT1.md),
//! `read_swap_alpha`, `read_invert_alpha`, `gray_to_rgb` and `bgr`
//! (verus/theorems/RT2.md), `unshift` and `strip_channel`
//! (verus/theorems/RT3.md), `expand` (verus/theorems/RT4.md), and
//! `read_filler` and `intrapixel` (verus/theorems/RT6.md): every function
//! in this file.

use vstd::prelude::*;

use crate::info::{Color, Color8, Color16};

verus! {

const GRAY: u8 = 0;
const RGB: u8 = 2;
const PALETTE: u8 = 3;
const GRAY_ALPHA: u8 = 4;
const RGB_ALPHA: u8 = 6;
/// `PNG_COLOR_MASK_COLOR`.
const MASK_COLOR: u8 = 2;

/// `png_row_info`: the shape of the row being transformed. The functions
/// below update it as upstream does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowInfo {
    pub width: u32,
    pub rowbytes: usize,
    pub color_type: u8,
    pub bit_depth: u8,
    pub channels: u8,
    pub pixel_depth: u8,
}

pub(crate) fn ux(v: u32) -> (r: usize)
    ensures
        r == v,
{
    v as usize
}

/// `PNG_ROWBYTES`, saturating at `usize::MAX`.
pub open spec fn spec_row_bytes(pixel_depth: int, width: int) -> int {
    if pixel_depth >= 8 {
        spec_sat(width * (pixel_depth / 8))
    } else {
        spec_sat(spec_sat(width * pixel_depth) + 7) / 8
    }
}

/// `n`, or `usize::MAX` where it does not fit.
pub open spec fn spec_sat(n: int) -> int {
    if n > usize::MAX {
        usize::MAX as int
    } else {
        n
    }
}

/// `PNG_ROWBYTES`: the bytes of a row of `width` pixels of `pixel_depth`
/// bits each.
pub fn row_bytes(pixel_depth: u8, width: u32) -> (r: usize)
    ensures
        r == spec_row_bytes(pixel_depth as int, width as int),
{
    let width = ux(width);
    let depth = pixel_depth as usize;
    proof {
        lemma_shr3(depth);
    }
    if depth >= 8 {
        width.saturating_mul(depth >> 3)
    } else {
        let bits = width.saturating_mul(depth).saturating_add(7);
        proof {
            lemma_shr3(bits);
        }
        bits >> 3
    }
}

/// Shifting right by 3 divides by 8.
proof fn lemma_shr3(x: usize)
    ensures
        x >> 3usize == x / 8,
{
    assert(x >> 3usize == x / 8usize) by (bit_vector);
}

/// How `spread` maps each sample: unchanged (`png_do_unpack`), or scaled
/// from 1, 2 or 4 bits to the full 8-bit range by repeating its bits
/// (`png_do_expand`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Widen {
    Same,
    Scale1,
    Scale2,
    Scale4,
}

pub open spec fn spec_widen(kind: Widen, v: u8) -> u8 {
    match kind {
        Widen::Same => v,
        Widen::Scale1 => if v != 0 {
            0xff
        } else {
            0
        },
        Widen::Scale2 => v | (v << 2u8) | (v << 4u8) | (v << 6u8),
        Widen::Scale4 => v | (v << 4u8),
    }
}

/// One sample, mapped as `kind` says. A scaled sample of its own depth is
/// its value times 255 over the depth's largest value.
#[inline(always)]
fn widen(kind: Widen, v: u8) -> (r: u8)
    ensures
        r == spec_widen(kind, v),
        kind == Widen::Scale1 && v < 2 ==> r == v * 0xff,
        kind == Widen::Scale2 && v < 4 ==> r == v * 0x55,
        kind == Widen::Scale4 && v < 16 ==> r == v * 0x11,
{
    match kind {
        Widen::Same => v,
        Widen::Scale1 => if v != 0 {
            0xff
        } else {
            0
        },
        Widen::Scale2 => {
            proof {
                assert(v < 4 ==> (v | (v << 2u8) | (v << 4u8) | (v << 6u8)) == (v * 0x55u8))
                    by (bit_vector);
                assert(v < 4 ==> v * 0x55 < 256) by (nonlinear_arith);
            }
            v | (v << 2) | (v << 4) | (v << 6)
        },
        Widen::Scale4 => {
            proof {
                assert(v < 16 ==> (v | (v << 4u8)) == (v * 0x11u8)) by (bit_vector);
                assert(v < 16 ==> v * 0x11 < 256) by (nonlinear_arith);
            }
            v | (v << 4)
        },
    }
}

/// The samples per byte at a depth of 1, 2 or 4 bits.
pub open spec fn spec_per_byte(bits: u8) -> int {
    8int / (bits as int)
}

/// `(1 << bits) - 1`.
pub open spec fn spec_mask(bits: u8) -> u8 {
    if bits == 1 {
        1
    } else if bits == 2 {
        3
    } else {
        15
    }
}

/// Sample `i` of a row packed `bits` to a sample, the first sample of a
/// byte in its high bits.
pub open spec fn spec_sample(row: Seq<u8>, i: int, bits: u8) -> u8 {
    let per = spec_per_byte(bits);
    (row[i / per] >> (((per - 1 - i % per) * bits) as usize)) & spec_mask(bits)
}

/// Whether `spread` changes the row: a depth of 1, 2 or 4 bits and a row of
/// at least `width` bytes, `width` above 0.
pub open spec fn spec_spreads(len: int, width: int, bits: u8) -> bool {
    0 < width <= len && (bits == 1 || bits == 2 || bits == 4)
}

/// Byte `j` of the row `spread` leaves.
pub open spec fn spec_spread(f: Seq<u8>, width: int, bits: u8, kind: Widen, j: int) -> u8 {
    if spec_spreads(f.len() as int, width, bits) && j < width {
        spec_widen(kind, spec_sample(f, j, bits))
    } else {
        f[j]
    }
}

/// Stepping from sample `i` to sample `i - 1`: the same byte one sample
/// further left, or the last sample of the byte before.
pub(crate) proof fn lemma_prev(i: int, per: int)
    requires
        0 < i,
        0 < per,
    ensures
        i % per == 0 ==> (i - 1) / per == i / per - 1 && (i - 1) % per == per - 1,
        i % per != 0 ==> (i - 1) / per == i / per && (i - 1) % per == i % per - 1,
        i / per <= i,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, per);
    vstd::arithmetic::div_mod::lemma_mod_bound(i, per);
    let q = i / per;
    let r = i % per;
    assert((r == 0 ==> i - 1 == (q - 1) * per + (per - 1)) && i - 1 == q * per + (r - 1))
        by (nonlinear_arith)
        requires
            i == per * q + r,
    ;
    if i % per == 0 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            i - 1,
            per,
            i / per - 1,
            per - 1,
        );
    } else {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
            i - 1,
            per,
            i / per,
            i % per - 1,
        );
    }
    vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(i, 1, per);
}

/// The bit offset of a sample `r` places from the first in its byte, and
/// how it steps to the sample before.
pub(crate) proof fn lemma_shift_fits(per: int, b: int, r: int)
    requires
        per * b == 8,
        0 < b,
        0 <= r < per,
    ensures
        0 <= (per - 1 - r) * b <= 8 - b,
        (per - 1 - r) * b == 8 - b <==> r == 0,
        r > 0 ==> (per - 1 - (r - 1)) * b == (per - 1 - r) * b + b,
{
    assert(0 <= (per - 1 - r) * b <= 8 - b) by (nonlinear_arith)
        requires
            per * b == 8,
            0 < b,
            0 <= r < per,
    ;
    assert((per - 1 - r) * b == 8 - b <==> r == 0) by (nonlinear_arith)
        requires
            per * b == 8,
            0 < b,
            0 <= r < per,
    ;
    assert((per - 1 - (r - 1)) * b == (per - 1 - r) * b + b) by (nonlinear_arith);
}

/// The loop shared by `png_do_unpack`, `png_do_expand_palette` and
/// `png_do_expand` for `bits` of 1, 2 or 4: the packed samples of the first
/// `ceil(width * bits / 8)` bytes become one byte each, `widen(kind,
/// sample)`, from the last sample to the first. Any other depth, or a row
/// shorter than `width`, is left unchanged.
#[inline(always)]
fn spread(row: &mut [u8], width: usize, bits: u8, kind: Widen)
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_spread(
                old(row)@,
                width as int,
                bits,
                kind,
                j,
            ),
{
    if width == 0 || width > row.len() || !(bits == 1 || bits == 2 || bits == 4) {
        return;
    }
    let ghost f = row@;
    let bits_wide = bits as usize;
    let per_byte = 8 / bits_wide;
    proof {
        assert(1u8 << bits >= 1 && (1u8 << bits) - 1 == spec_mask(bits)) by (bit_vector)
            requires
                bits == 1 || bits == 2 || bits == 4,
        ;
        if bits == 1 {
            assert(per_byte == 8);
        } else if bits == 2 {
            assert(per_byte == 4);
        } else {
            assert(per_byte == 2);
        }
        assert(per_byte * bits_wide == 8 && per_byte == spec_per_byte(bits));
        vstd::arithmetic::div_mod::lemma_mod_bound((width - 1) as int, per_byte as int);
        lemma_shift_fits(per_byte as int, bits_wide as int, (width - 1) as int % per_byte as int);
    }
    let mask = (1u8 << bits) - 1;
    let mut sp = (width - 1) / per_byte;
    let mut dp = width - 1;
    let mut shift = (per_byte - 1 - (width - 1) % per_byte) * bits_wide;
    // `_k` counts the samples written; only the proof reads it.
    for _k in 0..width
        invariant
            f.len() == row@.len(),
            0 < width <= f.len(),
            bits == 1 || bits == 2 || bits == 4,
            bits_wide == bits,
            per_byte == spec_per_byte(bits),
            per_byte * bits_wide == 8,
            mask == spec_mask(bits),
            _k < width ==> dp == width - 1 - _k,
            _k < width ==> sp == (width - 1 - _k) as int / per_byte as int,
            _k < width ==> shift == (per_byte - 1 - (width - 1 - _k) as int % per_byte as int)
                * bits_wide,
            forall|j: int| 0 <= j < width - _k ==> #[trigger] row@[j] == f[j],
            forall|j: int|
                width - _k <= j < width ==> #[trigger] row@[j] == spec_widen(
                    kind,
                    spec_sample(f, j, bits),
                ),
            forall|j: int| width <= j < f.len() ==> #[trigger] row@[j] == f[j],
    {
        let ghost i = (width - 1 - _k) as int;
        proof {
            vstd::arithmetic::div_mod::lemma_mod_bound(i, per_byte as int);
            lemma_shift_fits(per_byte as int, bits_wide as int, i % per_byte as int);
            if i > 0 {
                lemma_prev(i, per_byte as int);
                lemma_shift_fits(per_byte as int, bits_wide as int, (i - 1) % per_byte as int);
            } else {
                lemma_block(i, 0, per_byte as int);
            }
            assert(row@[sp as int] == f[sp as int]);
        }
        let v = widen(kind, (row[sp] >> shift) & mask);
        proof {
            assert(v == spec_widen(kind, spec_sample(f, i, bits)));
        }
        row[dp] = v;
        if shift == 8 - bits_wide {
            shift = 0;
            sp = sp.wrapping_sub(1);
        } else {
            shift += bits_wide;
        }
        dp = dp.wrapping_sub(1);
    }
    proof {
        assert forall|j: int| 0 <= j < f.len() implies #[trigger] row@[j] == spec_spread(
            f,
            width as int,
            bits,
            kind,
            j,
        ) by {}
    }
}

/// `png_do_unpack`: the 1, 2 or 4 bit samples of a row become one byte
/// each, with their values unchanged. Updates `bit_depth`, `pixel_depth`
/// and `rowbytes`; a row of 8 or more bits, or shorter than its width, is
/// left alone.
pub fn unpack(info: &mut RowInfo, row: &mut [u8])
    ensures
        old(info).bit_depth >= 8 || old(row)@.len() < old(info).width ==> *final(info) == *old(info)
            && final(row)@ == old(row)@,
        old(info).bit_depth < 8 && old(row)@.len() >= old(info).width ==> final(info).width
            == old(info).width && final(info).color_type == old(info).color_type && final(info).channels
            == old(info).channels && final(info).bit_depth == 8,
        old(info).bit_depth < 8 && old(row)@.len() >= old(info).width ==> final(info).pixel_depth
            == (old(info).channels * 8) % 256,
        old(info).bit_depth < 8 && old(row)@.len() >= old(info).width ==> final(info).rowbytes
            == spec_sat(old(info).width * old(info).channels),
        old(row)@.len() == final(row)@.len(),
        old(info).bit_depth < 8 && old(row)@.len() >= old(info).width ==> forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_spread(
                old(row)@,
                old(info).width as int,
                old(info).bit_depth,
                Widen::Same,
                j,
            ),
{
    if info.bit_depth >= 8 {
        return;
    }
    let width = ux(info.width);
    if row.len() < width {
        return;
    }
    spread(row, width, info.bit_depth, Widen::Same);
    info.bit_depth = 8;
    info.pixel_depth = info.channels.wrapping_mul(8);
    info.rowbytes = width.saturating_mul(info.channels as usize);
}

/// The shift `unshift` gives a channel of `sig` significant bits at
/// `bit_depth`: `bit_depth - sig`, or 0 where that is not above 0 and below
/// `bit_depth`.
pub open spec fn spec_unshift_by(bit_depth: u8, sig: u8) -> u32 {
    if 0 < sig < bit_depth {
        (bit_depth - sig) as u32
    } else {
        0
    }
}

#[inline(always)]
fn unshift_by(bit_depth: u8, sig: u8) -> (r: u32)
    ensures
        r == spec_unshift_by(bit_depth, sig),
        r < bit_depth || r == 0,
{
    if 0 < sig && sig < bit_depth {
        (bit_depth - sig) as u32
    } else {
        0
    }
}

/// The channels of a pixel `unshift` reads `sig_bit` for: red, green and
/// blue, or gray, then alpha where the colour type has it.
pub open spec fn spec_unshift_channels(color_type: u8) -> int {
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

/// The shift `unshift` gives channel `c` of each pixel; 0 for a channel the
/// colour type does not have.
pub open spec fn spec_unshift_shift(color_type: u8, bit_depth: u8, sig: Color8, c: int) -> u32 {
    if color_type & 2 != 0 {
        if c == 0 {
            spec_unshift_by(bit_depth, sig.red)
        } else if c == 1 {
            spec_unshift_by(bit_depth, sig.green)
        } else if c == 2 {
            spec_unshift_by(bit_depth, sig.blue)
        } else if c == 3 && color_type & 4 != 0 {
            spec_unshift_by(bit_depth, sig.alpha)
        } else {
            0
        }
    } else if c == 0 {
        spec_unshift_by(bit_depth, sig.gray)
    } else if c == 1 && color_type & 4 != 0 {
        spec_unshift_by(bit_depth, sig.alpha)
    } else {
        0
    }
}

/// Whether `unshift` changes a row: not a palette row, and some channel has
/// a shift.
pub open spec fn spec_unshifts(color_type: u8, bit_depth: u8, sig: Color8) -> bool {
    color_type != 3 && (spec_unshift_shift(color_type, bit_depth, sig, 0) != 0
        || spec_unshift_shift(color_type, bit_depth, sig, 1) != 0 || spec_unshift_shift(
        color_type,
        bit_depth,
        sig,
        2,
    ) != 0 || spec_unshift_shift(color_type, bit_depth, sig, 3) != 0)
}

/// `(0xf >> s) | (0xf >> s) << 4`: the bits of both 4 bit samples of a
/// byte that remain once each is shifted right by `s`.
pub open spec fn spec_mask4(s: u32) -> u8 {
    (0xfu8 >> s) | ((0xfu8 >> s) << 4u8)
}

/// The 16 bit sample in bytes `hi`, `lo`, shifted right by `s`.
pub open spec fn spec_unshift16(hi: u8, lo: u8, s: u32) -> u16 {
    (((hi as u16) << 8u16) | (lo as u16)) >> s
}

/// Byte `i` of a row `f` once `unshift` has shifted it, the bytes below
/// `len` shifted as the bit depth says.
pub open spec fn spec_unshifted(info: RowInfo, sig: Color8, f: Seq<u8>, i: int) -> u8 {
    let len = spec_min(info.rowbytes as int, f.len() as int);
    let ch = spec_unshift_channels(info.color_type);
    if !spec_unshifts(info.color_type, info.bit_depth, sig) || i >= len {
        f[i]
    } else if info.bit_depth == 2 {
        (f[i] >> 1u8) & 0x55
    } else if info.bit_depth == 4 {
        let s = spec_unshift_shift(info.color_type, 4, sig, 0);
        (f[i] >> s) & spec_mask4(s)
    } else if info.bit_depth == 8 {
        f[i] >> spec_unshift_shift(info.color_type, 8, sig, i % ch)
    } else if info.bit_depth == 16 && i < len / 2 * 2 {
        let k = i / 2;
        let v = spec_unshift16(
            f[2 * k],
            f[2 * k + 1],
            spec_unshift_shift(info.color_type, 16, sig, k % ch),
        );
        if i % 2 == 0 {
            (v >> 8u16) as u8
        } else {
            v as u8
        }
    } else {
        f[i]
    }
}

/// `i + 1` modulo `n`, from `i` modulo `n`.
pub(crate) proof fn lemma_next_mod(i: int, n: int)
    requires
        0 <= i,
        0 < n,
    ensures
        i % n + 1 < n ==> (i + 1) % n == i % n + 1,
        i % n + 1 == n ==> (i + 1) % n == 0,
        0 <= i % n < n,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, n);
    vstd::arithmetic::div_mod::lemma_mod_bound(i, n);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(i, n);
    let q = i / n;
    assert((q + 1) * n == q * n + n && q * n == n * q) by (nonlinear_arith);
    if i % n + 1 < n {
        lemma_block(i + 1, q, n);
    } else {
        lemma_block(i + 1, q + 1, n);
    }
}

/// Each of the first `len` bytes becomes `(b >> s) & mask`.
#[inline(always)]
fn unshift_bytes(row: &mut [u8], len: usize, s: u32, mask: u8)
    requires
        len <= old(row)@.len(),
        s < 8,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < len {
                (old(row)@[i] >> s) & mask
            } else {
                old(row)@[i]
            },
{
    let ghost f = row@;
    let mut i = 0usize;
    while i < len
        invariant
            len <= f.len(),
            s < 8,
            row@.len() == f.len(),
            f == old(row)@,
            i <= len,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < i {
                    (f[j] >> s) & mask
                } else {
                    f[j]
                },
        decreases len - i,
    {
        row[i] = (row[i] >> s) & mask;
        i += 1;
    }
}

/// The 8 bit samples of the first `len` bytes, each shifted right by the
/// shift of its channel.
#[inline(always)]
fn unshift_8(
    row: &mut [u8],
    len: usize,
    shifts: &[u32; 4],
    channels: usize,
    Ghost(color_type): Ghost<u8>,
    Ghost(sig): Ghost<Color8>,
)
    requires
        len <= old(row)@.len(),
        channels == spec_unshift_channels(color_type),
        forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] == spec_unshift_shift(color_type, 8, sig, c),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < len {
                old(row)@[i] >> spec_unshift_shift(color_type, 8, sig, i % channels as int)
            } else {
                old(row)@[i]
            },
{
    let ghost f = row@;
    proof {
        assert(1 <= channels <= 4);
        assert forall|c: int| 0 <= c < 4 implies #[trigger] shifts@[c] < 8 by {
            assert(spec_unshift_shift(color_type, 8, sig, c) < 8);
        }
    }
    let mut c = 0usize;
    let mut i = 0usize;
    while i < len
        invariant
            len <= f.len(),
            1 <= channels <= 4,
            forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] == spec_unshift_shift(color_type, 8, sig, c),
            forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] < 8,
            row@.len() == f.len(),
            f == old(row)@,
            i <= len,
            c == i as int % channels as int,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < i {
                    f[j] >> spec_unshift_shift(color_type, 8, sig, j % channels as int)
                } else {
                    f[j]
                },
        decreases len - i,
    {
        proof {
            lemma_next_mod(i as int, channels as int);
        }
        row[i] >>= shifts[c];
        c += 1;
        if c == channels {
            c = 0;
        }
        i += 1;
    }
}

/// The 16 bit samples of the first `len / 2` byte pairs, each shifted right
/// by the shift of its channel.
#[inline(always)]
fn unshift_16(
    row: &mut [u8],
    len: usize,
    shifts: &[u32; 4],
    channels: usize,
    Ghost(color_type): Ghost<u8>,
    Ghost(sig): Ghost<Color8>,
)
    requires
        len <= old(row)@.len(),
        channels == spec_unshift_channels(color_type),
        forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] == spec_unshift_shift(color_type, 16, sig, c),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < len / 2 * 2 {
                if i % 2 == 0 {
                    (spec_unshift16(
                        old(row)@[i],
                        old(row)@[i + 1],
                        spec_unshift_shift(color_type, 16, sig, (i / 2) % channels as int),
                    ) >> 8u16) as u8
                } else {
                    spec_unshift16(
                        old(row)@[i - 1],
                        old(row)@[i],
                        spec_unshift_shift(color_type, 16, sig, (i / 2) % channels as int),
                    ) as u8
                }
            } else {
                old(row)@[i]
            },
{
    let ghost f = row@;
    proof {
        assert(1 <= channels <= 4);
        assert forall|c: int| 0 <= c < 4 implies #[trigger] shifts@[c] < 16 by {
            assert(spec_unshift_shift(color_type, 16, sig, c) < 16);
        }
    }
    let n = len / 2;
    let mut c = 0usize;
    let mut k = 0usize;
    while k < n
        invariant
            len <= f.len(),
            n == len / 2,
            1 <= channels <= 4,
            forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] == spec_unshift_shift(color_type, 16, sig, c),
            forall|c: int| 0 <= c < 4 ==> #[trigger] shifts@[c] < 16,
            row@.len() == f.len(),
            f == old(row)@,
            k <= n,
            c == k as int % channels as int,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < 2 * k {
                    if j % 2 == 0 {
                        (spec_unshift16(
                            f[j],
                            f[j + 1],
                            spec_unshift_shift(color_type, 16, sig, (j / 2) % channels as int),
                        ) >> 8u16) as u8
                    } else {
                        spec_unshift16(
                            f[j - 1],
                            f[j],
                            spec_unshift_shift(color_type, 16, sig, (j / 2) % channels as int),
                        ) as u8
                    }
                } else {
                    f[j]
                },
        decreases n - k,
    {
        proof {
            lemma_next_mod(k as int, channels as int);
            lemma_block(2 * k as int, k as int, 2);
            lemma_block(2 * k + 1, k as int, 2);
        }
        let v = (((row[2 * k] as u16) << 8u16) | (row[2 * k + 1] as u16)) >> shifts[c];
        #[allow(clippy::cast_possible_truncation)]  // the low byte
        let lo = v as u8;
        row[2 * k] = (v >> 8u16) as u8;
        row[2 * k + 1] = lo;
        c += 1;
        if c == channels {
            c = 0;
        }
        k += 1;
    }
}

/// `png_do_unshift`: shifts each sample right by `bit_depth` minus the
/// significant bits of its channel in `sig_bit`. A shift of zero or less, or
/// of the bit depth or more, is ignored. A palette row is left alone. The
/// row's bytes are shifted whole, padding bits of a last partial byte
/// included. Updates nothing in `info`.
///
/// A 2 bit row is always shifted by 1, whatever `sig_bit` says (upstream
/// asserts it cannot be anything else).
///
/// Verified (verus/theorems/RT3.md): every byte below the `rowbytes` and
/// the row's length becomes `spec_unshifted` of the row, and nothing else
/// changes.
pub fn unshift(info: &RowInfo, row: &mut [u8], sig_bit: &Color8)
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_unshifted(
                *info,
                *sig_bit,
                old(row)@,
                i,
            ),
{
    if info.color_type == PALETTE {
        return;
    }
    let bd = info.bit_depth;
    let alpha = info.color_type & 4 != 0;
    let (s0, s1, s2, s3, channels): (u32, u32, u32, u32, usize) = if info.color_type & MASK_COLOR
        != 0 {
        (
            unshift_by(bd, sig_bit.red),
            unshift_by(bd, sig_bit.green),
            unshift_by(bd, sig_bit.blue),
            if alpha {
                unshift_by(bd, sig_bit.alpha)
            } else {
                0
            },
            if alpha {
                4
            } else {
                3
            },
        )
    } else {
        (
            unshift_by(bd, sig_bit.gray),
            if alpha {
                unshift_by(bd, sig_bit.alpha)
            } else {
                0
            },
            0,
            0,
            if alpha {
                2
            } else {
                1
            },
        )
    };
    if s0 == 0 && s1 == 0 && s2 == 0 && s3 == 0 {
        return;
    }
    let shifts = [s0, s1, s2, s3];
    proof {
        assert(channels == spec_unshift_channels(info.color_type));
        assert forall|c: int| 0 <= c < 4 implies #[trigger] shifts@[c] == spec_unshift_shift(
            info.color_type,
            bd,
            *sig_bit,
            c,
        ) by {}
    }
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    if bd == 2 {
        unshift_bytes(row, len, 1, 0x55);
    } else if bd == 4 {
        let mut mask = 0xfu8 >> s0;
        mask = mask | (mask << 4u8);
        unshift_bytes(row, len, s0, mask);
    } else if bd == 8 {
        unshift_8(row, len, &shifts, channels, Ghost(info.color_type), Ghost(*sig_bit));
    } else if bd == 16 {
        unshift_16(row, len, &shifts, channels, Ghost(info.color_type), Ghost(*sig_bit));
    }
}

/// `(V * 255 + 32895) >> 16` for the 16 bit sample `V = hi * 256 + lo`.
pub open spec fn spec_scale(hi: u8, lo: u8) -> u32 {
    ((((hi as u32) * 256 + (lo as u32)) * 255 + 32895) as u32) >> 16u32
}

/// The `info` a 16 bit row has once each sample is one byte
/// (`scale_16_to_8`, `chop`).
pub open spec fn spec_info_8(info: RowInfo) -> RowInfo {
    RowInfo {
        bit_depth: 8,
        pixel_depth: ((info.channels * 8) % 256) as u8,
        rowbytes: spec_sat(info.width * info.channels) as usize,
        ..info
    }
}

/// Upstream's `tmp + (((lo - tmp + 128) * 65535) >> 24)` for `tmp = hi`, in
/// 32 bit signed arithmetic, is `spec_scale(hi, lo)`.
proof fn lemma_scale(h: i32, l: i32, d: i32, p: i32, s: i32)
    requires
        0 <= h <= 255,
        0 <= l <= 255,
        d == l - h + 128,
        p == d * 65535,
        s == p >> 24,
    ensures
        0 <= h + s <= 255,
        (h + s) as i32 as u32 == ((((h as u32) * 256 + (l as u32)) * 255 + 32895) as u32)
            >> 16u32,
{
    assert(0 <= (h + s) as i32 <= 255 && (h + s) as i32 as u32 == ((((h as u32) * 256 + (
    l as u32)) * 255 + 32895) as u32) >> 16u32 && -1 <= s <= 1) by (bit_vector)
        requires
            0 <= h <= 255,
            0 <= l <= 255,
            d == l - h + 128,
            p == d * 65535,
            s == p >> 24,
    ;
}

/// One 16 bit sample scaled to 8 bits, as `png_do_scale_16_to_8` computes
/// it.
#[inline(always)]
fn scale_sample(hi: u8, lo: u8) -> (r: u8)
    ensures
        r as u32 == spec_scale(hi, lo),
{
    let h = hi as i32;
    let l = lo as i32;
    let d = l - h + 128;
    proof {
        assert(-127 * 65535 <= d * 65535 <= 383 * 65535) by (nonlinear_arith)
            requires
                -127 <= d <= 383,
        ;
    }
    let p = d * 65535;
    let s = p >> 24;
    proof {
        lemma_scale(h, l, d, p, s);
    }
    let t = h + s;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 255
    let r = t as u8;
    r
}

/// `png_do_scale_16_to_8`: each 16 bit sample becomes `(V * 255 + 32895) >>
/// 16`, the correctly rounded `V * 255 / 65535`. Updates `bit_depth`,
/// `pixel_depth` and `rowbytes`; a row that is not 16 bit is left alone.
///
/// Verified (verus/theorems/RT1.md): byte `k` of the row becomes
/// `spec_scale` of bytes `2k` and `2k + 1` for every sample `k` of the
/// `rowbytes`, and nothing else changes.
pub fn scale_16_to_8(info: &mut RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        old(info).bit_depth != 16 || old(row)@.len() < old(info).rowbytes ==> *final(info)
            == *old(info) && final(row)@ == old(row)@,
        old(info).bit_depth == 16 && old(row)@.len() >= old(info).rowbytes ==> *final(info)
            == spec_info_8(*old(info)),
        old(info).bit_depth == 16 && old(row)@.len() >= old(info).rowbytes ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] as u32 == if i
                < old(info).rowbytes / 2 {
                spec_scale(old(row)@[2 * i], old(row)@[2 * i + 1])
            } else {
                old(row)@[i] as u32
            },
{
    if info.bit_depth != 16 || row.len() < info.rowbytes {
        return;
    }
    let n = info.rowbytes / 2;
    let ghost f = row@;
    let mut k = 0usize;
    while k < n
        invariant
            n == old(info).rowbytes / 2,
            old(info).rowbytes <= f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            k <= n,
            forall|i: int| 0 <= i < k ==> #[trigger] row@[i] as u32 == spec_scale(f[2 * i], f[2 * i + 1]),
            forall|i: int| k <= i < f.len() ==> #[trigger] row@[i] == f[i],
        decreases n - k,
    {
        let r = scale_sample(row[2 * k], row[2 * k + 1]);
        row[k] = r;
        k += 1;
    }
    info.bit_depth = 8;
    info.pixel_depth = info.channels.wrapping_mul(8);
    info.rowbytes = ux(info.width).saturating_mul(info.channels as usize);
}

/// `png_do_chop`: each 16 bit sample becomes its high byte. Updates
/// `bit_depth`, `pixel_depth` and `rowbytes`; a row that is not 16 bit is
/// left alone.
///
/// Verified (verus/theorems/RT1.md): byte `k` of the row becomes byte `2k`
/// for every `k` below half the `rowbytes`, rounded up, and nothing else
/// changes.
pub fn chop(info: &mut RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        old(info).bit_depth != 16 || old(row)@.len() < old(info).rowbytes ==> *final(info)
            == *old(info) && final(row)@ == old(row)@,
        old(info).bit_depth == 16 && old(row)@.len() >= old(info).rowbytes ==> *final(info)
            == spec_info_8(*old(info)),
        old(info).bit_depth == 16 && old(row)@.len() >= old(info).rowbytes ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < (old(info).rowbytes
                + 1) / 2 {
                old(row)@[2 * i]
            } else {
                old(row)@[i]
            },
{
    if info.bit_depth != 16 || row.len() < info.rowbytes {
        return;
    }
    let n = info.rowbytes / 2 + info.rowbytes % 2;
    let ghost f = row@;
    let mut k = 0usize;
    while k < n
        invariant
            n == (old(info).rowbytes + 1) / 2,
            old(info).rowbytes <= f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            k <= n,
            forall|i: int| 0 <= i < k ==> #[trigger] row@[i] == f[2 * i],
            forall|i: int| k <= i < f.len() ==> #[trigger] row@[i] == f[i],
        decreases n - k,
    {
        row[k] = row[2 * k];
        k += 1;
    }
    info.bit_depth = 8;
    info.pixel_depth = info.channels.wrapping_mul(8);
    info.rowbytes = ux(info.width).saturating_mul(info.channels as usize);
}

/// `t` is byte `t - q * n` of block `q`, for blocks of `n` bytes.
pub(crate) proof fn lemma_block(t: int, q: int, n: int)
    requires
        0 < n,
        0 <= q,
        q * n <= t < q * n + n,
    ensures
        t / n == q,
        t % n == t - q * n,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(t, n, q, t - q * n);
}

/// `m` blocks of `n` bytes fit in `len` bytes when `m` is at most
/// `len / n`.
pub(crate) proof fn lemma_blocks_fit(m: int, len: int, n: int)
    requires
        0 < n,
        0 <= len,
        0 <= m <= len / n,
    ensures
        m * n <= len,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(len, n);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(len, n);
    assert(m * n <= (len / n) * n) by (nonlinear_arith)
        requires
            m <= len / n,
            0 < n,
    ;
    assert((len / n) * n == n * (len / n)) by (nonlinear_arith);
}

/// The bytes of a pixel of an RGBA or GA row (`color_type` 6 or 4) of
/// `bit_depth`, anything not 8 bit taken as 16 as upstream does; 0 for any
/// other colour type.
pub open spec fn spec_alpha_pixel(color_type: u8, bit_depth: u8) -> int {
    if color_type == 6 {
        if bit_depth == 8 {
            4
        } else {
            8
        }
    } else if color_type == 4 {
        if bit_depth == 8 {
            2
        } else {
            4
        }
    } else {
        0
    }
}

/// The bytes of one sample: 1 at 8 bit, otherwise 2.
pub open spec fn spec_sample_bytes(bit_depth: u8) -> int {
    if bit_depth == 8 {
        1
    } else {
        2
    }
}

/// The pixels of `px` bytes the alpha transforms change: the width, but no
/// more than fit in the `rowbytes` or the row.
pub open spec fn spec_alpha_pixels(info: RowInfo, len: int, px: int) -> int {
    spec_min(info.width as int, spec_min(info.rowbytes as int, len) / px)
}

/// Byte `i` of a row `f` whose first `m` pixels of `px` bytes are rotated
/// right by `sb` bytes (`rotate_right(sb)`).
pub open spec fn spec_rotated(f: Seq<u8>, px: int, sb: int, m: int, i: int) -> u8 {
    if i < m * px {
        if i % px < sb {
            f[i + px - sb]
        } else {
            f[i - sb]
        }
    } else {
        f[i]
    }
}

/// `png_do_read_swap_alpha`: RGBA becomes ARGB and GA becomes AG (16 bit
/// samples move whole). Any other colour type is left alone. Updates
/// nothing in `info`. Anything that is not 8 bit is taken to be 16 bit, as
/// upstream does.
///
/// Verified (verus/theorems/RT2.md): each of the first
/// `spec_alpha_pixels` pixels is rotated right by one sample, and nothing
/// else changes.
pub fn read_swap_alpha(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_alpha_pixel(info.color_type, info.bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_alpha_pixel(info.color_type, info.bit_depth) != 0 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_rotated(
                old(row)@,
                spec_alpha_pixel(info.color_type, info.bit_depth),
                spec_sample_bytes(info.bit_depth),
                spec_alpha_pixels(
                    *info,
                    old(row)@.len() as int,
                    spec_alpha_pixel(info.color_type, info.bit_depth),
                ),
                i,
            ),
{
    let samples: usize = if info.color_type == RGB_ALPHA {
        4
    } else if info.color_type == GRAY_ALPHA {
        2
    } else {
        return ;
    };
    let sb: usize = if info.bit_depth == 8 {
        1
    } else {
        2
    };
    let px = samples * sb;
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let width = ux(info.width);
    let m = if width < len / px {
        width
    } else {
        len / px
    };
    proof {
        lemma_blocks_fit(m as int, len as int, px as int);
    }
    let ghost f = row@;
    let mut q = 0usize;
    while q < m
        invariant
            px == spec_alpha_pixel(info.color_type, info.bit_depth),
            px == 2 && sb == 1 || px == 4 || px == 8 && sb == 2,
            sb == spec_sample_bytes(info.bit_depth),
            m == spec_alpha_pixels(*info, f.len() as int, px as int),
            m * px <= len <= f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            q <= m,
            forall|i: int|
                0 <= i < f.len() ==> #[trigger] row@[i] == if i < q * px {
                    spec_rotated(f, px as int, sb as int, m as int, i)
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
        // `rotate_right`, spelled out: vstd does not specify it.
        if px == 2 {
            row.swap(base + 1, base);
        } else if px == 4 && sb == 1 {
            let a = row[base + 3];
            row[base + 3] = row[base + 2];
            row[base + 2] = row[base + 1];
            row[base + 1] = row[base];
            row[base] = a;
        } else if px == 4 {
            row.swap(base + 3, base + 1);
            row.swap(base + 2, base);
        } else {
            let a0 = row[base + 6];
            let a1 = row[base + 7];
            row[base + 7] = row[base + 5];
            row[base + 6] = row[base + 4];
            row[base + 5] = row[base + 3];
            row[base + 4] = row[base + 2];
            row[base + 3] = row[base + 1];
            row[base + 2] = row[base];
            row[base] = a0;
            row[base + 1] = a1;
        }
        proof {
            assert forall|i: int| 0 <= i < f.len() implies #[trigger] row@[i] == if i < (q + 1)
                * px {
                spec_rotated(f, px as int, sb as int, m as int, i)
            } else {
                f[i]
            } by {
                if base <= i < base + px {
                    lemma_block(i, q as int, px as int);
                }
            }
        }
        q += 1;
    }
}

/// Byte `i` of a row `f` whose first `m` pixels of `px` bytes have their
/// last `sb` bytes (the alpha sample) complemented.
pub open spec fn spec_alpha_inverted(f: Seq<u8>, px: int, sb: int, m: int, i: int) -> u8 {
    if i < m * px && i % px >= px - sb {
        (255 - f[i]) as u8
    } else {
        f[i]
    }
}

/// `png_do_read_invert_alpha`: the alpha channel of RGBA and GA becomes
/// `255 - byte` for each of its bytes (so `65535 - V` at 16 bit). Any other
/// colour type is left alone. Updates nothing in `info`. Anything that is not
/// 8 bit is taken to be 16 bit, as upstream does.
///
/// Verified (verus/theorems/RT2.md): the alpha bytes of the first
/// `spec_alpha_pixels` pixels are complemented, and nothing else changes.
pub fn read_invert_alpha(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_alpha_pixel(info.color_type, info.bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_alpha_pixel(info.color_type, info.bit_depth) != 0 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_alpha_inverted(
                old(row)@,
                spec_alpha_pixel(info.color_type, info.bit_depth),
                spec_sample_bytes(info.bit_depth),
                spec_alpha_pixels(
                    *info,
                    old(row)@.len() as int,
                    spec_alpha_pixel(info.color_type, info.bit_depth),
                ),
                i,
            ),
{
    let samples: usize = if info.color_type == RGB_ALPHA {
        4
    } else if info.color_type == GRAY_ALPHA {
        2
    } else {
        return ;
    };
    let sb: usize = if info.bit_depth == 8 {
        1
    } else {
        2
    };
    let px = samples * sb;
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let width = ux(info.width);
    let m = if width < len / px {
        width
    } else {
        len / px
    };
    proof {
        lemma_blocks_fit(m as int, len as int, px as int);
    }
    let ghost f = row@;
    let mut q = 0usize;
    while q < m
        invariant
            px == spec_alpha_pixel(info.color_type, info.bit_depth),
            px == 2 && sb == 1 || px == 4 || px == 8 && sb == 2,
            sb == spec_sample_bytes(info.bit_depth),
            m == spec_alpha_pixels(*info, f.len() as int, px as int),
            m * px <= len <= f.len(),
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
                    lemma_block(i, q as int, px as int);
                }
            }
        }
        q += 1;
    }
}

/// Whether `gray_to_rgb` applies to a row of `len` bytes: an 8 or 16 bit
/// gray row of 1 channel or GA row of 2, whose result (`spec_rgb_pixel`
/// bytes a pixel) and `rowbytes` both fit.
pub open spec fn spec_gray_to_rgb_applies(info: RowInfo, len: int) -> bool {
    (info.bit_depth == 8 || info.bit_depth == 16) && ((info.color_type == 0 && info.channels == 1)
        || (info.color_type == 4 && info.channels == 2)) && info.width * spec_rgb_pixel(info)
        <= len && info.rowbytes <= len
}

/// The bytes of a pixel after `gray_to_rgb`: 3 or 4 samples of 1 or 2
/// bytes.
pub open spec fn spec_rgb_pixel(info: RowInfo) -> int {
    (if info.color_type == 4 {
        4int
    } else {
        3int
    }) * spec_sample_bytes(info.bit_depth)
}

/// Where byte `t` of a `gray_to_rgb` row comes from in the gray row: pixel
/// `t / px` holds the gray sample three times, then the alpha sample.
pub open spec fn spec_gray_source(alpha: bool, s: int, t: int) -> int {
    let px = if alpha {
        4 * s
    } else {
        3 * s
    };
    let cs = if alpha {
        2 * s
    } else {
        s
    };
    (t / px) * cs + spec_gray_offset(alpha, s, t % px)
}

/// The bytes of a gray (or GA) pixel of `s`-byte samples.
pub open spec fn spec_gray_in(alpha: bool, s: int) -> int {
    if alpha {
        2 * s
    } else {
        s
    }
}

/// The bytes of the RGB (or RGBA) pixel it becomes.
pub open spec fn spec_gray_out(alpha: bool, s: int) -> int {
    if alpha {
        4 * s
    } else {
        3 * s
    }
}

/// Where byte `o` of an RGB(A) pixel comes from in its gray pixel: the
/// gray sample for the first three samples, then the alpha sample.
pub open spec fn spec_gray_offset(alpha: bool, s: int, o: int) -> int {
    let b = if s == 1 {
        0
    } else {
        o % 2
    };
    if alpha && o >= 3 * s {
        s + b
    } else {
        b
    }
}

/// One pixel of `gray_to_rgb`: the gray pixel at `from` becomes the RGB(A)
/// pixel at `to`. Every byte is read before any is written, and the
/// highest of each first, so one bounds check covers the pixel.
#[inline(always)]
fn gray_pixel(row: &mut [u8], from: usize, to: usize, alpha: bool, s: usize)
    requires
        s == 1 || s == 2,
        from + spec_gray_in(alpha, s as int) <= old(row)@.len(),
        to + spec_gray_out(alpha, s as int) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|k: int|
            0 <= k < spec_gray_out(alpha, s as int) ==> #[trigger] final(row)@[to + k] == old(
                row,
            )@[from + spec_gray_offset(alpha, s as int, k)],
        forall|j: int|
            0 <= j < old(row)@.len() && !(to <= j < to + spec_gray_out(alpha, s as int))
                ==> #[trigger] final(row)@[j] == old(row)@[j],
{
    if !alpha && s == 1 {
        let g = row[from];
        row[to + 2] = g;
        row[to + 1] = g;
        row[to] = g;
    } else if !alpha {
        let g1 = row[from + 1];
        let g0 = row[from];
        row[to + 5] = g1;
        row[to + 4] = g0;
        row[to + 3] = g1;
        row[to + 2] = g0;
        row[to + 1] = g1;
        row[to] = g0;
    } else if s == 1 {
        let a = row[from + 1];
        let g = row[from];
        row[to + 3] = a;
        row[to + 2] = g;
        row[to + 1] = g;
        row[to] = g;
    } else {
        let a1 = row[from + 3];
        let a0 = row[from + 2];
        let g1 = row[from + 1];
        let g0 = row[from];
        row[to + 7] = a1;
        row[to + 6] = a0;
        row[to + 5] = g1;
        row[to + 4] = g0;
        row[to + 3] = g1;
        row[to + 2] = g0;
        row[to + 1] = g1;
        row[to] = g0;
    }
}

/// `png_do_gray_to_rgb`: G becomes RGB and GA becomes RGBA, at 8 or 16 bit,
/// by repeating the gray sample. Updates `channels` (plus 2), `color_type`
/// (colour bit set), `pixel_depth` and `rowbytes`. Rows under 8 bit, colour
/// rows, rows whose `info` is inconsistent (a bit depth other than 8 or 16,
/// or a channel count that is not the colour type's) and rows too short for
/// the result or the `rowbytes` are left alone, `info` included.
///
/// Verified (verus/theorems/RT2.md): byte `t` of the result is byte
/// `spec_gray_source` of the gray row for every `t` below `width` RGB(A)
/// pixels, and nothing past them changes.
pub fn gray_to_rgb(info: &mut RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        !spec_gray_to_rgb_applies(*old(info), old(row)@.len() as int) ==> *final(info) == *old(
            info,
        ) && final(row)@ == old(row)@,
        spec_gray_to_rgb_applies(*old(info), old(row)@.len() as int) ==> *final(info) == (RowInfo {
            rowbytes: (old(info).width * spec_rgb_pixel(*old(info))) as usize,
            color_type: if old(info).color_type == 4 {
                6u8
            } else {
                2u8
            },
            channels: (old(info).channels + 2) as u8,
            pixel_depth: (spec_rgb_pixel(*old(info)) * 8) as u8,
            ..*old(info)
        }),
        spec_gray_to_rgb_applies(*old(info), old(row)@.len() as int) ==> forall|t: int|
            0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < old(info).width
                * spec_rgb_pixel(*old(info)) {
                old(row)@[spec_gray_source(
                    old(info).color_type == 4,
                    spec_sample_bytes(old(info).bit_depth),
                    t,
                )]
            } else {
                old(row)@[t]
            },
{
    let alpha = if info.color_type == GRAY && info.channels == 1 {
        false
    } else if info.color_type == GRAY_ALPHA && info.channels == 2 {
        true
    } else {
        return ;
    };
    let s: usize = if info.bit_depth == 8 {
        1
    } else if info.bit_depth == 16 {
        2
    } else {
        return ;
    };
    // The bytes of a gray pixel, and of the RGB(A) pixel it becomes.
    let cs = if alpha {
        2 * s
    } else {
        s
    };
    let px = if alpha {
        4 * s
    } else {
        3 * s
    };
    let width = ux(info.width);
    let len = row.len();
    proof {
        let (w, l, n) = (width as int, len as int, px as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l, n);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(l, n);
        assert(l / n < w ==> w * n > l) by (nonlinear_arith)
            requires
                l == n * (l / n) + l % n,
                l % n < n,
                0 < n,
        ;
    }
    if len / px < width || len < info.rowbytes {
        return ;
    }
    proof {
        lemma_blocks_fit(width as int, len as int, px as int);
    }
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            s == spec_sample_bytes(info.bit_depth),
            s == 1 || s == 2,
            alpha == (info.color_type == 4),
            cs as int == if alpha {
                2 * s as int
            } else {
                s as int
            },
            px as int == if alpha {
                4 * s as int
            } else {
                3 * s as int
            },
            px == spec_rgb_pixel(*info),
            width == info.width,
            width * px <= len,
            len == f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|t: int|
                0 <= t < f.len() ==> #[trigger] row@[t] == if i * px <= t < width * px {
                    f[spec_gray_source(alpha, s as int, t)]
                } else {
                    f[t]
                },
        decreases i,
    {
        i -= 1;
        proof {
            assert((i + 1) * px <= width * px) by (nonlinear_arith)
                requires
                    i < width,
            ;
            assert((i + 1) * px == i * px + px) by (nonlinear_arith);
            assert((i + 1) * cs == i * cs + cs) by (nonlinear_arith);
            assert(i * cs + cs <= i * px + px) by (nonlinear_arith)
                requires
                    cs <= px,
            ;
        }
        let from = i * cs;
        let to = i * px;
        let ghost before = row@;
        gray_pixel(row, from, to, alpha, s);
        proof {
            assert forall|t: int| 0 <= t < f.len() implies #[trigger] row@[t] == if i * px <= t
                < width * px {
                f[spec_gray_source(alpha, s as int, t)]
            } else {
                f[t]
            } by {
                if to <= t < to + px {
                    lemma_block(t, i as int, px as int);
                    let k = t - to;
                    assert(row@[to + k] == before[from + spec_gray_offset(alpha, s as int, k)]);
                    assert(0 <= spec_gray_offset(alpha, s as int, k) < cs);
                }
            }
        }
    }
    info.channels = if alpha {
        4
    } else {
        3
    };
    info.color_type = if alpha {
        RGB_ALPHA
    } else {
        RGB
    };
    info.pixel_depth = if alpha && s == 2 {
        64
    } else if alpha {
        32
    } else if s == 2 {
        48
    } else {
        24
    };
    info.rowbytes = width * px;
}

/// Channel `c` (0 red, 1 green, 2 blue, 3 alpha) of palette entry `index`:
/// black past the palette, and alpha 255 for an index of `num_trans` or
/// more or past `trans_alpha`.
pub open spec fn spec_palette_channel(
    palette: Seq<Color>,
    trans_alpha: Seq<u8>,
    num_trans: int,
    index: int,
    c: int,
) -> u8 {
    if c == 3 {
        if index < num_trans && index < trans_alpha.len() {
            trans_alpha[index]
        } else {
            0xff
        }
    } else if index >= palette.len() {
        0
    } else if c == 0 {
        palette[index].red
    } else if c == 1 {
        palette[index].green
    } else {
        palette[index].blue
    }
}

/// Byte `k` of a palette row expanded to `px` bytes a pixel (3, or 4 with
/// alpha) from the one-byte indices `f`.
pub open spec fn spec_expanded(
    palette: Seq<Color>,
    trans_alpha: Seq<u8>,
    num_trans: int,
    f: Seq<u8>,
    px: int,
    k: int,
) -> u8 {
    spec_palette_channel(palette, trans_alpha, num_trans, f[k / px] as int, k % px)
}

/// Palette entry `index`, or black past the palette.
#[inline(always)]
fn palette_rgb(palette: &[Color], index: usize) -> (r: (u8, u8, u8))
    ensures
        r.0 == spec_palette_channel(palette@, Seq::empty(), 0, index as int, 0),
        r.1 == spec_palette_channel(palette@, Seq::empty(), 0, index as int, 1),
        r.2 == spec_palette_channel(palette@, Seq::empty(), 0, index as int, 2),
{
    if index < palette.len() {
        (palette[index].red, palette[index].green, palette[index].blue)
    } else {
        (0, 0, 0)
    }
}

/// The alpha of each palette index (`spec_palette_channel`'s channel 3):
/// `trans_alpha[i]` below `num_trans` and the alphas' length, 255 past
/// them. The fence builds it once per image (#673) and `expand_palette`
/// reads each pixel's alpha from it: a byte indexes it with no check,
/// clamp or select.
pub fn alpha_table(trans_alpha: &[u8], num_trans: usize) -> (r: [u8; 256])
    ensures
        forall|i: int|
            0 <= i < 256 ==> #[trigger] r@[i] == spec_palette_channel(
                Seq::empty(),
                trans_alpha@,
                num_trans as int,
                i,
                3,
            ),
{
    let alphas = if num_trans < trans_alpha.len() {
        num_trans
    } else {
        trans_alpha.len()
    };
    let used = vstd::slice::slice_subrange(trans_alpha, 0, alphas);
    let t = crate::palette::alpha_copy(used);
    assert forall|i: int| 0 <= i < 256 implies #[trigger] t@[i] == spec_palette_channel(
        Seq::empty(),
        trans_alpha@,
        num_trans as int,
        i,
        3,
    ) by {
        if i < alphas {
            assert(used@[i] == trans_alpha@[i]);
        }
    }
    t
}

/// The 8-bit loop of `png_do_expand_palette`: the first `width` bytes are
/// palette indices, and each becomes `px` bytes (RGB, or RGBA when `px` is
/// 4, the alpha from `alpha`), from the last pixel to the first.
#[inline(always)]
fn lookup(row: &mut [u8], width: usize, px: usize, palette: &[Color], alpha: &[u8; 256])
    requires
        px == 3 || px == 4,
        width * px <= old(row)@.len(),
        width * px <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|k: int|
            0 <= k < width * px ==> #[trigger] final(row)@[k] == spec_expanded(
                palette@,
                alpha@,
                256,
                old(row)@,
                px as int,
                k,
            ),
        forall|k: int| width * px <= k < old(row)@.len() ==> #[trigger] final(row)@[k] == old(row)@[k],
{
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            alpha@.len() == 256,
            px == 3 || px == 4,
            width * px <= usize::MAX,
            width * px <= f.len(),
            row@.len() == f.len(),
            i <= width,
            forall|j: int| 0 <= j < i ==> #[trigger] row@[j] == f[j],
            forall|k: int|
                i * px <= k < width * px ==> #[trigger] row@[k] == spec_expanded(
                    palette@,
                    alpha@,
                    256,
                    f,
                    px as int,
                    k,
                ),
            forall|k: int| width * px <= k < f.len() ==> #[trigger] row@[k] == f[k],
        decreases i,
    {
        i -= 1;
        proof {
            assert(i * px + px <= width * px) by (nonlinear_arith)
                requires
                    i < width,
                    px > 0,
            ;
            assert(i <= i * px) by (nonlinear_arith)
                requires
                    px > 0,
            ;
        }
        let at = i * px;
        let index = row[i] as usize;
        let (r, g, b) = palette_rgb(palette, index);
        if px == 4 {
            row[at + 3] = alpha[index];
        }
        row[at + 2] = b;
        row[at + 1] = g;
        row[at] = r;
        proof {
            assert((i + 1) * px == at + px) by (nonlinear_arith)
                requires
                    at == i * px,
            ;
            assert forall|k: int| i * px <= k < width * px implies #[trigger] row@[k]
                == spec_expanded(palette@, alpha@, 256, f, px as int, k) by {
                if k < at + px {
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                        k,
                        px as int,
                        i as int,
                        k - at,
                    );
                    assert(k / (px as int) == i && k % (px as int) == k - at);
                }
            }
        }
    }
}

/// `png_do_expand_palette`: palette indices become RGB, or RGBA when
/// `num_trans > 0` with each alpha `alpha[index]` (`alpha_table` of the
/// tRNS alphas). An index past `palette` reads as black. Rows under 8 bit
/// are unpacked first. Updates
/// `bit_depth`, `pixel_depth`, `rowbytes`, `color_type` and `channels`. A
/// row that is not palette, or is shorter than the expanded row, is left
/// alone.
pub fn expand_palette(
    info: &mut RowInfo,
    row: &mut [u8],
    palette: &[Color],
    alpha: &[u8; 256],
    num_trans: usize,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let px: int = if num_trans > 0 {
                4
            } else {
                3
            };
            old(info).color_type == 3 && old(info).bit_depth <= 8 && old(info).width * px
                <= old(row)@.len() ==> {
                &&& final(info).color_type == (if px == 4 {
                    6u8
                } else {
                    2u8
                })
                &&& final(info).channels == px
                &&& final(info).bit_depth == 8
                &&& final(info).pixel_depth == px * 8
                &&& final(info).rowbytes == old(info).width * px
                &&& final(info).width == old(info).width
                &&& forall|k: int|
                    0 <= k < old(info).width * px ==> #[trigger] final(row)@[k]
                        == spec_palette_channel(
                        palette@,
                        alpha@,
                        256,
                        spec_spread(
                            old(row)@,
                            old(info).width as int,
                            old(info).bit_depth,
                            Widen::Same,
                            k / px,
                        ) as int,
                        k % px,
                    )
                &&& forall|k: int|
                    old(info).width * px <= k < old(row)@.len() ==> #[trigger] final(row)@[k]
                        == old(row)@[k]
            }
        }),
        old(info).color_type != 3 ==> *final(info) == *old(info) && final(row)@
            == old(row)@,
{
    if info.color_type != PALETTE {
        return;
    }
    let width = ux(info.width);
    let px: usize = if num_trans > 0 {
        4
    } else {
        3
    };
    if info.bit_depth <= 8 {
        let len = row.len();
        let fits = match width.checked_mul(px) {
            Some(out) => out <= len,
            None => false,
        };
        if !fits {
            return;
        }
    }
    let ghost f = row@;
    if info.bit_depth < 8 {
        spread(row, width, info.bit_depth, Widen::Same);
        info.bit_depth = 8;
        info.pixel_depth = 8;
        info.rowbytes = width;
    }
    if info.bit_depth != 8 {
        return;
    }
    let ghost mid = row@;
    proof {
        assert(width <= width * px) by (nonlinear_arith)
            requires
                px > 0,
        ;
    }
    // A literal `px` in each call lets the compiler specialize the
    // inlined loop for 3 and 4 bytes a pixel.
    if px == 4 {
        lookup(row, width, 4, palette, alpha);
    } else {
        lookup(row, width, 3, palette, alpha);
    }
    proof {
        assert forall|k: int| 0 <= k < width * px implies #[trigger] row@[k]
            == spec_palette_channel(
            palette@,
            alpha@,
            256,
            spec_spread(f, width as int, old(info).bit_depth, Widen::Same, k / (px as int))
                as int,
            k % (px as int),
        ) by {
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(k, px as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(k, px as int);
            vstd::arithmetic::div_mod::lemma_div_by_multiple_is_strongly_ordered(
                k,
                (width * px) as int,
                width as int,
                px as int,
            );
            assert(mid[k / (px as int)] == spec_spread(
                f,
                width as int,
                old(info).bit_depth,
                Widen::Same,
                k / (px as int),
            ));
        }
    }
    info.bit_depth = 8;
    info.pixel_depth = if px == 4 {
        32
    } else {
        24
    };
    info.rowbytes = width * px;
    info.color_type = if px == 4 {
        RGB_ALPHA
    } else {
        RGB
    };
    info.channels = if px == 4 {
        4
    } else {
        3
    };
}

/// Byte `r` (0 or 1) of the gray-alpha pixel `expand` makes of the 8 bit
/// gray sample `s`: the sample, then alpha 0 where it is `key` and 255
/// elsewhere.
pub open spec fn spec_ga8(s: u8, key: u8, r: int) -> u8 {
    if r == 0 {
        s
    } else if s == key {
        0
    } else {
        255
    }
}

/// Byte `r` (0 to 3) of the gray-alpha pixel `expand` makes of the 16 bit
/// gray sample `s0, s1`: the sample, then two alpha bytes, 0 where the
/// sample is `k0, k1` and 255 elsewhere.
pub open spec fn spec_ga16(s0: u8, s1: u8, k0: u8, k1: u8, r: int) -> u8 {
    if r == 0 {
        s0
    } else if r == 1 {
        s1
    } else if s0 == k0 && s1 == k1 {
        0
    } else {
        255
    }
}

/// Byte `r` (0 to 3) of the RGBA pixel `expand` makes of the 8 bit RGB
/// pixel at `p` in `f`: the three samples, then alpha 0 where they are
/// `k` and 255 elsewhere.
pub open spec fn spec_rgba8(f: Seq<u8>, p: int, k: Seq<u8>, r: int) -> u8 {
    if r < 3 {
        f[p + r]
    } else if f[p] == k[0] && f[p + 1] == k[1] && f[p + 2] == k[2] {
        0
    } else {
        255
    }
}

/// Byte `r` (0 to 7) of the RGBA pixel `expand` makes of the 16 bit RGB
/// pixel at `p` in `f`: the six sample bytes, then two alpha bytes, 0 where
/// the six are `k` and 255 elsewhere.
pub open spec fn spec_rgba16(f: Seq<u8>, p: int, k: Seq<u8>, r: int) -> u8 {
    if r < 6 {
        f[p + r]
    } else if f[p] == k[0] && f[p + 1] == k[1] && f[p + 2] == k[2] && f[p + 3] == k[3] && f[p
        + 4] == k[4] && f[p + 5] == k[5] {
        0
    } else {
        255
    }
}

/// The four bytes of 4-byte block `q`.
proof fn lemma_block4(q: int)
    requires
        0 <= q,
    ensures
        forall|t: int| 4 * q <= t < 4 * q + 4 ==> #[trigger] (t / 4) == q && t % 4 == t - 4 * q,
{
    assert forall|t: int| 4 * q <= t < 4 * q + 4 implies #[trigger] (t / 4) == q && t % 4 == t
        - 4 * q by {
        lemma_block(t, q, 4);
    }
}

/// The eight bytes of 8-byte block `q`.
proof fn lemma_block8(q: int)
    requires
        0 <= q,
    ensures
        forall|t: int| 8 * q <= t < 8 * q + 8 ==> #[trigger] (t / 8) == q && t % 8 == t - 8 * q,
{
    assert forall|t: int| 8 * q <= t < 8 * q + 8 implies #[trigger] (t / 8) == q && t % 8 == t
        - 8 * q by {
        lemma_block(t, q, 8);
    }
}

/// The 8 bit gray samples of the first `width` bytes become gray-alpha
/// pixels (`spec_ga8`), from the last to the first.
#[inline(always)]
fn gray_alpha_8(row: &mut [u8], width: usize, key: u8)
    requires
        2 * width <= old(row)@.len(),
        2 * width <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < 2 * width {
                spec_ga8(old(row)@[j / 2], key, j % 2)
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            2 * width <= f.len(),
            2 * width <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if 2 * i <= j < 2 * width {
                    spec_ga8(f[j / 2], key, j % 2)
                } else {
                    f[j]
                },
        decreases i,
    {
        i -= 1;
        proof {
            lemma_block(2 * i as int, i as int, 2);
            lemma_block(2 * i + 1, i as int, 2);
        }
        let s = row[i];
        row[2 * i + 1] = if s == key {
            0
        } else {
            0xff
        };
        row[2 * i] = s;
    }
}

/// The 16 bit gray samples of the first `2 * width` bytes become
/// gray-alpha pixels (`spec_ga16`), from the last to the first.
#[inline(always)]
fn gray_alpha_16(row: &mut [u8], width: usize, k0: u8, k1: u8)
    requires
        4 * width <= old(row)@.len(),
        4 * width <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < 4 * width {
                spec_ga16(old(row)@[2 * (j / 4)], old(row)@[2 * (j / 4) + 1], k0, k1, j % 4)
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            4 * width <= f.len(),
            4 * width <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if 4 * i <= j < 4 * width {
                    spec_ga16(f[2 * (j / 4)], f[2 * (j / 4) + 1], k0, k1, j % 4)
                } else {
                    f[j]
                },
        decreases i,
    {
        i -= 1;
        proof {
            lemma_block4(i as int);
        }
        let (s0, s1) = (row[2 * i], row[2 * i + 1]);
        let a = if s0 == k0 && s1 == k1 {
            0
        } else {
            0xff
        };
        row[4 * i + 3] = a;
        row[4 * i + 2] = a;
        row[4 * i + 1] = s1;
        row[4 * i] = s0;
    }
}

/// The 8 bit RGB pixels of the first `3 * width` bytes become RGBA pixels
/// (`spec_rgba8`), from the last to the first.
#[inline(always)]
fn rgb_alpha_8(row: &mut [u8], width: usize, k: [u8; 3])
    requires
        4 * width <= old(row)@.len(),
        4 * width <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < 4 * width {
                spec_rgba8(old(row)@, 3 * (j / 4), k@, j % 4)
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            4 * width <= f.len(),
            4 * width <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if 4 * i <= j < 4 * width {
                    spec_rgba8(f, 3 * (j / 4), k@, j % 4)
                } else {
                    f[j]
                },
        decreases i,
    {
        i -= 1;
        proof {
            lemma_block4(i as int);
        }
        let (b, g, r) = (row[3 * i + 2], row[3 * i + 1], row[3 * i]);
        let a = if r == k[0] && g == k[1] && b == k[2] {
            0
        } else {
            0xff
        };
        row[4 * i + 3] = a;
        row[4 * i + 2] = b;
        row[4 * i + 1] = g;
        row[4 * i] = r;
    }
}

/// The 16 bit RGB pixels of the first `6 * width` bytes become RGBA pixels
/// (`spec_rgba16`), from the last to the first.
#[inline(always)]
fn rgb_alpha_16(row: &mut [u8], width: usize, k: [u8; 6])
    requires
        8 * width <= old(row)@.len(),
        8 * width <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < 8 * width {
                spec_rgba16(old(row)@, 6 * (j / 8), k@, j % 8)
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            8 * width <= f.len(),
            8 * width <= usize::MAX,
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if 8 * i <= j < 8 * width {
                    spec_rgba16(f, 6 * (j / 8), k@, j % 8)
                } else {
                    f[j]
                },
        decreases i,
    {
        i -= 1;
        proof {
            lemma_block8(i as int);
        }
        let p = 6 * i;
        let (s5, s4, s3) = (row[p + 5], row[p + 4], row[p + 3]);
        let (s2, s1, s0) = (row[p + 2], row[p + 1], row[p]);
        let a = if s0 == k[0] && s1 == k[1] && s2 == k[2] && s3 == k[3] && s4 == k[4] && s5
            == k[5] {
            0
        } else {
            0xff
        };
        let d = 8 * i;
        row[d + 7] = a;
        row[d + 6] = a;
        row[d + 5] = s5;
        row[d + 4] = s4;
        row[d + 3] = s3;
        row[d + 2] = s2;
        row[d + 1] = s1;
        row[d] = s0;
    }
}

/// How `expand` scales a gray sample of `bit_depth` bits to 8.
pub open spec fn spec_expand_widen(bit_depth: u8) -> Widen {
    if bit_depth == 1 {
        Widen::Scale1
    } else if bit_depth == 2 {
        Widen::Scale2
    } else if bit_depth == 4 {
        Widen::Scale4
    } else {
        Widen::Same
    }
}

/// The 8 bit value a gray `trans_color` of `gray` at `bit_depth` becomes
/// when the row is scaled to 8 bit: masked to the depth and scaled as the
/// samples are; at any other depth, its low byte.
pub open spec fn spec_gray_key8(bit_depth: u8, gray: u16) -> u8 {
    if bit_depth == 1 || bit_depth == 2 || bit_depth == 4 {
        spec_widen(spec_expand_widen(bit_depth), (gray & (spec_mask(bit_depth) as u16)) as u8)
    } else {
        (gray & 0xff) as u8
    }
}

/// Byte `j` of a gray row of `bit_depth` once `expand` has made it 8 bit:
/// `spread`'s scaled sample below 8 bit, the row's own byte otherwise.
pub open spec fn spec_gray8(f: Seq<u8>, width: int, bit_depth: u8, j: int) -> u8 {
    if bit_depth < 8 {
        spec_spread(f, width, bit_depth, spec_expand_widen(bit_depth), j)
    } else {
        f[j]
    }
}

/// Whether `expand` changes a gray row of `len` bytes: it is long enough
/// for the result (`width` bytes below 8 bit, `2 * width` with alpha at 8
/// bit or below, `4 * width` with alpha at 16 bit, whose `rowbytes` must
/// be `2 * width`), and below 8 bit or with alpha.
pub open spec fn spec_expands_gray(info: RowInfo, len: int, trans: bool) -> bool {
    let w = info.width as int;
    if trans && info.bit_depth <= 8 {
        2 * w <= len
    } else if info.bit_depth < 8 {
        w <= len
    } else if trans && info.bit_depth == 16 {
        4 * w <= len && info.rowbytes == 2 * w
    } else {
        trans
    }
}

/// What `expand` does to a gray row `f` with `info` `i0`, leaving `g` and
/// `i1`: unchanged unless `spec_expands_gray`; otherwise each byte `j` of
/// `g` is a gray-alpha byte of the row made 8 bit (`spec_ga8`) below
/// `2 * width` with `trans` at 8 bit or below, a 16 bit gray-alpha byte
/// (`spec_ga16`) below `4 * width` with `trans` at 16 bit, else the row
/// made 8 bit (`spec_gray8`), and `i1` is upstream's.
pub open spec fn spec_expanded_gray(
    i0: RowInfo,
    i1: RowInfo,
    f: Seq<u8>,
    g: Seq<u8>,
    trans: Option<&Color16>,
) -> bool {
    &&& g.len() == f.len()
    &&& !spec_expands_gray(i0, f.len() as int, trans is Some) ==> i1 == i0 && g == f
    &&& spec_expands_gray(i0, f.len() as int, trans is Some) ==> ({
        let w = i0.width as int;
        let bd = i0.bit_depth;
        &&& forall|j: int|
            0 <= j < f.len() ==> #[trigger] g[j] == if trans is Some && bd <= 8 && j < 2 * w {
                spec_ga8(spec_gray8(f, w, bd, j / 2), spec_gray_key8(bd, trans->0.gray), j % 2)
            } else if trans is Some && bd == 16 && j < 4 * w {
                spec_ga16(
                    f[2 * (j / 4)],
                    f[2 * (j / 4) + 1],
                    (trans->0.gray >> 8u16) as u8,
                    (trans->0.gray & 0xff) as u8,
                    j % 4,
                )
            } else {
                spec_gray8(f, w, bd, j)
            }
        &&& i1.width == i0.width
        &&& i1.bit_depth == if bd < 8 {
            8
        } else {
            bd
        }
        &&& trans is Some ==> i1.color_type == 4 && i1.channels == 2 && i1.pixel_depth == (
        i1.bit_depth * 2) % 256 && i1.rowbytes == spec_row_bytes(i1.pixel_depth as int, w)
        &&& trans is None ==> i1.color_type == 0 && i1.channels == i0.channels && i1.pixel_depth
            == 8 && i1.rowbytes == w
    })
}

/// `spread` of 2 bit samples scaled to 8 bits, made out of line: inlined
/// into `expand_gray`, the loop ran about 5% slower than on its own (#619).
#[inline(never)]
fn spread_scale2(row: &mut [u8], width: usize)
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_spread(
                old(row)@,
                width as int,
                2,
                Widen::Scale2,
                j,
            ),
{
    spread(row, width, 2, Widen::Scale2);
}

/// `png_do_expand` for a gray row: see [`expand`].
fn expand_gray(info: &mut RowInfo, row: &mut [u8], trans: Option<&Color16>)
    requires
        old(info).color_type == GRAY,
    ensures
        spec_expanded_gray(*old(info), *final(info), old(row)@, final(row)@, trans),
{
    let width = ux(info.width);
    let len = row.len();
    let bd = info.bit_depth;
    let has_trans = trans.is_some();
    if has_trans && bd <= 8 {
        if width > len / 2 {
            return ;
        }
        proof {
            lemma_blocks_fit(width as int, len as int, 2);
        }
    } else if bd < 8 {
        if width > len {
            return ;
        }
    } else if has_trans && bd == 16 {
        if width > len / 4 {
            return ;
        }
        proof {
            lemma_blocks_fit(width as int, len as int, 4);
        }
        if info.rowbytes != 2 * width {
            return ;
        }
    } else if !has_trans {
        return ;
    }
    let ghost f = row@;
    if bd < 8 {
        // A literal depth and kind for each, as `spread` is inlined (2 bit
        // out of line, #619). Any other depth `spread` leaves alone.
        if bd == 1 {
            spread(row, width, 1, Widen::Scale1);
        } else if bd == 2 {
            spread_scale2(row, width);
        } else if bd == 4 {
            spread(row, width, 4, Widen::Scale4);
        }
        info.bit_depth = 8;
        info.pixel_depth = 8;
        info.rowbytes = width;
    }
    proof {
        assert forall|j: int| 0 <= j < f.len() implies #[trigger] row@[j] == spec_gray8(
            f,
            width as int,
            bd,
            j,
        ) by {}
    }
    match trans {
        None => {},
        Some(t) => {
            if info.bit_depth == 8 {
                let key = gray_key8(bd, t.gray);
                gray_alpha_8(row, width, key);
            } else if info.bit_depth == 16 {
                #[allow(clippy::cast_possible_truncation)]  // the low byte
                let k1 = (t.gray & 0xff) as u8;
                gray_alpha_16(row, width, (t.gray >> 8u16) as u8, k1);
            }
            info.color_type = GRAY_ALPHA;
            info.channels = 2;
            info.pixel_depth = info.bit_depth.wrapping_mul(2);
            info.rowbytes = row_bytes(info.pixel_depth, info.width);
        },
    }
}

/// `spec_gray_key8`.
#[inline(always)]
fn gray_key8(bit_depth: u8, gray: u16) -> (r: u8)
    ensures
        r == spec_gray_key8(bit_depth, gray),
{
    if bit_depth == 1 || bit_depth == 2 || bit_depth == 4 {
        let kind = if bit_depth == 1 {
            Widen::Scale1
        } else if bit_depth == 2 {
            Widen::Scale2
        } else {
            Widen::Scale4
        };
        let mask: u16 = if bit_depth == 1 {
            1
        } else if bit_depth == 2 {
            3
        } else {
            15
        };
        proof {
            assert((gray & mask) <= mask) by (bit_vector);
        }
        #[allow(clippy::cast_possible_truncation)]  // at most 15
        let s = (gray & mask) as u8;
        widen(kind, s)
    } else {
        proof {
            assert((gray & 0xff) <= 0xff) by (bit_vector);
        }
        (gray & 0xff) as u8
    }
}

/// Whether `expand` changes an RGB row of `len` bytes: with alpha, and at
/// 8 or 16 bit, its `rowbytes` exactly `width` pixels and the row long
/// enough for the result.
pub open spec fn spec_expands_rgb(info: RowInfo, len: int, trans: bool) -> bool {
    let w = info.width as int;
    trans && if info.bit_depth == 8 {
        4 * w <= len && info.rowbytes == 3 * w
    } else if info.bit_depth == 16 {
        8 * w <= len && info.rowbytes == 6 * w
    } else {
        true
    }
}

/// What `expand` does to an RGB row `f` with `info` `i0`, leaving `g` and
/// `i1`: unchanged unless `spec_expands_rgb`; otherwise each byte `j` of
/// `g` below `width` RGBA pixels is an RGBA byte (`spec_rgba8`,
/// `spec_rgba16`) at 8 or 16 bit, every other byte unchanged, and `i1` is
/// upstream's.
pub open spec fn spec_expanded_rgb(
    i0: RowInfo,
    i1: RowInfo,
    f: Seq<u8>,
    g: Seq<u8>,
    trans: Option<&Color16>,
) -> bool {
    &&& g.len() == f.len()
    &&& !spec_expands_rgb(i0, f.len() as int, trans is Some) ==> i1 == i0 && g == f
    &&& spec_expands_rgb(i0, f.len() as int, trans is Some) ==> ({
        let w = i0.width as int;
        let bd = i0.bit_depth;
        let t = trans->0;
        &&& forall|j: int|
            0 <= j < f.len() ==> #[trigger] g[j] == if bd == 8 && j < 4 * w {
                spec_rgba8(f, 3 * (j / 4), seq![t.red as u8, t.green as u8, t.blue as u8], j % 4)
            } else if bd == 16 && j < 8 * w {
                spec_rgba16(
                    f,
                    6 * (j / 8),
                    seq![
                        (t.red >> 8u16) as u8,
                        t.red as u8,
                        (t.green >> 8u16) as u8,
                        t.green as u8,
                        (t.blue >> 8u16) as u8,
                        t.blue as u8,
                    ],
                    j % 8,
                )
            } else {
                f[j]
            }
        &&& i1.color_type == 6
        &&& i1.channels == 4
        &&& i1.width == i0.width
        &&& i1.bit_depth == bd
        &&& i1.pixel_depth == (bd * 4) % 256
        &&& i1.rowbytes == spec_row_bytes(i1.pixel_depth as int, w)
    })
}

/// `png_do_expand` for an RGB row: see [`expand`].
fn expand_rgb(info: &mut RowInfo, row: &mut [u8], trans: Option<&Color16>)
    requires
        old(info).color_type == RGB,
    ensures
        spec_expanded_rgb(*old(info), *final(info), old(row)@, final(row)@, trans),
{
    let t = match trans {
        Some(t) => t,
        None => return ,
    };
    let width = ux(info.width);
    let len = row.len();
    if info.bit_depth == 8 {
        if width > len / 4 {
            return ;
        }
        proof {
            lemma_blocks_fit(width as int, len as int, 4);
        }
        if info.rowbytes != 3 * width {
            return ;
        }
        #[allow(clippy::cast_possible_truncation)]  // the low bytes
        let k = [t.red as u8, t.green as u8, t.blue as u8];
        rgb_alpha_8(row, width, k);
        proof {
            assert(k@ =~= seq![t.red as u8, t.green as u8, t.blue as u8]);
        }
    } else if info.bit_depth == 16 {
        if width > len / 8 {
            return ;
        }
        proof {
            lemma_blocks_fit(width as int, len as int, 8);
        }
        if info.rowbytes != 6 * width {
            return ;
        }
        #[allow(clippy::cast_possible_truncation)]  // the high and low bytes
        let k = [
            (t.red >> 8u16) as u8,
            t.red as u8,
            (t.green >> 8u16) as u8,
            t.green as u8,
            (t.blue >> 8u16) as u8,
            t.blue as u8,
        ];
        rgb_alpha_16(row, width, k);
        proof {
            assert(k@ =~= seq![
                (t.red >> 8u16) as u8,
                t.red as u8,
                (t.green >> 8u16) as u8,
                t.green as u8,
                (t.blue >> 8u16) as u8,
                t.blue as u8,
            ]);
        }
    }
    info.color_type = RGB_ALPHA;
    info.channels = 4;
    info.pixel_depth = info.bit_depth.wrapping_mul(4);
    info.rowbytes = row_bytes(info.pixel_depth, info.width);
}

/// `png_do_expand`: a gray row under 8 bit becomes 8 bit, scaling each
/// sample to the full range; with `trans_color`, a gray or RGB row of 8 or 16
/// bit also gains an alpha channel, 0 where the pixel equals the colour and
/// 255 elsewhere. `trans_color` is the value as stored in the image's bit
/// depth: a gray value under 8 bit is masked to the depth (upstream's
/// `png_set_tRNS_to_alpha` caller passes it unscaled), an 8 bit value is
/// compared by its low byte. Updates `bit_depth`, `pixel_depth` and
/// `rowbytes`, and with alpha also `color_type` and `channels`. Palette, GA
/// and RGBA rows are left alone, and so is an RGB row without `trans_color`.
/// A row too short for the result is left alone, and so, with
/// `trans_color`, is a 16 bit gray row whose `rowbytes` is not `2 * width`
/// and an 8 or 16 bit RGB row whose `rowbytes` is not `width` pixels.
///
/// Verified (verus/theorems/RT4.md): each byte of the result is the one
/// `expand_gray` or `expand_rgb` names, and nothing else changes.
pub fn expand(info: &mut RowInfo, row: &mut [u8], trans_color: Option<&Color16>)
    ensures
        final(row)@.len() == old(row)@.len(),
        old(info).color_type == 0 ==> spec_expanded_gray(
            *old(info),
            *final(info),
            old(row)@,
            final(row)@,
            trans_color,
        ),
        old(info).color_type == 2 ==> spec_expanded_rgb(
            *old(info),
            *final(info),
            old(row)@,
            final(row)@,
            trans_color,
        ),
        old(info).color_type != 0 && old(info).color_type != 2 ==> *final(info) == *old(
            info,
        ) && final(row)@ == old(row)@,
{
    if info.color_type == GRAY {
        expand_gray(info, row, trans_color);
    } else if info.color_type == RGB {
        expand_rgb(info, row, trans_color);
    }
}


/// `png_do_expand_16`: each sample of an 8 bit row that is not palette
/// becomes two equal bytes (`V * 257`). Updates `rowbytes` (doubled),
/// `bit_depth` and `pixel_depth`. Other rows are left alone.
///
/// Verified (verus/theorems/RT1.md): bytes `2k` and `2k + 1` of the row
/// become byte `k` for every `k` below `rowbytes`, nothing past twice the
/// `rowbytes` changes, and a row shorter than that is left alone.
pub fn expand_16(info: &mut RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        // Colour type 3 is palette.
        old(info).bit_depth != 8 || old(info).color_type == 3 || old(row)@.len() < 2
            * old(info).rowbytes ==> *final(info) == *old(info) && final(row)@ == old(row)@,
        old(info).bit_depth == 8 && old(info).color_type != 3 && old(row)@.len() >= 2
            * old(info).rowbytes ==> *final(info) == (RowInfo {
            rowbytes: (2 * old(info).rowbytes) as usize,
            bit_depth: 16,
            pixel_depth: ((old(info).channels * 16) % 256) as u8,
            ..*old(info)
        }),
        old(info).bit_depth == 8 && old(info).color_type != 3 && old(row)@.len() >= 2
            * old(info).rowbytes ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < 2
                * old(info).rowbytes {
                old(row)@[i / 2]
            } else {
                old(row)@[i]
            },
{
    if info.bit_depth != 8 || info.color_type == PALETTE {
        return;
    }
    // A doubled `rowbytes` that does not fit is longer than any row.
    let len = row.len();
    if info.rowbytes > usize::MAX / 2 || len < info.rowbytes * 2 {
        return;
    }
    let n = info.rowbytes;
    let ghost f = row@;
    let mut k = n;
    while k > 0
        invariant
            n == old(info).rowbytes,
            2 * n <= f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            k <= n,
            forall|i: int| 0 <= i < 2 * k ==> #[trigger] row@[i] == f[i],
            forall|i: int| 2 * k <= i < 2 * n ==> #[trigger] row@[i] == f[i / 2],
            forall|i: int| 2 * n <= i < f.len() ==> #[trigger] row@[i] == f[i],
        decreases k,
    {
        k -= 1;
        let v = row[k];
        row[2 * k] = v;
        row[2 * k + 1] = v;
    }
    info.rowbytes = n * 2;
    info.bit_depth = 16;
    info.pixel_depth = info.channels.wrapping_mul(16);
}

/// Whether `invert` complements byte `i` of a row of `color_type` and
/// `bit_depth`, below the `rowbytes`.
pub open spec fn spec_inverts(color_type: u8, bit_depth: u8, i: int) -> bool {
    // 0 is gray and 4 gray with alpha.
    color_type == 0 || (color_type == 4 && bit_depth == 8 && i % 2 == 0) || (color_type == 4
        && bit_depth == 16 && i % 4 < 2)
}

/// `png_do_invert` (the `PNG_INVERT_MONO` transform): every byte of a gray
/// row is complemented, padding bits included; of a GA row, only the gray
/// sample. Other colour types are left alone. Updates nothing in `info`.
///
/// Verified (verus/theorems/RT1.md): byte `i` of the row is complemented
/// exactly when it is below the `rowbytes` and `spec_inverts` says so.
pub fn invert(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < info.rowbytes
                && spec_inverts(info.color_type, info.bit_depth, i) {
                !old(row)@[i]
            } else {
                old(row)@[i]
            },
{
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let ghost f = row@;
    if info.color_type == GRAY {
        let mut i = 0usize;
        while i < len
            invariant
                len == spec_min(info.rowbytes as int, f.len() as int),
                row@.len() == f.len(),
                f == old(row)@,
                info.color_type == GRAY,
                i <= len,
                forall|j: int|
                    0 <= j < f.len() ==> #[trigger] row@[j] == if j < i {
                        !f[j]
                    } else {
                        f[j]
                    },
            decreases len - i,
        {
            row[i] = !row[i];
            i += 1;
        }
    } else if info.color_type == GRAY_ALPHA && info.bit_depth == 8 {
        let pixels = len / 2 + len % 2;
        let mut p = 0usize;
        while p < pixels
            invariant
                len == spec_min(info.rowbytes as int, f.len() as int),
                pixels == len / 2 + len % 2,
                row@.len() == f.len(),
                f == old(row)@,
                p <= pixels,
                forall|j: int|
                    0 <= j < f.len() ==> #[trigger] row@[j] == if j < 2 * p && j < len && j % 2
                        == 0 {
                        !f[j]
                    } else {
                        f[j]
                    },
            decreases pixels - p,
        {
            row[2 * p] = !row[2 * p];
            p += 1;
        }
    } else if info.color_type == GRAY_ALPHA && info.bit_depth == 16 {
        let pixels = len / 4 + if len % 4 == 0 {
            0
        } else {
            1
        };
        let mut p = 0usize;
        while p < pixels
            invariant
                len == spec_min(info.rowbytes as int, f.len() as int),
                pixels == len / 4 + if len % 4 == 0 {
                    0int
                } else {
                    1int
                },
                row@.len() == f.len(),
                f == old(row)@,
                p <= pixels,
                forall|j: int|
                    0 <= j < f.len() ==> #[trigger] row@[j] == if j < 4 * p && j < len && j % 4
                        < 2 {
                        !f[j]
                    } else {
                        f[j]
                    },
            decreases pixels - p,
        {
            row[4 * p] = !row[4 * p];
            if 4 * p + 1 < len {
                row[4 * p + 1] = !row[4 * p + 1];
            }
            p += 1;
        }
    }
}

/// `png_do_swap`: the two bytes of each 16 bit sample (`width * channels`
/// of them) are exchanged. Other rows are left alone. Updates nothing in
/// `info`.
///
/// Verified (verus/theorems/RT1.md): bytes `2k` and `2k + 1` are exchanged
/// for every `k` below the sample count (`width * channels`, wrapping at 32
/// bits) and half the row's length, and nothing else changes.
pub fn swap(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        info.bit_depth != 16 ==> final(row)@ == old(row)@,
        info.bit_depth == 16 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < 2 * spec_min(
                (info.width * info.channels) % 0x1_0000_0000,
                old(row)@.len() as int / 2,
            ) {
                old(row)@[if i % 2 == 0 {
                    i + 1
                } else {
                    i - 1
                }]
            } else {
                old(row)@[i]
            },
{
    if info.bit_depth != 16 {
        return;
    }
    let samples = ux(info.width.wrapping_mul(info.channels as u32));
    let half = row.len() / 2;
    let m = if samples < half {
        samples
    } else {
        half
    };
    let ghost f = row@;
    let mut k = 0usize;
    while k < m
        invariant
            m == spec_min((info.width * info.channels) % 0x1_0000_0000, f.len() as int / 2),
            m <= half,
            half == f.len() / 2,
            half <= usize::MAX / 2,
            row@.len() == f.len(),
            f == old(row)@,
            k <= m,
            forall|i: int|
                0 <= i < f.len() ==> #[trigger] row@[i] == if i < 2 * k {
                    f[if i % 2 == 0 {
                        i + 1
                    } else {
                        i - 1
                    }]
                } else {
                    f[i]
                },
        decreases m - k,
    {
        row.swap(2 * k + 1, 2 * k);
        k += 1;
    }
}

/// The smaller of `a` and `b`.
pub open spec fn spec_min(a: int, b: int) -> int {
    if a < b {
        a
    } else {
        b
    }
}

/// A byte of `bits`-bit pixels with their order reversed (upstream's
/// `onebppswaptable`, `twobppswaptable` and `fourbppswaptable`).
pub open spec fn spec_packswap(bits: u8, b: u8) -> u8 {
    if bits == 1 {
        ((b & 0x01) << 7u8) | ((b & 0x02) << 5u8) | ((b & 0x04) << 3u8) | ((b & 0x08) << 1u8) | ((b
            & 0x10) >> 1u8) | ((b & 0x20) >> 3u8) | ((b & 0x40) >> 5u8) | ((b & 0x80) >> 7u8)
    } else if bits == 2 {
        ((b & 0x03) << 6u8) | ((b & 0x0c) << 2u8) | ((b >> 2u8) & 0x0c) | (b >> 6u8)
    } else {
        (b << 4u8) | (b >> 4u8)
    }
}

/// Pixel `p` of a byte of `bits`-bit pixels, counting from the most
/// significant.
pub open spec fn spec_pixel(bits: u8, b: u8, p: u8) -> u8 {
    if bits == 1 {
        (b >> ((7 - p) as u8)) & 1u8
    } else if bits == 2 {
        (b >> ((6 - 2 * p) as u8)) & 3u8
    } else {
        (b >> ((4 - 4 * p) as u8)) & 15u8
    }
}

/// `spec_packswap` puts pixel `p` of `b` at `8 / bits - 1 - p`, and so
/// undoes itself.
pub proof fn lemma_packswap(bits: u8, b: u8, p: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        bits * (p + 1) <= 8,
    ensures
        spec_pixel(bits, spec_packswap(bits, b), p) == spec_pixel(
            bits,
            b,
            (8int / bits as int - 1 - p as int) as u8,
        ),
        spec_packswap(bits, spec_packswap(bits, b)) == b,
{
    if bits == 1 {
        assert(((((b & 0x01) << 7u8) | ((b & 0x02) << 5u8) | ((b & 0x04) << 3u8) | ((b & 0x08)
            << 1u8) | ((b & 0x10) >> 1u8) | ((b & 0x20) >> 3u8) | ((b & 0x40) >> 5u8) | ((b
            & 0x80) >> 7u8)) >> ((7 - p) as u8)) & 1u8 == (b >> p) & 1u8) by (bit_vector)
            requires
                p < 8,
        ;
        let q = (8int / bits as int - 1 - p as int) as u8;
        assert(q == 7 - p);
        assert((7 - q) as u8 == p);
    } else if bits == 2 {
        assert(((((b & 0x03) << 6u8) | ((b & 0x0c) << 2u8) | ((b >> 2u8) & 0x0c) | (b >> 6u8))
            >> ((6 - 2 * p) as u8)) & 3u8 == (b >> ((2 * p) as u8)) & 3u8) by (bit_vector)
            requires
                p < 4,
        ;
        let q = (8int / bits as int - 1 - p as int) as u8;
        assert(q == 3 - p);
        assert((6 - 2 * q) as u8 == (2 * p) as u8);
    } else {
        assert((((b << 4u8) | (b >> 4u8)) >> ((4 - 4 * p) as u8)) & 15u8 == (b >> ((4 * p) as u8))
            & 15u8) by (bit_vector)
            requires
                p < 2,
        ;
        let q = (8int / bits as int - 1 - p as int) as u8;
        assert(q == 1 - p);
        assert((4 - 4 * q) as u8 == (4 * p) as u8);
    }
    let s = spec_packswap(bits, b);
    if bits == 1 {
        assert(((((s & 0x01) << 7u8) | ((s & 0x02) << 5u8) | ((s & 0x04) << 3u8) | ((s & 0x08)
            << 1u8) | ((s & 0x10) >> 1u8) | ((s & 0x20) >> 3u8) | ((s & 0x40) >> 5u8) | ((s
            & 0x80) >> 7u8))) == b) by (bit_vector)
            requires
                s == ((b & 0x01) << 7u8) | ((b & 0x02) << 5u8) | ((b & 0x04) << 3u8) | ((b & 0x08)
                    << 1u8) | ((b & 0x10) >> 1u8) | ((b & 0x20) >> 3u8) | ((b & 0x40) >> 5u8) | ((b
                    & 0x80) >> 7u8),
        ;
    } else if bits == 2 {
        assert(((s & 0x03) << 6u8) | ((s & 0x0c) << 2u8) | ((s >> 2u8) & 0x0c) | (s >> 6u8) == b)
            by (bit_vector)
            requires
                s == ((b & 0x03) << 6u8) | ((b & 0x0c) << 2u8) | ((b >> 2u8) & 0x0c) | (b >> 6u8),
        ;
    } else {
        assert((s << 4u8) | (s >> 4u8) == b) by (bit_vector)
            requires
                s == (b << 4u8) | (b >> 4u8),
        ;
    }
}

/// `spec_packswap`, computed. The 4 bit case is `rotate_left(4)` spelled
/// out: vstd specifies the shifts but not `rotate_left`.
#[inline(always)]
#[allow(clippy::manual_rotate)]
fn packswap_byte(bits: u8, b: u8) -> (r: u8)
    ensures
        r == spec_packswap(bits, b),
{
    if bits == 1 {
        ((b & 0x01) << 7u8) | ((b & 0x02) << 5u8) | ((b & 0x04) << 3u8) | ((b & 0x08) << 1u8) | ((b
            & 0x10) >> 1u8) | ((b & 0x20) >> 3u8) | ((b & 0x40) >> 5u8) | ((b & 0x80) >> 7u8)
    } else if bits == 2 {
        ((b & 0x03) << 6u8) | ((b & 0x0c) << 2u8) | ((b >> 2u8) & 0x0c) | (b >> 6u8)
    } else {
        (b << 4u8) | (b >> 4u8)
    }
}

/// `png_do_packswap`: the order of the 1, 2 or 4 bit pixels within each
/// byte is reversed (upstream's `onebppswaptable`, `twobppswaptable` and
/// `fourbppswaptable`). Rows of 8 bit or more are left alone. Updates nothing
/// in `info`.
///
/// Verified (verus/theorems/RT1.md): every byte below the `rowbytes` becomes
/// `spec_packswap` of itself (`lemma_packswap`: its pixels in reverse
/// order), and nothing else changes.
pub fn packswap(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == if i < info.rowbytes && (
            info.bit_depth == 1 || info.bit_depth == 2 || info.bit_depth == 4) {
                spec_packswap(info.bit_depth, old(row)@[i])
            } else {
                old(row)@[i]
            },
{
    let bits = info.bit_depth;
    if !(bits == 1 || bits == 2 || bits == 4) {
        return;
    }
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let ghost f = row@;
    let mut i = 0usize;
    while i < len
        invariant
            bits == info.bit_depth,
            bits == 1 || bits == 2 || bits == 4,
            len == spec_min(info.rowbytes as int, f.len() as int),
            row@.len() == f.len(),
            f == old(row)@,
            i <= len,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < i {
                    spec_packswap(bits, f[j])
                } else {
                    f[j]
                },
        decreases len - i,
    {
        row[i] = packswap_byte(bits, row[i]);
        i += 1;
    }
}

/// The bytes of a pixel `strip_channel` works on, for a row of `channels`
/// at `bit_depth`: 2 or 4 channels at 8 or 16 bit; 0 for any other row.
pub open spec fn spec_strip_pixel(channels: u8, bit_depth: u8) -> int {
    if channels == 2 && bit_depth == 8 {
        2
    } else if (channels == 2 && bit_depth == 16) || (channels == 4 && bit_depth == 8) {
        4
    } else if channels == 4 && bit_depth == 16 {
        8
    } else {
        0
    }
}

/// The bytes `strip_channel` keeps of each pixel: all but one sample.
pub open spec fn spec_strip_kept(channels: u8, bit_depth: u8) -> int {
    if channels == 2 && bit_depth == 8 {
        1
    } else if channels == 2 && bit_depth == 16 {
        2
    } else if channels == 4 && bit_depth == 8 {
        3
    } else if channels == 4 && bit_depth == 16 {
        6
    } else {
        0
    }
}

/// Whether `strip_channel` changes a row of `len` bytes: a row it works on,
/// at least as long as the `rowbytes` rounded up to whole pixels.
pub open spec fn spec_strips(info: RowInfo, len: int) -> bool {
    let px = spec_strip_pixel(info.channels, info.bit_depth);
    px != 0 && (info.rowbytes + px - 1) / px <= len / px
}

/// The pixels `strip_channel` keeps of a row of `ep` bytes, pixels of `px`
/// bytes of which it keeps `kept`: those whose first kept byte lies below
/// `ep`. Dropping the last channel always keeps the first pixel.
pub open spec fn spec_strip_count(ep: int, px: int, kept: int, at_start: bool) -> int {
    if at_start {
        (ep + kept - 1) / px
    } else if ep == 0 {
        1
    } else {
        (ep + px - 1) / px
    }
}

/// The first kept byte of a pixel: past the dropped sample when it is the
/// first.
pub open spec fn spec_strip_skip(px: int, kept: int, at_start: bool) -> int {
    if at_start {
        px - kept
    } else {
        0
    }
}

/// Byte `j` of the row `strip_channel` leaves: byte `j % kept` of the kept
/// bytes of pixel `j / kept` for the pixels it keeps, else unchanged.
pub open spec fn spec_stripped(f: Seq<u8>, px: int, kept: int, at_start: bool, m: int, j: int) -> u8 {
    if j < m * kept {
        f[(j / kept) * px + spec_strip_skip(px, kept, at_start) + j % kept]
    } else {
        f[j]
    }
}

/// Copies `k` bytes from `sp` down to `dp`.
#[inline(always)]
fn move_down(row: &mut [u8], dp: usize, sp: usize, k: usize)
    requires
        dp <= sp,
        sp + k <= old(row)@.len(),
        sp + k <= usize::MAX,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if dp <= j < dp + k {
                old(row)@[j - dp + sp]
            } else {
                old(row)@[j]
            },
{
    row.copy_within(sp..sp + k, dp);
}

/// `n`, the whole pixels of `px` bytes it takes to hold `ep` bytes, is
/// `ceil(ep / px)`, and they do hold them.
proof fn lemma_ceil(ep: int, px: int, n: int)
    requires
        0 < px,
        0 <= ep,
        n == ep / px + if ep % px != 0 {
            1int
        } else {
            0int
        },
    ensures
        n == (ep + px - 1) / px,
        ep <= n * px,
        0 <= n,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(ep, px);
    vstd::arithmetic::div_mod::lemma_mod_bound(ep, px);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(ep, px);
    let q = ep / px;
    assert((q + 1) * px == q * px + px && q * px == px * q) by (nonlinear_arith);
    if ep % px != 0 {
        lemma_block(ep + px - 1, q + 1, px);
    } else {
        lemma_block(ep + px - 1, q, px);
    }
}

/// The count `strip_channel` ends with is `spec_strip_count`: `p` pixels
/// kept, the next one not, and the one before kept.
proof fn lemma_strip_count(ep: int, px: int, kept: int, at_start: bool, p: int)
    requires
        0 < kept <= px,
        0 <= ep,
        at_start ==> 0 <= p,
        !at_start ==> 1 <= p,
        p * px + spec_strip_skip(px, kept, at_start) >= ep,
        p > (if at_start {
            0int
        } else {
            1int
        }) ==> (p - 1) * px + spec_strip_skip(px, kept, at_start) < ep,
    ensures
        p == spec_strip_count(ep, px, kept, at_start),
{
    assert((p - 1) * px == p * px - px) by (nonlinear_arith);
    if at_start {
        lemma_block(ep + kept - 1, p, px);
    } else if ep == 0 {
        assert(p * px >= px) by (nonlinear_arith)
            requires
                1 <= p,
                0 < px,
        ;
    } else {
        lemma_block(ep + px - 1, p, px);
    }
}

/// `png_do_strip_channel`: removes the first channel of each pixel when
/// `at_start`, else the last (AG, XG, ARGB, XRGB and so on when `at_start`;
/// GA, GX, RGBA, RGBX when not), for rows of 2 or 4 channels at 8 or 16
/// bit. Updates `pixel_depth`, `channels`, `rowbytes`, and `color_type` when
/// it was GA or RGBA (a gray or RGB row with a filler keeps its type). Any
/// other channel count, or a bit depth that is not 8 or 16, or a row shorter
/// than the `rowbytes` rounded up to whole pixels, leaves row and `info`
/// unchanged.
///
/// Verified (verus/theorems/RT3.md): the kept bytes of the first
/// `spec_strip_count` pixels move down to the front of the row in order,
/// nothing else changes, every byte read or written is below the
/// `rowbytes` rounded up to whole pixels, and the new `rowbytes` counts the
/// bytes moved.
pub fn strip_channel(info: &mut RowInfo, row: &mut [u8], at_start: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        !spec_strips(*old(info), old(row)@.len() as int) ==> *final(info) == *old(info)
            && final(row)@ == old(row)@,
        spec_strips(*old(info), old(row)@.len() as int) ==> ({
            let px = spec_strip_pixel(old(info).channels, old(info).bit_depth);
            let kept = spec_strip_kept(old(info).channels, old(info).bit_depth);
            let m = spec_strip_count(old(info).rowbytes as int, px, kept, at_start);
            &&& forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_stripped(
                    old(row)@,
                    px,
                    kept,
                    at_start,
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
    // Each shape gets its own copy of the loop, its pixel sizes constants.
    let r = if info.channels == 2 && info.bit_depth == 8 {
        strip_pixels(row, info.rowbytes, 2, 1, at_start)
    } else if info.channels == 2 && info.bit_depth == 16 {
        strip_pixels(row, info.rowbytes, 4, 2, at_start)
    } else if info.channels == 4 && info.bit_depth == 8 {
        strip_pixels(row, info.rowbytes, 4, 3, at_start)
    } else if info.channels == 4 && info.bit_depth == 16 {
        strip_pixels(row, info.rowbytes, 8, 6, at_start)
    } else {
        return ;
    };
    let dp = match r {
        Some(dp) => dp,
        None => return ,
    };
    info.pixel_depth = if info.channels == 2 {
        info.bit_depth
    } else {
        info.bit_depth * 3
    };
    info.channels -= 1;
    if info.color_type == GRAY_ALPHA && info.channels == 1 {
        info.color_type = GRAY;
    }
    if info.color_type == RGB_ALPHA && info.channels == 3 {
        info.color_type = RGB;
    }
    info.rowbytes = dp;
}

/// The loop of [`strip_channel`] for a row of `ep` bytes in pixels of `px`
/// bytes, of which it keeps `kept`: the new `rowbytes`, or `None`, the row
/// unchanged, when the row is shorter than `ep` rounded up to whole pixels.
#[inline(always)]
fn strip_pixels(row: &mut [u8], ep: usize, px: usize, kept: usize, at_start: bool) -> (r: Option<
    usize,
>)
    requires
        px == 2 && kept == 1 || px == 4 && kept == 2 || px == 4 && kept == 3 || px == 8 && kept
            == 6,
    ensures
        final(row)@.len() == old(row)@.len(),
        r is None <==> (ep + px - 1) as int / px as int > old(row)@.len() as int / px as int,
        r is None ==> final(row)@ == old(row)@,
        r is Some ==> ({
            let m = spec_strip_count(ep as int, px as int, kept as int, at_start);
            &&& forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == spec_stripped(
                    old(row)@,
                    px as int,
                    kept as int,
                    at_start,
                    m,
                    j,
                )
            &&& r->0 == m * kept
        }),
{
    // `ep` rounded up to whole pixels, as a count of pixels: `div_ceil`,
    // which vstd does not specify.
    let n = ep / px + if !ep.is_multiple_of(px) {
        1
    } else {
        0
    };
    let len = row.len();
    proof {
        lemma_ceil(ep as int, px as int, n as int);
    }
    if n > len / px {
        return None;
    }
    proof {
        lemma_blocks_fit(n as int, len as int, px as int);
    }
    let ghost f = row@;
    let off = if at_start {
        px - kept
    } else {
        0
    };
    // `ps` is the first byte of pixel `p`, and `dp` where its kept bytes go.
    // Dropping the last channel leaves the first pixel in place.
    let (mut ps, mut dp) = if at_start {
        (0, 0)
    } else {
        (px, kept)
    };
    let ghost mut p: int = if at_start {
        0
    } else {
        1
    };
    proof {
        assert forall|j: int| 0 <= j < f.len() implies #[trigger] row@[j] == if j < dp {
            spec_stripped(f, px as int, kept as int, at_start, p, j)
        } else {
            f[j]
        } by {
            if j < dp {
                lemma_block(j, 0, kept as int);
            }
        }
    }
    while ps < ep && ep - ps > off
        invariant
            px == 2 && kept == 1 || px == 4 && kept == 2 || px == 4 && kept == 3 || px == 8 && kept
                == 6,
            off == spec_strip_skip(px as int, kept as int, at_start),
            ep <= n * px <= len,
            len == f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            at_start ==> 0 <= p,
            !at_start ==> 1 <= p,
            ps == p * px,
            dp == p * kept,
            p > (if at_start {
                0int
            } else {
                1int
            }) ==> (p - 1) * px + off < ep,
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < dp {
                    spec_stripped(f, px as int, kept as int, at_start, p, j)
                } else {
                    f[j]
                },
        decreases n - p,
    {
        proof {
            assert(p < n) by (nonlinear_arith)
                requires
                    p * px < ep,
                    ep <= n * px,
                    0 < px,
            ;
            assert((p + 1) * px <= n * px && (p + 1) * px == p * px + px && (p + 1) * kept == p
                * kept + kept && p * kept <= p * px) by (nonlinear_arith)
                requires
                    p < n,
                    0 <= p,
                    0 < px,
                    kept <= px,
            ;
        }
        move_down(row, dp, ps + off, kept);
        proof {
            assert forall|j: int| 0 <= j < f.len() implies #[trigger] row@[j] == if j < dp + kept {
                spec_stripped(f, px as int, kept as int, at_start, p + 1, j)
            } else {
                f[j]
            } by {
                if dp <= j < dp + kept {
                    lemma_block(j, p, kept as int);
                }
            }
        }
        dp += kept;
        ps += px;
        proof {
            p = p + 1;
        }
    }
    proof {
        lemma_strip_count(ep as int, px as int, kept as int, at_start, p);
    }
    Some(dp)
}

/// The bytes of a pixel `bgr` changes: an RGB or RGBA row at 8 or 16 bit;
/// 0 for any other row.
pub open spec fn spec_bgr_pixel(color_type: u8, bit_depth: u8) -> int {
    if color_type == 2 && bit_depth == 8 {
        3
    } else if color_type == 6 && bit_depth == 8 {
        4
    } else if color_type == 2 && bit_depth == 16 {
        6
    } else if color_type == 6 && bit_depth == 16 {
        8
    } else {
        0
    }
}

/// Byte `i` of a row `f` whose first `m` pixels of `px` bytes have their
/// first and third samples of `s` bytes exchanged.
pub open spec fn spec_bgr(f: Seq<u8>, px: int, s: int, m: int, i: int) -> u8 {
    if i < m * px && i % px < s {
        f[i + 2 * s]
    } else if i < m * px && 2 * s <= i % px < 3 * s {
        f[i - 2 * s]
    } else {
        f[i]
    }
}

/// `png_do_bgr`: red and blue are exchanged in each pixel of an RGB or RGBA
/// row, at 8 or 16 bit. Other rows are left alone. Updates nothing in
/// `info`.
///
/// Verified (verus/theorems/RT2.md): red and blue are exchanged in each of
/// the first `width` pixels that fit in the row, and nothing else changes.
pub fn bgr(info: &RowInfo, row: &mut [u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_bgr_pixel(info.color_type, info.bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_bgr_pixel(info.color_type, info.bit_depth) != 0 ==> forall|i: int|
            0 <= i < old(row)@.len() ==> #[trigger] final(row)@[i] == spec_bgr(
                old(row)@,
                spec_bgr_pixel(info.color_type, info.bit_depth),
                spec_sample_bytes(info.bit_depth),
                spec_min(
                    info.width as int,
                    old(row)@.len() as int / spec_bgr_pixel(info.color_type, info.bit_depth),
                ),
                i,
            ),
{
    let px: usize = if info.color_type == RGB && info.bit_depth == 8 {
        3
    } else if info.color_type == RGB_ALPHA && info.bit_depth == 8 {
        4
    } else if info.color_type == RGB && info.bit_depth == 16 {
        6
    } else if info.color_type == RGB_ALPHA && info.bit_depth == 16 {
        8
    } else {
        return ;
    };
    let s: usize = if info.bit_depth == 8 {
        1
    } else {
        2
    };
    let len = row.len();
    let width = ux(info.width);
    let m = if width < len / px {
        width
    } else {
        len / px
    };
    proof {
        lemma_blocks_fit(m as int, len as int, px as int);
    }
    let ghost f = row@;
    let mut q = 0usize;
    while q < m
        invariant
            px == spec_bgr_pixel(info.color_type, info.bit_depth),
            (px == 3 || px == 4) && s == 1 || (px == 6 || px == 8) && s == 2,
            s == spec_sample_bytes(info.bit_depth),
            m == spec_min(info.width as int, f.len() as int / px as int),
            m * px <= len,
            len == f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            q <= m,
            forall|i: int|
                0 <= i < f.len() ==> #[trigger] row@[i] == if i < q * px {
                    spec_bgr(f, px as int, s as int, m as int, i)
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
        // The highest index first (`swap` checks its first argument
        // first) leaves one bounds check a pixel.
        if s == 1 {
            row.swap(base + 2, base);
        } else {
            row.swap(base + 5, base + 1);
            row.swap(base + 4, base);
        }
        proof {
            assert forall|i: int| 0 <= i < f.len() implies #[trigger] row@[i] == if i < (q + 1)
                * px {
                spec_bgr(f, px as int, s as int, m as int, i)
            } else {
                f[i]
            } by {
                if base <= i < base + px {
                    lemma_block(i, q as int, px as int);
                }
            }
        }
        q += 1;
    }
}

/// Byte `k` of the filler `read_filler` adds: the low byte at 8 bits
/// (`sb` 1); the high, then the low byte at 16.
pub open spec fn spec_fill_byte(filler: u16, sb: int, k: int) -> u8 {
    if sb == 2 && k == 0 {
        (filler / 256) as u8
    } else {
        (filler % 256) as u8
    }
}

/// The samples of a pixel `read_filler` fills: 3 for RGB, 1 for gray.
pub open spec fn spec_filler_samples(info: RowInfo) -> int {
    if info.color_type == 2 {
        3
    } else {
        1
    }
}

/// The bytes of a pixel after `read_filler`.
pub open spec fn spec_filler_pixel(info: RowInfo) -> int {
    (spec_filler_samples(info) + 1) * spec_sample_bytes(info.bit_depth)
}

/// Whether `read_filler` applies to a row of `len` bytes: a gray or RGB row
/// of 8 or 16 bits whose result and `rowbytes` both fit.
pub open spec fn spec_filler_applies(info: RowInfo, len: int) -> bool {
    (info.color_type == 0 || info.color_type == 2) && (info.bit_depth == 8 || info.bit_depth == 16)
        && info.width * spec_filler_pixel(info) <= len && info.rowbytes <= len
}

/// Byte `k` of a filled pixel whose samples are the `op` bytes of `f` at
/// `from`: the samples, then the filler (`after`), or the filler first.
pub open spec fn spec_filler_at(
    f: Seq<u8>,
    from: int,
    op: int,
    sb: int,
    after: bool,
    filler: u16,
    k: int,
) -> u8 {
    if after {
        if k < op {
            f[from + k]
        } else {
            spec_fill_byte(filler, sb, k - op)
        }
    } else if k < sb {
        spec_fill_byte(filler, sb, k)
    } else {
        f[from + k - sb]
    }
}

/// Byte `t` of a filled row of `op`-byte pixels: byte `t % (op + sb)` of
/// filled pixel `t / (op + sb)`.
pub open spec fn spec_filler_byte(
    f: Seq<u8>,
    op: int,
    sb: int,
    after: bool,
    filler: u16,
    t: int,
) -> u8 {
    let np = op + sb;
    spec_filler_at(f, (t / np) * op, op, sb, after, filler, t % np)
}

/// One pixel of `read_filler`: the `op` bytes at `from` move to `to` (or
/// `to + sb` when the filler goes first), highest first, so a source byte is
/// read before the move reaches it, and the filler bytes follow.
#[allow(clippy::cast_possible_truncation)]  // the bytes of a 16 bit value
fn filler_pixel(
    row: &mut [u8],
    from: usize,
    to: usize,
    op: usize,
    sb: usize,
    after: bool,
    filler: u16,
)
    requires
        sb == 1 || sb == 2,
        from <= to,
        to + op + sb <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|k: int|
            0 <= k < op + sb ==> #[trigger] final(row)@[to + k] == spec_filler_at(
                old(row)@,
                from as int,
                op as int,
                sb as int,
                after,
                filler,
                k,
            ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(to <= j < to + op + sb) ==> #[trigger] final(row)@[j]
                == old(row)@[j],
{
    let ghost f = row@;
    let _len = row.len();
    let shift = if after {
        0
    } else {
        sb
    };
    let mut k = op;
    while k > 0
        invariant
            row@.len() == f.len(),
            _len == f.len(),
            k <= op,
            from <= to,
            to + op + sb <= f.len(),
            shift <= sb,
            forall|q: int| k <= q < op ==> #[trigger] row@[to + shift + q] == f[from + q],
            forall|j: int|
                0 <= j < f.len() && !(to + shift + k <= j < to + shift + op) ==> #[trigger] row@[j]
                    == f[j],
        decreases k,
    {
        k -= 1;
        let b = row[from + k];
        row[to + shift + k] = b;
    }
    let hi = (filler / 256) as u8;
    let lo = (filler % 256) as u8;
    let at = if after {
        to + op
    } else {
        to
    };
    if sb == 2 {
        row[at] = hi;
        row[at + 1] = lo;
    } else {
        row[at] = lo;
    }
    proof {
        assert forall|kk: int| 0 <= kk < op + sb implies #[trigger] row@[to + kk] == spec_filler_at(
            f,
            from as int,
            op as int,
            sb as int,
            after,
            filler,
            kk,
        ) by {
            if after {
                if kk < op {
                    assert(row@[to + shift + kk] == f[from + kk]);
                }
            } else if kk >= sb {
                assert(row@[to + shift + (kk - sb)] == f[from + (kk - sb)]);
            }
        }
    }
}

/// `png_do_read_filler`: a gray or RGB row of 8 or 16 bit samples gets a
/// filler sample per pixel, after the pixel's samples when `after` and
/// before them otherwise (G to GX or XG, RGB to RGBX or XRGB; the low byte
/// of `filler` is the 8 bit filler, and all of it the 16 bit one). Updates
/// `channels` (2 or 4), `pixel_depth` and `rowbytes`, and leaves
/// `color_type` alone, as upstream does. Any other row, and a row too short
/// for the result or the `rowbytes`, is left alone, `info` included.
///
/// Verified (verus/theorems/RT6.md): byte `t` of the result is
/// `spec_filler_byte` of the row for every `t` below `width` filled pixels,
/// and nothing past them changes.
#[allow(clippy::cast_possible_truncation)]  // 2 or 4 channels
pub fn read_filler(info: &mut RowInfo, row: &mut [u8], filler: u16, after: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        !spec_filler_applies(*old(info), old(row)@.len() as int) ==> *final(info) == *old(info)
            && final(row)@ == old(row)@,
        spec_filler_applies(*old(info), old(row)@.len() as int) ==> *final(info) == (RowInfo {
            rowbytes: (old(info).width * spec_filler_pixel(*old(info))) as usize,
            channels: (spec_filler_samples(*old(info)) + 1) as u8,
            pixel_depth: ((spec_filler_samples(*old(info)) + 1) * old(info).bit_depth) as u8,
            ..*old(info)
        }),
        spec_filler_applies(*old(info), old(row)@.len() as int) ==> forall|t: int|
            0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < old(info).width
                * spec_filler_pixel(*old(info)) {
                spec_filler_byte(
                    old(row)@,
                    spec_filler_samples(*old(info)) * spec_sample_bytes(old(info).bit_depth),
                    spec_sample_bytes(old(info).bit_depth),
                    after,
                    filler,
                    t,
                )
            } else {
                old(row)@[t]
            },
{
    let samples: usize = if info.color_type == GRAY {
        1
    } else if info.color_type == RGB {
        3
    } else {
        return ;
    };
    let sb: usize = if info.bit_depth == 8 {
        1
    } else if info.bit_depth == 16 {
        2
    } else {
        return ;
    };
    let op = samples * sb;
    let np = op + sb;
    let width = ux(info.width);
    let len = row.len();
    proof {
        let (w, l, n) = (width as int, len as int, np as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(l, n);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(l, n);
        assert(l / n < w ==> w * n > l) by (nonlinear_arith)
            requires
                l == n * (l / n) + l % n,
                l % n < n,
                0 < n,
        ;
    }
    if len / np < width || len < info.rowbytes {
        return ;
    }
    proof {
        lemma_blocks_fit(width as int, len as int, np as int);
    }
    let ghost f = row@;
    let mut i = width;
    while i > 0
        invariant
            sb == 1 || sb == 2,
            op == samples * sb,
            np == op + sb,
            0 < op < np,
            width * np <= len,
            len == f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            i <= width,
            forall|t: int|
                0 <= t < f.len() ==> #[trigger] row@[t] == if i * np <= t < width * np {
                    spec_filler_byte(f, op as int, sb as int, after, filler, t)
                } else {
                    f[t]
                },
        decreases i,
    {
        i -= 1;
        proof {
            assert((i + 1) * np <= width * np) by (nonlinear_arith)
                requires
                    i < width,
            ;
            assert((i + 1) * np == i * np + np) by (nonlinear_arith);
            assert((i + 1) * op == i * op + op) by (nonlinear_arith);
            assert(i * op <= i * np) by (nonlinear_arith)
                requires
                    op <= np,
            ;
        }
        let from = i * op;
        let to = i * np;
        let ghost before = row@;
        filler_pixel(row, from, to, op, sb, after, filler);
        proof {
            assert forall|t: int| 0 <= t < f.len() implies #[trigger] row@[t] == if i * np <= t
                < width * np {
                spec_filler_byte(f, op as int, sb as int, after, filler, t)
            } else {
                f[t]
            } by {
                if to <= t < to + np {
                    lemma_block(t, i as int, np as int);
                    let k = t - to;
                    assert(row@[to + k] == spec_filler_at(
                        before,
                        from as int,
                        op as int,
                        sb as int,
                        after,
                        filler,
                        k,
                    ));
                    // The pixel's source bytes are below the part already moved.
                    assert forall|q: int| 0 <= q < op implies #[trigger] before[from + q] == f[from + q] by {
                        assert(from + q < (i + 1) * np);
                    }
                }
            }
        }
    }
    info.channels = (samples + 1) as u8;
    info.pixel_depth = info.channels * info.bit_depth;
    info.rowbytes = width * np;
}

/// `v` plus or minus `g` modulo 256, as `undo` says.
pub open spec fn spec_apply8(v: u8, g: u8, undo: bool) -> u8 {
    if undo {
        ((v + g) % 256) as u8
    } else {
        ((v - g + 256) % 256) as u8
    }
}

/// `v` plus or minus `g` modulo 65536, as `undo` says.
pub open spec fn spec_apply16(v: int, g: int, undo: bool) -> int {
    if undo {
        (v + g) % 65536
    } else {
        (v - g + 65536) % 65536
    }
}

/// The bytes of a pixel `intrapixel` changes, or 0 for a row it leaves.
pub open spec fn spec_intra_px(color_type: u8, bit_depth: u8) -> int {
    if bit_depth == 8 && color_type == 2 {
        3
    } else if bit_depth == 8 && color_type == 6 {
        4
    } else if bit_depth == 16 && color_type == 2 {
        6
    } else if bit_depth == 16 && color_type == 6 {
        8
    } else {
        0
    }
}

/// The 16 bit sample at `at` of `f`.
pub open spec fn spec_sample16(f: Seq<u8>, at: int) -> int {
    f[at] * 256 + f[at + 1]
}

/// Byte `o` of the pixel at `p` of `f` after `intrapixel`: red and blue
/// plus or minus green, every other byte as it was.
pub open spec fn spec_intra_at(f: Seq<u8>, p: int, px: int, undo: bool, o: int) -> u8 {
    if px <= 4 {
        if o == 0 || o == 2 {
            spec_apply8(f[p + o], f[p + 1], undo)
        } else {
            f[p + o]
        }
    } else if o < 2 || 4 <= o < 6 {
        let base = if o < 2 {
            p
        } else {
            p + 4
        };
        let v = spec_apply16(spec_sample16(f, base), spec_sample16(f, p + 2), undo);
        if o % 2 == 0 {
            (v / 256) as u8
        } else {
            (v % 256) as u8
        }
    } else {
        f[p + o]
    }
}

/// One pixel of `intrapixel`, at `p`. One function per sample size: as
/// one body it used 75.4% of its rlimit on arm64.
fn intra_pixel(row: &mut [u8], p: usize, px: usize, undo: bool)
    requires
        px == 3 || px == 4 || px == 6 || px == 8,
        p + px <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|o: int|
            0 <= o < px ==> #[trigger] final(row)@[p + o] == spec_intra_at(
                old(row)@,
                p as int,
                px as int,
                undo,
                o,
            ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(p <= j < p + px) ==> #[trigger] final(row)@[j] == old(
                row,
            )@[j],
{
    if px <= 4 {
        intra_pixel8(row, p, Ghost(px), undo);
    } else {
        intra_pixel16(row, p, Ghost(px), undo);
    }
}

/// `intra_pixel` for an 8-bit pixel.
#[allow(clippy::cast_possible_truncation)]  // each value is reduced below 256 first
fn intra_pixel8(row: &mut [u8], p: usize, Ghost(px): Ghost<usize>, undo: bool)
    requires
        px == 3 || px == 4,
        p + px <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|o: int|
            0 <= o < px ==> #[trigger] final(row)@[p + o] == spec_intra_at(
                old(row)@,
                p as int,
                px as int,
                undo,
                o,
            ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(p <= j < p + px) ==> #[trigger] final(row)@[j] == old(
                row,
            )@[j],
{
    let _len = row.len();
    let g = row[p + 1] as u16;
    let r = row[p] as u16;
    let b = row[p + 2] as u16;
    let (r, b) = if undo {
        ((r + g) % 256, (b + g) % 256)
    } else {
        ((r + 256 - g) % 256, (b + 256 - g) % 256)
    };
    row[p] = r as u8;
    row[p + 2] = b as u8;
}

/// `intra_pixel` for a 16-bit pixel. On a prover of its own: sharing one,
/// its rlimit count swung between 34% and 88% of the default with the
/// module's other queries (#668).
#[allow(clippy::cast_possible_truncation)]  // each value is reduced below 256 first
#[verifier::spinoff_prover]
fn intra_pixel16(row: &mut [u8], p: usize, Ghost(px): Ghost<usize>, undo: bool)
    requires
        px == 6 || px == 8,
        p + px <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|o: int|
            0 <= o < px ==> #[trigger] final(row)@[p + o] == spec_intra_at(
                old(row)@,
                p as int,
                px as int,
                undo,
                o,
            ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(p <= j < p + px) ==> #[trigger] final(row)@[j] == old(
                row,
            )@[j],
{
    let _len = row.len();
    let g = row[p + 2] as u32 * 256 + row[p + 3] as u32;
    let r = row[p] as u32 * 256 + row[p + 1] as u32;
    let b = row[p + 4] as u32 * 256 + row[p + 5] as u32;
    let ghost f = row@;
    proof {
        assert(g as int == spec_sample16(f, p + 2));
        assert(r as int == spec_sample16(f, p as int));
        assert(b as int == spec_sample16(f, p + 4));
    }
    let (r, b) = if undo {
        ((r + g) % 65536, (b + g) % 65536)
    } else {
        ((r + 65536 - g) % 65536, (b + 65536 - g) % 65536)
    };
    proof {
        assert(r as int == spec_apply16(spec_sample16(f, p as int), spec_sample16(f, p + 2), undo));
        assert(b as int == spec_apply16(spec_sample16(f, p + 4), spec_sample16(f, p + 2), undo));
    }
    row[p] = (r / 256) as u8;
    row[p + 1] = (r % 256) as u8;
    row[p + 4] = (b / 256) as u8;
    row[p + 5] = (b % 256) as u8;
    proof {
        assert forall|o: int| 0 <= o < px implies #[trigger] row@[p + o] == spec_intra_at(
            f,
            p as int,
            px as int,
            undo,
            o,
        ) by {
            if o == 0 || o == 1 {
                assert(o % 2 == o);
            } else if o == 4 || o == 5 {
                assert(o % 2 == o - 4);
            }
        }
    }
}

/// `png_do_read_intrapixel` (`undo`) and `png_do_write_intrapixel`: MNG's
/// intrapixel differencing (filter method 64), which stores red and blue
/// less green. Only RGB and RGBA rows of 8 or 16 bits change; the first
/// `width` pixels of `row` that fit in it are done.
///
/// Verified (verus/theorems/RT6.md): byte `t` of each of those pixels is
/// `spec_intra_at` of the row, and every other byte is unchanged.
pub fn intrapixel(row: &mut [u8], color_type: u8, bit_depth: u8, width: u32, undo: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_intra_px(color_type, bit_depth) == 0 ==> final(row)@ == old(row)@,
        spec_intra_px(color_type, bit_depth) != 0 ==> ({
            let px = spec_intra_px(color_type, bit_depth);
            let n = spec_min(width as int, old(row)@.len() as int / px);
            forall|t: int|
                0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < n * px {
                    spec_intra_at(old(row)@, (t / px) * px, px, undo, t % px)
                } else {
                    old(row)@[t]
                }
        }),
{
    let px: usize = if bit_depth == 8 && color_type == RGB {
        3
    } else if bit_depth == 8 && color_type == RGB_ALPHA {
        4
    } else if bit_depth == 16 && color_type == RGB {
        6
    } else if bit_depth == 16 && color_type == RGB_ALPHA {
        8
    } else {
        return ;
    };
    let len = row.len();
    let width = ux(width);
    let n = if width < len / px {
        width
    } else {
        len / px
    };
    proof {
        lemma_blocks_fit(n as int, len as int, px as int);
    }
    let ghost f = row@;
    let mut i: usize = 0;
    while i < n
        invariant
            px == 3 || px == 4 || px == 6 || px == 8,
            n * px <= len,
            len == f.len(),
            row@.len() == f.len(),
            f == old(row)@,
            i <= n,
            forall|t: int|
                0 <= t < f.len() ==> #[trigger] row@[t] == if t < i * px {
                    spec_intra_at(f, (t / px as int) * px as int, px as int, undo, t % px as int)
                } else {
                    f[t]
                },
        decreases n - i,
    {
        proof {
            assert((i + 1) * px <= n * px) by (nonlinear_arith)
                requires
                    i < n,
            ;
            assert((i + 1) * px == i * px + px) by (nonlinear_arith);
        }
        let p = i * px;
        let ghost before = row@;
        intra_pixel(row, p, px, undo);
        proof {
            assert forall|t: int| 0 <= t < f.len() implies #[trigger] row@[t] == if t < (i + 1)
                * px {
                spec_intra_at(f, (t / px as int) * px as int, px as int, undo, t % px as int)
            } else {
                f[t]
            } by {
                if p <= t < p + px {
                    lemma_block(t, i as int, px as int);
                    assert forall|q: int| p <= q < p + px implies #[trigger] before[q] == f[q] by {}
                    assert(row@[p + (t - p)] == spec_intra_at(before, p as int, px as int, undo, t - p));
                }
            }
        }
        i += 1;
    }
}

} // verus!

#[cfg(test)]
#[allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss
)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;
    use crate::compose::{Tables, do_gamma};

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
        let pixel_depth = channels * bit_depth;
        RowInfo {
            width,
            rowbytes: (width as usize * usize::from(pixel_depth)).div_ceil(8),
            color_type,
            bit_depth,
            channels,
            pixel_depth,
        }
    }

    /// `count` samples of `bits` bits, most significant first.
    fn read_samples(bytes: &[u8], bits: usize, count: usize) -> Vec<u16> {
        (0..count)
            .map(|k| {
                if bits == 16 {
                    u16::from_be_bytes([bytes[2 * k], bytes[2 * k + 1]])
                } else {
                    let at = k * bits;
                    u16::from((bytes[at / 8] >> (8 - bits - at % 8)) & ((1u16 << bits) - 1) as u8)
                }
            })
            .collect()
    }

    /// Packs samples, filling the padding bits of the last byte at random.
    fn write_samples(samples: &[u16], bits: usize, rng: &mut Rng) -> Vec<u8> {
        let nbytes = (samples.len() * bits).div_ceil(8);
        let mut out = vec![0u8; nbytes];
        for (k, &v) in samples.iter().enumerate() {
            if bits == 16 {
                out[2 * k..2 * k + 2].copy_from_slice(&v.to_be_bytes());
            } else {
                let at = k * bits;
                out[at / 8] |= (v as u8) << (8 - bits - at % 8);
            }
        }
        for bit in samples.len() * bits..nbytes * 8 {
            if rng.byte() & 1 == 1 {
                out[bit / 8] |= 0x80 >> (bit % 8);
            }
        }
        out
    }

    /// Half the time from a tiny alphabet, so that equal pixels are common.
    fn rand_samples(rng: &mut Rng, n: usize, bits: usize) -> Vec<u16> {
        let small = rng.byte() & 1 == 1;
        (0..n)
            .map(|_| {
                let v = if small {
                    rng.below(3) & ((1 << bits) - 1)
                } else {
                    rng.below(1 << bits)
                };
                v as u16
            })
            .collect()
    }

    /// Runs `f` on a buffer holding `input`, junk up to the longer of
    /// `input` and `want`, then poison; checks the info, the result bytes and
    /// that nothing past them was written.
    fn check(
        rng: &mut Rng,
        ctx: &str,
        input_info: RowInfo,
        input: &[u8],
        want_info: RowInfo,
        want: &[u8],
        f: impl FnOnce(&mut RowInfo, &mut [u8]),
    ) {
        check_with_headroom(rng, ctx, (input_info, input), (want_info, want), 0, f);
    }

    /// As `check`, with `headroom` more junk bytes before the poison, to see
    /// whether a function wrongly widens a row it should leave alone.
    fn check_with_headroom(
        rng: &mut Rng,
        ctx: &str,
        (input_info, input): (RowInfo, &[u8]),
        (want_info, want): (RowInfo, &[u8]),
        headroom: usize,
        f: impl FnOnce(&mut RowInfo, &mut [u8]),
    ) {
        assert_eq!(want_info.rowbytes, want.len(), "{ctx}: bad expectation");
        let cap = want.len().max(input.len());
        let mut buf = input.to_vec();
        while buf.len() < cap + headroom {
            buf.push(rng.byte());
        }
        buf.extend([POISON; 5]);
        let before = buf.clone();
        let mut info = input_info;
        f(&mut info, &mut buf);
        assert_eq!(info, want_info, "{ctx}: row info");
        assert_eq!(&buf[..want.len()], want, "{ctx}: row bytes");
        assert!(
            buf[cap..] == before[cap..],
            "{ctx}: bytes past the result written"
        );
    }

    /// The row and the info come back as they went in.
    fn check_unchanged(
        rng: &mut Rng,
        ctx: &str,
        info: RowInfo,
        input: &[u8],
        f: impl FnOnce(&mut RowInfo, &mut [u8]),
    ) {
        check_with_headroom(rng, ctx, (info, input), (info, input), 64, f);
    }

    const WIDTHS: std::ops::RangeInclusive<u32> = 1..=33;

    #[test]
    fn row_bytes_matches_the_macro() {
        for depth in [1u8, 2, 4, 8, 16, 24, 32, 48, 64] {
            for w in 0..=40u32 {
                assert_eq!(
                    row_bytes(depth, w),
                    (w as usize * usize::from(depth)).div_ceil(8),
                    "depth {depth} width {w}"
                );
            }
        }
        assert_eq!(row_bytes(8, u32::MAX), u32::MAX as usize);
    }

    #[test]
    fn unpack_matches_oracle() {
        let mut rng = Rng::new(1);
        for color_type in [GRAY, PALETTE] {
            for bd in [1u8, 2, 4] {
                for w in WIDTHS {
                    for _ in 0..6 {
                        let info = shape(w, color_type, bd);
                        let samples = rand_samples(&mut rng, w as usize, usize::from(bd));
                        let input = write_samples(&samples, usize::from(bd), &mut rng);
                        let want: Vec<u8> = samples.iter().map(|&s| s as u8).collect();
                        let want_info = shape(w, color_type, 8);
                        check(
                            &mut rng,
                            &format!("ct {color_type} bd {bd} w {w}"),
                            info,
                            &input,
                            want_info,
                            &want,
                            unpack,
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn unpack_leaves_bytes_and_16_bit_rows_alone() {
        let mut rng = Rng::new(2);
        for (ct, bd) in [
            (GRAY, 8),
            (GRAY, 16),
            (RGB, 8),
            (RGB_ALPHA, 16),
            (PALETTE, 8),
        ] {
            let info = shape(7, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, unpack);
        }
    }

    #[test]
    fn widen_scales_each_depth_to_the_full_range() {
        for v in 0..2u8 {
            assert_eq!(widen(Widen::Scale1, v), v * 0xff, "1 bit {v}");
        }
        for v in 0..4u8 {
            assert_eq!(widen(Widen::Scale2, v), v * 0x55, "2 bit {v}");
        }
        for v in 0..16u8 {
            assert_eq!(widen(Widen::Scale4, v), v * 0x11, "4 bit {v}");
        }
        for v in 0..=255u8 {
            assert_eq!(widen(Widen::Same, v), v);
        }
    }

    // `spread` divides by `8 / bits`: a depth outside 1, 2 and 4 (0 among
    // them) or a row shorter than its width leaves the row alone.
    #[test]
    fn spread_leaves_other_depths_and_short_rows_alone() {
        let mut rng = Rng::new(3);
        let input = rng.bytes(16);
        for bits in [0u8, 3, 5, 8, 16, 255] {
            let mut row = input.clone();
            spread(&mut row, 16, bits, Widen::Same);
            assert_eq!(row, input, "bits {bits}");
        }
        for bits in [1u8, 2, 4] {
            let mut row = input.clone();
            spread(&mut row, 17, bits, Widen::Same);
            assert_eq!(row, input, "short row, bits {bits}");
            spread(&mut row, 0, bits, Widen::Same);
            assert_eq!(row, input, "width 0, bits {bits}");
        }
    }

    fn palette_of(rng: &mut Rng, n: usize) -> Vec<Color> {
        (0..n)
            .map(|_| Color {
                red: rng.byte(),
                green: rng.byte(),
                blue: rng.byte(),
            })
            .collect()
    }

    /// Covers the class of CVE-2011-0408 (`png_do_expand_palette` indexing a palette or `trans_alpha` table shorter than the sample range): the palettes here hold 5 or 0 entries and `trans_alpha` is shorter than `num_trans`, for 8-bit samples that index past both, and the oracle gives the row an index past the palette reads as black. No input of the CVE's report is used.
    #[test]
    fn expand_palette_matches_oracle() {
        let mut rng = Rng::new(3);
        // (num_trans, length of trans_alpha)
        let trans_cases = [
            (0usize, 0usize),
            (1, 1),
            (2, 6),
            (3, 3),
            (10, 4),
            (4, 0),
            (16, 16),
            (256, 256),
        ];
        for bd in [1u8, 2, 4, 8] {
            for w in WIDTHS {
                for pal_len in [256usize, 5, 0] {
                    for &(num_trans, alpha_len) in &trans_cases {
                        let palette = palette_of(&mut rng, pal_len);
                        let trans_alpha = rng.bytes(alpha_len);
                        let samples = rand_samples(&mut rng, w as usize, usize::from(bd));
                        let input = write_samples(&samples, usize::from(bd), &mut rng);
                        let mut want = Vec::new();
                        for &s in &samples {
                            let idx = usize::from(s);
                            let c = palette.get(idx).copied().unwrap_or_default();
                            want.extend([c.red, c.green, c.blue]);
                            if num_trans > 0 {
                                want.push(if idx < num_trans {
                                    trans_alpha.get(idx).copied().unwrap_or(255)
                                } else {
                                    255
                                });
                            }
                        }
                        let want_info = if num_trans > 0 {
                            shape(w, RGB_ALPHA, 8)
                        } else {
                            shape(w, RGB, 8)
                        };
                        check(
                            &mut rng,
                            &format!("bd {bd} w {w} pal {pal_len} trans {num_trans}/{alpha_len}"),
                            shape(w, PALETTE, bd),
                            &input,
                            want_info,
                            &want,
                            |i, r| {
                                expand_palette(
                                    i,
                                    r,
                                    &palette,
                                    &alpha_table(&trans_alpha, num_trans),
                                    num_trans,
                                )
                            },
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn expand_palette_leaves_other_rows_alone() {
        let mut rng = Rng::new(4);
        let palette = palette_of(&mut rng, 256);
        for (ct, bd) in [(GRAY, 8), (RGB, 8), (GRAY, 2), (RGB_ALPHA, 16)] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| {
                expand_palette(i, r, &palette, &alpha_table(&[1, 2, 3], 3), 3);
            });
        }
    }

    /// A transparent colour that matches pixel `pick` of `pixels` (each of
    /// `n` samples) about half the time, with garbage above the sample's
    /// bits, one channel perturbed a third of the time.
    fn trans_for(rng: &mut Rng, pixels: &[u16], n: usize, bits: usize) -> Color16 {
        let pixel = rng.below((pixels.len() / n) as u32) as usize;
        let mut s: Vec<u16> = pixels[pixel * n..(pixel + 1) * n].to_vec();
        if rng.below(3) == 0 {
            let c = rng.below(n as u32) as usize;
            s[c] ^= 1 << rng.below(bits as u32);
        }
        let junk = |rng: &mut Rng| -> u16 {
            if bits < 16 {
                (rng.next() as u16) << bits
            } else {
                0
            }
        };
        let mut t = Color16::default();
        if n == 1 {
            t.gray = s[0] | junk(rng);
        } else {
            t.red = s[0] | junk(rng);
            t.green = s[1] | junk(rng);
            t.blue = s[2] | junk(rng);
        }
        t
    }

    #[test]
    fn expand_gray_matches_oracle() {
        let mut rng = Rng::new(5);
        for bd in [1u8, 2, 4, 8, 16] {
            let bits = usize::from(bd);
            for w in WIDTHS {
                for round in 0..8 {
                    let samples = rand_samples(&mut rng, w as usize, bits);
                    let input = write_samples(&samples, bits, &mut rng);
                    let trans = match round % 4 {
                        0 => None,
                        1 => Some(Color16 {
                            gray: rng.next() as u16,
                            ..Color16::default()
                        }),
                        _ => Some(trans_for(&mut rng, &samples, 1, bits)),
                    };
                    let ctx = format!("bd {bd} w {w} trans {trans:?}");
                    let scale = 255 / ((1u16 << bd.min(8)) - 1);
                    let (want_info, want) = match trans {
                        None if bd >= 8 => (shape(w, GRAY, bd), input.clone()),
                        None => (
                            shape(w, GRAY, 8),
                            samples.iter().map(|&s| (s * scale) as u8).collect(),
                        ),
                        Some(t) => {
                            let key = match bd {
                                16 => t.gray,
                                8 => t.gray & 0xff,
                                _ => t.gray & ((1 << bd) - 1),
                            };
                            let mut out = Vec::new();
                            for &s in &samples {
                                let alpha = if s == key { 0 } else { 255 };
                                if bd == 16 {
                                    out.extend(s.to_be_bytes());
                                    out.extend([alpha, alpha]);
                                } else {
                                    out.extend([(s * scale) as u8, alpha]);
                                }
                            }
                            (shape(w, GRAY_ALPHA, bd.max(8)), out)
                        }
                    };
                    check(
                        &mut rng,
                        &ctx,
                        shape(w, GRAY, bd),
                        &input,
                        want_info,
                        &want,
                        |i, r| {
                            expand(i, r, trans.as_ref());
                        },
                    );
                }
            }
        }
    }

    #[test]
    fn expand_rgb_matches_oracle() {
        let mut rng = Rng::new(6);
        for bd in [8u8, 16] {
            let bits = usize::from(bd);
            for w in WIDTHS {
                for round in 0..8 {
                    let samples = rand_samples(&mut rng, 3 * w as usize, bits);
                    let input = write_samples(&samples, bits, &mut rng);
                    let trans = match round % 4 {
                        0 => None,
                        1 => Some(Color16 {
                            red: rng.next() as u16,
                            green: rng.next() as u16,
                            blue: rng.next() as u16,
                            ..Color16::default()
                        }),
                        _ => Some(trans_for(&mut rng, &samples, 3, bits)),
                    };
                    let ctx = format!("bd {bd} w {w} trans {trans:?}");
                    let (want_info, want) = match trans {
                        None => (shape(w, RGB, bd), input.clone()),
                        Some(t) => {
                            let mask = if bd == 8 { 0xff } else { 0xffff };
                            let key = [t.red & mask, t.green & mask, t.blue & mask];
                            let mut out = Vec::new();
                            for px in samples.chunks(3) {
                                let alpha = if px == key { 0 } else { 255 };
                                for &s in px {
                                    if bd == 16 {
                                        out.extend(s.to_be_bytes());
                                    } else {
                                        out.push(s as u8);
                                    }
                                }
                                out.extend(if bd == 16 {
                                    vec![alpha; 2]
                                } else {
                                    vec![alpha]
                                });
                            }
                            (shape(w, RGB_ALPHA, bd), out)
                        }
                    };
                    check(
                        &mut rng,
                        &ctx,
                        shape(w, RGB, bd),
                        &input,
                        want_info,
                        &want,
                        |i, r| {
                            expand(i, r, trans.as_ref());
                        },
                    );
                }
            }
        }
    }

    #[test]
    fn expand_leaves_other_rows_alone() {
        let mut rng = Rng::new(7);
        let t = Color16 {
            pad: 0,
            red: 1,
            green: 2,
            blue: 3,
            gray: 4,
            index: 0,
        };
        for (ct, bd) in [
            (PALETTE, 8),
            (GRAY_ALPHA, 8),
            (GRAY_ALPHA, 16),
            (RGB_ALPHA, 8),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| {
                expand(i, r, Some(&t))
            });
        }
    }

    /// With `trans_color`, a 16 bit gray row or an 8 or 16 bit RGB row
    /// whose `rowbytes` is not `width` pixels is left alone, row and `info`.
    #[test]
    fn expand_leaves_inconsistent_rows_alone() {
        let mut rng = Rng::new(19);
        let t = Color16 {
            pad: 0,
            red: 1,
            green: 2,
            blue: 3,
            gray: 4,
            index: 0,
        };
        for (ct, bd) in [(GRAY, 16u8), (RGB, 8), (RGB, 16)] {
            let info = shape(9, ct, bd);
            for rowbytes in [info.rowbytes - 1, info.rowbytes + 1] {
                let odd = RowInfo { rowbytes, ..info };
                let input = rng.bytes(rowbytes);
                check_unchanged(&mut rng, "rowbytes", odd, &input, |i, r| {
                    expand(i, r, Some(&t))
                });
            }
        }
    }

    #[test]
    fn expand_16_matches_oracle() {
        let mut rng = Rng::new(8);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for w in 1..=17u32 {
                let info = shape(w, ct, 8);
                let input = rng.bytes(info.rowbytes);
                let want: Vec<u8> = input.iter().flat_map(|&b| [b, b]).collect();
                // b * 257, the same thing as two equal bytes.
                for (pair, &b) in want.chunks(2).zip(&input) {
                    assert_eq!(u16::from_be_bytes([pair[0], pair[1]]), u16::from(b) * 257);
                }
                check(
                    &mut rng,
                    &format!("ct {ct} w {w}"),
                    info,
                    &input,
                    shape(w, ct, 16),
                    &want,
                    expand_16,
                );
            }
        }
    }

    #[test]
    fn expand_16_leaves_other_rows_alone() {
        let mut rng = Rng::new(9);
        for (ct, bd) in [(PALETTE, 8), (GRAY, 16), (RGB, 16), (GRAY, 4), (GRAY, 1)] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, expand_16);
        }
    }

    #[test]
    fn unshift_matches_oracle() {
        let mut rng = Rng::new(10);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for bd in [1u8, 2, 4, 8, 16] {
                if bd < 8 && ct != GRAY {
                    continue;
                }
                let bits = usize::from(bd);
                let channels = usize::from(channels_of(ct));
                for w in 1..=17u32 {
                    for _ in 0..10 {
                        let info = shape(w, ct, bd);
                        let sig_of = |rng: &mut Rng| rng.below(u32::from(bd) + 2) as u8;
                        let sig = Color8 {
                            red: sig_of(&mut rng),
                            green: sig_of(&mut rng),
                            blue: sig_of(&mut rng),
                            gray: sig_of(&mut rng),
                            alpha: sig_of(&mut rng),
                        };
                        let per_channel: Vec<u8> = match ct {
                            GRAY => vec![sig.gray],
                            RGB => vec![sig.red, sig.green, sig.blue],
                            GRAY_ALPHA => vec![sig.gray, sig.alpha],
                            _ => vec![sig.red, sig.green, sig.blue, sig.alpha],
                        };
                        let input = rng.bytes(info.rowbytes);
                        let count = info.rowbytes * 8 / bits;
                        let samples = read_samples(&input, bits, count);
                        let shifted: Vec<u16> = samples
                            .iter()
                            .enumerate()
                            .map(|(k, &s)| {
                                let shift = i32::from(bd) - i32::from(per_channel[k % channels]);
                                if shift <= 0 || shift >= i32::from(bd) {
                                    s
                                } else {
                                    s >> shift
                                }
                            })
                            .collect();
                        let want = write_samples(&shifted, bits, &mut rng);
                        assert_eq!(want.len(), input.len());
                        check(
                            &mut rng,
                            &format!("ct {ct} bd {bd} w {w} sig {sig:?}"),
                            info,
                            &input,
                            info,
                            &want,
                            |i, r| unshift(i, r, &sig),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn unshift_leaves_palette_alone() {
        let mut rng = Rng::new(11);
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
            check_unchanged(&mut rng, "palette", info, &input, |i, r| {
                unshift(i, r, &sig)
            });
        }
    }

    #[test]
    fn scale_16_to_8_matches_oracle() {
        let mut rng = Rng::new(12);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for w in 1..=17u32 {
                for _ in 0..8 {
                    let info = shape(w, ct, 16);
                    let input = rng.bytes(info.rowbytes);
                    let want: Vec<u8> = read_samples(&input, 16, info.rowbytes / 2)
                        .iter()
                        .map(|&v| ((u32::from(v) * 255 + 32895) >> 16) as u8)
                        .collect();
                    check(
                        &mut rng,
                        &format!("ct {ct} w {w}"),
                        info,
                        &input,
                        shape(w, ct, 8),
                        &want,
                        scale_16_to_8,
                    );
                }
            }
        }
    }

    #[test]
    fn scale_16_to_8_is_exact_for_every_value() {
        let mut rng = Rng::new(13);
        let input: Vec<u8> = (0..=u16::MAX).flat_map(u16::to_be_bytes).collect();
        // round(V / 257), in integers.
        let want: Vec<u8> = (0..=u32::from(u16::MAX))
            .map(|v| ((2 * v + 257) / 514) as u8)
            .collect();
        check(
            &mut rng,
            "all values",
            shape(65536, GRAY, 16),
            &input,
            shape(65536, GRAY, 8),
            &want,
            scale_16_to_8,
        );
    }

    #[test]
    fn chop_matches_oracle() {
        let mut rng = Rng::new(14);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for w in 1..=17u32 {
                let info = shape(w, ct, 16);
                let input = rng.bytes(info.rowbytes);
                let want: Vec<u8> = read_samples(&input, 16, info.rowbytes / 2)
                    .iter()
                    .map(|&v| (v >> 8) as u8)
                    .collect();
                check(
                    &mut rng,
                    &format!("ct {ct} w {w}"),
                    info,
                    &input,
                    shape(w, ct, 8),
                    &want,
                    chop,
                );
            }
        }
    }

    #[test]
    fn scale_and_chop_leave_8_bit_rows_alone() {
        let mut rng = Rng::new(15);
        for (ct, bd) in [(GRAY, 8), (RGB, 8), (GRAY, 4), (PALETTE, 8)] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "scale", info, &input, scale_16_to_8);
            check_unchanged(&mut rng, "chop", info, &input, chop);
        }
    }

    /// Pixels of `channels` samples of `bits` bits.
    fn pixels_of(input: &[u8], bits: usize, channels: usize, width: usize) -> Vec<Vec<u16>> {
        read_samples(input, bits, channels * width)
            .chunks(channels)
            .map(<[u16]>::to_vec)
            .collect()
    }

    fn flatten(pixels: &[Vec<u16>], bits: usize, rng: &mut Rng) -> Vec<u8> {
        let all: Vec<u16> = pixels.iter().flatten().copied().collect();
        write_samples(&all, bits, rng)
    }

    #[test]
    fn strip_channel_matches_oracle() {
        let mut rng = Rng::new(16);
        // (color type, channels): the filler variants keep their type.
        let kinds = [
            (GRAY_ALPHA, 2u8, GRAY),
            (GRAY, 2, GRAY),
            (RGB_ALPHA, 4, RGB),
            (RGB, 4, RGB),
        ];
        for (ct, channels, out_ct) in kinds {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                for w in 1..=17u32 {
                    for at_start in [true, false] {
                        let info = shape_ch(w, ct, bd, channels);
                        let input = rng.bytes(info.rowbytes);
                        let pixels = pixels_of(&input, bits, usize::from(channels), w as usize);
                        let kept: Vec<Vec<u16>> = pixels
                            .iter()
                            .map(|p| {
                                if at_start {
                                    p[1..].to_vec()
                                } else {
                                    p[..p.len() - 1].to_vec()
                                }
                            })
                            .collect();
                        let want = flatten(&kept, bits, &mut rng);
                        let want_info = shape_ch(w, out_ct, bd, channels - 1);
                        check(
                            &mut rng,
                            &format!("ct {ct} ch {channels} bd {bd} w {w} at_start {at_start}"),
                            info,
                            &input,
                            want_info,
                            &want,
                            |i, r| strip_channel(i, r, at_start),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn strip_channel_leaves_other_rows_alone() {
        let mut rng = Rng::new(17);
        // (color type, channels, depth): no filler left, or no such depth.
        let cases = [
            (GRAY, 1u8, 8u8),
            (RGB, 3, 8),
            (RGB, 3, 16),
            (PALETTE, 1, 8),
            (GRAY_ALPHA, 2, 4),
            (GRAY, 2, 1),
            (RGB_ALPHA, 4, 4),
        ];
        for (ct, channels, bd) in cases {
            for at_start in [true, false] {
                let info = shape_ch(5, ct, bd, channels);
                let input = rng.bytes(info.rowbytes);
                check_unchanged(&mut rng, "no-op", info, &input, |i, r| {
                    strip_channel(i, r, at_start);
                });
            }
        }
    }

    /// The CVE-2006-0481 class: a `rowbytes` past the end of the row, whole
    /// or rounded up to whole pixels, leaves row and `info` unchanged.
    #[test]
    fn strip_channel_refuses_rowbytes_past_the_row() {
        for (ct, channels, bd) in [
            (GRAY_ALPHA, 2u8, 8u8),
            (GRAY_ALPHA, 2, 16),
            (RGB_ALPHA, 4, 8),
            (RGB_ALPHA, 4, 16),
        ] {
            let info = shape_ch(5, ct, bd, channels);
            let px = usize::from(channels * bd / 8);
            for (rowbytes, len) in [
                (info.rowbytes + 1, info.rowbytes),
                (info.rowbytes - 1, info.rowbytes - 1),
                (usize::MAX, info.rowbytes),
                (usize::MAX - px + 2, info.rowbytes),
            ] {
                for at_start in [true, false] {
                    let mut got = RowInfo { rowbytes, ..info };
                    let input: Vec<u8> = (0..len).map(|i| i as u8).collect();
                    let mut row = input.clone();
                    strip_channel(&mut got, &mut row, at_start);
                    assert_eq!(row, input, "{ct} {bd} {rowbytes} {len} {at_start}");
                    assert_eq!(got, RowInfo { rowbytes, ..info });
                }
            }
        }
    }

    #[test]
    fn gray_to_rgb_matches_oracle() {
        let mut rng = Rng::new(18);
        for ct in [GRAY, GRAY_ALPHA] {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let pixels = pixels_of(&input, bits, usize::from(info.channels), w as usize);
                    let out: Vec<Vec<u16>> = pixels
                        .iter()
                        .map(|p| {
                            let mut q = vec![p[0]; 3];
                            q.extend_from_slice(&p[1..]);
                            q
                        })
                        .collect();
                    let want = flatten(&out, bits, &mut rng);
                    check(
                        &mut rng,
                        &format!("ct {ct} bd {bd} w {w}"),
                        info,
                        &input,
                        shape(w, ct | 2, bd),
                        &want,
                        gray_to_rgb,
                    );
                }
            }
        }
    }

    #[test]
    fn gray_to_rgb_leaves_other_rows_alone() {
        let mut rng = Rng::new(19);
        for (ct, bd) in [
            (GRAY, 1),
            (GRAY, 2),
            (GRAY, 4),
            (RGB, 8),
            (PALETTE, 8),
            (RGB_ALPHA, 16),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, gray_to_rgb);
        }
    }

    #[test]
    fn gray_to_rgb_leaves_inconsistent_rows_alone() {
        // A bit depth that is not 8 or 16, or a channel count that is not
        // the colour type's, says nothing reliable about the result's size.
        let mut rng = Rng::new(42);
        for (ct, bd, channels) in [
            (GRAY, 12, 1),
            (GRAY_ALPHA, 12, 2),
            (GRAY, 255, 1),
            (GRAY, 8, 0),
            (GRAY, 8, 2),
            (GRAY, 8, 255),
            (GRAY_ALPHA, 16, 1),
            (GRAY_ALPHA, 8, 254),
        ] {
            let width = 9u32;
            let info = RowInfo {
                width,
                rowbytes: width as usize * 8,
                color_type: ct,
                bit_depth: bd,
                channels,
                pixel_depth: channels.wrapping_mul(bd),
            };
            let input = rng.bytes(info.rowbytes);
            let ctx = format!("ct {ct} bd {bd} channels {channels}");
            check_unchanged(&mut rng, &ctx, info, &input, gray_to_rgb);
        }
    }

    #[test]
    fn do_gamma_maps_colour_samples_only() {
        let mut rng = Rng::new(23);
        let t8: Vec<u8> = (0..=255u8).map(|v| 255 - v).collect();
        // shift 3: 32 subtables; the value is the sample's high byte and
        // low byte >> 3, here made recognisable.
        let shift = 3u32;
        let t16: Vec<u16> = (0..32 * 256)
            .map(|k| ((k % 256) as u16) << 8 | (k / 256) as u16)
            .collect();
        for (ct, bd) in [
            (GRAY, 8u8),
            (RGB, 8),
            (GRAY_ALPHA, 8),
            (RGB_ALPHA, 8),
            (GRAY, 16),
            (RGB, 16),
            (GRAY_ALPHA, 16),
            (RGB_ALPHA, 16),
        ] {
            for w in WIDTHS {
                let info = shape(w, ct, bd);
                let input = rng.bytes(info.rowbytes);
                let colour = match ct {
                    GRAY | GRAY_ALPHA => 1,
                    _ => 3,
                };
                let channels = usize::from(info.channels);
                let want: Vec<u8> = if bd == 8 {
                    input
                        .iter()
                        .enumerate()
                        .map(|(k, &b)| {
                            if k % channels < colour {
                                t8[usize::from(b)]
                            } else {
                                b
                            }
                        })
                        .collect()
                } else {
                    let mut o = input.clone();
                    for (k, s) in o.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                        if k % channels < colour {
                            let v = t16[(usize::from(s[1]) >> shift) * 256 + usize::from(s[0])];
                            s.copy_from_slice(&v.to_be_bytes());
                        }
                    }
                    o
                };
                check(
                    &mut rng,
                    &format!("ct {ct} bd {bd} w {w}"),
                    info,
                    &input,
                    info,
                    &want,
                    |i, r| {
                        do_gamma(
                            i,
                            r,
                            &Tables::new(Some(&t8), None, None, Some(&t16), None, None, shift),
                        );
                    },
                );
            }
        }
    }

    #[test]
    fn do_gamma_on_low_bit_gray_maps_each_pixel() {
        let mut rng = Rng::new(24);
        let t8: Vec<u8> = (0..=255u32).map(|v| ((v * 7 + 3) & 0xff) as u8).collect();
        for bd in [2u8, 4] {
            let bits = usize::from(bd);
            for w in WIDTHS {
                let info = shape(w, GRAY, bd);
                let input = rng.bytes(info.rowbytes);
                let px = read_samples(&input, bits, info.rowbytes * 8 / bits);
                let scale = 255 / ((1u32 << bd) - 1);
                let out: Vec<u16> = px
                    .iter()
                    .map(|&v| u16::from(t8[(u32::from(v) * scale) as usize] >> (8 - bd)))
                    .collect();
                let want = write_samples(&out, bits, &mut rng);
                check(
                    &mut rng,
                    &format!("bd {bd} w {w}"),
                    info,
                    &input,
                    info,
                    &want,
                    |i, r| {
                        do_gamma(
                            i,
                            r,
                            &Tables::new(Some(&t8), None, None, None, None, None, 0),
                        );
                    },
                );
            }
        }
        for (ct, bd) in [(GRAY, 1u8), (PALETTE, 8), (PALETTE, 4)] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| {
                do_gamma(
                    i,
                    r,
                    &Tables::new(Some(&t8), None, None, None, None, None, 0),
                );
            });
        }
        let info = shape(9, RGB, 8);
        let input = rng.bytes(info.rowbytes);
        check_unchanged(&mut rng, "no table", info, &input, |i, r| {
            do_gamma(i, r, &Tables::none());
        });
    }

    #[test]
    fn read_filler_matches_oracle() {
        let mut rng = Rng::new(21);
        for ct in [GRAY, RGB] {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                for w in WIDTHS {
                    for after in [true, false] {
                        for filler in [0u16, 0x00ab, 0x1234, 0xffff] {
                            let info = shape(w, ct, bd);
                            let input = rng.bytes(info.rowbytes);
                            let fill = if bd == 8 { filler & 0xff } else { filler };
                            let out: Vec<Vec<u16>> =
                                pixels_of(&input, bits, usize::from(info.channels), w as usize)
                                    .into_iter()
                                    .map(|mut p| {
                                        if after {
                                            p.push(fill);
                                        } else {
                                            p.insert(0, fill);
                                        }
                                        p
                                    })
                                    .collect();
                            let want = flatten(&out, bits, &mut rng);
                            let mut want_info = shape_ch(w, ct, bd, info.channels + 1);
                            want_info.color_type = ct;
                            check(
                                &mut rng,
                                &format!("ct {ct} bd {bd} w {w} after {after} filler {filler:#x}"),
                                info,
                                &input,
                                want_info,
                                &want,
                                |i, r| read_filler(i, r, filler, after),
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn read_filler_leaves_other_rows_alone() {
        let mut rng = Rng::new(22);
        for (ct, bd) in [
            (GRAY, 4),
            (GRAY, 1),
            (RGB_ALPHA, 8),
            (GRAY_ALPHA, 16),
            (PALETTE, 8),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "filler", info, &input, |i, r| {
                read_filler(i, r, 0xff, true);
            });
        }
    }

    #[test]
    fn read_swap_alpha_matches_oracle() {
        let mut rng = Rng::new(20);
        for ct in [GRAY_ALPHA, RGB_ALPHA] {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let out: Vec<Vec<u16>> =
                        pixels_of(&input, bits, usize::from(info.channels), w as usize)
                            .into_iter()
                            .map(|mut p| {
                                let alpha = p.pop().unwrap_or_default();
                                p.insert(0, alpha);
                                p
                            })
                            .collect();
                    let want = flatten(&out, bits, &mut rng);
                    check(
                        &mut rng,
                        &format!("ct {ct} bd {bd} w {w}"),
                        info,
                        &input,
                        info,
                        &want,
                        |i, r| read_swap_alpha(i, r),
                    );
                }
            }
        }
    }

    #[test]
    fn read_invert_alpha_matches_oracle() {
        let mut rng = Rng::new(21);
        for ct in [GRAY_ALPHA, RGB_ALPHA] {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                let max = if bd == 8 { 255 } else { 65535 };
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let out: Vec<Vec<u16>> =
                        pixels_of(&input, bits, usize::from(info.channels), w as usize)
                            .into_iter()
                            .map(|mut p| {
                                if let Some(alpha) = p.last_mut() {
                                    *alpha = max - *alpha;
                                }
                                p
                            })
                            .collect();
                    let want = flatten(&out, bits, &mut rng);
                    check(
                        &mut rng,
                        &format!("ct {ct} bd {bd} w {w}"),
                        info,
                        &input,
                        info,
                        &want,
                        |i, r| read_invert_alpha(i, r),
                    );
                }
            }
        }
    }

    #[test]
    fn alpha_transforms_leave_other_rows_alone() {
        let mut rng = Rng::new(22);
        for (ct, bd) in [
            (GRAY, 8),
            (RGB, 8),
            (RGB, 16),
            (PALETTE, 8),
            (GRAY, 16),
            (GRAY, 2),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "swap", info, &input, |i, r| read_swap_alpha(i, r));
            check_unchanged(&mut rng, "invert", info, &input, |i, r| {
                read_invert_alpha(i, r)
            });
        }
    }

    #[test]
    fn invert_matches_oracle() {
        let mut rng = Rng::new(23);
        for (ct, bd) in [
            (GRAY, 1u8),
            (GRAY, 2),
            (GRAY, 4),
            (GRAY, 8),
            (GRAY, 16),
            (GRAY_ALPHA, 8),
            (GRAY_ALPHA, 16),
        ] {
            let bits = usize::from(bd);
            let channels = usize::from(channels_of(ct));
            for w in WIDTHS {
                let info = shape(w, ct, bd);
                let input = rng.bytes(info.rowbytes);
                let max = (1u32 << bd) - 1;
                // Every sample of the row's bytes, padding included; only
                // the gray sample of each pixel is inverted.
                let samples = read_samples(&input, bits, info.rowbytes * 8 / bits);
                let out: Vec<u16> = samples
                    .iter()
                    .enumerate()
                    .map(|(k, &s)| {
                        if k % channels == 0 {
                            (max - u32::from(s)) as u16
                        } else {
                            s
                        }
                    })
                    .collect();
                let want = write_samples(&out, bits, &mut rng);
                check(
                    &mut rng,
                    &format!("ct {ct} bd {bd} w {w}"),
                    info,
                    &input,
                    info,
                    &want,
                    |i, r| invert(i, r),
                );
            }
        }
    }

    #[test]
    fn invert_leaves_colour_rows_alone() {
        let mut rng = Rng::new(24);
        for (ct, bd) in [
            (RGB, 8),
            (RGB, 16),
            (RGB_ALPHA, 8),
            (RGB_ALPHA, 16),
            (PALETTE, 8),
            (PALETTE, 2),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| invert(i, r));
        }
    }

    #[test]
    fn swap_matches_oracle() {
        let mut rng = Rng::new(25);
        for ct in [GRAY, RGB, GRAY_ALPHA, RGB_ALPHA] {
            for w in WIDTHS {
                let info = shape(w, ct, 16);
                let input = rng.bytes(info.rowbytes);
                let swapped: Vec<u16> = read_samples(&input, 16, info.rowbytes / 2)
                    .iter()
                    .map(|v| v.swap_bytes())
                    .collect();
                let want = write_samples(&swapped, 16, &mut rng);
                check(
                    &mut rng,
                    &format!("ct {ct} w {w}"),
                    info,
                    &input,
                    info,
                    &want,
                    |i, r| {
                        swap(i, r);
                    },
                );
            }
        }
    }

    #[test]
    fn swap_leaves_other_depths_alone() {
        let mut rng = Rng::new(26);
        for (ct, bd) in [
            (GRAY, 1),
            (GRAY, 2),
            (GRAY, 4),
            (GRAY, 8),
            (RGB, 8),
            (PALETTE, 8),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| swap(i, r));
        }
    }

    #[test]
    fn packswap_matches_oracle() {
        let mut rng = Rng::new(27);
        for ct in [GRAY, PALETTE] {
            for bd in [1u8, 2, 4] {
                let bits = usize::from(bd);
                let per_byte = 8 / bits;
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let samples = read_samples(&input, bits, info.rowbytes * per_byte);
                    let reversed: Vec<u16> = samples
                        .chunks(per_byte)
                        .flat_map(|group| group.iter().rev().copied())
                        .collect();
                    let want = write_samples(&reversed, bits, &mut rng);
                    check(
                        &mut rng,
                        &format!("ct {ct} bd {bd} w {w}"),
                        info,
                        &input,
                        info,
                        &want,
                        |i, r| packswap(i, r),
                    );
                }
            }
        }
    }

    #[test]
    fn packswap_is_an_involution_over_all_bytes() {
        let mut rng = Rng::new(28);
        let input: Vec<u8> = (0..=255).collect();
        for bd in [1u8, 2, 4] {
            let info = shape(256 * 8 / u32::from(bd), GRAY, bd);
            let mut once = input.clone();
            packswap(&info, &mut once);
            assert_ne!(once, input, "bd {bd}");
            let mut twice = once.clone();
            packswap(&info, &mut twice);
            assert_eq!(twice, input, "bd {bd}");
        }
        for bd in [8u8, 16] {
            let info = shape(256 / u32::from(bd / 8), GRAY, bd);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| packswap(i, r));
        }
    }

    #[test]
    fn bgr_matches_oracle() {
        let mut rng = Rng::new(29);
        for ct in [RGB, RGB_ALPHA] {
            for bd in [8u8, 16] {
                let bits = usize::from(bd);
                for w in WIDTHS {
                    let info = shape(w, ct, bd);
                    let input = rng.bytes(info.rowbytes);
                    let out: Vec<Vec<u16>> =
                        pixels_of(&input, bits, usize::from(info.channels), w as usize)
                            .into_iter()
                            .map(|mut p| {
                                p.swap(0, 2);
                                p
                            })
                            .collect();
                    let want = flatten(&out, bits, &mut rng);
                    check(
                        &mut rng,
                        &format!("ct {ct} bd {bd} w {w}"),
                        info,
                        &input,
                        info,
                        &want,
                        |i, r| bgr(i, r),
                    );
                }
            }
        }
    }

    #[test]
    fn bgr_leaves_other_rows_alone() {
        let mut rng = Rng::new(30);
        for (ct, bd) in [
            (GRAY, 8),
            (GRAY, 16),
            (GRAY_ALPHA, 8),
            (GRAY_ALPHA, 16),
            (PALETTE, 8),
            (PALETTE, 4),
        ] {
            let info = shape(9, ct, bd);
            let input = rng.bytes(info.rowbytes);
            check_unchanged(&mut rng, "no-op", info, &input, |i, r| bgr(i, r));
        }
    }

    type RowFn = Box<dyn Fn(&mut RowInfo, &mut [u8])>;

    #[test]
    fn rows_too_short_for_the_result_are_left_alone() {
        let mut rng = Rng::new(31);
        let trans = Color16::default();
        let cases: Vec<(RowInfo, RowFn)> = vec![
            (shape(9, GRAY, 4), Box::new(unpack)),
            (
                shape(9, PALETTE, 8),
                Box::new(|i, r| expand_palette(i, r, &[], &alpha_table(&[], 0), 0)),
            ),
            (
                shape(9, PALETTE, 8),
                Box::new(|i, r| expand_palette(i, r, &[], &alpha_table(&[1], 1), 1)),
            ),
            (
                shape(9, GRAY, 2),
                Box::new(move |i, r| expand(i, r, Some(&trans))),
            ),
            (
                shape(9, GRAY, 8),
                Box::new(move |i, r| expand(i, r, Some(&trans))),
            ),
            (
                shape(9, GRAY, 16),
                Box::new(move |i, r| expand(i, r, Some(&trans))),
            ),
            (
                shape(9, RGB, 8),
                Box::new(move |i, r| expand(i, r, Some(&trans))),
            ),
            (
                shape(9, RGB, 16),
                Box::new(move |i, r| expand(i, r, Some(&trans))),
            ),
            (shape(9, GRAY, 8), Box::new(expand_16)),
            (shape(9, GRAY, 8), Box::new(gray_to_rgb)),
            (shape(9, GRAY_ALPHA, 16), Box::new(gray_to_rgb)),
            (shape(9, GRAY, 16), Box::new(scale_16_to_8)),
            (shape(9, GRAY, 16), Box::new(chop)),
            (
                shape_ch(9, RGB, 8, 4),
                Box::new(|i, r| strip_channel(i, r, true)),
            ),
        ];
        for (n, (info, f)) in cases.into_iter().enumerate() {
            let input = rng.bytes(info.rowbytes);
            // The widening functions get exactly the input's length, with no
            // room for the result; the last three shrink the row, so they get
            // a byte less than the row itself.
            let cut = usize::from(n >= 11);
            check_unchanged(&mut rng, &format!("case {n}"), info, &input, |i, r| {
                f(i, &mut r[..input.len() - cut]);
            });
        }
    }
}

#[cfg(test)]
mod intrapixel_tests {
    use super::intrapixel;

    #[test]
    fn eight_bit_rgb_matches_libpng_and_round_trips() {
        // libpng writes R-G, G, B-G (pngwrite.c, png_do_write_intrapixel).
        let mut row = [200, 100, 50, 10, 20, 30];
        intrapixel(&mut row, 2, 8, 2, false);
        assert_eq!(row, [100, 100, 206, 246, 20, 10]);
        intrapixel(&mut row, 2, 8, 2, true);
        assert_eq!(row, [200, 100, 50, 10, 20, 30]);
    }

    #[test]
    fn sixteen_bit_rgba_keeps_green_and_alpha() {
        let mut row = [0x10, 0x00, 0x20, 0x00, 0x05, 0x00, 0xab, 0xcd];
        intrapixel(&mut row, 6, 16, 1, false);
        assert_eq!(row, [0xf0, 0x00, 0x20, 0x00, 0xe5, 0x00, 0xab, 0xcd]);
        intrapixel(&mut row, 6, 16, 1, true);
        assert_eq!(row, [0x10, 0x00, 0x20, 0x00, 0x05, 0x00, 0xab, 0xcd]);
    }

    #[test]
    fn gray_and_palette_rows_are_left_alone() {
        for (color_type, depth) in [(0, 8), (4, 8), (3, 8), (2, 4)] {
            let mut row = [9u8; 8];
            intrapixel(&mut row, color_type, depth, 2, false);
            assert_eq!(row, [9u8; 8], "color type {color_type} depth {depth}");
        }
    }
}
