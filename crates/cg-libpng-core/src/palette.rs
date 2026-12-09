//! Finding the largest palette index a row uses, to report an image whose
//! palette is smaller than its pixels need.
//!
//! Upstream: `png_do_check_palette_indexes` in pngtrans.c.
//!
//! `largest_index` is verified (verus/theorems/TB1.md): every index it
//! derives from a row fits the bit depth, so the result stays within
//! `2^bit_depth - 1` or the `max` it was given. `alpha_copy`, the tRNS
//! values on the stack for the palette transforms, is verified too
//! (verus/theorems/FV2.md).

use vstd::prelude::*;

verus! {

/// The largest index a pixel of `bit_depth` bits can hold, for the depths
/// a palette image has.
pub open spec fn spec_limit(bit_depth: u8) -> int {
    if bit_depth == 1 {
        1
    } else if bit_depth == 2 {
        3
    } else if bit_depth == 4 {
        15
    } else {
        255
    }
}

/// Whether `largest_index` looks at the row: a palette depth, and a
/// palette with entries but fewer than the depth can index.
pub open spec fn spec_checked(num_palette: u16, bit_depth: u8) -> bool {
    &&& (bit_depth == 1 || bit_depth == 2 || bit_depth == 4 || bit_depth == 8)
    &&& num_palette > 0
    &&& num_palette <= spec_limit(bit_depth)
}

/// The largest index seen so far, `max`, updated with the pixels of `row`
/// (the row's bytes, without the filter byte), for a palette of
/// `num_palette` entries in an image of `bit_depth` bits and `width` pixels
/// at `pixel_depth` bits each.
///
/// The check only applies when the palette is smaller than the bit depth
/// allows, and has entries.
#[allow(clippy::cast_possible_wrap)]  // the casts take pixel values of at most 15
pub fn largest_index(
    max: i32,
    num_palette: u16,
    bit_depth: u8,
    pixel_depth: u32,
    width: u32,
    row: &[u8],
) -> (r: i32)
    ensures
        !spec_checked(num_palette, bit_depth) ==> r == max,
        spec_checked(num_palette, bit_depth) ==> r <= if max > spec_limit(bit_depth) {
            max as int
        } else {
            spec_limit(bit_depth)
        },
        spec_checked(num_palette, bit_depth) && bit_depth != 1 ==> r >= max,
{
    // `1 << bit_depth` for the depths a palette has; other depths have no
    // row check.
    let size: u32 = if bit_depth == 1 {
        2
    } else if bit_depth == 2 {
        4
    } else if bit_depth == 4 {
        16
    } else if bit_depth == 8 {
        256
    } else {
        return max;
    };
    if num_palette == 0 || num_palette as u32 >= size {
        return max;
    }
    // Bits of the last byte past the last pixel: the row is read from its
    // end, so only that byte is shifted. `pixel_depth * (width % 8)` taken
    // modulo 8, without the product.
    let pd = pixel_depth % 8;
    let wm = width % 8;
    assert(pd * wm <= 49) by (nonlinear_arith)
        requires
            pd < 8,
            wm < 8,
    ;
    let trailing = (pd * wm) % 8;
    proof {
        vstd::arithmetic::div_mod::lemma_mul_mod_noop_left(pixel_depth as int, wm as int, 8);
        assert(trailing == (pixel_depth as int * (width % 8) as int) % 8);
    }
    let padding = (8 - trailing) % 8;
    let len = row.len();
    if len == 0 {
        return max;
    }
    // The last byte holds the padding: shift it out, below 8 bits only,
    // as upstream does (a write user transform can leave an 8-bit row
    // with a pixel depth that pads it, and upstream then compares the
    // byte as it is). Only the pixels matter, not their order, so the
    // bytes are folded into one maximum for each pixel position, under a
    // mask keeping that pixel and the ones below it: the largest masked
    // byte, shifted down, is the largest pixel there. Each fold is a
    // plain byte maximum, which the compiler vectorizes (#103).
    let last = row[len - 1];
    let shifted = if bit_depth == 8 {
        last
    } else {
        last >> padding
    };
    let body = len - 1;
    let m8 = fold_max(row, body, 0xff, shifted);
    let mut max = max;
    if bit_depth == 1 {
        // Every byte must be 0 for a palette of one entry.
        if m8 != 0 {
            max = 1;
        }
    } else if bit_depth == 2 {
        // The byte's four pixels.
        let m6 = fold_max(row, body, 0x3f, shifted);
        let m4 = fold_max(row, body, 0x0f, shifted);
        let m2 = fold_max(row, body, 0x03, shifted);
        assert(m8 >> 6u8 <= 3 && m6 >> 4u8 <= 3 && m4 >> 2u8 <= 3) by (bit_vector)
            requires
                m6 <= 0x3f,
                m4 <= 0x0f,
        ;
        max = raise(max, (m8 >> 6) as i32);
        max = raise(max, (m6 >> 4) as i32);
        max = raise(max, (m4 >> 2) as i32);
        max = raise(max, m2 as i32);
    } else if bit_depth == 4 {
        // The byte's two pixels.
        let m4 = fold_max(row, body, 0x0f, shifted);
        assert(m8 >> 4u8 <= 15) by (bit_vector);
        max = raise(max, (m8 >> 4) as i32);
        max = raise(max, m4 as i32);
    } else {
        max = raise(max, m8 as i32);
    }
    max
}

/// The larger of `max` and a pixel `p`.
#[inline(always)]
fn raise(max: i32, p: i32) -> (r: i32)
    ensures
        r >= max,
        r == max || r == p,
{
    if p > max {
        p
    } else {
        max
    }
}

/// The largest `b & mask` over the bytes `b` of `row[..n]` and `last`.
#[inline(always)]
fn fold_max(row: &[u8], n: usize, mask: u8, last: u8) -> (r: u8)
    requires
        n <= row@.len(),
    ensures
        r <= mask,
{
    let mut m: u8 = last & mask;
    assert(last & mask <= mask) by (bit_vector);
    let mut i: usize = 0;
    while i < n
        invariant
            n <= row@.len(),
            i <= n,
            m <= mask,
        decreases n - i,
    {
        let b = row[i];
        let v = b & mask;
        assert(b & mask <= mask) by (bit_vector);
        if v > m {
            m = v;
        }
        i += 1;
    }
    m
}

} // verus!

verus! {

/// The tRNS alpha values of a palette, up to 256, on the stack; the
/// entries past them read as opaque (255).
///
/// Verified (verus/theorems/FV2.md): entry `i` is `alpha[i]` for `i`
/// below the smaller of `alpha.len()` and 256, and 255 above it.
pub fn alpha_copy(alpha: &[u8]) -> (r: [u8; 256])
    ensures
        forall|i: int|
            0 <= i < 256 ==> #[trigger] r@[i] == if i < alpha@.len() {
                alpha@[i]
            } else {
                255u8
            },
{
    let mut out = [255u8; 256];
    let n = if alpha.len() < 256 {
        alpha.len()
    } else {
        256
    };
    let ghost o0 = out@;
    out[..n].copy_from_slice(&alpha[..n]);
    proof {
        assert forall|i: int| 0 <= i < 256 implies #[trigger] out@[i] == if i < alpha@.len() {
            alpha@[i]
        } else {
            255u8
        } by {
            if i < n {
                assert(out@.subrange(0, n as int)[i] == out@[i]);
            } else {
                assert(out@.subrange(n as int, 256)[i - n] == out@[i]);
                assert(o0.subrange(n as int, 256)[i - n] == o0[i]);
            }
        }
    }
    out
}

} // verus!

verus! {

/// `png_init_palette_transformations` (pngrtran.c): with
/// `PNG_BACKGROUND_EXPAND` (0x100) and `PNG_EXPAND` (0x1000) the
/// background takes its colour from the palette (`.0`); then, with
/// `PNG_INVERT_ALPHA` (0x8_0000) and without `PNG_EXPAND_tRNS`
/// (0x200_0000), the tRNS alphas are inverted (`.1`).
///
/// Verified (verus/theorems/PX1.md).
pub fn palette_expand_steps(flags: u32) -> (r: (bool, bool))
    ensures
        r.0 == (flags & 0x100u32 != 0 && flags & 0x1000u32 != 0),
        r.1 == (r.0 && flags & 0x8_0000u32 != 0 && flags & 0x200_0000u32 == 0),
{
    let lookup = flags & crate::rtran::flag::BACKGROUND_EXPAND != 0 && flags
        & crate::rtran::flag::EXPAND != 0;
    (
        lookup,
        lookup && flags & crate::rtran::flag::INVERT_ALPHA != 0 && flags
            & crate::rtran::flag::EXPAND_TRNS == 0,
    )
}

/// The background with its red, green and blue from the palette entry its
/// index names, or black past the palette's end; index and gray kept.
pub open spec fn spec_palette_background(
    bg: crate::info::Color16,
    palette: Seq<crate::info::Color>,
) -> crate::info::Color16 {
    if (bg.index as int) < palette.len() {
        crate::info::Color16 {
            red: palette[bg.index as int].red as u16,
            green: palette[bg.index as int].green as u16,
            blue: palette[bg.index as int].blue as u16,
            ..bg
        }
    } else {
        crate::info::Color16 { red: 0, green: 0, blue: 0, ..bg }
    }
}

/// `spec_palette_background`.
///
/// Verified (verus/theorems/PX1.md).
pub fn palette_background(bg: crate::info::Color16, palette: &[crate::info::Color]) -> (r:
    crate::info::Color16)
    ensures
        r == spec_palette_background(bg, palette@),
{
    if (bg.index as usize) < palette.len() {
        let e = palette[bg.index as usize];
        crate::info::Color16 {
            red: e.red as u16,
            green: e.green as u16,
            blue: e.blue as u16,
            ..bg
        }
    } else {
        crate::info::Color16 { red: 0, green: 0, blue: 0, ..bg }
    }
}

/// Inverts the first `n` alphas (`255 - a`), at most the slice; the rest
/// are kept.
///
/// Verified (verus/theorems/PX1.md).
pub fn invert_alphas(alpha: &mut [u8], n: usize)
    ensures
        final(alpha)@.len() == old(alpha)@.len(),
        forall|i: int|
            0 <= i < final(alpha)@.len() ==> #[trigger] final(alpha)@[i] == if i < n {
                (255 - old(alpha)@[i]) as u8
            } else {
                old(alpha)@[i]
            },
{
    let m = if n < alpha.len() {
        n
    } else {
        alpha.len()
    };
    let mut i = 0;
    while i < m
        invariant
            m <= alpha@.len(),
            m == n || m == alpha@.len(),
            i <= m,
            alpha@.len() == old(alpha)@.len(),
            forall|j: int|
                0 <= j < alpha@.len() ==> #[trigger] alpha@[j] == if j < i {
                    (255 - old(alpha)@[j]) as u8
                } else {
                    old(alpha)@[j]
                },
        decreases m - i,
    {
        let a = alpha[i];
        alpha[i] = 255 - a;
        i += 1;
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn alpha_copy_pads_with_opaque() {
        assert_eq!(alpha_copy(&[]), [255u8; 256]);
        let three = alpha_copy(&[0, 7, 128]);
        assert_eq!(three[..3], [0, 7, 128]);
        assert!(three[3..].iter().all(|&a| a == 255));
        let full: Vec<u8> = (0..=255u8).collect();
        assert_eq!(alpha_copy(&full)[..], full[..]);
        // One short of a full palette: the last entry is opaque.
        let short = alpha_copy(&full[..255]);
        assert_eq!(short[..255], full[..255]);
        assert_eq!(short[255], 255);
        // More than 256 values: the first 256 are kept.
        let long: Vec<u8> = (0..300u32).map(|i| (i % 251) as u8).collect();
        assert_eq!(alpha_copy(&long)[..], long[..256]);
    }

    #[test]
    fn eight_bit_rows_give_their_largest_byte() {
        assert_eq!(largest_index(0, 5, 8, 8, 4, &[1, 4, 2, 3]), 4);
        assert_eq!(largest_index(7, 5, 8, 8, 4, &[1, 4, 2, 3]), 7);
        assert_eq!(largest_index(0, 5, 8, 8, 4, &[1, 9, 2, 3]), 9);
    }

    #[test]
    fn a_full_palette_or_no_palette_is_not_checked() {
        assert_eq!(largest_index(0, 256, 8, 8, 2, &[255, 255]), 0);
        assert_eq!(largest_index(0, 4, 2, 2, 4, &[0xff]), 0);
        assert_eq!(largest_index(0, 0, 8, 8, 2, &[255, 255]), 0);
    }

    #[test]
    fn four_and_two_bit_rows_unpack_every_pixel() {
        // Two 4-bit pixels per byte: 0x3a holds 3 and 10.
        assert_eq!(largest_index(0, 11, 4, 4, 2, &[0x3a]), 10);
        // A palette of 10 entries and a pixel of 10.
        assert_eq!(largest_index(0, 10, 4, 4, 2, &[0x3a]), 10);
        // Four 2-bit pixels per byte: 0b11_00_01_10.
        assert_eq!(largest_index(0, 3, 2, 2, 4, &[0b1100_0110]), 3);
        assert_eq!(largest_index(0, 3, 2, 2, 4, &[0b0100_0010]), 2);
    }

    #[test]
    fn the_padding_of_the_last_byte_is_not_a_pixel() {
        // Three 2-bit pixels: the last byte's low two bits are padding.
        assert_eq!(largest_index(0, 3, 2, 2, 3, &[0b0001_0011]), 1);
        // 4-bit, one pixel: the low nibble is padding.
        assert_eq!(largest_index(0, 5, 4, 4, 1, &[0x2f]), 2);
        // The padding applies to the last byte only.
        assert_eq!(largest_index(0, 5, 4, 4, 3, &[0x4f, 0x20]), 15);
        assert_eq!(largest_index(0, 5, 4, 4, 3, &[0x41, 0x2f]), 4);
    }

    #[test]
    fn one_bit_rows_with_a_one_entry_palette_must_be_all_zero() {
        assert_eq!(largest_index(0, 1, 1, 1, 8, &[0]), 0);
        assert_eq!(largest_index(0, 1, 1, 1, 8, &[0x10]), 1);
        // Seven pixels: the last bit is padding.
        assert_eq!(largest_index(0, 1, 1, 1, 7, &[0x01]), 0);
        assert_eq!(largest_index(0, 1, 1, 1, 7, &[0x02]), 1);
    }

    #[test]
    fn other_depths_are_not_checked() {
        assert_eq!(largest_index(0, 5, 16, 16, 1, &[255, 255]), 0);
    }

    // The function as it was before it was verified, as an oracle.
    fn reference(
        max: i32,
        num_palette: u16,
        bit_depth: u8,
        pixel_depth: u32,
        width: u32,
        row: &[u8],
    ) -> i32 {
        if num_palette == 0 || u32::from(num_palette) >= 1u32 << bit_depth {
            return max;
        }
        let trailing = (pixel_depth * (width % 8)) % 8;
        let padding = (8 - trailing) % 8;
        let mut max = max;
        for (n, &byte) in row.iter().rev().enumerate() {
            let shifted = u32::from(byte) >> if n == 0 { padding } else { 0 };
            match bit_depth {
                1 => {
                    if shifted != 0 {
                        max = 1;
                    }
                }
                2 => {
                    for k in 0..4 {
                        max = max.max(i32::try_from((shifted >> (2 * k)) & 3).unwrap_or(0));
                    }
                }
                4 => {
                    for k in 0..2 {
                        max = max.max(i32::try_from((shifted >> (4 * k)) & 15).unwrap_or(0));
                    }
                }
                8 => max = max.max(i32::from(byte)),
                _ => {}
            }
        }
        max
    }

    #[test]
    fn matches_the_unverified_version() {
        let mut x: u32 = 0x9e37_79b9;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            x
        };
        for bit_depth in [1u8, 2, 3, 4, 8, 16] {
            // Pixel depths that do not match the bit depth: a write user
            // transform can change the bit depth and leave the pixel
            // depth, so an 8-bit row can carry padding bits.
            for pixel_depth in [u32::from(bit_depth), 1, 2, 4, 8, 24] {
                for _ in 0..400 {
                    let width = next() % 40;
                    let num_palette = u16::try_from(next() % 300).unwrap();
                    let max = i32::try_from(next() % 4).unwrap() - 1;
                    let len = usize::try_from(next() % 12).unwrap();
                    // Mostly small bytes, so the result is not always 255.
                    let row: Vec<u8> = (0..len)
                        .map(|_| u8::try_from((next() % 256) & (next() % 256)).unwrap())
                        .collect();
                    assert_eq!(
                        largest_index(max, num_palette, bit_depth, pixel_depth, width, &row),
                        reference(max, num_palette, bit_depth, pixel_depth, width, &row),
                        "{bit_depth} {pixel_depth} {width} {num_palette} {max} {row:?}"
                    );
                }
            }
        }
    }

    /// The palette branch's background lookup and tRNS inversion against
    /// the fence's earlier forms; flags pinned to pngpriv.h's values.
    #[test]
    fn palette_expand_follows_png_init_palette_transformations() {
        use crate::info::{Color, Color16};
        use crate::rtran::flag::{BACKGROUND_EXPAND, EXPAND, EXPAND_TRNS, INVERT_ALPHA};
        assert_eq!(
            (BACKGROUND_EXPAND, EXPAND, INVERT_ALPHA, EXPAND_TRNS),
            (0x100, 0x1000, 0x8_0000, 0x200_0000)
        );
        let parts = [BACKGROUND_EXPAND, EXPAND, INVERT_ALPHA, EXPAND_TRNS];
        for mask in 0..16u32 {
            let flags = (0..4)
                .filter(|i| mask & (1 << i) != 0)
                .fold(0, |f, i| f | parts[i]);
            let lookup = flags & BACKGROUND_EXPAND != 0 && flags & EXPAND != 0;
            let invert = lookup && flags & INVERT_ALPHA != 0 && flags & EXPAND_TRNS == 0;
            assert_eq!(palette_expand_steps(flags), (lookup, invert), "{flags:#x}");
        }
        let palette = [
            Color {
                red: 1,
                green: 2,
                blue: 3,
            },
            Color {
                red: 250,
                green: 128,
                blue: 0,
            },
        ];
        for index in [0u8, 1, 2, 255] {
            let bg = Color16 {
                pad: 0,
                index,
                red: 999,
                green: 998,
                blue: 997,
                gray: 42,
            };
            let entry = palette.get(usize::from(index)).copied().unwrap_or_default();
            let want = Color16 {
                red: u16::from(entry.red),
                green: u16::from(entry.green),
                blue: u16::from(entry.blue),
                ..bg
            };
            assert_eq!(palette_background(bg, &palette), want, "{index}");
        }
        for n in 0..6 {
            let mut a = [0u8, 1, 128, 254, 255];
            let mut want = a;
            for x in want.iter_mut().take(n) {
                *x = 255 - *x;
            }
            invert_alphas(&mut a, n);
            assert_eq!(a, want, "{n}");
        }
        // Pinned: index 1's colour, and 0 and 255 swap.
        let bg = Color16 {
            pad: 0,
            index: 1,
            red: 0,
            green: 0,
            blue: 0,
            gray: 0,
        };
        assert_eq!(palette_background(bg, &palette).red, 250);
        let mut a = [0u8, 255, 100];
        invert_alphas(&mut a, 2);
        assert_eq!(a, [255, 0, 100]);
    }
}
