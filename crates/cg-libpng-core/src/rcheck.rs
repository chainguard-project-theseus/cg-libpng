//! `png_rtran_ok` (pngrtran.c): whether a read transform may still be
//! requested; and `png_set_interlace_handling` (pngtrans.c).
//!
//! Verified (verus/theorems/RO1.md): `rtran_verdict` is exactly upstream's
//! two tests, in its order. The fence maps a refusal to upstream's message
//! and raises it. Verified (verus/theorems/IP1.md): `interlace_handling`.
//! Verified (verus/theorems/UT1.md): the plain setters' flags and
//! `png_set_user_transform_info`'s bytes. Verified
//! (verus/theorems/TG1.md): `png_do_read_transformations`' compound gates
//! (`expand_step`, `strip_alpha_step`, `gray_to_rgb_step`, `gamma_step`,
//! `encode_alpha_step`, `palette_index_step`, `nongray_action`) and
//! whether the chain runs at all (`row_steps_idle`). Verified
//! (verus/theorems/RP2.md): `png_read_png`'s row-pointer table size
//! (`row_table_bytes`).

use vstd::prelude::*;

use crate::rtran::{GRAY_ALPHA, MASK_ALPHA, PALETTE, RGB_ALPHA, flag};

verus! {

/// Why `png_rtran_ok` refuses a read transform.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RtranRefusal {
    /// Row processing has started (`PNG_FLAG_ROW_INIT`): "invalid after
    /// png_start_read_image or png_read_update_info".
    AfterStart,
    /// The setter needs the header and `PNG_HAVE_IHDR` is clear: "invalid
    /// before the PNG header has been read".
    BeforeHeader,
}

/// `png_rtran_ok`'s verdict for a live `png_struct`: `row_init` is
/// `PNG_FLAG_ROW_INIT`, `need_ihdr` the setter's argument and `have_ihdr`
/// `PNG_HAVE_IHDR`. `Ok` allows the call (the caller then sets
/// `PNG_FLAG_DETECT_UNINITIALIZED`).
///
/// Verified (verus/theorems/RO1.md): the row test first, then the header
/// test, else allowed.
pub fn rtran_verdict(row_init: bool, need_ihdr: bool, have_ihdr: bool) -> (r: Result<
    (),
    RtranRefusal,
>)
    ensures
        r == (if row_init {
            Err::<(), RtranRefusal>(RtranRefusal::AfterStart)
        } else if need_ihdr && !have_ihdr {
            Err(RtranRefusal::BeforeHeader)
        } else {
            Ok(())
        }),
{
    if row_init {
        Err(RtranRefusal::AfterStart)
    } else if need_ihdr && !have_ihdr {
        Err(RtranRefusal::BeforeHeader)
    } else {
        Ok(())
    }
}

/// `PNG_INTERLACE_ADAM7_PASSES`.
pub const ADAM7_PASSES: i32 = 7;

/// `png_set_interlace_handling` for a live `png_struct`: the new
/// `transformations` and the passes the application makes. An interlaced
/// image gets `PNG_INTERLACE` and 7 passes; any other keeps its bits and
/// makes 1.
///
/// Verified (verus/theorems/IP1.md): exactly pngtrans.c's test.
pub fn interlace_handling(interlaced: bool, transformations: u32) -> (r: (u32, i32))
    ensures
        r == (if interlaced {
            (transformations | crate::rtran::flag::INTERLACE, 7i32)
        } else {
            (transformations, 1i32)
        }),
{
    if interlaced {
        (transformations | crate::rtran::flag::INTERLACE, ADAM7_PASSES)
    } else {
        (transformations, 1)
    }
}

/// `png_set_packing` for a live `png_struct` of bit depth `bit_depth`: the
/// new `transformations`, and whether the request applied (a writer's rows
/// are then one byte a pixel). Only an image of fewer than 8 bits gets
/// `PNG_PACK`.
///
/// Verified (verus/theorems/FL1.md): exactly pngtrans.c's test.
pub fn packing(bit_depth: u8, transformations: u32) -> (r: (u32, bool))
    ensures
        r == (if bit_depth < 8 {
            (transformations | 0x0004u32, true)
        } else {
            (transformations, false)
        }),
{
    if bit_depth < 8 {
        (transformations | crate::rtran::flag::PACK, true)
    } else {
        (transformations, false)
    }
}

/// `png_set_packswap`: `PNG_PACKSWAP` for an image of fewer than 8 bits.
///
/// Verified (verus/theorems/FL1.md).
pub fn packswap(bit_depth: u8, transformations: u32) -> (r: u32)
    ensures
        r == (if bit_depth < 8 {
            transformations | 0x1_0000u32
        } else {
            transformations
        }),
{
    if bit_depth < 8 {
        transformations | crate::rtran::flag::PACKSWAP
    } else {
        transformations
    }
}

/// `png_set_swap`: `PNG_SWAP_BYTES` for a 16 bit image only.
///
/// Verified (verus/theorems/FL1.md).
pub fn swap(bit_depth: u8, transformations: u32) -> (r: u32)
    ensures
        r == (if bit_depth == 16 {
            transformations | 0x0010u32
        } else {
            transformations
        }),
{
    if bit_depth == 16 {
        transformations | crate::rtran::flag::SWAP_BYTES
    } else {
        transformations
    }
}

/// `PNG_FILLER_AFTER`.
pub const FILLER_AFTER: i32 = 1;

/// `png_set_filler` on a read struct: the new `transformations` (with
/// `PNG_FILLER`), the filler (the low 16 bits of `filler`, as upstream's
/// `(png_uint_16)` cast) and whether it goes after the samples
/// (`filler_loc == PNG_FILLER_AFTER`).
///
/// Verified (verus/theorems/FL1.md).
#[allow(clippy::cast_possible_truncation)]  // the low 16 bits, as upstream's cast
pub fn read_filler(transformations: u32, filler: u32, filler_loc: i32) -> (r: (u32, u16, bool))
    ensures
        r == (transformations | 0x8000u32, (filler % 65536) as u16, filler_loc == 1i32),
{
    (transformations | crate::rtran::flag::FILLER, (filler % 65536) as u16, filler_loc
        == FILLER_AFTER)
}

/// `png_set_add_alpha` after its `png_set_filler`: `PNG_ADD_ALPHA` when
/// `PNG_FILLER` is set, else the bits unchanged.
///
/// Verified (verus/theorems/FL1.md).
pub fn add_alpha(transformations: u32) -> (r: u32)
    ensures
        r == (if transformations & 0x8000u32 != 0 {
            transformations | 0x100_0000u32
        } else {
            transformations
        }),
{
    if transformations & crate::rtran::flag::FILLER != 0 {
        transformations | crate::rtran::flag::ADD_ALPHA
    } else {
        transformations
    }
}

/// `png_set_invert_mono`: `PNG_INVERT_MONO`.
///
/// Verified (verus/theorems/UT1.md).
pub fn invert_mono(transformations: u32) -> (r: u32)
    ensures
        r == transformations | 0x0020u32,
{
    transformations | crate::rtran::flag::INVERT_MONO
}

/// `png_set_bgr`: `PNG_BGR`.
///
/// Verified (verus/theorems/UT1.md).
pub fn bgr(transformations: u32) -> (r: u32)
    ensures
        r == transformations | 0x0001u32,
{
    transformations | crate::rtran::flag::BGR
}

/// `png_set_swap_alpha`: `PNG_SWAP_ALPHA`.
///
/// Verified (verus/theorems/UT1.md).
pub fn swap_alpha(transformations: u32) -> (r: u32)
    ensures
        r == transformations | 0x2_0000u32,
{
    transformations | crate::rtran::flag::SWAP_ALPHA
}

/// `png_set_invert_alpha`: `PNG_INVERT_ALPHA`.
///
/// Verified (verus/theorems/UT1.md).
pub fn invert_alpha(transformations: u32) -> (r: u32)
    ensures
        r == transformations | 0x8_0000u32,
{
    transformations | crate::rtran::flag::INVERT_ALPHA
}

/// `png_set_user_transform_info`'s `(png_byte)` casts of the depth and the
/// channels: the value mod 256, so the low byte of its two's complement.
///
/// Verified (verus/theorems/UT1.md).
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // upstream's (png_byte) cast
pub fn user_transform_byte(value: i32) -> (r: u8)
    ensures
        r as int == value as int % 256,
{
    let low = value & 0xff;
    assert(low == value & 0xffi32 ==> 0 <= low <= 255 && low as int == value as int % 256)
        by (bit_vector);
    low as u8
}

/// Which expansion `png_do_read_transformations` runs on a row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExpandStep {
    /// No `PNG_EXPAND`.
    None,
    /// `png_do_expand_palette`.
    Palette,
    /// `png_do_expand` with the tRNS colour.
    Trns,
    /// `png_do_expand` without one.
    Plain,
}

/// The expansion step for a row of colour type `color_type` (the image's,
/// before any transform) when the image has `num_trans` tRNS entries.
///
/// Verified (verus/theorems/TG1.md): `PNG_EXPAND` (0x1000) first, then a
/// palette, then `PNG_EXPAND_TRNS` (0x200_0000) with tRNS, as pngrtran.c.
pub fn expand_step(flags: u32, color_type: u8, num_trans: usize) -> (r: ExpandStep)
    ensures
        r == (if flags & 0x1000u32 == 0 {
            ExpandStep::None
        } else if color_type == 3 {
            ExpandStep::Palette
        } else if num_trans != 0 && flags & 0x200_0000u32 != 0 {
            ExpandStep::Trns
        } else {
            ExpandStep::Plain
        }),
{
    if flags & flag::EXPAND == 0 {
        ExpandStep::None
    } else if color_type == PALETTE {
        ExpandStep::Palette
    } else if num_trans != 0 && flags & flag::EXPAND_TRNS != 0 {
        ExpandStep::Trns
    } else {
        ExpandStep::Plain
    }
}

/// Whether `PNG_STRIP_ALPHA` strips a row of colour type `color_type` at
/// this place: `late` is the place after the compose and gamma steps,
/// which a composing read uses, else the place before them.
///
/// Verified (verus/theorems/TG1.md): `PNG_STRIP_ALPHA` (0x4_0000), the
/// place matching `PNG_COMPOSE` (0x0080), and a row with alpha (colour
/// type 4 or 6).
pub fn strip_alpha_step(flags: u32, color_type: u8, late: bool) -> (r: bool)
    ensures
        r == (flags & 0x4_0000u32 != 0 && (flags & 0x0080u32 != 0) == late && (color_type == 6
            || color_type == 4)),
{
    flags & flag::STRIP_ALPHA != 0 && (flags & flag::COMPOSE != 0) == late && (color_type
        == RGB_ALPHA || color_type == GRAY_ALPHA)
}

/// Whether `PNG_GRAY_TO_RGB` runs at this place: `late` is the place after
/// the arithmetic, which a gray background uses, else the place before it.
///
/// Verified (verus/theorems/TG1.md): `PNG_GRAY_TO_RGB` (0x4000) and the
/// place matching `background_is_gray`.
pub fn gray_to_rgb_step(flags: u32, background_is_gray: bool, late: bool) -> (r: bool)
    ensures
        r == (flags & 0x4000u32 != 0 && background_is_gray == late),
{
    flags & flag::GRAY_TO_RGB != 0 && background_is_gray == late
}

/// Whether the gamma step runs for an image of colour type `color_type`
/// (the image's) with `num_trans` tRNS entries.
///
/// Verified (verus/theorems/TG1.md): `PNG_GAMMA` (0x2000) without
/// `PNG_RGB_TO_GRAY` (0x60_0000), not when `PNG_COMPOSE` (0x0080) composed
/// an image with tRNS or alpha (it corrected the gamma itself), and not for
/// a palette image (its palette was corrected), as pngrtran.c.
pub fn gamma_step(flags: u32, color_type: u8, num_trans: usize) -> (r: bool)
    ensures
        r == (flags & 0x2000u32 != 0 && flags & 0x60_0000u32 == 0 && !(flags & 0x0080u32 != 0
            && (num_trans != 0 || color_type & 4 != 0)) && color_type != 3),
{
    flags & flag::GAMMA != 0 && flags & flag::RGB_TO_GRAY == 0 && !(flags & flag::COMPOSE != 0
        && (num_trans != 0 || color_type & MASK_ALPHA != 0)) && color_type != PALETTE
}

/// Whether `PNG_ENCODE_ALPHA` runs on a row of colour type `color_type`.
///
/// Verified (verus/theorems/TG1.md): `PNG_ENCODE_ALPHA` (0x80_0000) and a
/// row with alpha.
pub fn encode_alpha_step(flags: u32, color_type: u8) -> (r: bool)
    ensures
        r == (flags & 0x80_0000u32 != 0 && color_type & 4 != 0),
{
    flags & flag::ENCODE_ALPHA != 0 && color_type & MASK_ALPHA != 0
}

/// Whether `png_do_check_palette_indexes` runs: `index_check` is the
/// caller's request, `color_type` the row's, and `num_palette_max` the
/// largest index seen so far (negative once the check is disabled).
///
/// Verified (verus/theorems/TG1.md).
pub fn palette_index_step(index_check: bool, color_type: u8, num_palette_max: i32) -> (r: bool)
    ensures
        r == (index_check && color_type == 3 && num_palette_max >= 0),
{
    index_check && color_type == PALETTE && num_palette_max >= 0
}

/// The `transformations` bits no step of `png_do_read_transformations`'s
/// row chain tests: `PNG_INTERLACE` (0x0002, the pass handling) and
/// `PNG_USER_TRANSFORM` (0x10_0000, which the fence runs after the chain).
pub const NOT_ROW_STEPS: u32 = flag::INTERLACE | flag::USER_TRANSFORM;

/// Whether the row chain has nothing to do: no bit outside `NOT_ROW_STEPS`
/// is set and the palette index check does not run. The fence then skips
/// the chain, which with these flags would change nothing.
///
/// Verified (verus/theorems/TG1.md, item 8): exactly that test, and when it
/// holds every bit a gate or a single-flag step tests is clear, so every
/// gate above says no for any colour type.
pub fn row_steps_idle(flags: u32, index_check: bool, color_type: u8, num_palette_max: i32) -> (r:
    bool)
    ensures
        r == (flags & 0xffef_fffdu32 == 0 && !(index_check && color_type == 3 && num_palette_max
            >= 0)),
        r ==> flags & 0x1000u32 == 0 && flags & 0x4_0000u32 == 0 && flags & 0x4000u32 == 0
            && flags & 0x2000u32 == 0 && flags & 0x80_0000u32 == 0 && flags & 0x60_0000u32 == 0
            && flags & 0x0080u32 == 0 && flags & 0x40b_867du32 == 0,
{
    proof {
        assert(flags & 0xffef_fffdu32 == 0 ==> flags & 0x1000u32 == 0 && flags & 0x4_0000u32 == 0
            && flags & 0x4000u32 == 0 && flags & 0x2000u32 == 0 && flags & 0x80_0000u32 == 0
            && flags & 0x60_0000u32 == 0 && flags & 0x0080u32 == 0 && flags & 0x40b_867du32 == 0)
            by (bit_vector);
        assert(NOT_ROW_STEPS == 0x10_0002u32) by (compute);
        assert(flags | 0x10_0002u32 == 0x10_0002u32 <==> flags & 0xffef_fffdu32 == 0)
            by (bit_vector);
    }
    flags | NOT_ROW_STEPS == NOT_ROW_STEPS && !palette_index_step(
        index_check,
        color_type,
        num_palette_max,
    )
}

/// What `png_do_read_transformations` does once `png_do_rgb_to_gray` found
/// a pixel that is not gray.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NongrayAction {
    /// Nothing (no warning or error asked for).
    None,
    /// "png_do_rgb_to_gray found nongray pixel" as a warning.
    Warn,
    /// The same text as an error, at once, before the row's other
    /// transforms.
    Error,
}

/// The nongray action `flags` asks for.
///
/// Verified (verus/theorems/TG1.md): `PNG_RGB_TO_GRAY_WARN` (0x40_0000)
/// alone warns, `PNG_RGB_TO_GRAY_ERR` (0x20_0000) alone raises, as
/// pngrtran.c's switch on the two bits.
pub fn nongray_action(flags: u32) -> (r: NongrayAction)
    ensures
        r == (if flags & 0x60_0000u32 == 0x40_0000u32 {
            NongrayAction::Warn
        } else if flags & 0x60_0000u32 == 0x20_0000u32 {
            NongrayAction::Error
        } else {
            NongrayAction::None
        }),
{
    let bits = flags & flag::RGB_TO_GRAY;
    if bits == flag::RGB_TO_GRAY_WARN {
        NongrayAction::Warn
    } else if bits == flag::RGB_TO_GRAY_ERR {
        NongrayAction::Error
    } else {
        NongrayAction::None
    }
}

/// The size in bytes of `png_read_png`'s row-pointer table for an image
/// `height` rows high, with pointers of `ptr_size` bytes, or `None` for
/// upstream's refusal "Image is too high to process with png_read_png()"
/// (pngread.c, libpng 1.6.59: `height > PNG_UINT_32_MAX / sizeof
/// (png_bytep)`). A `ptr_size` of 0, which no target has, is refused
/// rather than divided by.
///
/// Verified (verus/theorems/RP2.md): `None` exactly for upstream's
/// refusal, otherwise the exact product, at most `u32::MAX`, with no
/// overflow (CVE-2004-0599), for every argument.
pub fn row_table_bytes(height: u32, ptr_size: usize) -> (r: Option<usize>)
    ensures
        r.is_none() <==> (ptr_size == 0 || height as int > u32::MAX as int / ptr_size as int),
        r matches Some(n) ==> n == height as int * ptr_size as int && n <= u32::MAX,
{
    if ptr_size == 0 {
        return None;
    }
    let max = u32::MAX as usize / ptr_size;
    let h = height as usize;
    if h > max {
        None
    } else {
        proof {
            assert(h as int * ptr_size as int <= u32::MAX as int) by (nonlinear_arith)
                requires
                    h as int <= u32::MAX as int / ptr_size as int,
                    ptr_size > 0,
            ;
        }
        Some(h * ptr_size)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// pngread.c's test, `height > PNG_UINT_32_MAX / sizeof (png_bytep)`,
    /// and the product, for 4 and 8 byte pointers and the edges: the size
    /// computation of CVE-2004-0599.
    #[test]
    fn row_table_bytes_is_png_read_pngs_test() {
        for ptr in [1usize, 2, 4, 8, 16, usize::MAX] {
            let max = u64::from(u32::MAX) / ptr as u64;
            for h in [
                0u64,
                1,
                2,
                max.saturating_sub(1),
                max,
                max + 1,
                u64::from(u32::MAX),
            ] {
                let Ok(height) = u32::try_from(h) else {
                    continue;
                };
                let want = (h <= max).then(|| usize::try_from(h * ptr as u64).unwrap());
                assert_eq!(row_table_bytes(height, ptr), want, "{height} {ptr}");
            }
        }
        assert_eq!(row_table_bytes(0, 0), None);
        assert_eq!(row_table_bytes(5, 0), None);
        assert_eq!(row_table_bytes(0x1fff_ffff, 8), Some(0xffff_fff8));
        assert_eq!(row_table_bytes(0x2000_0000, 8), None);
    }
    use crate::rtran::{GRAY, RGB, flag::*};

    /// Only `PNG_INTERLACE` and `PNG_USER_TRANSFORM` leave the row chain
    /// idle; every other bit, or the palette index check, wakes it.
    #[test]
    fn row_steps_idle_only_without_row_steps() {
        assert_eq!(NOT_ROW_STEPS, INTERLACE | USER_TRANSFORM);
        for ct in [GRAY, RGB, PALETTE, GRAY_ALPHA, RGB_ALPHA] {
            assert!(row_steps_idle(0, false, ct, 0));
            assert!(row_steps_idle(INTERLACE | USER_TRANSFORM, true, ct, -1));
            for bit in 0..32 {
                let f = 1u32 << bit;
                assert_eq!(row_steps_idle(f, false, ct, 0), f & NOT_ROW_STEPS != 0);
            }
        }
        assert!(!row_steps_idle(0, true, PALETTE, 0));
        assert!(row_steps_idle(0, true, PALETTE, -1));
        assert!(row_steps_idle(0, true, GRAY, 0));
        assert!(row_steps_idle(0, false, PALETTE, 0));
        // Every gate says no when the chain is idle.
        for ct in [GRAY, RGB, PALETTE, GRAY_ALPHA, RGB_ALPHA] {
            let f = INTERLACE | USER_TRANSFORM;
            assert_eq!(expand_step(f, ct, 1), ExpandStep::None);
            for late in [false, true] {
                assert!(!strip_alpha_step(f, ct, late));
                assert!(!gray_to_rgb_step(f, late, late));
                assert!(!gray_to_rgb_step(f, late, !late));
            }
            assert!(!gamma_step(f, ct, 1));
            assert!(!encode_alpha_step(f, ct));
            assert_eq!(nongray_action(f), NongrayAction::None);
        }
    }

    #[test]
    fn read_gates_match_pngrtran() {
        assert_eq!(expand_step(0, PALETTE, 1), ExpandStep::None);
        assert_eq!(expand_step(EXPAND, PALETTE, 0), ExpandStep::Palette);
        assert_eq!(expand_step(EXPAND | EXPAND_TRNS, GRAY, 1), ExpandStep::Trns);
        assert_eq!(
            expand_step(EXPAND | EXPAND_TRNS, GRAY, 0),
            ExpandStep::Plain
        );
        assert_eq!(expand_step(EXPAND, RGB, 1), ExpandStep::Plain);

        assert!(strip_alpha_step(STRIP_ALPHA, RGB_ALPHA, false));
        assert!(!strip_alpha_step(STRIP_ALPHA, RGB_ALPHA, true));
        assert!(strip_alpha_step(STRIP_ALPHA | COMPOSE, GRAY_ALPHA, true));
        assert!(!strip_alpha_step(STRIP_ALPHA, RGB, false));

        assert!(gray_to_rgb_step(GRAY_TO_RGB, false, false));
        assert!(gray_to_rgb_step(GRAY_TO_RGB, true, true));
        assert!(!gray_to_rgb_step(GRAY_TO_RGB, true, false));
        assert!(!gray_to_rgb_step(0, false, false));

        assert!(gamma_step(GAMMA, RGB, 0));
        assert!(gamma_step(GAMMA | COMPOSE, RGB, 0));
        assert!(!gamma_step(GAMMA | COMPOSE, RGB, 1));
        assert!(!gamma_step(GAMMA | COMPOSE, GRAY_ALPHA, 0));
        assert!(gamma_step(GAMMA, GRAY_ALPHA, 0));
        assert!(!gamma_step(GAMMA, PALETTE, 0));
        assert!(!gamma_step(GAMMA | RGB_TO_GRAY_WARN, RGB, 0));

        assert!(encode_alpha_step(ENCODE_ALPHA, GRAY_ALPHA));
        assert!(!encode_alpha_step(ENCODE_ALPHA, RGB));

        assert!(palette_index_step(true, PALETTE, 0));
        assert!(!palette_index_step(true, PALETTE, -1));
        assert!(!palette_index_step(false, PALETTE, 0));
        assert!(!palette_index_step(true, GRAY, 0));

        assert_eq!(nongray_action(RGB_TO_GRAY_WARN), NongrayAction::Warn);
        assert_eq!(nongray_action(RGB_TO_GRAY_ERR), NongrayAction::Error);
        assert_eq!(nongray_action(RGB_TO_GRAY), NongrayAction::None);
        assert_eq!(nongray_action(0), NongrayAction::None);
    }

    #[test]
    fn rtran_verdict_follows_png_rtran_ok() {
        for row_init in [false, true] {
            for need_ihdr in [false, true] {
                for have_ihdr in [false, true] {
                    let want = if row_init {
                        Err(RtranRefusal::AfterStart)
                    } else if need_ihdr && !have_ihdr {
                        Err(RtranRefusal::BeforeHeader)
                    } else {
                        Ok(())
                    };
                    assert_eq!(rtran_verdict(row_init, need_ihdr, have_ihdr), want);
                }
            }
        }
    }

    #[test]
    fn interlace_handling_follows_png_set_interlace_handling() {
        use crate::rtran::flag::{EXPAND, INTERLACE};
        assert_eq!(INTERLACE, 0x0002);
        for bits in [0, INTERLACE, EXPAND, u32::MAX] {
            assert_eq!(interlace_handling(true, bits), (bits | INTERLACE, 7));
            assert_eq!(interlace_handling(false, bits), (bits, 1));
        }
    }

    /// pngtrans.c's `png_set_packing`, `png_set_packswap`, `png_set_swap`,
    /// `png_set_filler` (read side) and `png_set_add_alpha`, with the
    /// bits pinned to pngpriv.h's values.
    #[test]
    fn shared_requests_follow_pngtrans() {
        use crate::rtran::flag::{ADD_ALPHA, FILLER, PACK, PACKSWAP, SWAP_BYTES};
        assert_eq!(
            (PACK, SWAP_BYTES, FILLER, PACKSWAP, ADD_ALPHA),
            (0x0004, 0x0010, 0x8000, 0x1_0000, 0x100_0000)
        );
        assert_eq!(FILLER_AFTER, 1);
        for bits in [0, PACK | PACKSWAP | SWAP_BYTES, FILLER, ADD_ALPHA, u32::MAX] {
            for depth in [0u8, 1, 2, 4, 7, 8, 16, 255] {
                let low = depth < 8;
                assert_eq!(
                    packing(depth, bits),
                    if low {
                        (bits | PACK, true)
                    } else {
                        (bits, false)
                    }
                );
                assert_eq!(
                    packswap(depth, bits),
                    if low { bits | PACKSWAP } else { bits }
                );
                assert_eq!(
                    swap(depth, bits),
                    if depth == 16 { bits | SWAP_BYTES } else { bits }
                );
            }
            for (filler, value) in [(0, 0), (0xa5, 0xa5), (0xbeef, 0xbeef), (0x1_2345, 0x2345)] {
                for (loc, after) in [(0, false), (1, true), (2, false), (-1, false)] {
                    assert_eq!(
                        read_filler(bits, filler, loc),
                        (bits | FILLER, value, after)
                    );
                }
            }
            let want = if bits & FILLER != 0 {
                bits | ADD_ALPHA
            } else {
                bits
            };
            assert_eq!(add_alpha(bits), want);
        }
        assert_eq!(add_alpha(0), 0);
        assert_eq!(add_alpha(FILLER), FILLER | ADD_ALPHA);
    }

    #[test]
    fn plain_setters_and_user_bytes_follow_pngtrans() {
        use crate::rtran::flag::{BGR, INVERT_ALPHA, INVERT_MONO, SWAP_ALPHA};
        assert_eq!(
            (BGR, INVERT_MONO, SWAP_ALPHA, INVERT_ALPHA),
            (0x0001, 0x0020, 0x2_0000, 0x8_0000)
        );
        for bits in [
            0,
            BGR,
            INVERT_MONO | SWAP_ALPHA,
            INVERT_ALPHA,
            0x8000,
            u32::MAX,
        ] {
            assert_eq!(invert_mono(bits), bits | INVERT_MONO);
            assert_eq!(bgr(bits), bits | BGR);
            assert_eq!(swap_alpha(bits), bits | SWAP_ALPHA);
            assert_eq!(invert_alpha(bits), bits | INVERT_ALPHA);
        }
        // upstream's (png_byte) cast keeps the low byte of the two's
        // complement.
        for (value, byte) in [
            (0, 0u8),
            (1, 1),
            (8, 8),
            (255, 255),
            (256, 0),
            (0x108, 8),
            (-1, 255),
            (-256, 0),
            (-255, 1),
            (i32::MAX, 255),
            (i32::MIN, 0),
        ] {
            assert_eq!(user_transform_byte(value), byte);
        }
    }
}
