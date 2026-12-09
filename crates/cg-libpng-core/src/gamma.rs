//! Gamma values as the API takes them. Upstream: `translate_gamma_flags`,
//! `convert_gamma_value` and `unsupported_gamma` in pngrtran.c.
//!
//! Gamma is a fixed-point number scaled by 100,000. The API also accepts a
//! few negative values as names for colour spaces.

use vstd::prelude::*;

verus! {

/// `PNG_FP_1`.
pub const FP_1: i32 = 100_000;

/// `PNG_DEFAULT_sRGB` and `PNG_GAMMA_MAC_18`: values that name a colour
/// space instead of a gamma.
pub const DEFAULT_SRGB: i32 = -1;
pub const GAMMA_MAC_18: i32 = -2;
/// `PNG_GAMMA_sRGB`, the screen gamma of sRGB, and its inverse, the file
/// gamma.
pub const GAMMA_SRGB: i32 = 220_000;
pub const GAMMA_SRGB_INVERSE: i32 = 45_455;
/// The old Mac gamma and its inverse.
pub const GAMMA_MAC_OLD: i32 = 151_724;
pub const GAMMA_MAC_INVERSE: i32 = 65_909;
/// `PNG_LIB_GAMMA_MIN` and `PNG_LIB_GAMMA_MAX`: the gammas libpng supports.
pub const LIB_GAMMA_MIN: i32 = 1_000;
pub const LIB_GAMMA_MAX: i32 = 10_000_000;

/// `PNG_FP_MAX`; `PNG_FP_MIN` is its negative.
const FP_MAX: i32 = 0x7fff_ffff;

/// `translate_gamma_flags`: the gamma a colour-space name stands for, as a
/// screen gamma or as a file gamma; other values are returned as given.
///
/// Verified (verus/theorems/CM1.md): those four values, and `gamma` for any
/// other.
pub fn translate_flags(gamma: i32, is_screen: bool) -> (r: i32)
    ensures
        r == if gamma == DEFAULT_SRGB || gamma == -FP_1 {
            if is_screen {
                GAMMA_SRGB
            } else {
                GAMMA_SRGB_INVERSE
            }
        } else if gamma == GAMMA_MAC_18 || gamma == -(FP_1 / 2) {
            if is_screen {
                GAMMA_MAC_OLD
            } else {
                GAMMA_MAC_INVERSE
            }
        } else {
            gamma
        },
{
    // `FP_1 / DEFAULT_SRGB` and `FP_1 / GAMMA_MAC_18`, C's division
    // truncating toward zero.
    if gamma == DEFAULT_SRGB || gamma == -FP_1 {
        if is_screen {
            GAMMA_SRGB
        } else {
            GAMMA_SRGB_INVERSE
        }
    } else if gamma == GAMMA_MAC_18 || gamma == -(FP_1 / 2) {
        if is_screen {
            GAMMA_MAC_OLD
        } else {
            GAMMA_MAC_INVERSE
        }
    } else {
        gamma
    }
}

} // verus!

/// `convert_gamma_value`: a floating-point gamma as fixed point. A value
/// that is already fixed point (128 or more) is left as it is, so the fixed
/// point constants work with the floating-point API. None on overflow.
pub fn convert_value(gamma: f64) -> Option<i32> {
    let mut g = gamma;
    if g > 0.0 && g < 128.0 {
        g *= f64::from(FP_1);
    }
    g = (g + 0.5).floor();
    if g > f64::from(FP_MAX) || g < -f64::from(FP_MAX) {
        return None;
    }
    #[allow(clippy::cast_possible_truncation)] // g is within i32's range, checked above
    Some(g as i32)
}

verus! {

/// `unsupported_gamma`'s test: whether libpng can process this gamma.
///
/// Verified (verus/theorems/CM1.md): `LIB_GAMMA_MIN..=LIB_GAMMA_MAX`.
pub const fn is_supported(gamma: i32) -> (r: bool)
    ensures
        r == (LIB_GAMMA_MIN <= gamma <= LIB_GAMMA_MAX),
{
    LIB_GAMMA_MIN <= gamma && gamma <= LIB_GAMMA_MAX
}

/// `translate_flags`'s result, as its `ensures` states it (CM1).
pub open spec fn spec_translate_flags(gamma: i32, is_screen: bool) -> i32 {
    if gamma == DEFAULT_SRGB || gamma == -FP_1 {
        if is_screen {
            GAMMA_SRGB
        } else {
            GAMMA_SRGB_INVERSE
        }
    } else if gamma == GAMMA_MAC_18 || gamma == -(FP_1 / 2) {
        if is_screen {
            GAMMA_MAC_OLD
        } else {
            GAMMA_MAC_INVERSE
        }
    } else {
        gamma
    }
}

/// What `png_set_gamma_fixed` does with its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GammaFixed {
    /// The screen gamma, translated.
    pub screen: i32,
    /// The file gamma, translated.
    pub file: i32,
    /// "invalid file gamma in png_set_gamma" is raised.
    pub file_invalid: bool,
    /// "invalid screen gamma in png_set_gamma" is raised (after the file
    /// one, when that returns).
    pub screen_invalid: bool,
    /// "gamma out of supported range" is warned, once, and nothing is
    /// stored; otherwise both gammas are stored.
    pub unsupported: bool,
}

/// `png_set_gamma_fixed`'s checks: both gammas translated (`translate_flags`,
/// the screen's as a screen gamma), an error for each of 0 or less, and one
/// warning, with nothing stored, when the file gamma or else the screen
/// gamma is outside libpng's range (upstream's `unsupported_gamma(file) ||
/// unsupported_gamma(screen)`, whose second call warns only when the first
/// did not).
///
/// Verified (verus/theorems/GF1.md): exactly that.
pub fn gamma_fixed(screen: i32, file: i32) -> (r: GammaFixed)
    ensures
        r.screen == spec_translate_flags(screen, true),
        r.file == spec_translate_flags(file, false),
        r.file_invalid == (r.file <= 0),
        r.screen_invalid == (r.screen <= 0),
        r.unsupported == !(LIB_GAMMA_MIN <= r.file <= LIB_GAMMA_MAX && LIB_GAMMA_MIN <= r.screen
            <= LIB_GAMMA_MAX),
{
    let screen = translate_flags(screen, true);
    let file = translate_flags(file, false);
    GammaFixed {
        screen,
        file,
        file_invalid: file <= 0,
        screen_invalid: screen <= 0,
        unsupported: !is_supported(file) || !is_supported(screen),
    }
}

} // verus!

verus! {

/// `PNG_GAMMA_THRESHOLD_FIXED`: how far from 1.0 a gamma must be to be worth
/// correcting.
pub const GAMMA_THRESHOLD_FIXED: i32 = 5_000;

} // verus!

verus! {

/// `png_muldiv`: `a * times / divisor`, rounded. None when the result does
/// not fit 32 bits or `divisor` is 0.
///
/// Trusted (seam S-cm1, verus/theorems/CM1.md): its arithmetic is `f64`,
/// which Verus does not reason about; a Kani harness checks the contract.
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn muldiv(a: i32, times: i32, divisor: i32) -> (r: Option<i32>)
    ensures
        divisor == 0 ==> r is None,
        divisor != 0 && (a == 0 || times == 0) ==> r == Some(0i32),
{
    if divisor == 0 {
        return None;
    }
    if a == 0 || times == 0 {
        return Some(0);
    }
    let r = (f64::from(a) * f64::from(times) / f64::from(divisor) + 0.5).floor();
    if (-2_147_483_648.0..=2_147_483_647.0).contains(&r) {
        #[allow(clippy::cast_possible_truncation)] // within i32's range, checked above
        Some(r as i32)
    } else {
        None
    }
}

/// `png_reciprocal`: `1 / a` as fixed point; 0 on division by zero or
/// overflow.
///
/// Trusted (seam S-cm2, verus/theorems/CM1.md): its arithmetic is `f64`; a
/// Kani harness checks the contract.
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn reciprocal(a: i32) -> (r: i32)
    ensures
        a == 0 ==> r == 0,
{
    let r = (1e10 / f64::from(a) + 0.5).floor();
    if (-2_147_483_648.0..=2_147_483_647.0).contains(&r) {
        #[allow(clippy::cast_possible_truncation)] // within i32's range, checked above
        let v = r as i32;
        v
    } else {
        0
    }
}

/// `png_reciprocal2`: `1 / a * 1 / b` as fixed point; 0 when either is 0 or
/// the result overflows.
///
/// Trusted (seam S-cm5, verus/theorems/CM1.md): its arithmetic is `f64`; a
/// Kani harness checks the contract.
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn reciprocal2(a: i32, b: i32) -> (r: i32)
    ensures
        a == 0 || b == 0 ==> r == 0,
{
    if a != 0 && b != 0 {
        let mut r = 1e15 / f64::from(a);
        r /= f64::from(b);
        r = (r + 0.5).floor();
        if (-2_147_483_648.0..=2_147_483_647.0).contains(&r) {
            #[allow(clippy::cast_possible_truncation)] // within i32's range, checked above
            return r as i32;
        }
    }
    0
}

} // verus!

verus! {

/// `png_gamma_significant`: whether `gamma` is far enough from 1.0 to be
/// worth correcting for.
///
/// Verified (verus/theorems/CM1.md): outside `FP_1 +- GAMMA_THRESHOLD_FIXED`.
// The range written out, so that Verus reads the comparisons themselves
// (const, since `contains` is not).
pub const fn significant(gamma: i32) -> (r: bool)
    ensures
        r == !(FP_1 - GAMMA_THRESHOLD_FIXED <= gamma <= FP_1 + GAMMA_THRESHOLD_FIXED),
{
    gamma < FP_1 - GAMMA_THRESHOLD_FIXED || gamma > FP_1 + GAMMA_THRESHOLD_FIXED
}

} // verus!

verus! {

/// `png_gamma_threshold`: whether the overall correction from `file` to
/// `screen` is significant. Overflow counts as significant.
///
/// Verified (verus/theorems/CM1.md): `significant` of `muldiv`'s product,
/// true when `muldiv` overflows.
pub fn threshold(screen: i32, file: i32) -> (r: bool)
    ensures
        screen == 0 || file == 0 ==> r == !(FP_1 - GAMMA_THRESHOLD_FIXED <= 0 <= FP_1
            + GAMMA_THRESHOLD_FIXED),
{
    match muldiv(screen, file, FP_1) {
        Some(product) => significant(product),
        None => true,
    }
}

} // verus!

/// `png_gamma_8bit_correct`: `value` (0 to 255) raised to `gamma`.
pub fn correct_8bit(value: u32, gamma: i32) -> u8 {
    if value > 0 && value < 255 {
        let r =
            (255.0 * (f64::from(value) / 255.0).powf(f64::from(gamma) * 0.000_01) + 0.5).floor();
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // 0..=255
        return r as u8;
    }
    u8::try_from(value & 0xff).unwrap_or(0)
}

/// `png_build_8bit_table`: the table for `gamma`, the identity when it is
/// not significant.
pub fn table_8bit(gamma: i32) -> [u8; 256] {
    let mut table = [0u8; 256];
    for (i, t) in (0u32..).zip(table.iter_mut()) {
        *t = if significant(gamma) {
            correct_8bit(i, gamma)
        } else {
            u8::try_from(i & 0xff).unwrap_or(0)
        };
    }
    table
}

verus! {

/// `png_gamma_16bit_correct`: `value` (0 to 65535) raised to `gamma`.
///
/// Trusted (seam S-cm3, verus/theorems/CM1.md): `powf`, which Verus does not
/// reason about; a Kani harness checks that it never panics.
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn correct_16bit(value: u32, gamma: i32) -> u16 {
    if value > 0 && value < 65535 {
        let r = (65535.0 * (f64::from(value) / 65535.0).powf(f64::from(gamma) * 0.000_01) + 0.5)
            .floor();
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // 0..=65535
        return r as u16;
    }
    u16::try_from(value & 0xffff).unwrap_or(0)
}

/// The number of entries of a 16 bit table built for `shift`: 256 for each
/// of the `2^(8 - shift)` subtables, `shift` taken at most 8.
///
/// Verified (verus/theorems/CM1.md): that count, with no overflow.
pub fn table_16_len(shift: u32) -> (r: usize)
    ensures
        r == (1usize << ((8 - (if shift < 8 { shift } else { 8 })) as usize)) * 256,
        256 <= r <= 65536,
{
    let s = if shift < 8 {
        shift
    } else {
        8
    };
    let n = 1usize << ((8 - s) as usize);
    assert(1 <= n <= 256) by (bit_vector)
        requires
            n == 1usize << ((8 - s) as usize),
            s <= 8,
    ;
    n * 256
}

} // verus!

verus! {

/// One entry of `png_build_16bit_table`'s corrected table: the `16 - shift`
/// bit value `ig` (shift taken at most 8) raised to `gamma`, as 16 bits.
///
/// Trusted (seam S-cm4, verus/theorems/CM1.md): `powf`; a Kani harness
/// checks that it never panics.
#[verifier::external_body]
#[cfg_attr(any(), discharged_by = "kani")]
pub fn pow_16(ig: u32, shift: u32, gamma: i32) -> u16 {
    let shift = shift.min(8);
    let fmax = 1.0 / f64::from((1u32 << (16 - shift)) - 1);
    let d = (65535.0 * (f64::from(ig) * fmax).powf(f64::from(gamma) * 0.000_01) + 0.5).floor();
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)] // 0..=65535
    {
        d as u16
    }
}

/// `png_build_16bit_table`: fills `out` (`table_16_len(shift)` entries; the
/// subtable for the low bits `n` is `out[n * 256..][..256]`, indexed by the
/// high byte) with `value` raised to `gamma`, where `value` is
/// `(high << (8 - shift)) + n` of the `16 - shift` significant bits. A
/// gamma that is not significant scales `value` to 16 bits instead. Only
/// the whole subtables `out` holds are filled.
///
/// Verified (verus/theorems/CM1.md): every write lands inside `out`, which
/// keeps its length, and nothing overflows or panics; the corrected values
/// are `pow_16`'s.
pub fn build_16bit_table(out: &mut [u16], shift: u32, gamma: i32)
    ensures
        final(out)@.len() == old(out)@.len(),
{
    let shift = if shift < 8 {
        shift
    } else {
        8
    };
    proof {
        assert(1u32 << ((8 - shift) as u32) <= 256 && 1u32 << ((8 - shift) as u32) >= 1 && 1u32
            << ((16 - shift) as u32) <= 65536 && 1u32 << ((16 - shift) as u32) >= 256 && 1u32
            << ((15 - shift) as u32) <= 32768) by (bit_vector)
            requires
                shift <= 8,
        ;
    }
    let num = 1u32 << (8 - shift);
    let max = (1u32 << (16 - shift)) - 1;
    let max_by_2 = 1u32 << (15 - shift);
    let sig = significant(gamma);
    let olen = out.len();
    let mut i: u32 = 0;
    while i < num && (i as usize) * 256 + 256 <= olen
        invariant
            shift <= 8,
            1 <= num <= 256,
            255 <= max <= 65535,
            max_by_2 <= 32768,
            i <= num,
            olen == out@.len(),
            out@.len() == old(out)@.len(),
        decreases num - i,
    {
        let mut j: u32 = 0;
        while j < 256
            invariant
                shift <= 8,
                i < num <= 256,
                255 <= max <= 65535,
                max_by_2 <= 32768,
                (i as usize) * 256 + 256 <= olen,
                olen == out@.len(),
                out@.len() == old(out)@.len(),
                j <= 256,
            decreases 256 - j,
        {
            let high = j << (8 - shift);
            assert(high <= 255 * 256) by (bit_vector)
                requires
                    high == j << ((8 - shift) as u32),
                    j < 256,
                    shift <= 8,
            ;
            let mut ig = high + i;
            let v = if sig {
                pow_16(ig, shift, gamma)
            } else {
                if shift != 0 {
                    assert(ig * 65535 + max_by_2 <= 0xffff_ffff) by (nonlinear_arith)
                        requires
                            ig <= 65535,
                            max_by_2 <= 32768,
                    ;
                    ig = (ig * 65535 + max_by_2) / max;
                }
                (ig & 0xffff) as u16
            };
            out[(i as usize) * 256 + (j as usize)] = v;
            j += 1;
        }
        i += 1;
    }
}

} // verus!

verus! {

/// Writes `v` at the slot of position `at` of a 16 to 8 bit table: the
/// subtable of `at`'s low `8 - shift` bits, the entry of its high byte; a
/// slot past `out` is skipped, as `get_mut` did.
fn put_16to8(out: &mut [u16], at: u32, shift: u32, v: u16)
    requires
        shift <= 8,
        at < 65536,
    ensures
        final(out)@.len() == old(out)@.len(),
{
    let sub = (at & (0xff >> shift)) as usize;
    let idx = (at >> (8 - shift)) as usize;
    proof {
        assert(at & (0xffu32 >> shift) <= 0xff && at >> ((8 - shift) as u32) <= at) by (
        bit_vector)
            requires
                shift <= 8,
        ;
    }
    let k = sub * 256 + idx;
    if k < out.len() {
        out[k] = v;
    }
}

/// `png_build_16to8_table`: as `build_16bit_table`, for a 16 bit image that
/// is then reduced to 8 bits; the entries are the 16 bit values `i * 257` of
/// the nearest 8 bit output. `gamma` is the reciprocal of the correction.
///
/// Verified (verus/theorems/CM1.md): every write lands inside `out`, which
/// keeps its length, and nothing overflows or panics. What it writes is
/// tested, not proved: it rests on `correct_16bit`.
#[allow(clippy::cast_possible_truncation)]  // `i * 257` is at most 65535
pub fn build_16to8_table(out: &mut [u16], shift: u32, gamma: i32)
    ensures
        final(out)@.len() == old(out)@.len(),
{
    let shift = if shift < 8 {
        shift
    } else {
        8
    };
    proof {
        assert(1u32 << ((8 - shift) as u32) <= 256 && 1u32 << ((8 - shift) as u32) >= 1 && 1u32
            << ((16 - shift) as u32) <= 65536 && 1u32 << ((16 - shift) as u32) >= 256) by (bit_vector)
            requires
                shift <= 8,
        ;
    }
    let num = 1u32 << (8 - shift);
    let max = (1u32 << (16 - shift)) - 1;
    let mut last = 0u32;
    let mut i: u32 = 0;
    while i < 255
        invariant
            shift <= 8,
            1 <= num <= 256,
            255 <= max <= 65535,
            last <= 65536,
            out@.len() == old(out)@.len(),
        decreases 255 - i,
    {
        let o = i * 257;
        let mut bound = correct_16bit(o + 128, gamma) as u32;
        assert(bound * max + 32768 <= 0xffff_ffff) by (nonlinear_arith)
            requires
                bound <= 65535,
                max <= 65535,
        ;
        assert((bound * max + 32768) / 65535 + 1 <= 65536) by (nonlinear_arith)
            requires
                bound <= 65535,
                max <= 65535,
        ;
        bound = (bound * max + 32768) / 65535 + 1;
        while last < bound
            invariant
                shift <= 8,
                bound <= 65536,
                last <= 65536,
                o <= 65535,
                out@.len() == old(out)@.len(),
            decreases bound - last,
        {
            put_16to8(out, last, shift, o as u16);
            last += 1;
        }
        i += 1;
    }
    assert(num << 8u32 <= 65536) by (bit_vector)
        requires
            1 <= num <= 256,
    ;
    while last < (num << 8)
        invariant
            shift <= 8,
            1 <= num <= 256,
            num << 8u32 <= 65536,
            last <= 65536,
            out@.len() == old(out)@.len(),
        decreases (num << 8) - last,
    {
        put_16to8(out, last, shift, 65535);
        last += 1;
    }
}

/// `png_build_gamma_table`'s choice of `gamma_shift` for a 16 bit image:
/// the insignificant bits of the sBIT (`sig_bit`, the largest of the colour
/// ones), at least `16 - PNG_MAX_GAMMA_8` when the image is reduced to 8
/// bits, and at most 8.
///
/// Verified (verus/theorems/CM1.md): that shift, at most 8.
pub fn shift_16(sig_bit: u8, reducing_to_8: bool) -> (r: u32)
    ensures
        r <= 8,
        r == {
            let s: u32 = if 0 < sig_bit < 16 {
                (16 - sig_bit) as u32
            } else {
                0u32
            };
            let s: u32 = if reducing_to_8 && s < 16 - MAX_GAMMA_8 {
                (16 - MAX_GAMMA_8) as u32
            } else {
                s
            };
            if s < 8 {
                s
            } else {
                8
            }
        },
{
    let mut shift = if sig_bit > 0 && sig_bit < 16 {
        (16 - sig_bit) as u32
    } else {
        0
    };
    if reducing_to_8 && shift < 16 - MAX_GAMMA_8 {
        shift = 16 - MAX_GAMMA_8;
    }
    if shift < 8 {
        shift
    } else {
        8
    }
}

/// `PNG_MAX_GAMMA_8`.
pub const MAX_GAMMA_8: u32 = 11;

} // verus!

verus! {

/// What `png_init_gamma_values` decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resolved {
    pub file_gamma: i32,
    pub screen_gamma: i32,
    /// Whether the file to screen correction is worth doing (`PNG_GAMMA`).
    pub correct: bool,
}

/// `png_resolve_file_gamma`: `png_set_gamma`'s file gamma, else the
/// chunks' (`chunk_gamma`), else the default (`default_gamma`), else the
/// reciprocal of the screen gamma; 0 when there is none.
///
/// Verified (verus/theorems/CM1.md): the first of the four that is not 0,
/// the screen gamma as its reciprocal.
pub fn resolve_file_gamma(file: i32, chunk: i32, default: i32, screen: i32) -> (r: i32)
    ensures
        file != 0 ==> r == file,
        file == 0 && chunk != 0 ==> r == chunk,
        file == 0 && chunk == 0 && default != 0 ==> r == default,
        file == 0 && chunk == 0 && default == 0 && screen == 0 ==> r == 0,
{
    if file != 0 {
        file
    } else if chunk != 0 {
        chunk
    } else if default != 0 {
        default
    } else if screen != 0 {
        reciprocal(screen)
    } else {
        0
    }
}

/// `png_init_gamma_values`.
///
/// Verified (verus/theorems/CM1.md): no gamma to resolve gives `FP_1` for
/// both and no correction; a correction only with both gammas positive.
pub fn init_values(file: i32, chunk: i32, default: i32, screen: i32) -> (r: Resolved)
    ensures
        r.correct ==> r.file_gamma > 0 && r.screen_gamma == screen && screen > 0,
        file == 0 && chunk == 0 && default == 0 && screen == 0 ==> r == (Resolved {
            file_gamma: FP_1,
            screen_gamma: FP_1,
            correct: false,
        }),
{
    let mut file_gamma = resolve_file_gamma(file, chunk, default, screen);
    let mut screen_gamma = screen;
    let mut correct = false;
    if file_gamma > 0 {
        if screen_gamma > 0 {
            correct = threshold(file_gamma, screen_gamma);
        } else {
            screen_gamma = reciprocal(file_gamma);
        }
    } else {
        file_gamma = FP_1;
        screen_gamma = FP_1;
    }
    Resolved {
        file_gamma,
        screen_gamma,
        correct,
    }
}

/// The correction `png_build_gamma_table` applies: `1 / screen * 1 / file`
/// (the reciprocal of their product), or none when the screen gamma is
/// unknown.
///
/// Verified (verus/theorems/CM1.md): `FP_1` without a screen gamma, and 0
/// for a file gamma of 0.
pub fn correction(file: i32, screen: i32) -> (r: i32)
    ensures
        screen <= 0 ==> r == FP_1,
        screen > 0 && file == 0 ==> r == 0,
{
    if screen > 0 {
        reciprocal2(screen, file)
    } else {
        FP_1
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn gamma_fixed_follows_png_set_gamma_fixed() {
        let values = [
            i32::MIN,
            -100_000,
            -50_000,
            -2,
            -1,
            0,
            1,
            999,
            1_000,
            45_455,
            100_000,
            10_000_000,
            10_000_001,
            i32::MAX,
        ];
        for screen in values {
            for file in values {
                let r = gamma_fixed(screen, file);
                let (s, f) = (translate_flags(screen, true), translate_flags(file, false));
                assert_eq!((r.screen, r.file), (s, f));
                assert_eq!(r.file_invalid, f <= 0);
                assert_eq!(r.screen_invalid, s <= 0);
                // The fence's earlier short-circuit: the file's test first.
                let unsupported = !is_supported(f) || !is_supported(s);
                assert_eq!(r.unsupported, unsupported);
            }
        }
        let r = gamma_fixed(DEFAULT_SRGB, DEFAULT_SRGB);
        assert_eq!((r.screen, r.file), (GAMMA_SRGB, GAMMA_SRGB_INVERSE));
        assert!(!r.file_invalid && !r.screen_invalid && !r.unsupported);
        let r = gamma_fixed(-50_000, GAMMA_MAC_18);
        assert_eq!((r.screen, r.file), (GAMMA_MAC_OLD, GAMMA_MAC_INVERSE));
        let r = gamma_fixed(0, 500);
        assert!(!r.file_invalid && r.screen_invalid && r.unsupported);
    }

    #[test]
    fn sixteen_bit_correction_matches_the_formula_and_keeps_the_ends() {
        assert_eq!(correct_16bit(0, 220_000), 0);
        assert_eq!(correct_16bit(65535, 45_455), 65535);
        assert_eq!(correct_16bit(65535, 0), 65535);
        // 32768 / 65535 squared, scaled and rounded.
        assert_eq!(correct_16bit(32768, 200_000), 16384);
        assert_eq!(correct_16bit(65536 + 7, 100_000), 7);
    }

    #[test]
    fn the_16_bit_table_is_the_identity_for_gamma_1_and_monotone_otherwise() {
        for shift in [0u32, 1, 5, 8] {
            let mut t = vec![0u16; table_16_len(shift)];
            build_16bit_table(&mut t, shift, FP_1);
            let max = (1u32 << (16 - shift)) - 1;
            for (n, sub) in t.as_chunks::<256>().0.iter().enumerate() {
                for (j, &v) in sub.iter().enumerate() {
                    let ig = (u32::try_from(j).unwrap() << (8 - shift)) + u32::try_from(n).unwrap();
                    let want = if shift == 0 {
                        ig
                    } else {
                        (ig * 65535 + (max + 1).div_ceil(2)) / max
                    };
                    assert_eq!(u32::from(v), want, "shift {shift} n {n} j {j}");
                }
            }
            build_16bit_table(&mut t, shift, 220_000);
            let mut prev = 0u16;
            for k in 0..(256usize << (8 - shift)) {
                let n = k & (0xff >> shift);
                let j = k >> (8 - shift);
                let v = t[n * 256 + j];
                assert!(v >= prev, "shift {shift} k {k}");
                prev = v;
            }
            assert_eq!(t[0], 0);
        }
    }

    #[test]
    fn the_16_to_8_table_picks_the_nearest_output() {
        let mut t = vec![0u16; table_16_len(5)];
        build_16to8_table(&mut t, 5, FP_1 * 2);
        let entries: Vec<u16> = {
            let mut v = vec![0u16; 1 << 11];
            for (k, e) in v.iter_mut().enumerate() {
                *e = t[(k & 0x7) * 256 + (k >> 3)];
            }
            v
        };
        assert_eq!(entries[0], 0);
        assert_eq!(entries[(1 << 11) - 1], 65535);
        assert!(entries.windows(2).all(|w| w[0] <= w[1]));
        assert!(entries.iter().all(|&e| e % 257 == 0));
    }

    #[test]
    fn the_shift_follows_the_sbit_and_the_reduction() {
        assert_eq!(shift_16(0, false), 0);
        assert_eq!(shift_16(16, false), 0);
        assert_eq!(shift_16(12, false), 4);
        assert_eq!(shift_16(1, false), 8);
        assert_eq!(shift_16(15, true), 5);
        assert_eq!(shift_16(8, true), 8);
        assert_eq!(shift_16(12, true), 5);
    }

    #[test]
    fn the_srgb_names_translate_by_role() {
        for name in [-1, -100_000] {
            assert_eq!(translate_flags(name, true), 220_000);
            assert_eq!(translate_flags(name, false), 45_455);
        }
    }

    #[test]
    fn the_old_mac_names_translate_by_role() {
        for name in [-2, -50_000] {
            assert_eq!(translate_flags(name, true), 151_724);
            assert_eq!(translate_flags(name, false), 65_909);
        }
    }

    #[test]
    fn other_values_pass_through() {
        for g in [0, 1, 45_455, 220_000, -3, i32::MAX] {
            assert_eq!(translate_flags(g, true), g);
            assert_eq!(translate_flags(g, false), g);
        }
    }

    #[test]
    fn floating_point_gammas_scale_and_round() {
        assert_eq!(convert_value(2.2), Some(220_000));
        assert_eq!(convert_value(0.45455), Some(45_455));
        assert_eq!(convert_value(1.0), Some(100_000));
        assert_eq!(convert_value(0.000_004), Some(0));
        assert_eq!(convert_value(0.000_006), Some(1));
    }

    #[test]
    fn values_of_128_and_over_are_taken_as_fixed_point() {
        assert_eq!(convert_value(127.9), Some(12_790_000));
        assert_eq!(convert_value(128.0), Some(128));
        assert_eq!(convert_value(100_000.0), Some(100_000));
        assert_eq!(convert_value(220_000.4), Some(220_000));
    }

    #[test]
    fn the_flag_values_survive_conversion() {
        assert_eq!(convert_value(-1.0), Some(-1));
        assert_eq!(convert_value(-2.0), Some(-2));
        assert_eq!(convert_value(0.0), Some(0));
    }

    #[test]
    fn overflow_is_refused() {
        assert_eq!(convert_value(1e10), None);
        assert_eq!(convert_value(-1e10), None);
        assert_eq!(convert_value(2_147_483_647.0), Some(i32::MAX));
        assert_eq!(convert_value(2_147_483_648.0), None);
        assert_eq!(convert_value(-2_147_483_647.0), Some(-i32::MAX));
        assert_eq!(convert_value(-2_147_483_648.0), None);
    }

    #[test]
    fn the_supported_range() {
        assert!(!is_supported(999));
        assert!(is_supported(1_000));
        assert!(is_supported(10_000_000));
        assert!(!is_supported(10_000_001));
        assert!(!is_supported(-1));
    }

    #[test]
    fn muldiv_rounds_and_refuses_overflow() {
        assert_eq!(muldiv(100_000, 100_000, 100_000), Some(100_000));
        assert_eq!(muldiv(3, 1, 2), Some(2));
        assert_eq!(muldiv(-3, 1, 2), Some(-1));
        assert_eq!(muldiv(5, 0, 7), Some(0));
        assert_eq!(muldiv(5, 3, 0), None);
        assert_eq!(muldiv(i32::MAX, i32::MAX, 1), None);
    }

    #[test]
    fn reciprocals_are_fixed_point() {
        assert_eq!(reciprocal(100_000), 100_000);
        assert_eq!(reciprocal(220_000), 45_455);
        assert_eq!(reciprocal(45_455), 219_998);
        assert_eq!(reciprocal(0), 0);
        assert_eq!(reciprocal(1), 0);
        assert_eq!(reciprocal2(100_000, 100_000), 100_000);
        assert_eq!(reciprocal2(220_000, 45_455), 99_999);
        assert_eq!(reciprocal2(0, 5), 0);
        assert_eq!(reciprocal2(5, 0), 0);
    }

    #[test]
    fn significance_has_a_dead_band_around_one() {
        assert!(!significant(100_000));
        assert!(!significant(95_000));
        assert!(!significant(105_000));
        assert!(significant(94_999));
        assert!(significant(105_001));
        // sRGB to sRGB is no correction; the Mac gamma is.
        assert!(!threshold(220_000, 45_455));
        assert!(threshold(220_000, 100_000));
        assert!(threshold(i32::MAX, i32::MAX));
    }

    #[test]
    fn the_8bit_tables() {
        let id = table_8bit(100_000);
        assert!((0..=255u8).all(|i| id[usize::from(i)] == i));
        let t = table_8bit(220_000);
        assert_eq!((t[0], t[255]), (0, 255));
        assert!(t.windows(2).all(|w| w[0] <= w[1]));
        // 128/255 ^ 2.2 * 255, rounded.
        assert_eq!(t[128], 56);
        let down = table_8bit(45_455);
        assert_eq!(down[128], 186);
    }

    #[test]
    fn file_gamma_comes_from_the_first_source_that_has_one() {
        assert_eq!(resolve_file_gamma(7, 8, 9, 220_000), 7);
        assert_eq!(resolve_file_gamma(0, 8, 9, 220_000), 8);
        assert_eq!(resolve_file_gamma(0, 0, 9, 220_000), 9);
        assert_eq!(resolve_file_gamma(0, 0, 0, 220_000), 45_455);
        assert_eq!(resolve_file_gamma(0, 0, 0, 0), 0);
    }

    #[test]
    fn init_values_follow_the_rules() {
        // Nothing set: no correction.
        let r = init_values(0, 0, 0, 0);
        assert_eq!(
            (r.file_gamma, r.screen_gamma, r.correct),
            (100_000, 100_000, false)
        );
        // File known, screen not: assume the output matches.
        let r = init_values(0, 45_455, 0, 0);
        assert_eq!(
            (r.file_gamma, r.screen_gamma, r.correct),
            (45_455, 219_998, false)
        );
        // Both known and far apart.
        let r = init_values(100_000, 0, 0, 220_000);
        assert!(r.correct);
        // Both known and reciprocal.
        let r = init_values(45_455, 0, 0, 220_000);
        assert!(!r.correct);
    }

    #[test]
    fn the_correction_is_the_reciprocal_of_the_product() {
        assert_eq!(correction(100_000, 220_000), 45_455);
        assert_eq!(correction(45_455, 0), 100_000);
    }
}

// The contracts of the trusted functions above, checked by Kani
// (verus/seams/kani-s-cm1.md to kani-s-cm4.md).
#[cfg(kani)]
mod kani_harnesses {
    use super::*;

    /// S-cm1: `muldiv`'s contract, for every `a`, `times` and `divisor`.
    #[kani::proof]
    fn check_muldiv() {
        let (a, times, divisor): (i32, i32, i32) = (kani::any(), kani::any(), kani::any());
        let r = muldiv(a, times, divisor);
        if divisor == 0 {
            assert!(r.is_none());
        }
        if divisor != 0 && (a == 0 || times == 0) {
            assert!(r == Some(0));
        }
    }

    /// S-cm2: `reciprocal`'s contract, for every `a`.
    #[kani::proof]
    fn check_reciprocal() {
        let a: i32 = kani::any();
        let r = reciprocal(a);
        if a == 0 {
            assert!(r == 0);
        }
    }

    /// S-cm5: `reciprocal2`'s contract, for every `a` and `b`.
    #[kani::proof]
    fn check_reciprocal2() {
        let (a, b): (i32, i32) = (kani::any(), kani::any());
        let r = reciprocal2(a, b);
        if a == 0 || b == 0 {
            assert!(r == 0);
        }
    }

    /// S-cm3: `correct_16bit` returns for every `value` and `gamma`.
    #[kani::proof]
    fn check_correct_16bit() {
        let (value, gamma): (u32, i32) = (kani::any(), kani::any());
        let _ = correct_16bit(value, gamma);
    }

    /// S-cm4: `pow_16` returns for every `ig`, `shift` and `gamma`.
    #[kani::proof]
    fn check_pow_16() {
        let (ig, shift, gamma): (u32, u32, i32) = (kani::any(), kani::any(), kani::any());
        let _ = pow_16(ig, shift, gamma);
    }
}
