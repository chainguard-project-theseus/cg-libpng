//! The cHRM chromaticities (x, y) and the CIE XYZ tristimulus values they
//! stand for. Upstream: `png_xy_from_XYZ` and `png_XYZ_from_xy` in png.c.
//!
//! Both work in fixed point scaled by 100,000, return None where upstream
//! returns 1 (an overflow, a division by zero or a value out of range), and
//! match upstream's rounding.
//!
//! Verified (verus/theorems/CM1.md): no overflow and no panic for any input,
//! the sums are `png_fp_add`'s and `png_fp_sub`'s, and chromaticities out
//! of range are refused. `muldiv` and `reciprocal` are trusted, checked by
//! Kani (seams S-cm1, S-cm2).

use crate::gamma::{muldiv, reciprocal};
use crate::info::Chromaticities;
use vstd::prelude::*;

verus! {

/// `PNG_FP_1`.
const FP_1: i32 = 100_000;

/// `png_XYZ`: the tristimulus values of the three end points.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Xyz {
    pub red_x: i32,
    pub red_y: i32,
    pub red_z: i32,
    pub green_x: i32,
    pub green_y: i32,
    pub green_z: i32,
    pub blue_x: i32,
    pub blue_y: i32,
    pub blue_z: i32,
}

/// Whether `png_fp_add` takes `a0 + a1`: the sum is in
/// `-0x7fff_ffff..=0x7fff_ffff`, or `a0` is 0 (then any `a1`).
pub open spec fn spec_add_fits(a0: int, a1: int) -> bool {
    a0 == 0 || (-0x7fff_ffff <= a0 + a1 <= 0x7fff_ffff)
}

/// Whether `png_fp_sub` takes `a0 - a1`: the difference is in
/// `-0x7fff_ffff..=0x7fff_ffff`, or `a1` is 0 (then any `a0`).
pub open spec fn spec_sub_fits(a0: int, a1: int) -> bool {
    a1 == 0 || (-0x7fff_ffff <= a0 - a1 <= 0x7fff_ffff)
}

/// `png_fp_add`: a sum, or 0.5 and the error flag on overflow.
fn fp_add(a0: i32, a1: i32, error: &mut bool) -> (r: i32)
    ensures
        spec_add_fits(a0 as int, a1 as int) ==> r == a0 + a1 && *final(error) == *old(error),
        !spec_add_fits(a0 as int, a1 as int) ==> r == FP_1 / 2 && *final(error),
{
    if a0 > 0 {
        if 0x7fff_ffff - a0 >= a1 {
            return a0 + a1;
        }
    } else if a0 < 0 {
        if -0x7fff_ffff - a0 <= a1 {
            return a0 + a1;
        }
    } else {
        return a1;
    }
    *error = true;
    FP_1 / 2
}

/// `png_fp_sub`: a difference, or 0.5 and the error flag on overflow.
fn fp_sub(a0: i32, a1: i32, error: &mut bool) -> (r: i32)
    ensures
        spec_sub_fits(a0 as int, a1 as int) ==> r == a0 - a1 && *final(error) == *old(error),
        !spec_sub_fits(a0 as int, a1 as int) ==> r == FP_1 / 2 && *final(error),
{
    if a1 > 0 {
        if -0x7fff_ffff + a1 <= a0 {
            return a0 - a1;
        }
    } else if a1 < 0 {
        if 0x7fff_ffff + a1 >= a0 {
            return a0 - a1;
        }
    } else {
        return a0;
    }
    *error = true;
    FP_1 / 2
}

/// `png_safe_add`: the sum of three, or None on overflow.
fn safe_add(a0: i32, a1: i32, a2: i32) -> (r: Option<i32>)
    ensures
        r is Some <==> spec_add_fits(a1 as int, a2 as int) && spec_add_fits(a0 as int, a1 + a2),
        r matches Some(v) ==> v == a0 + a1 + a2,
{
    let mut error = false;
    let inner = fp_add(a1, a2, &mut error);
    let sum = fp_add(a0, inner, &mut error);
    if error {
        None
    } else {
        Some(sum)
    }
}

/// `png_xy_from_XYZ`: the chromaticities of the end points and the white
/// point their sum makes.
pub fn xy_from_xyz(x: &Xyz) -> Option<Chromaticities> {
    let dred = safe_add(x.red_x, x.red_y, x.red_z)?;
    let redx = muldiv(x.red_x, FP_1, dred)?;
    let redy = muldiv(x.red_y, FP_1, dred)?;
    let dgreen = safe_add(x.green_x, x.green_y, x.green_z)?;
    let greenx = muldiv(x.green_x, FP_1, dgreen)?;
    let greeny = muldiv(x.green_y, FP_1, dgreen)?;
    let dblue = safe_add(x.blue_x, x.blue_y, x.blue_z)?;
    let bluex = muldiv(x.blue_x, FP_1, dblue)?;
    let bluey = muldiv(x.blue_y, FP_1, dblue)?;
    // The reference white is the sum of the end points.
    let dwhite = safe_add(dblue, dred, dgreen)?;
    let white_x = safe_add(x.red_x, x.green_x, x.blue_x)?;
    let white_y = safe_add(x.red_y, x.green_y, x.blue_y)?;
    let whitex = muldiv(white_x, FP_1, dwhite)?;
    let whitey = muldiv(white_y, FP_1, dwhite)?;
    Some(
        Chromaticities {
            white_x: whitex,
            white_y: whitey,
            red_x: redx,
            red_y: redy,
            green_x: greenx,
            green_y: greeny,
            blue_x: bluex,
            blue_y: bluey,
        },
    )
}

/// The chromaticity ranges `png_XYZ_from_xy` accepts: each x from 0 to
/// 1.1, each y from 0 to 1.1 less its x, and the white y at least 5.
pub open spec fn spec_xy_in_range(xy: Chromaticities) -> bool {
    let limit: int = 110_000;
    &&& 0 <= xy.red_x <= limit && 0 <= xy.red_y <= limit - xy.red_x
    &&& 0 <= xy.green_x <= limit && 0 <= xy.green_y <= limit - xy.green_x
    &&& 0 <= xy.blue_x <= limit && 0 <= xy.blue_y <= limit - xy.blue_x
    &&& 0 <= xy.white_x <= limit && 5 <= xy.white_y <= limit - xy.white_x
}

/// `png_XYZ_from_xy`: the tristimulus values, taking the white point's Y to
/// be one. None for chromaticities out of range or end points that do not
/// give positive scales.
pub fn xyz_from_xy(xy: &Chromaticities) -> (r: Option<Xyz>)
    ensures
        !spec_xy_in_range(*xy) ==> r is None,
{
    // The limits accept wide-gamut end points whose z is a little below 0.
    let limit = FP_1 + FP_1 / 10;
    if xy.red_x < 0 || xy.red_x > limit {
        return None;
    }
    if xy.red_y < 0 || xy.red_y > limit - xy.red_x {
        return None;
    }
    if xy.green_x < 0 || xy.green_x > limit {
        return None;
    }
    if xy.green_y < 0 || xy.green_y > limit - xy.green_x {
        return None;
    }
    if xy.blue_x < 0 || xy.blue_x > limit {
        return None;
    }
    if xy.blue_y < 0 || xy.blue_y > limit - xy.blue_x {
        return None;
    }
    if xy.white_x < 0 || xy.white_x > limit {
        return None;
    }
    if xy.white_y < 5 || xy.white_y > limit - xy.white_x {
        return None;
    }
    let mut error = false;
    let left = muldiv(xy.green_x - xy.blue_x, xy.red_y - xy.blue_y, 8)?;
    let right = muldiv(xy.green_y - xy.blue_y, xy.red_x - xy.blue_x, 8)?;
    let denominator = fp_sub(left, right, &mut error);
    if error {
        return None;
    }
    // The red numerator. This is the reciprocal of the scale, so that the
    // multiplication by white-y can wait.
    let left = muldiv(xy.green_x - xy.blue_x, xy.white_y - xy.blue_y, 8)?;
    let right = muldiv(xy.green_y - xy.blue_y, xy.white_x - xy.blue_x, 8)?;
    let numerator = fp_sub(left, right, &mut error);
    let red_inverse = muldiv(xy.white_y, denominator, numerator)?;
    if error || red_inverse <= xy.white_y {
        return None;
    }
    let left = muldiv(xy.red_y - xy.blue_y, xy.white_x - xy.blue_x, 8)?;
    let right = muldiv(xy.red_x - xy.blue_x, xy.white_y - xy.blue_y, 8)?;
    let numerator = fp_sub(left, right, &mut error);
    let green_inverse = muldiv(xy.white_y, denominator, numerator)?;
    if error || green_inverse <= xy.white_y {
        return None;
    }
    // The blue scale cannot overflow here but can be 0 for extreme values.
    let step = fp_sub(reciprocal(xy.white_y), reciprocal(red_inverse), &mut error);
    let blue_scale = fp_sub(step, reciprocal(green_inverse), &mut error);
    if error || blue_scale <= 0 {
        return None;
    }
    Some(
        Xyz {
            red_x: muldiv(xy.red_x, FP_1, red_inverse)?,
            red_y: muldiv(xy.red_y, FP_1, red_inverse)?,
            red_z: muldiv(FP_1 - xy.red_x - xy.red_y, FP_1, red_inverse)?,
            green_x: muldiv(xy.green_x, FP_1, green_inverse)?,
            green_y: muldiv(xy.green_y, FP_1, green_inverse)?,
            green_z: muldiv(FP_1 - xy.green_x - xy.green_y, FP_1, green_inverse)?,
            blue_x: muldiv(xy.blue_x, blue_scale, FP_1)?,
            blue_y: muldiv(xy.blue_y, blue_scale, FP_1)?,
            blue_z: muldiv(FP_1 - xy.blue_x - xy.blue_y, blue_scale, FP_1)?,
        },
    )
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn srgb() -> Chromaticities {
        Chromaticities {
            white_x: 31270,
            white_y: 32900,
            red_x: 64000,
            red_y: 33000,
            green_x: 30000,
            green_y: 60000,
            blue_x: 15000,
            blue_y: 6000,
        }
    }

    #[test]
    fn srgb_gives_the_known_luminance_coefficients() {
        // upstream's comment: Y of the three end points is
        // 0.2126, 0.7152, 0.0722; and the Ys add up to 1.
        let x = xyz_from_xy(&srgb()).unwrap();
        assert!((x.red_y - 21264).abs() <= 20, "{}", x.red_y);
        assert!((x.green_y - 71517).abs() <= 20, "{}", x.green_y);
        assert!((x.blue_y - 7219).abs() <= 20, "{}", x.blue_y);
        assert!((x.red_y + x.green_y + x.blue_y - FP_1).abs() <= 3);
    }

    #[test]
    fn xy_comes_back_from_xyz_to_within_rounding() {
        let back = xy_from_xyz(&xyz_from_xy(&srgb()).unwrap()).unwrap();
        let near = |a: i32, b: i32| (a - b).abs() <= 30;
        assert!(near(back.red_x, 64000) && near(back.red_y, 33000));
        assert!(near(back.green_x, 30000) && near(back.green_y, 60000));
        assert!(near(back.blue_x, 15000) && near(back.blue_y, 6000));
        assert!(near(back.white_x, 31270) && near(back.white_y, 32900));
    }

    #[test]
    fn values_out_of_range_are_refused() {
        let mut c = srgb();
        c.white_y = 4;
        assert_eq!(xyz_from_xy(&c), None);
        let mut c = srgb();
        c.red_x = -1;
        assert_eq!(xyz_from_xy(&c), None);
        let mut c = srgb();
        c.red_y = 110_000 - c.red_x + 1;
        assert_eq!(xyz_from_xy(&c), None);
        // Three equal end points have no scales.
        let mut c = srgb();
        c.green_x = c.red_x;
        c.green_y = c.red_y;
        c.blue_x = c.red_x;
        c.blue_y = c.red_y;
        assert_eq!(xyz_from_xy(&c), None);
    }

    // CVE-2011-3328: a cHRM chunk with zero values reached a division.
    #[test]
    fn zero_white_and_zero_end_points_are_refused() {
        // An all-zero chunk, and a zero white point on its own.
        assert_eq!(xyz_from_xy(&Chromaticities::default()), None);
        let mut c = srgb();
        c.white_x = 0;
        c.white_y = 0;
        assert_eq!(xyz_from_xy(&c), None);
        // A red or green end point at zero is refused. A blue one at zero
        // is the point (0, 0, 1): a valid chromaticity, converted without a
        // zero divisor.
        let mut c = srgb();
        (c.red_x, c.red_y) = (0, 0);
        assert_eq!(xyz_from_xy(&c), None);
        let mut c = srgb();
        (c.green_x, c.green_y) = (0, 0);
        assert_eq!(xyz_from_xy(&c), None);
        let mut c = srgb();
        (c.blue_x, c.blue_y) = (0, 0);
        assert!(xyz_from_xy(&c).is_some());
        // All three end points at zero.
        (c.red_x, c.red_y) = (0, 0);
        (c.green_x, c.green_y) = (0, 0);
        assert_eq!(xyz_from_xy(&c), None);
    }

    #[test]
    fn a_zero_channel_sum_is_refused_by_the_inverse() {
        for end in 0..3 {
            let mut x = xyz_from_xy(&srgb()).unwrap();
            match end {
                0 => (x.red_x, x.red_y, x.red_z) = (0, 0, 0),
                1 => (x.green_x, x.green_y, x.green_z) = (0, 0, 0),
                _ => (x.blue_x, x.blue_y, x.blue_z) = (0, 0, 0),
            }
            assert_eq!(xy_from_xyz(&x), None, "channel {end}");
        }
    }

    #[test]
    fn a_zero_sum_or_an_overflow_is_refused() {
        assert_eq!(xy_from_xyz(&Xyz::default()), None);
        let big = Xyz {
            red_x: i32::MAX,
            red_y: 1,
            ..Xyz::default()
        };
        assert_eq!(xy_from_xyz(&big), None);
    }
}
