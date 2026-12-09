//! The simplified API's small value helpers: the colour-map index macros,
//! the pixel layout of a format, the passes of an interlaced read, the
//! gamma test, the unpremultiplication of the 8 bit write path, and a
//! file's base format and colour-space test.
//!
//! Upstream: `PNG_DIV51`, `PNG_DIV257`, `PNG_RGB_INDEX`, `png_gamma_not_sRGB`,
//! `png_image_format`, `png_image_is_not_sRGB` (pngread.c),
//! `PNG_IMAGE_PIXEL_CHANNELS` and `PNG_IMAGE_PIXEL_COMPONENT_SIZE` (png.h),
//! `UNP_RECIPROCAL` and `png_unpremultiply` (pngwrite.c).
//!
//! Every function here is verified (verus/theorems/SV1.md and SF1.md).

use crate::dispatch::{Known, Seen};
use crate::gamma::{self, LIB_GAMMA_MAX, LIB_GAMMA_MIN};
#[cfg(verus_keep_ghost)]
use crate::info::spec_matches_srgb;
use crate::info::{Chromaticities, Color, Color16, matches_srgb};
use crate::interlace::{PASS_COL_INC, PASS_ROW_INC, PASS_START_COL, PASS_START_ROW};
#[cfg(verus_keep_ghost)]
use crate::interlace::{spec_col_inc, spec_row_inc, spec_start_col, spec_start_row};
use crate::rtran::flag;
use crate::srgb;
#[cfg(verus_keep_ghost)]
use crate::srgb::spec_from_linear;
use vstd::prelude::*;

verus! {

/// `PNG_FORMAT_FLAG_ALPHA`.
pub const FORMAT_ALPHA: u32 = 0x01;
/// `PNG_FORMAT_FLAG_COLOR`.
pub const FORMAT_COLOR: u32 = 0x02;
/// `PNG_FORMAT_FLAG_LINEAR`.
pub const FORMAT_LINEAR: u32 = 0x04;
/// `PNG_FORMAT_FLAG_COLORMAP`.
pub const FORMAT_COLORMAP: u32 = 0x08;

/// `PNG_DIV51(v)`: `(v * 5 + 130) >> 8`, an 8 bit value scaled to 0 to 5.
pub open spec fn spec_div51(v: u32) -> int {
    (v * 5 + 130) / 256
}

/// `PNG_DIV51`. The product is taken in 64 bits, so every `u32` gives the
/// formula's value; upstream's callers pass 8 bit values.
///
/// Verified (verus/theorems/SV1.md): `spec_div51(v)`, for every `v`.
#[allow(clippy::cast_possible_truncation)]  // at most 83,886,080
pub fn div51(v: u32) -> (r: u32)
    ensures
        r == spec_div51(v),
        r <= 83_886_080,
{
    let p = v as u64 * 5 + 130;
    let w = p >> 8;
    assert(w == p / 256 && w <= 83_886_080) by (bit_vector)
        requires
            w == p >> 8,
            p <= 0xffff_ffffu64 * 5 + 130,
    ;
    w as u32
}

/// `PNG_DIV257(v)`: `(v * 255 + 32895) >> 16`, a 16 bit value scaled to 8
/// bits.
pub open spec fn spec_div257(v: u32) -> int {
    (v * 255 + 32895) / 65536
}

/// `PNG_DIV257`. The product is taken in 64 bits, as in `div51`; upstream's
/// callers pass 16 bit values.
///
/// Verified (verus/theorems/SV1.md): `spec_div257(v)`, for every `v`.
#[allow(clippy::cast_possible_truncation)]  // under 2^32 * 255 / 65536
pub fn div257(v: u32) -> (r: u32)
    ensures
        r == spec_div257(v),
{
    let p = v as u64 * 255 + 32895;
    let w = p >> 16;
    assert(w == p / 65536) by (bit_vector)
        requires
            w == p >> 16,
    ;
    w as u32
}

/// `PNG_RGB_INDEX(r, g, b)`: the entry of the 6x6x6 colour cube, as a byte.
pub open spec fn spec_rgb_index(r: u32, g: u32, b: u32) -> int {
    (6 * (6 * spec_div51(r) + spec_div51(g)) + spec_div51(b)) % 256
}

/// `PNG_RGB_INDEX`, truncated to a byte as upstream's `(png_byte)` cast.
///
/// Verified (verus/theorems/SV1.md): `spec_rgb_index(r, g, b)`, for every
/// input, with no overflow.
#[allow(clippy::cast_possible_truncation)]  // a remainder of 256
#[inline]  // per pixel in the colour-mapped read
pub fn rgb_index(r: u32, g: u32, b: u32) -> (out: u8)
    ensures
        out == spec_rgb_index(r, g, b),
{
    // Each is at most 83,886,080, so the sum is at most 43 times that,
    // under 2^32.
    let (dr, dg, db) = (div51(r), div51(g), div51(b));
    let sum = 6 * (6 * dr + dg) + db;
    (sum % 256) as u8
}

/// `PNG_DIV51` of a byte is at most 5.
proof fn lemma_div51_byte(v: u32)
    requires
        v <= 255,
    ensures
        spec_div51(v) <= 5,
{
    assert((v * 5 + 130) / 256 <= 5) by (nonlinear_arith)
        requires
            v <= 255,
    ;
}

/// `png_image_read_and_map`'s index for a gray-alpha pixel (`PNG_CMAP_GA`):
/// the gray scaled to the 231 gray entries for an alpha above 229, the
/// background (231) for an alpha below 26, else the 5 by 5 grid of mixes
/// from 226.
pub open spec fn spec_ga_index(gray: u8, alpha: u8) -> int {
    if alpha > 229 {
        (231 * gray + 128) / 256
    } else if alpha < 26 {
        231
    } else {
        226 + 6 * spec_div51(alpha as u32) + spec_div51(gray as u32)
    }
}

/// Verified (verus/theorems/MP1.md): `spec_ga_index`, which is at most
/// 255, inside the 256 entries of the GA colour-map, with no overflow.
#[inline]  // per pixel of the colour-mapped read
#[allow(clippy::cast_possible_truncation)]  // at most 255
pub fn ga_index(gray: u8, alpha: u8) -> (r: u8)
    ensures
        r == spec_ga_index(gray, alpha),
{
    let g = gray as u32;
    let a = alpha as u32;
    if alpha > 229 {
        let x = 231 * g + 128;
        let e = x >> 8;
        assert(e == x / 256 && e <= 230) by (bit_vector)
            requires
                e == x >> 8u32,
                x <= 231 * 255 + 128,
        ;
        e as u8
    } else if alpha < 26 {
        231
    } else {
        let da = div51(a);
        let dg = div51(g);
        proof {
            lemma_div51_byte(a);
            lemma_div51_byte(g);
            assert(da <= 4) by (nonlinear_arith)
                requires
                    da == (a * 5 + 130) / 256,
                    a <= 229,
            ;
        }
        (226 + 6 * da + dg) as u8
    }
}

/// `png_image_read_and_map`'s index for a gray-alpha pixel of a palette
/// with a transparent entry (`PNG_CMAP_TRANS`, background 254): the
/// background for alpha 0, the gray, or 255 when the gray is the
/// background.
pub open spec fn spec_trans_index(gray: u8, alpha: u8) -> int {
    if alpha == 0 {
        254
    } else if gray != 254 {
        gray as int
    } else {
        255
    }
}

/// Verified (verus/theorems/MP1.md): `spec_trans_index`.
#[inline]  // per pixel of the colour-mapped read
pub fn trans_index(gray: u8, alpha: u8) -> (r: u8)
    ensures
        r == spec_trans_index(gray, alpha),
{
    if alpha == 0 {
        254
    } else if gray != 254 {
        gray
    } else {
        255
    }
}

/// `png_image_read_and_map`'s index for an RGBA pixel (`PNG_CMAP_RGB_ALPHA`):
/// the colour cube's entry for an alpha from 196, the background (216) for
/// an alpha below 64, else 217 plus 9, 3 and 1 for each of the top two bits
/// set in red, green and blue.
pub open spec fn spec_rgb_alpha_index(r: u8, g: u8, b: u8, alpha: u8) -> int {
    if alpha >= 196 {
        spec_rgb_index(r as u32, g as u32, b as u32)
    } else if alpha < 64 {
        216
    } else {
        217 + 9 * ((if r & 0x80 != 0 { 1int } else { 0 }) + (if r & 0x40 != 0 { 1int } else { 0 }))
            + 3 * ((if g & 0x80 != 0 { 1int } else { 0 }) + (if g & 0x40 != 0 { 1int } else { 0 }))
            + ((if b & 0x80 != 0 { 1int } else { 0 }) + (if b & 0x40 != 0 { 1int } else { 0 }))
    }
}

/// Verified (verus/theorems/MP1.md): `spec_rgb_alpha_index`, which is at
/// most 243, inside the 244 entries of the RGB_ALPHA colour-map (the 216
/// cube entries, the background and 27 mixes).
#[inline]  // per pixel of the colour-mapped read
pub fn rgb_alpha_index(r: u8, g: u8, b: u8, alpha: u8) -> (out: u8)
    ensures
        out == spec_rgb_alpha_index(r, g, b, alpha),
        out <= 243,
{
    if alpha >= 196 {
        let (r32, g32, b32) = (r as u32, g as u32, b as u32);
        let out = rgb_index(r32, g32, b32);
        proof {
            lemma_div51_byte(r32);
            lemma_div51_byte(g32);
            lemma_div51_byte(b32);
            assert(6 * (6 * spec_div51(r32) + spec_div51(g32)) + spec_div51(b32) <= 215);
        }
        out
    } else if alpha < 64 {
        216
    } else {
        let mut back_i: u8 = 217;
        if r & 0x80 != 0 {
            back_i += 9;
        }
        if r & 0x40 != 0 {
            back_i += 9;
        }
        if g & 0x80 != 0 {
            back_i += 3;
        }
        if g & 0x40 != 0 {
            back_i += 3;
        }
        if b & 0x80 != 0 {
            back_i += 1;
        }
        if b & 0x40 != 0 {
            back_i += 1;
        }
        back_i
    }
}

/// `png_gamma_not_sRGB`: whether the file gamma `g` is a supported one that
/// is significantly different from sRGB's (1/2.2): `g * 2.2`, rounded, is
/// significant (`gamma::significant`, CM1).
pub open spec fn spec_gamma_not_srgb(g: i32) -> bool {
    LIB_GAMMA_MIN <= g <= LIB_GAMMA_MAX && !(gamma::FP_1 - gamma::GAMMA_THRESHOLD_FIXED <= (g * 11
        + 2) / 5 <= gamma::FP_1 + gamma::GAMMA_THRESHOLD_FIXED)
}

/// `png_gamma_not_sRGB`.
///
/// Verified (verus/theorems/SV1.md): `spec_gamma_not_srgb(g)`, for every
/// `g`, with no overflow.
#[allow(clippy::manual_range_contains)]  // Verus has no RangeInclusive::contains
pub fn gamma_not_srgb(g: i32) -> (r: bool)
    ensures
        r == spec_gamma_not_srgb(g),
{
    if g < LIB_GAMMA_MIN || g > LIB_GAMMA_MAX {
        return false;
    }
    gamma::significant((g * 11 + 2) / 5)
}

/// `png_do_rgb_to_gray`'s weighted sum of 16 bit linear channels, as
/// `png_create_colormap_entry` takes it: at most `32768 * 65535`.
pub open spec fn spec_gray_sum(red: u32, green: u32, blue: u32) -> int {
    6968 * red + 23434 * green + 2366 * blue
}

/// `png_create_colormap_entry`'s gray of a linear colour: the weighted sum
/// rounded `>> 15` to 16 bit linear when `linear`, else rounded `>> 8`,
/// scaled by 255 and rounded `>> 7` into `PNG_sRGB_FROM_LINEAR`.
///
/// Verified (verus/theorems/GY1.md): exactly upstream's arithmetic for
/// 16 bit channels, with no overflow (the sum peaks at 2,147,450,880, under
/// 2^31), a linear result at most 65535, and the sRGB one
/// `spec_from_linear` of an argument inside its tables (CM1).
#[inline]  // per gray colour-map entry, as the fence's code was
pub fn gray(red: u32, green: u32, blue: u32, linear: bool) -> (r: u32)
    requires
        red <= 65535,
        green <= 65535,
        blue <= 65535,
    ensures
        linear ==> r == (spec_gray_sum(red, green, blue) + 16384) / 32768 && r <= 65535,
        !linear ==> r == spec_from_linear(
            ((((spec_gray_sum(red, green, blue) + 128) / 256) * 255 + 64) / 128) as u32,
        ) && r <= 255,
{
    proof {
        assert(6968 * red <= 6968 * 65535) by (nonlinear_arith)
            requires
                red <= 65535,
        ;
        assert(23434 * green <= 23434 * 65535) by (nonlinear_arith)
            requires
                green <= 65535,
        ;
        assert(2366 * blue <= 2366 * 65535) by (nonlinear_arith)
            requires
                blue <= 65535,
        ;
    }
    let y = 6968 * red + 23434 * green + 2366 * blue;
    assert(y <= 2_147_450_880);
    if linear {
        let t = y + 16384;
        let r = t >> 15;
        assert(r == t / 32768 && r <= 65535) by (bit_vector)
            requires
                r == t >> 15,
                t <= 2_147_467_264u32,
        ;
        r
    } else {
        let t = y + 128;
        let h = t >> 8;
        assert(h == t / 256 && h <= 8_388_480) by (bit_vector)
            requires
                h == t >> 8,
                t <= 2_147_451_008u32,
        ;
        let s = h * 255 + 64;
        let a = s >> 7;
        assert(a == s / 128 && a < 512 * 32768) by (bit_vector)
            requires
                a == s >> 7,
                s <= 2_139_062_464u32,
        ;
        srgb::from_linear(a) as u32
    }
}

/// `png_colormap_compose`'s mix of a foreground `f` and a background `b`
/// (both linear, 16 bit) at `alpha` (8 bit): `f * alpha + b * (255 -
/// alpha)`, at most `65535 * 255`.
pub open spec fn spec_mix(f: u32, b: u32, alpha: u32) -> int {
    f * alpha + b * (255 - alpha)
}

/// The linear output of `png_colormap_compose`: the mix scaled from
/// `65535 * 255` to 65535 by `* 257`, `+ (x >> 16)`, then rounded `>> 16`.
pub open spec fn spec_compose_linear(x: int) -> int {
    (x * 257 + (x * 257) / 65536 + 32768) / 65536
}

/// `png_colormap_compose` after the decoding: the mix of `f` and `b` at
/// `alpha`, as a 16 bit linear value when `linear` (the output encoding is
/// `P_LINEAR`) and as an 8 bit sRGB value otherwise.
///
/// Verified (verus/theorems/CC1.md): exactly upstream's arithmetic for
/// every 16 bit `f` and `b` and 8 bit `alpha`, with no overflow (the linear
/// branch peaks at 4,294,934,527, under 2^32), a linear result at most
/// 65535, and the sRGB one `spec_from_linear` of the mix (CM1).
pub fn compose(f: u32, b: u32, alpha: u32, linear: bool) -> (r: u32)
    requires
        f <= 65535,
        b <= 65535,
        alpha <= 255,
    ensures
        linear ==> r == spec_compose_linear(spec_mix(f, b, alpha)) && r <= 65535,
        !linear ==> r == spec_from_linear(spec_mix(f, b, alpha) as u32) && r <= 255,
{
    proof {
        assert(f * alpha <= 65535 * alpha) by (nonlinear_arith)
            requires
                f <= 65535,
        ;
        assert(b * (255 - alpha) <= 65535 * (255 - alpha)) by (nonlinear_arith)
            requires
                b <= 65535,
                alpha <= 255,
        ;
    }
    let x = f * alpha + b * (255 - alpha);
    assert(x <= 16_711_425);
    if linear {
        let y = x * 257;
        let h = y >> 16;
        assert(h == y / 65536 && h <= 65534) by (bit_vector)
            requires
                h == y >> 16,
                y <= 4_294_836_225u32,
        ;
        let z = y + h + 32768;
        let r = z >> 16;
        assert(r == z / 65536 && r <= 65535) by (bit_vector)
            requires
                r == z >> 16,
                z <= 4_294_934_527u32,
        ;
        r
    } else {
        assert(x < 512 * 32768);
        let r = srgb::from_linear(x);
        r as u32
    }
}

/// `PNG_FORMAT_FLAG_ASSOCIATED_ALPHA`.
pub const FORMAT_ASSOCIATED_ALPHA: u32 = 0x40;
/// The format flags `png_image_read_direct` handles: ALPHA, COLOR,
/// LINEAR, BGR, AFIRST and ASSOCIATED_ALPHA.
pub const DIRECT_HANDLED: u32 = 0x77;
/// `PNG_ALPHA_PNG`.
pub const ALPHA_PNG: i32 = 0;
/// `PNG_ALPHA_STANDARD`.
pub const ALPHA_STANDARD: i32 = 1;
/// `PNG_ALPHA_OPTIMIZED`.
pub const ALPHA_OPTIMIZED: i32 = 2;

/// `png_image_read_direct`'s colour step and input gamma, the choices
/// made before its first `png_set_alpha_mode_fixed`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirectInput {
    /// `png_set_gray_to_rgb`.
    pub gray_to_rgb: bool,
    /// `png_set_rgb_to_gray_fixed(png_ptr, 1, -1, -1)`.
    pub rgb_to_gray: bool,
    /// The alpha is dropped by RGB to gray, so a local background may be
    /// needed (`do_local_background = 1`).
    pub local_background: bool,
    /// The input gamma is `PNG_GAMMA_LINEAR` (else `PNG_DEFAULT_sRGB`).
    pub input_gamma_linear: bool,
}

/// `png_image_read_direct`'s colour step and input gamma (pngread.c,
/// libpng 1.6.59).
pub open spec fn spec_direct_input(format: u32, base_format: u32, srgb16: bool) -> DirectInput {
    let c = format ^ base_format;
    let color_change = c & FORMAT_COLOR != 0;
    let rgb_to_gray = color_change && format & FORMAT_COLOR == 0;
    DirectInput {
        gray_to_rgb: color_change && format & FORMAT_COLOR != 0,
        rgb_to_gray,
        local_background: rgb_to_gray && base_format & FORMAT_ALPHA != 0,
        input_gamma_linear: base_format & FORMAT_LINEAR != 0 && !srgb16,
    }
}

/// Verified (verus/theorems/DR1.md): `spec_direct_input`, for every
/// argument.
pub fn direct_input(format: u32, base_format: u32, srgb16: bool) -> (r: DirectInput)
    ensures
        r == spec_direct_input(format, base_format, srgb16),
        !(r.gray_to_rgb && r.rgb_to_gray),
        r.local_background ==> r.rgb_to_gray,
{
    let c = format ^ base_format;
    let color_change = c & FORMAT_COLOR != 0;
    let rgb_to_gray = color_change && format & FORMAT_COLOR == 0;
    DirectInput {
        gray_to_rgb: color_change && format & FORMAT_COLOR != 0,
        rgb_to_gray,
        local_background: rgb_to_gray && base_format & FORMAT_ALPHA != 0,
        input_gamma_linear: base_format & FORMAT_LINEAR != 0 && !srgb16,
    }
}

/// The transforms `png_image_read_direct` sets for a direct read, and its
/// local choices.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirectPlan {
    /// The colour step and input gamma.
    pub input: DirectInput,
    /// The output is linear: output gamma `PNG_GAMMA_LINEAR` (else
    /// `PNG_DEFAULT_sRGB`), filler 65535 (else 255).
    pub output_linear: bool,
    /// The alpha mode of the second `png_set_alpha_mode_fixed`.
    pub mode: i32,
    /// `do_local_background`: 0 no, 1 maybe, 2 required.
    pub local_background: u8,
    /// `png_set_expand_16`.
    pub expand_16: bool,
    /// `png_set_scale_16`.
    pub scale_16: bool,
    /// `do_local_scale`.
    pub local_scale: bool,
    /// `png_set_strip_alpha`.
    pub strip_alpha: bool,
    /// `png_set_background_fixed` with the application's background.
    pub set_background: bool,
    /// `do_local_compose`.
    pub local_compose: bool,
    /// `png_set_add_alpha`.
    pub add_alpha: bool,
    /// The added alpha goes first (`PNG_FILLER_BEFORE`).
    pub add_alpha_first: bool,
    /// `png_set_bgr`.
    pub bgr: bool,
    /// `png_set_swap_alpha`.
    pub swap_alpha: bool,
    /// `png_set_swap`.
    pub swap: bool,
    /// The format with BGR or AFIRST dropped where they do not apply.
    pub format: u32,
    /// The change no step handled: "png_read_image: unsupported
    /// transformation" when not 0.
    pub change: u32,
}

/// `png_image_read_direct`'s choices (pngread.c, libpng 1.6.59), in its
/// order: the colour step, the alpha mode, ASSOCIATED_ALPHA, the local
/// background's gamma test (`gamma_insignificant`, consulted only for a
/// possible local background), LINEAR, ALPHA, BGR, AFIRST and the swap.
pub open spec fn spec_direct_plan(
    format: u32,
    base_format: u32,
    srgb16: bool,
    gamma_insignificant: bool,
    interlaced: bool,
    has_background: bool,
    little_endian: bool,
) -> DirectPlan {
    let input = spec_direct_input(format, base_format, srgb16);
    let c = format ^ base_format;
    let linear = format & FORMAT_LINEAR != 0;
    let file_alpha = base_format & FORMAT_ALPHA != 0;
    let mode0 = if linear && file_alpha {
        ALPHA_STANDARD
    } else {
        ALPHA_PNG
    };
    let mode1 = if c & FORMAT_ASSOCIATED_ALPHA != 0 {
        ALPHA_OPTIMIZED
    } else {
        mode0
    };
    let lb1: u8 = if !input.local_background || gamma_insignificant {
        0
    } else if mode1 == ALPHA_STANDARD {
        2
    } else {
        1
    };
    let mode2 = if input.local_background && !gamma_insignificant && mode1 == ALPHA_STANDARD {
        ALPHA_PNG
    } else {
        mode1
    };
    let linear_change = c & FORMAT_LINEAR != 0;
    let alpha_strip = c & FORMAT_ALPHA != 0 && file_alpha;
    let add_alpha = c & FORMAT_ALPHA != 0 && !file_alpha;
    let add_alpha_first = add_alpha && format & FORMAT_AFIRST != 0;
    let lb2: u8 = if alpha_strip && lb1 != 0 {
        2
    } else {
        lb1
    };
    let strip_alpha = alpha_strip && lb1 == 0 && linear;
    let set_background = alpha_strip && lb1 == 0 && !linear && has_background;
    let local_compose = alpha_strip && lb1 == 0 && !linear && !has_background;
    let bgr_change = c & FORMAT_BGR != 0;
    let format1 = if bgr_change && format & FORMAT_COLOR == 0 {
        format & !FORMAT_BGR
    } else {
        format
    };
    let afirst_change = c & FORMAT_AFIRST != 0 && !add_alpha_first;
    let format2 = if afirst_change && format1 & FORMAT_ALPHA == 0 {
        format1 & !FORMAT_AFIRST
    } else {
        format1
    };
    DirectPlan {
        input,
        output_linear: linear,
        mode: if local_compose {
            ALPHA_OPTIMIZED
        } else {
            mode2
        },
        local_background: lb2,
        expand_16: linear_change && linear,
        scale_16: linear_change && !linear,
        local_scale: linear_change && !linear && interlaced,
        strip_alpha,
        set_background,
        local_compose,
        add_alpha,
        add_alpha_first,
        bgr: bgr_change && format & FORMAT_COLOR != 0,
        swap_alpha: afirst_change && format1 & FORMAT_ALPHA != 0 && lb2 != 2,
        swap: linear && little_endian,
        format: format2,
        change: c & !DIRECT_HANDLED,
    }
}

/// Verified (verus/theorems/DR1.md): `spec_direct_plan`, upstream's order,
/// for every argument. The change left is the format change outside the
/// six flags the read handles, so "unsupported transformation" is raised
/// exactly for those bits; the local background is 0, 1 or 2; a local
/// compose has an alpha in the file, an 8 bit output and no local
/// background; the plan's colour step is `direct_input`'s.
pub fn direct_plan(
    format: u32,
    base_format: u32,
    srgb16: bool,
    gamma_insignificant: bool,
    interlaced: bool,
    has_background: bool,
    little_endian: bool,
) -> (r: DirectPlan)
    ensures
        r == spec_direct_plan(
            format,
            base_format,
            srgb16,
            gamma_insignificant,
            interlaced,
            has_background,
            little_endian,
        ),
        r.input == spec_direct_input(format, base_format, srgb16),
        r.change == (format ^ base_format) & !DIRECT_HANDLED,
        r.local_background <= 2,
        r.mode == ALPHA_PNG || r.mode == ALPHA_STANDARD || r.mode == ALPHA_OPTIMIZED,
        r.local_compose ==> base_format & FORMAT_ALPHA != 0 && r.local_background == 0
            && !r.output_linear,
        !(r.expand_16 && r.scale_16),
        !(r.add_alpha && (r.strip_alpha || r.set_background || r.local_compose)),
{
    let input = direct_input(format, base_format, srgb16);
    let c = format ^ base_format;
    let linear = format & FORMAT_LINEAR != 0;
    let file_alpha = base_format & FORMAT_ALPHA != 0;
    let mode0 = if linear && file_alpha {
        ALPHA_STANDARD
    } else {
        ALPHA_PNG
    };
    let mode1 = if c & FORMAT_ASSOCIATED_ALPHA != 0 {
        ALPHA_OPTIMIZED
    } else {
        mode0
    };
    let lb1: u8 = if !input.local_background || gamma_insignificant {
        0
    } else if mode1 == ALPHA_STANDARD {
        2
    } else {
        1
    };
    let mode2 = if input.local_background && !gamma_insignificant && mode1 == ALPHA_STANDARD {
        ALPHA_PNG
    } else {
        mode1
    };
    let linear_change = c & FORMAT_LINEAR != 0;
    let alpha_strip = c & FORMAT_ALPHA != 0 && file_alpha;
    let add_alpha = c & FORMAT_ALPHA != 0 && !file_alpha;
    let add_alpha_first = add_alpha && format & FORMAT_AFIRST != 0;
    let lb2: u8 = if alpha_strip && lb1 != 0 {
        2
    } else {
        lb1
    };
    let strip_alpha = alpha_strip && lb1 == 0 && linear;
    let set_background = alpha_strip && lb1 == 0 && !linear && has_background;
    let local_compose = alpha_strip && lb1 == 0 && !linear && !has_background;
    let bgr_change = c & FORMAT_BGR != 0;
    let format1 = if bgr_change && format & FORMAT_COLOR == 0 {
        format & !FORMAT_BGR
    } else {
        format
    };
    let afirst_change = c & FORMAT_AFIRST != 0 && !add_alpha_first;
    let format2 = if afirst_change && format1 & FORMAT_ALPHA == 0 {
        format1 & !FORMAT_AFIRST
    } else {
        format1
    };
    DirectPlan {
        input,
        output_linear: linear,
        mode: if local_compose {
            ALPHA_OPTIMIZED
        } else {
            mode2
        },
        local_background: lb2,
        expand_16: linear_change && linear,
        scale_16: linear_change && !linear,
        local_scale: linear_change && !linear && interlaced,
        strip_alpha,
        set_background,
        local_compose,
        add_alpha,
        add_alpha_first,
        bgr: bgr_change && format & FORMAT_COLOR != 0,
        swap_alpha: afirst_change && format1 & FORMAT_ALPHA != 0 && lb2 != 2,
        swap: linear && little_endian,
        format: format2,
        change: c & !DIRECT_HANDLED,
    }
}

/// Why `direct_info_check` refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectInfoRefusal {
    /// "png_image_read: alpha channel lost".
    AlphaLost,
    /// "unexpected alpha swap transformation".
    UnexpectedSwap,
    /// "png_read_image: invalid transformations".
    Invalid,
}

/// The format `png_image_read_direct` reads back after
/// `png_read_update_info` (its `info_format`, pngread.c, libpng 1.6.59):
/// from the updated colour type and bit depth, the transformations set
/// (BGR, swap alpha, and an added alpha placed before), and the local
/// compose and local background choices.
pub open spec fn spec_direct_info_format(
    color_type: u8,
    bit_depth: u8,
    transformations: u32,
    filler_after: bool,
    format: u32,
    local_compose: bool,
    local_background: u8,
) -> u32 {
    let color = if color_type & 2 != 0 {
        FORMAT_COLOR
    } else {
        0
    };
    let alpha = if color_type & 4 != 0 && !local_compose && (local_background != 2 || format
        & FORMAT_ALPHA != 0) {
        FORMAT_ALPHA
    } else {
        0
    };
    let associated = if format & FORMAT_ASSOCIATED_ALPHA != 0 {
        FORMAT_ASSOCIATED_ALPHA
    } else {
        0
    };
    let linear = if bit_depth == 16 {
        FORMAT_LINEAR
    } else {
        0
    };
    let bgr = if transformations & flag::BGR != 0 {
        FORMAT_BGR
    } else {
        0
    };
    let afirst = if (local_background == 2 && format & FORMAT_AFIRST != 0) || spec_direct_swap(
        transformations,
        filler_after,
    ) {
        FORMAT_AFIRST
    } else {
        0
    };
    color | alpha | associated | linear | bgr | afirst
}

/// The alpha goes first in the transformed row: swap alpha is set, or an
/// added alpha is placed before.
pub open spec fn spec_direct_swap(transformations: u32, filler_after: bool) -> bool {
    transformations & flag::SWAP_ALPHA != 0 || (transformations & flag::ADD_ALPHA != 0
        && !filler_after)
}

/// `png_image_read_direct`'s check after `png_read_update_info`
/// (pngread.c, libpng 1.6.59), its three errors in upstream's order.
pub open spec fn spec_direct_info_check(
    color_type: u8,
    bit_depth: u8,
    transformations: u32,
    filler_after: bool,
    format: u32,
    local_compose: bool,
    local_background: u8,
) -> Result<(), DirectInfoRefusal> {
    if color_type & 4 == 0 && local_compose {
        Err(DirectInfoRefusal::AlphaLost)
    } else if spec_direct_swap(transformations, filler_after) && local_background == 2 {
        Err(DirectInfoRefusal::UnexpectedSwap)
    } else if spec_direct_info_format(
        color_type,
        bit_depth,
        transformations,
        filler_after,
        format,
        local_compose,
        local_background,
    ) != format {
        Err(DirectInfoRefusal::Invalid)
    } else {
        Ok(())
    }
}

/// Verified (verus/theorems/DI1.md): `spec_direct_info_check`, for every
/// argument. `Ok` means the transformed rows have the layout the
/// application asked for: colour exactly when the updated colour type has
/// it, 16 bit exactly when `format` is linear, an alpha in `format` only
/// when the updated colour type has one, BGR exactly when that transform
/// is set, and no flag outside the six the read handles.
pub fn direct_info_check(
    color_type: u8,
    bit_depth: u8,
    transformations: u32,
    filler_after: bool,
    format: u32,
    local_compose: bool,
    local_background: u8,
) -> (r: Result<(), DirectInfoRefusal>)
    ensures
        r == spec_direct_info_check(
            color_type,
            bit_depth,
            transformations,
            filler_after,
            format,
            local_compose,
            local_background,
        ),
        r is Ok ==> (format & FORMAT_COLOR != 0 <==> color_type & 2 != 0),
        r is Ok ==> (format & FORMAT_LINEAR != 0 <==> bit_depth == 16),
        r is Ok ==> (format & FORMAT_ALPHA != 0 ==> color_type & 4 != 0),
        r is Ok ==> (format & FORMAT_BGR != 0 <==> transformations & flag::BGR != 0),
        r is Ok ==> format & !DIRECT_HANDLED == 0,
{
    let swap = transformations & flag::SWAP_ALPHA != 0 || (transformations & flag::ADD_ALPHA != 0
        && !filler_after);
    if color_type & 4 == 0 && local_compose {
        return Err(DirectInfoRefusal::AlphaLost);
    }
    if swap && local_background == 2 {
        return Err(DirectInfoRefusal::UnexpectedSwap);
    }
    let color: u32 = if color_type & 2 != 0 {
        FORMAT_COLOR
    } else {
        0
    };
    let alpha: u32 = if color_type & 4 != 0 && !local_compose && (local_background != 2 || format
        & FORMAT_ALPHA != 0) {
        FORMAT_ALPHA
    } else {
        0
    };
    let associated: u32 = if format & FORMAT_ASSOCIATED_ALPHA != 0 {
        FORMAT_ASSOCIATED_ALPHA
    } else {
        0
    };
    let linear: u32 = if bit_depth == 16 {
        FORMAT_LINEAR
    } else {
        0
    };
    let bgr: u32 = if transformations & flag::BGR != 0 {
        FORMAT_BGR
    } else {
        0
    };
    let afirst: u32 = if (local_background == 2 && format & FORMAT_AFIRST != 0) || swap {
        FORMAT_AFIRST
    } else {
        0
    };
    let info_format = color | alpha | associated | linear | bgr | afirst;
    if info_format != format {
        return Err(DirectInfoRefusal::Invalid);
    }
    assert((info_format & 2 != 0 <==> color == 2) && (info_format & 4 != 0 <==> linear == 4) && (
    info_format & 1 != 0 ==> alpha == 1) && (info_format & 0x10 != 0 <==> bgr == 0x10) && (
    info_format & !0x77u32 == 0)) by (bit_vector)
        requires
            info_format == color | alpha | associated | linear | bgr | afirst,
            color == 0 || color == 2,
            alpha == 0 || alpha == 1,
            associated == 0 || associated == 0x40,
            linear == 0 || linear == 4,
            bgr == 0 || bgr == 0x10,
            afirst == 0 || afirst == 0x20,
    ;
    Ok(())
}

/// The bytes of one transformed row of `png_image_read_direct`, `width`
/// pixels of `format`'s colour channels, the alpha when the updated colour
/// type has one, each channel `format`'s component size: the row the
/// fence's loops read, whether into the application's row or into the
/// local row of a local compose or a required local background, whose
/// alpha is in the row but not in `format`.
pub open spec fn spec_direct_row_bytes(width: u32, format: u32, color_type: u8) -> int {
    let color: int = if format & FORMAT_COLOR != 0 {
        3
    } else {
        1
    };
    let alpha: int = if color_type & 4 != 0 {
        1
    } else {
        0
    };
    let size: int = if format & FORMAT_LINEAR != 0 {
        2
    } else {
        1
    };
    width as int * (color + alpha) * size
}

/// DL1: what `spec_direct_row_bytes` is in `format`'s terms. Where the
/// row's alpha is `format`'s (no local step, DI1), it is `width` pixels of
/// `format`, the application's row (FR1); where the row has an alpha
/// `format` lacks (a local compose, or a required local background), it is
/// `width` pixels of `format` and one more channel.
pub proof fn lemma_direct_row_format(width: u32, format: u32, color_type: u8)
    requires
        format & FORMAT_COLORMAP == 0,
    ensures
        (color_type & 4 != 0 <==> format & FORMAT_ALPHA != 0) ==> spec_direct_row_bytes(
            width,
            format,
            color_type,
        ) == width as int * spec_pixel_channels(format) * spec_pixel_component_size(format),
        color_type & 4 != 0 && format & FORMAT_ALPHA == 0 ==> spec_direct_row_bytes(
            width,
            format,
            color_type,
        ) == width as int * (spec_pixel_channels(format) + 1) * spec_pixel_component_size(
            format,
        ),
{
    let f = format;
    assert((f & 8 == 0) ==> ((f & (2u32 | 1u32)) + 1 == (if f & 2 != 0 {
        3u32
    } else {
        1u32
    }) + (if f & 1 != 0 {
        1u32
    } else {
        0u32
    }))) by (bit_vector);
    assert((f & 8 == 0) ==> (((f & 4) >> 2) + 1 == if f & 4 != 0 {
        2u32
    } else {
        1u32
    })) by (bit_vector);
}

/// Colour types the direct read's transforms keep among: gray, RGB, and
/// each with alpha.
pub open spec fn spec_direct_color(ct: u8) -> bool {
    ct == 0 || ct == 2 || ct == 4 || ct == 6
}

proof fn lemma_direct_colors(ct: u8)
    requires
        spec_direct_color(ct),
    ensures
        spec_direct_color(ct | 2),
        spec_direct_color(ct & !2u8),
        spec_direct_color(ct & !4u8),
        spec_direct_color(ct | 4),
        (ct & !4u8) & 2 == ct & 2,
        (ct & !4u8) & 4 == 0,
        (ct | 4) & 2 == ct & 2,
        (ct | 4) & 4 != 0,
        (ct == 2 || ct == 0) <==> ct & 4 == 0,
{
    assert(spec_direct_color(ct | 2) && spec_direct_color(ct & !2u8) && spec_direct_color(
        ct & !4u8,
    ) && spec_direct_color(ct | 4) && (ct & !4u8) & 2 == ct & 2 && (ct & !4u8) & 4 == 0 && (ct
        | 4) & 2 == ct & 2 && (ct | 4) & 4 != 0 && ((ct == 2 || ct == 0) <==> ct & 4 == 0))
        by (bit_vector)
        requires
            ct == 0 || ct == 2 || ct == 4 || ct == 6,
    ;
}

/// DL1, the producer: the row `png_read_update_info` describes (RT5's
/// `spec_transform_info`, which the fence stores in the info) for an IHDR
/// read with the transforms `png_image_read_direct` sets (expand; no
/// quantize; a filler only with an added alpha; no user transform depth or
/// channels), and
/// accepted by DI1's check, is `spec_direct_row_bytes` of the image's width,
/// `format` and the updated colour type, wherever that fits a `usize`.
pub proof fn lemma_direct_rowbytes(
    flags: u32,
    num_trans: u16,
    have_cube: bool,
    s: crate::rtran::Shape,
    filler_after: bool,
    format: u32,
    local_compose: bool,
    local_background: u8,
)
    requires
        flags & flag::EXPAND != 0,
        flags & flag::QUANTIZE == 0,
        flags & flag::FILLER != 0 ==> flags & flag::ADD_ALPHA != 0,
        s.color_type == 0 || s.color_type == 2 || s.color_type == 3 || s.color_type == 4
            || s.color_type == 6,
        s.bit_depth == 1 || s.bit_depth == 2 || s.bit_depth == 4 || s.bit_depth == 8
            || s.bit_depth == 16,
        spec_direct_info_check(
            crate::rtran::spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s).color_type,
            crate::rtran::spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s).bit_depth,
            flags,
            filler_after,
            format,
            local_compose,
            local_background,
        ) is Ok,
    ensures
        ({
            let t = crate::rtran::spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s);
            spec_direct_row_bytes(s.width, format, t.color_type) <= usize::MAX ==> t.rowbytes
                == spec_direct_row_bytes(s.width, format, t.color_type)
        }),
{
    let t = crate::rtran::spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s);
    let (ct1, bd1, nt1) = crate::rtran::spec_expanded(flags, num_trans, s);
    // The expanded colour type is gray, RGB or either with alpha, 8 or 16
    // bits.
    if s.color_type != crate::rtran::PALETTE {
        assert(s.color_type == 0 || s.color_type == 2 || s.color_type == 4 || s.color_type == 6);
        lemma_direct_colors(s.color_type);
    }
    assert(spec_direct_color(ct1));
    assert(bd1 == 8 || bd1 == 16);
    let bd2 = if bd1 == 16 && flags & (flag::SCALE_16 | flag::STRIP_16) != 0 {
        8u8
    } else {
        bd1
    };
    let a = if flags & flag::GRAY_TO_RGB != 0 {
        ct1 | 2
    } else {
        ct1
    };
    lemma_direct_colors(ct1);
    assert(spec_direct_color(a));
    lemma_direct_colors(a);
    let ct2 = crate::rtran::spec_recoloured(flags, have_cube, ct1, bd2);
    assert(spec_direct_color(ct2));
    lemma_direct_colors(ct2);
    let ct3 = if flags & flag::STRIP_ALPHA != 0 {
        ct2 & !4u8
    } else {
        ct2
    };
    assert(spec_direct_color(ct3));
    lemma_direct_colors(ct3);
    assert(ct3 & 2 == ct2 & 2);
    assert(t.bit_depth == 8 || t.bit_depth == 16);
    // The channels are the updated colour type's.
    let color: int = if t.color_type & 2 != 0 {
        3
    } else {
        1
    };
    let alpha: int = if t.color_type & 4 != 0 {
        1
    } else {
        0
    };
    assert(t.channels as int == color + alpha);
    // DI1's `Ok`: `format` has COLOR exactly with colour, LINEAR exactly
    // at 16 bits.
    let f = format;
    let info = spec_direct_info_format(
        t.color_type,
        t.bit_depth,
        flags,
        filler_after,
        format,
        local_compose,
        local_background,
    );
    assert(info == f);
    let tc = t.color_type;
    let tb = t.bit_depth;
    let c2: u32 = if tc & 2 != 0 {
        FORMAT_COLOR
    } else {
        0
    };
    let al: u32 = if tc & 4 != 0 && !local_compose && (local_background != 2 || format
        & FORMAT_ALPHA != 0) {
        FORMAT_ALPHA
    } else {
        0
    };
    let asc: u32 = if format & FORMAT_ASSOCIATED_ALPHA != 0 {
        FORMAT_ASSOCIATED_ALPHA
    } else {
        0
    };
    let lin: u32 = if tb == 16 {
        FORMAT_LINEAR
    } else {
        0
    };
    let bgr: u32 = if flags & flag::BGR != 0 {
        FORMAT_BGR
    } else {
        0
    };
    let af: u32 = if (local_background == 2 && format & FORMAT_AFIRST != 0) || spec_direct_swap(
        flags,
        filler_after,
    ) {
        FORMAT_AFIRST
    } else {
        0
    };
    assert(info == c2 | al | asc | lin | bgr | af);
    assert((f & 2 != 0 <==> c2 == 2) && (f & 4 != 0 <==> lin == 4)) by (bit_vector)
        requires
            f == c2 | al | asc | lin | bgr | af,
            c2 == 0 || c2 == 2,
            al == 0 || al == 1,
            asc == 0 || asc == 0x40,
            lin == 0 || lin == 4,
            bgr == 0 || bgr == 0x10,
            af == 0 || af == 0x20,
    ;
    let size: int = if format & FORMAT_LINEAR != 0 {
        2
    } else {
        1
    };
    assert(t.bit_depth as int == 8 * size);
    assert(t.pixel_depth as int == (color + alpha) * 8 * size);
    assert(crate::interlace::spec_rowbytes(t.pixel_depth as int, s.width as int) == s.width as int
        * ((color + alpha) * size)) by (nonlinear_arith)
        requires
            t.pixel_depth as int == (color + alpha) * 8 * size,
            1 <= color + alpha <= 4,
            size == 1 || size == 2,
    ;
    assert(s.width as int * ((color + alpha) * size) == s.width as int * (color + alpha) * size)
        by (nonlinear_arith);
}

/// The premises of `lemma_direct_row_format`'s two claims, from
/// DI1: once `direct_info_check` is `Ok`, `format` is not colour-mapped; with
/// no local step the row's alpha is `format`'s; a local compose has an
/// alpha in the row that `format` lacks.
pub proof fn lemma_direct_row_alpha(
    color_type: u8,
    bit_depth: u8,
    transformations: u32,
    filler_after: bool,
    format: u32,
    local_compose: bool,
    local_background: u8,
)
    requires
        spec_direct_info_check(
            color_type,
            bit_depth,
            transformations,
            filler_after,
            format,
            local_compose,
            local_background,
        ) is Ok,
    ensures
        format & FORMAT_COLORMAP == 0,
        !local_compose && local_background != 2 ==> (color_type & 4 != 0 <==> format
            & FORMAT_ALPHA != 0),
        local_compose ==> color_type & 4 != 0 && format & FORMAT_ALPHA == 0,
{
    let color: u32 = if color_type & 2 != 0 {
        FORMAT_COLOR
    } else {
        0
    };
    let alpha: u32 = if color_type & 4 != 0 && !local_compose && (local_background != 2 || format
        & FORMAT_ALPHA != 0) {
        FORMAT_ALPHA
    } else {
        0
    };
    let associated: u32 = if format & FORMAT_ASSOCIATED_ALPHA != 0 {
        FORMAT_ASSOCIATED_ALPHA
    } else {
        0
    };
    let linear: u32 = if bit_depth == 16 {
        FORMAT_LINEAR
    } else {
        0
    };
    let bgr: u32 = if transformations & flag::BGR != 0 {
        FORMAT_BGR
    } else {
        0
    };
    let afirst: u32 = if (local_background == 2 && format & FORMAT_AFIRST != 0) || spec_direct_swap(
        transformations,
        filler_after,
    ) {
        FORMAT_AFIRST
    } else {
        0
    };
    let f = color | alpha | associated | linear | bgr | afirst;
    assert(f == format);
    assert((f & 8 == 0) && (f & 1 != 0 <==> alpha == 1)) by (bit_vector)
        requires
            f == color | alpha | associated | linear | bgr | afirst,
            color == 0 || color == 2,
            alpha == 0 || alpha == 1,
            associated == 0 || associated == 0x40,
            linear == 0 || linear == 4,
            bgr == 0 || bgr == 0x10,
            afirst == 0 || afirst == 0x20,
    ;
}

/// The colour-map data encodings (`P_*`, pngread.c): not yet known.
pub const P_NOTSET: i32 = 0;
/// sRGB, 8 bit.
pub const P_SRGB: i32 = 1;
/// Linear, 16 bit.
pub const P_LINEAR: i32 = 2;
/// The file's gamma, 8 bit.
pub const P_FILE: i32 = 3;
/// Linear, 8 bit.
pub const P_LINEAR8: i32 = 4;

/// `decode_gamma`'s value for a known encoding (pngread.c), once the
/// caller has resolved `P_FILE` and `P_NOTSET` to the file's encoding:
/// `P_FILE` through `correct_16bit(value * 257, gamma_to_linear)`, `P_SRGB`
/// as `srgb::TABLE[value & 0xff]`, `P_LINEAR` as it is and `P_LINEAR8` as
/// `value * 257`; None for any other encoding (upstream's "unexpected
/// encoding (internal error)").
///
/// Verified (verus/theorems/DG1.md): each encoding's value exactly, given
/// an 8 bit value for `P_FILE` and `P_LINEAR8` and a 16 bit one for
/// `P_LINEAR`, with no overflow, and at most 65535 for every known
/// encoding (what `compose` requires of its inputs, CC1).
pub fn decode(value: u32, encoding: i32, gamma_to_linear: i32) -> (r: Option<u32>)
    requires
        encoding == P_FILE || encoding == P_LINEAR8 ==> value <= 255,
        encoding == P_LINEAR ==> value <= 65535,
    ensures
        r is Some <==> (encoding == P_FILE || encoding == P_SRGB || encoding == P_LINEAR
            || encoding == P_LINEAR8),
        r matches Some(v) ==> v <= 65535,
        encoding == P_SRGB ==> r == Some(srgb::TABLE[(value % 256) as int] as u32),
        encoding == P_LINEAR ==> r == Some(value),
        encoding == P_LINEAR8 ==> r == Some((value * 257) as u32),
{
    if encoding == P_FILE {
        Some(gamma::correct_16bit(value * 257, gamma_to_linear) as u32)
    } else if encoding == P_SRGB {
        let i = value & 0xff;
        assert(i == value % 256) by (bit_vector)
            requires
                i == value & 0xff,
        ;
        Some(srgb::TABLE[i as usize] as u32)
    } else if encoding == P_LINEAR {
        Some(value)
    } else if encoding == P_LINEAR8 {
        Some(value * 257)
    } else {
        None
    }
}

/// The colour `png_set_background_fixed` gets for a background of
/// `gray_or_red`, `green` and `blue`: each truncated to 16 bits, the gray
/// taken from `green` (upstream's `c.gray = c.green`).
///
/// Verified (verus/theorems/SV1.md): exactly that.
pub fn colour(gray_or_red: u32, green: u32, blue: u32) -> (c: Color16)
    ensures
        c.index == 0,
        c.red == gray_or_red % 65536,
        c.green == green % 65536,
        c.blue == blue % 65536,
        c.gray == green % 65536,
{
    let (r, g, b) = (low16(gray_or_red), low16(green), low16(blue));
    Color16 { pad: 0, index: 0, red: r, green: g, blue: b, gray: g }
}

/// The colour of a gray background: every channel `gray` truncated to 16
/// bits.
///
/// Verified (verus/theorems/SV1.md): exactly that.
pub fn gray_colour(gray: u32) -> (c: Color16)
    ensures
        c.index == 0,
        c.red == gray % 65536,
        c.green == gray % 65536,
        c.blue == gray % 65536,
        c.gray == gray % 65536,
{
    let g = low16(gray);
    Color16 { pad: 0, index: 0, red: g, green: g, blue: g, gray: g }
}

/// The low 16 bits of `v`.
fn low16(v: u32) -> (r: u16)
    ensures
        r == v % 65536,
{
    let m = v & 0xffff;
    assert(m == v % 65536) by (bit_vector)
        requires
            m == v & 0xffff,
    ;
    m as u16
}

/// `PNG_IMAGE_PIXEL_CHANNELS(format)`.
///
/// Verified (verus/theorems/SV1.md): 1 for a colour-mapped format, else
/// `(format & (COLOR | ALPHA)) + 1`.
pub fn pixel_channels(format: u32) -> (r: u32)
    ensures
        r == if format & FORMAT_COLORMAP != 0 {
            1
        } else {
            (format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1
        },
        1 <= r <= 4,
{
    if format & FORMAT_COLORMAP != 0 {
        1
    } else {
        let m = format & (FORMAT_COLOR | FORMAT_ALPHA);
        assert(m <= 3) by (bit_vector)
            requires
                m == format & (2u32 | 1u32),
        ;
        m + 1
    }
}

/// `PNG_IMAGE_PIXEL_COMPONENT_SIZE(format)`.
///
/// Verified (verus/theorems/SV1.md): 1 for a colour-mapped format, else
/// `((format & LINEAR) >> 2) + 1`, which is 1 or 2.
pub fn pixel_component_size(format: u32) -> (r: u32)
    ensures
        r == if format & FORMAT_COLORMAP != 0 {
            1
        } else {
            ((format & FORMAT_LINEAR) >> 2) + 1
        },
        1 <= r <= 2,
{
    if format & FORMAT_COLORMAP != 0 {
        1
    } else {
        let m = (format & FORMAT_LINEAR) >> 2;
        assert(m <= 1) by (bit_vector)
            requires
                m == (format & 4u32) >> 2u32,
        ;
        m + 1
    }
}

/// Why `write_geometry` refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WriteRefusal {
    /// "image row stride too large".
    RowStrideTooLarge,
    /// "supplied row stride too small".
    RowStrideTooSmall,
    /// "memory image too large".
    ImageTooLarge,
}

/// The simplified write's row geometry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WriteGeometry {
    /// `png_row_stride`: `width * channels`, in components.
    pub png_row_stride: u32,
    /// The row stride, the application's or by default `png_row_stride`.
    pub row_stride: i32,
}

/// The magnitude of an `i32`.
pub open spec fn spec_abs(v: i32) -> int {
    if v < 0 {
        -(v as int)
    } else {
        v as int
    }
}

/// The channels of `format`, as `PNG_IMAGE_PIXEL_CHANNELS`.
pub open spec fn spec_pixel_channels(format: u32) -> int {
    if format & FORMAT_COLORMAP != 0 {
        1
    } else {
        (format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1
    }
}

/// `png_image_write_main`'s size checks (pngwrite.c, libpng 1.6.59), in
/// its order. A row of 0 components is refused as too large.
pub open spec fn spec_write_geometry(format: u32, width: u32, height: u32, row_stride: i32) -> Result<WriteGeometry, WriteRefusal> {
    let channels = spec_pixel_channels(format);
    if width > (0x7fff_ffff as int) / channels {
        Err(WriteRefusal::RowStrideTooLarge)
    } else {
        let png_row_stride = width * channels;
        let stride: i32 = if row_stride == 0 {
            png_row_stride as i32
        } else {
            row_stride
        };
        if spec_abs(stride) < png_row_stride {
            Err(WriteRefusal::RowStrideTooSmall)
        } else if png_row_stride == 0 || height > (0xffff_ffff as int) / png_row_stride {
            Err(WriteRefusal::ImageTooLarge)
        } else {
            Ok(WriteGeometry { png_row_stride: png_row_stride as u32, row_stride: stride })
        }
    }
}

/// Verified (verus/theorems/WM1.md): `spec_write_geometry`, for every
/// argument. On success `width * channels` is at most 0x7fffffff, not 0,
/// and times `height` fits in 32 bits, and the row stride's magnitude is
/// at least `width * channels`; nothing overflows.
pub fn write_geometry(format: u32, width: u32, height: u32, row_stride: i32) -> (r: Result<WriteGeometry, WriteRefusal>)
    ensures
        r == spec_write_geometry(format, width, height, row_stride),
        r matches Ok(g) ==> {
            &&& g.png_row_stride == width * spec_pixel_channels(format)
            &&& 0 < g.png_row_stride <= 0x7fff_ffff
            &&& height * g.png_row_stride <= 0xffff_ffff
            &&& spec_abs(g.row_stride) >= g.png_row_stride
            &&& (row_stride != 0 ==> g.row_stride == row_stride)
        },
{
    let channels = pixel_channels(format);
    if width > 0x7fff_ffffu32 / channels {
        return Err(WriteRefusal::RowStrideTooLarge);
    }
    proof {
        lemma_mul_le_from_div(width as int, 0x7fff_ffff, channels as int);
    }
    let png_row_stride = width * channels;
    #[allow(clippy::cast_possible_wrap)]  // png_row_stride <= 0x7fffffff
    let stride: i32 = if row_stride == 0 {
        png_row_stride as i32
    } else {
        row_stride
    };
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 2^31
    let check: u32 = if stride < 0 {
        (0i64 - stride as i64) as u32
    } else {
        stride as u32
    };
    if check < png_row_stride {
        return Err(WriteRefusal::RowStrideTooSmall);
    }
    if png_row_stride == 0 || height > 0xffff_ffff / png_row_stride {
        return Err(WriteRefusal::ImageTooLarge);
    }
    proof {
        assert(check as int == spec_abs(stride));
        lemma_mul_le_from_div(height as int, 0xffff_ffff, png_row_stride as int);
    }
    Ok(WriteGeometry { png_row_stride, row_stride: stride })
}

/// `a <= x / d` with `d > 0` gives `a * d <= x`, each nonlinear step named
/// so the proof does not rest on Z3's nonlinear heuristics.
proof fn lemma_mul_le_from_div(a: int, x: int, d: int)
    requires
        0 <= a,
        0 <= x,
        0 < d,
        a <= x / d,
    ensures
        a * d <= x,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, d);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(x, d);
    vstd::arithmetic::mul::lemma_mul_inequality(a, x / d, d);
    vstd::arithmetic::mul::lemma_mul_is_commutative(d, x / d);
}

/// `png_image_write_main`'s row step in bytes (pngwrite.c, libpng 1.6.59):
/// the row stride, doubled for a 16 bit linear image.
pub open spec fn spec_row_step(row_stride: i32, linear: bool) -> int {
    if linear {
        2 * row_stride
    } else {
        row_stride as int
    }
}

/// The magnitude of an `int`.
pub open spec fn spec_abs_int(v: int) -> int {
    if v < 0 {
        -v
    } else {
        v
    }
}

/// Where each input row of the simplified writer starts, as a byte offset
/// from the application's buffer: `y * step` for row `y`, or for a negative
/// step (the rows stored bottom up) `(height - 1 - y) * -step`, upstream's
/// `buffer + (height - 1) * -step` plus `y * step`. Only `row_offsets`
/// makes one, so the last row's offset fits a `usize` (the type's
/// invariant) and `at` needs no premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RowOffsets {
    step: usize,
    negative: bool,
    height: usize,
}

impl RowOffsets {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.height == 0 || (self.height - 1) * self.step <= usize::MAX
    }

    /// The step's magnitude, in bytes.
    pub closed spec fn spec_step(&self) -> usize {
        self.step
    }

    /// Whether the step is negative.
    pub closed spec fn spec_negative(&self) -> bool {
        self.negative
    }

    /// The rows.
    pub closed spec fn spec_height(&self) -> usize {
        self.height
    }

    /// No rows: what a write control holds before `row_offsets`.
    pub const fn none() -> (r: RowOffsets)
        ensures
            r.spec_height() == 0,
    {
        RowOffsets { step: 0, negative: false, height: 0 }
    }

    /// Row `y`'s offset in bytes from the application's buffer: `y * step`,
    /// or `(height - 1 - y) * step` for a negative step, when `y` is below
    /// the height; otherwise `None`.
    ///
    /// Verified (verus/theorems/RW1.md): exactly that, with no wrapping,
    /// and the offset is at most the last row's, `(height - 1) * step`, for
    /// every argument.
    #[inline]
    pub fn at(&self, y: usize) -> (r: Option<usize>)
        ensures
            r == if y < self.spec_height() {
                Some(
                    if self.spec_negative() {
                        ((self.spec_height() - 1 - y) * self.spec_step()) as usize
                    } else {
                        (y * self.spec_step()) as usize
                    },
                )
            } else {
                None::<usize>
            },
            r matches Some(o) ==> o <= (self.spec_height() - 1) * self.spec_step(),
    {
        proof {
            use_type_invariant(self);
        }
        if y >= self.height {
            return None;
        }
        let rows = if self.negative {
            self.height - 1 - y
        } else {
            y
        };
        proof {
            assert(rows * self.step <= (self.height - 1) * self.step) by (nonlinear_arith)
                requires
                    rows <= self.height - 1,
            ;
        }
        Some(rows * self.step)
    }
}

/// `png_image_write_main`'s row step and first row (pngwrite.c, libpng
/// 1.6.59) as byte offsets: the step is `row_stride`, doubled when `linear`;
/// `None` ("image row stride too large") when that step does not fit an
/// `isize` (`isize::MAX` is `usize::MAX / 2`), or when the last row's offset
/// `(height - 1) * |step|` does not fit a `usize` (it always does with a 64
/// bit `usize`; docs/abi/ABI-019.md).
///
/// Verified (verus/theorems/RW1.md): exactly that, for every argument; the
/// offsets' step is `|step|`, negative exactly when the step is, over
/// `height` rows.
pub fn row_offsets(row_stride: i32, linear: bool, height: u32) -> (r: Option<RowOffsets>)
    ensures
        r is Some <==> {
            &&& -(usize::MAX / 2) - 1 <= spec_row_step(row_stride, linear) <= usize::MAX / 2
            &&& (height == 0 || (height - 1) * spec_abs_int(spec_row_step(row_stride, linear))
                <= usize::MAX)
        },
        r matches Some(o) ==> {
            &&& o.spec_step() == spec_abs_int(spec_row_step(row_stride, linear))
            &&& o.spec_negative() == (row_stride < 0)
            &&& o.spec_height() == height
        },
{
    let negative = row_stride < 0;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 2^31
    let magnitude: u32 = if negative {
        (0i64 - row_stride as i64) as u32
    } else {
        row_stride as u32
    };
    let mut step = magnitude as usize;
    if linear {
        step = step.checked_mul(2)?;
    }
    // The step in `isize`: `isize::MAX` is `usize::MAX / 2`, and
    // `isize::MIN`'s magnitude one more.
    let limit: usize = if negative {
        usize::MAX / 2 + 1
    } else {
        usize::MAX / 2
    };
    if step > limit {
        return None;
    }
    let rows = height as usize;
    if rows > 0 && (rows - 1).checked_mul(step).is_none() {
        return None;
    }
    Some(RowOffsets { step, negative, height: rows })
}

/// Why `read_geometry` refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadRefusal {
    /// "png_image_finish_read: row_stride too large".
    RowStrideTooLarge,
    /// "png_image_finish_read: invalid argument".
    InvalidArgument,
    /// "png_image_finish_read: image too large".
    ImageTooLarge,
    /// "png_image_finish_read[color-map]: no color-map".
    NoColormap,
}

/// The size of one component of `format`, as `PNG_IMAGE_PIXEL_COMPONENT_SIZE`.
pub open spec fn spec_pixel_component_size(format: u32) -> int {
    if format & FORMAT_COLORMAP != 0 {
        1
    } else {
        ((format & FORMAT_LINEAR) >> 2) + 1
    }
}

/// `png_image_finish_read`'s argument checks after the version check
/// (pngread.c, libpng 1.6.59), in its order, giving the row stride (the
/// application's, or by default `width * channels`). `has_args` is that the
/// image has its control block and the buffer is not NULL, `has_colormap`
/// that the colour-map is not NULL. A row stride of 0 (a width of 0 with
/// the default stride) is refused as too large.
pub open spec fn spec_read_geometry(
    format: u32,
    width: u32,
    height: u32,
    row_stride: i32,
    has_args: bool,
    entries: u32,
    has_colormap: bool,
) -> Result<i32, ReadRefusal> {
    let channels = spec_pixel_channels(format);
    if width > (0x7fff_ffff as int) / channels {
        Err(ReadRefusal::RowStrideTooLarge)
    } else {
        let png_row_stride = width * channels;
        let stride: i32 = if row_stride == 0 {
            png_row_stride as i32
        } else {
            row_stride
        };
        let check = spec_abs(stride);
        if !(has_args && check >= png_row_stride) {
            Err(ReadRefusal::InvalidArgument)
        } else if check == 0 || height > (0xffff_ffff as int) / spec_pixel_component_size(format)
            / check {
            Err(ReadRefusal::ImageTooLarge)
        } else if format & FORMAT_COLORMAP != 0 && !(entries > 0 && has_colormap) {
            Err(ReadRefusal::NoColormap)
        } else {
            Ok(stride)
        }
    }
}

/// Verified (verus/theorems/FR1.md): `spec_read_geometry`, for every
/// argument. On success the row stride is not 0, its magnitude covers
/// `width * channels`, which is at most 0x7fffffff, and `height` times the
/// component size times that magnitude fits in 32 bits; nothing overflows.
pub fn read_geometry(
    format: u32,
    width: u32,
    height: u32,
    row_stride: i32,
    has_args: bool,
    entries: u32,
    has_colormap: bool,
) -> (r: Result<i32, ReadRefusal>)
    ensures
        r == spec_read_geometry(format, width, height, row_stride, has_args, entries, has_colormap),
        r matches Ok(s) ==> {
            &&& s != 0
            &&& width * spec_pixel_channels(format) <= 0x7fff_ffff
            &&& spec_abs(s) >= width * spec_pixel_channels(format)
            &&& height * spec_pixel_component_size(format) * spec_abs(s) <= 0xffff_ffff
            &&& (row_stride != 0 ==> s == row_stride)
        },
{
    let channels = pixel_channels(format);
    if width > 0x7fff_ffffu32 / channels {
        return Err(ReadRefusal::RowStrideTooLarge);
    }
    proof {
        lemma_mul_le_from_div(width as int, 0x7fff_ffff, channels as int);
    }
    let png_row_stride = width * channels;
    #[allow(clippy::cast_possible_wrap)]  // png_row_stride <= 0x7fffffff
    let stride: i32 = if row_stride == 0 {
        png_row_stride as i32
    } else {
        row_stride
    };
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 2^31
    let check: u32 = if stride < 0 {
        (0i64 - stride as i64) as u32
    } else {
        stride as u32
    };
    assert(check as int == spec_abs(stride));
    if !(has_args && check >= png_row_stride) {
        return Err(ReadRefusal::InvalidArgument);
    }
    let size = pixel_component_size(format);
    if check == 0 || height > 0xffff_ffff / size / check {
        return Err(ReadRefusal::ImageTooLarge);
    }
    if format & FORMAT_COLORMAP != 0 && !(entries > 0 && has_colormap) {
        return Err(ReadRefusal::NoColormap);
    }
    proof {
        let q: int = 0xffff_ffffint / (size as int);
        assert(0 <= q) by {
            vstd::arithmetic::div_mod::lemma_div_pos_is_pos(0xffff_ffffint, size as int);
        }
        lemma_mul_le_from_div(height as int, q, check as int);
        lemma_mul_le_from_div((height as int) * (check as int), 0xffff_ffff, size as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(height as int, check as int, size as int);
        vstd::arithmetic::mul::lemma_mul_is_associative(height as int, size as int, check as int);
        vstd::arithmetic::mul::lemma_mul_is_commutative(check as int, size as int);
        vstd::arithmetic::mul::lemma_mul_nonnegative(height as int, check as int);
    }
    Ok(stride)
}

/// `png_image_write_main`'s header and transforms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WriteHeader {
    /// The format is colour-mapped.
    pub colormap: bool,
    /// A direct linear format.
    pub linear: bool,
    /// A direct format with alpha.
    pub alpha: bool,
    /// The image is written in 16 bits.
    pub write_16bit: bool,
    /// The IHDR bit depth.
    pub bit_depth: i32,
    /// The IHDR colour type.
    pub color_type: i32,
    /// `png_set_swap`.
    pub swap: bool,
    /// `png_set_bgr`.
    pub bgr: bool,
    /// `png_set_swap_alpha`.
    pub swap_alpha: bool,
    /// "png_write_image: unsupported transformation".
    pub unsupported: bool,
    /// How `png_image_write_main` hands over the rows.
    pub walk: RowWalk,
}

/// How `png_image_write_main` writes the application's rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RowWalk {
    /// Each row as it is, through `png_write_row`.
    Rows,
    /// `png_write_image_16bit`: the 16 bit linear rows with alpha,
    /// unpremultiplied.
    Walk16,
    /// `png_write_image_8bit`: the 16 bit linear rows converted to 8 bit
    /// sRGB.
    Walk8,
}

/// `png_image_write_main`'s header and transforms (pngwrite.c, libpng
/// 1.6.59), for a colour-mapped format with `entries` entries.
pub open spec fn spec_write_header(format: u32, entries: u32, convert_to_8bit: bool, little_endian: bool) -> WriteHeader {
    let colormap = format & FORMAT_COLORMAP != 0;
    let linear = !colormap && format & FORMAT_LINEAR != 0;
    let write_16bit = linear && !convert_to_8bit;
    let color_bit: i32 = if format & FORMAT_COLOR != 0 {
        2
    } else {
        0
    };
    let alpha_bit: i32 = if format & FORMAT_ALPHA != 0 {
        4
    } else {
        0
    };
    let format1 = if format & FORMAT_BGR != 0 {
        format & !FORMAT_BGR
    } else {
        format
    };
    let format2 = if format1 & FORMAT_AFIRST != 0 {
        format1 & !FORMAT_AFIRST
    } else {
        format1
    };
    WriteHeader {
        colormap,
        linear,
        alpha: !colormap && format & FORMAT_ALPHA != 0,
        write_16bit,
        bit_depth: if colormap {
            if entries > 16 {
                8
            } else if entries > 4 {
                4
            } else if entries > 2 {
                2
            } else {
                1
            }
        } else if write_16bit {
            16
        } else {
            8
        },
        color_type: if colormap {
            3
        } else {
            (color_bit + alpha_bit) as i32
        },
        swap: write_16bit && little_endian,
        bgr: format & FORMAT_BGR != 0 && !colormap && format & FORMAT_COLOR != 0,
        swap_alpha: format1 & FORMAT_AFIRST != 0 && !colormap && format1 & FORMAT_ALPHA != 0,
        unsupported: format2 & !(FORMAT_COLOR | FORMAT_LINEAR | FORMAT_ALPHA | FORMAT_COLORMAP)
            != 0,
        walk: if linear && (format & FORMAT_ALPHA != 0 || convert_to_8bit) {
            if write_16bit {
                RowWalk::Walk16
            } else {
                RowWalk::Walk8
            }
        } else {
            RowWalk::Rows
        },
    }
}

/// Verified (verus/theorems/WM1.md): `spec_write_header`, for every
/// argument. The unsupported-transformation test fires exactly for format
/// bits outside COLOR, LINEAR, ALPHA, COLORMAP, BGR and AFIRST; the bit
/// depth and colour type are a valid IHDR pair.
pub fn write_header(format: u32, entries: u32, convert_to_8bit: bool, little_endian: bool) -> (r: WriteHeader)
    ensures
        r == spec_write_header(format, entries, convert_to_8bit, little_endian),
        r.unsupported == (format & !0x3fu32 != 0),
        r.colormap ==> r.color_type == 3 && (r.bit_depth == 1 || r.bit_depth == 2 || r.bit_depth
            == 4 || r.bit_depth == 8),
        !r.colormap ==> (r.color_type == 0 || r.color_type == 2 || r.color_type == 4
            || r.color_type == 6) && (r.bit_depth == 8 || r.bit_depth == 16),
        // The 16 and 8 bit walks read 16 bit samples: each is chosen only
        // for a direct linear format (16 bit components), CVE-2025-64506.
        r.walk != RowWalk::Rows <==> (format & FORMAT_COLORMAP == 0 && format & FORMAT_LINEAR
            != 0 && (format & FORMAT_ALPHA != 0 || convert_to_8bit)),
        r.walk == RowWalk::Walk16 ==> r.write_16bit && r.alpha && r.bit_depth == 16,
        r.walk == RowWalk::Walk8 ==> convert_to_8bit && !r.write_16bit && r.bit_depth == 8,
{
    let colormap = format & FORMAT_COLORMAP != 0;
    let linear = !colormap && format & FORMAT_LINEAR != 0;
    let write_16bit = linear && !convert_to_8bit;
    let color_bit: i32 = if format & FORMAT_COLOR != 0 {
        2
    } else {
        0
    };
    let alpha_bit: i32 = if format & FORMAT_ALPHA != 0 {
        4
    } else {
        0
    };
    let format1 = if format & FORMAT_BGR != 0 {
        format & !FORMAT_BGR
    } else {
        format
    };
    let format2 = if format1 & FORMAT_AFIRST != 0 {
        format1 & !FORMAT_AFIRST
    } else {
        format1
    };
    proof {
        assert(FORMAT_COLOR | FORMAT_LINEAR | FORMAT_ALPHA | FORMAT_COLORMAP == 0x0fu32)
            by (compute_only);
        assert(format2 & !0x0fu32 != 0 <==> format & !0x3fu32 != 0) by (bit_vector)
            requires
                format1 == if format & 0x10u32 != 0 {
                    format & !0x10u32
                } else {
                    format
                },
                format2 == if format1 & 0x20u32 != 0 {
                    format1 & !0x20u32
                } else {
                    format1
                },
        ;
    }
    WriteHeader {
        colormap,
        linear,
        alpha: !colormap && format & FORMAT_ALPHA != 0,
        write_16bit,
        bit_depth: if colormap {
            if entries > 16 {
                8
            } else if entries > 4 {
                4
            } else if entries > 2 {
                2
            } else {
                1
            }
        } else if write_16bit {
            16
        } else {
            8
        },
        color_type: if colormap {
            3
        } else {
            color_bit + alpha_bit
        },
        swap: write_16bit && little_endian,
        bgr: format & FORMAT_BGR != 0 && !colormap && format & FORMAT_COLOR != 0,
        swap_alpha: format1 & FORMAT_AFIRST != 0 && !colormap && format1 & FORMAT_ALPHA != 0,
        unsupported: format2 & !(FORMAT_COLOR | FORMAT_LINEAR | FORMAT_ALPHA | FORMAT_COLORMAP)
            != 0,
        walk: if linear && (format & FORMAT_ALPHA != 0 || convert_to_8bit) {
            if write_16bit {
                RowWalk::Walk16
            } else {
                RowWalk::Walk8
            }
        } else {
            RowWalk::Rows
        },
    }
}

/// What `image_memory_write` does with `len` bytes written while
/// `png_image_write_to_memory` has `output` bytes counted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SinkStep {
    /// "png_image_write_to_memory: PNG too big".
    TooBig,
    /// Count the bytes, now this many in all, without copying them.
    Count(usize),
    /// Copy the bytes at `output`, and count them: this many in all,
    /// within the buffer.
    Store(usize),
}

/// `image_memory_write`'s step (pngwrite.c, libpng 1.6.59): `len` more
/// bytes after `output`, into a buffer of `memory_bytes` bytes when
/// `has_memory`.
///
/// Verified (verus/theorems/MS1.md): too big when `output + len` passes
/// `usize::MAX`; else a store exactly when there are bytes, a buffer and
/// `output + len <= memory_bytes`; else a count; the total is
/// `output + len` either way, for every argument.
#[inline]
pub fn sink_step(output: usize, len: usize, memory_bytes: usize, has_memory: bool) -> (r: SinkStep)
    ensures
        r == if output + len > usize::MAX {
            SinkStep::TooBig
        } else if len > 0 && has_memory && output + len <= memory_bytes {
            SinkStep::Store((output + len) as usize)
        } else {
            SinkStep::Count((output + len) as usize)
        },
{
    if len > usize::MAX - output {
        return SinkStep::TooBig;
    }
    let end = output + len;
    if len > 0 && has_memory && end <= memory_bytes {
        SinkStep::Store(end)
    } else {
        SinkStep::Count(end)
    }
}

/// `png_image_write_to_memory`'s short-buffer result: a buffer was given
/// and the `output` bytes the write counted run past its `memory_bytes`.
///
/// Verified (verus/theorems/MS1.md): exactly that.
pub fn sink_overrun(has_memory: bool, output: usize, memory_bytes: usize) -> (r: bool)
    ensures
        r == (has_memory && output > memory_bytes),
{
    has_memory && output > memory_bytes
}

/// The bytes of a simplified write's local row: `width` pixels of
/// `channels` components, one more for the alpha when `alpha`, each two
/// bytes when `wide`.
pub open spec fn spec_local_row_len(width: u32, channels: usize, alpha: bool, wide: bool) -> int {
    width as int * (channels as int + if alpha {
        1int
    } else {
        0int
    }) * if wide {
        2int
    } else {
        1int
    }
}

/// The size of the local row `png_write_image_16bit` (`alpha` and `wide`)
/// and `png_write_image_8bit` (narrow, with the alpha channel when the
/// format has one) build each row in.
///
/// Verified (verus/theorems/MS1.md): `spec_local_row_len` when it is at
/// most `usize::MAX`, else `None`, for every argument.
#[allow(clippy::cast_possible_truncation)]  // n is checked against usize::MAX first
pub fn local_row_len(width: u32, channels: usize, alpha: bool, wide: bool) -> (r: Option<usize>)
    ensures
        r == if spec_local_row_len(width, channels, alpha, wide) <= usize::MAX {
            Some(spec_local_row_len(width, channels, alpha, wide) as usize)
        } else {
            None::<usize>
        },
{
    let per: u128 = channels as u128 + if alpha {
        1u128
    } else {
        0u128
    };
    let size: u128 = if wide {
        2
    } else {
        1
    };
    let w = width as u128;
    proof {
        assert(w * per <= 0xffff_ffffu128 * 0x1_0000_0000_0000_0000u128) by (nonlinear_arith)
            requires
                w <= 0xffff_ffffu128,
                per <= 0x1_0000_0000_0000_0000u128,
        ;
        assert(w * per * size <= 0xffff_ffffu128 * 0x1_0000_0000_0000_0000u128 * 2)
            by (nonlinear_arith)
            requires
                w * per <= 0xffff_ffffu128 * 0x1_0000_0000_0000_0000u128,
                size <= 2,
        ;
    }
    let n = w * per * size;
    if n > usize::MAX as u128 {
        None
    } else {
        Some(n as usize)
    }
}

/// Where pass `pass` starts and steps, in columns and in rows: the Adam7
/// tables for an interlaced image, `(0, 1, 0, 1)` (one pass of every
/// pixel) otherwise.
///
/// Verified (verus/theorems/SV1.md): exactly that, for a pass below 7 when
/// interlaced.
pub fn pass_geometry(interlaced: bool, pass: usize) -> (r: (usize, usize, usize, usize))
    requires
        interlaced ==> pass < 7,
    ensures
        interlaced ==> {
            &&& r.0 == spec_start_col()[pass as int]
            &&& r.1 == spec_col_inc()[pass as int]
            &&& r.2 == spec_start_row()[pass as int]
            &&& r.3 == spec_row_inc()[pass as int]
        },
        !interlaced ==> r == (0usize, 1usize, 0usize, 1usize),
{
    if interlaced {
        let (sc, ci, sr, ri) = (
            PASS_START_COL[pass],
            PASS_COL_INC[pass],
            PASS_START_ROW[pass],
            PASS_ROW_INC[pass],
        );
        assert(sc as int == spec_start_col()[pass as int]);
        assert(ci as int == spec_col_inc()[pass as int]);
        assert(sr as int == spec_start_row()[pass as int]);
        assert(ri as int == spec_row_inc()[pass as int]);
        (sc as usize, ci as usize, sr as usize, ri as usize)
    } else {
        (0, 1, 0, 1)
    }
}

/// The pixels of one pass in a row of the simplified reader's output: the
/// first column, the column step, the pixel count and the row's width.
/// Only `pass_columns` makes one, so the last pixel's column is below the
/// width (the type's invariant) and `at` gives positions inside the row
/// with no premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PassColumns {
    start: usize,
    step: usize,
    count: usize,
    width: usize,
}

impl PassColumns {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.step >= 1
        &&& self.count == 0 || self.start + (self.count - 1) * self.step < self.width
    }

    /// The first column.
    pub closed spec fn spec_start(&self) -> usize {
        self.start
    }

    /// The column step.
    pub closed spec fn spec_step(&self) -> usize {
        self.step
    }

    /// The pixels in the pass's row.
    pub closed spec fn spec_count(&self) -> usize {
        self.count
    }

    /// The row's width, in pixels.
    pub closed spec fn spec_width(&self) -> usize {
        self.width
    }

    /// The pixels in the pass's row.
    pub fn count(&self) -> (r: usize)
        ensures
            r == self.spec_count(),
    {
        self.count
    }

    /// The column step.
    pub fn step(&self) -> (r: usize)
        ensures
            r == self.spec_step(),
    {
        self.step
    }

    /// Where pixel `k` of the pass starts in a row of `w` bytes a pixel:
    /// `(start + k * step) * w`, for `k` below the count, when that fits a
    /// `usize`.
    ///
    /// Verified (verus/theorems/PW1.md): exactly that, and the pixel's `w`
    /// bytes end within the row's `width * w`, for every argument.
    #[inline]
    pub fn at(&self, k: usize, w: usize) -> (r: Option<usize>)
        ensures
            r == if k < self.spec_count() && (self.spec_start() + k * self.spec_step()) * w
                <= usize::MAX {
                Some(((self.spec_start() + k * self.spec_step()) * w) as usize)
            } else {
                None::<usize>
            },
            r matches Some(a) ==> a + w <= self.spec_width() * w,
    {
        proof {
            use_type_invariant(self);
        }
        if k >= self.count {
            return None;
        }
        proof {
            assert(k * self.step <= (self.count - 1) * self.step) by (nonlinear_arith)
                requires
                    k <= self.count - 1,
                    self.step >= 1,
            ;
        }
        let col = self.start + k * self.step;
        match col.checked_mul(w) {
            None => None,
            Some(a) => {
                proof {
                    assert((col + 1) * w <= self.width * w) by (nonlinear_arith)
                        requires
                            col + 1 <= self.width,
                            w >= 0,
                    ;
                    assert((col + 1) * w == col * w + w) by (nonlinear_arith);
                }
                Some(a)
            },
        }
    }
}

impl PassColumns {
    /// A cursor over the pass's pixels in a row of `w` bytes a pixel: it
    /// gives `start * w`, then adds `step * w`, `count` times. `None` when
    /// the row's `width * w` or the stride `step * w` does not fit a
    /// `usize`.
    ///
    /// Verified (verus/theorems/PW2.md): exactly that, and the cursor's
    /// invariant holds: its pixels are PW1's, each ending within the row.
    pub fn cursor(&self, w: usize) -> (r: Option<PassCursor>)
        ensures
            r is None <==> self.spec_width() * w > usize::MAX || self.spec_step() * w
                > usize::MAX,
            r matches Some(c) ==> {
                &&& c.spec_w() == w
                &&& c.spec_limit() == self.spec_width() * w
                &&& c.spec_left() == self.spec_count()
                &&& c.spec_k() == 0
                &&& c.spec_start() == self.spec_start()
                &&& c.spec_step() == self.spec_step()
            },
    {
        proof {
            use_type_invariant(self);
        }
        // The row's size bounds every position; only the proof keeps it.
        self.width.checked_mul(w)?;
        let stride = self.step.checked_mul(w)?;
        proof {
            if self.count > 0 {
                let last = self.start + (self.count - 1) * self.step;
                assert((last + 1) * w <= self.width * w) by (nonlinear_arith)
                    requires
                        last + 1 <= self.width,
                ;
                assert((last + 1) * w == self.start * w + (self.count - 1) * (self.step * w) + w)
                    by (nonlinear_arith)
                    requires
                        last == self.start + (self.count - 1) * self.step,
                ;
                assert(self.start * w <= (last + 1) * w) by (nonlinear_arith)
                    requires
                        self.start <= last + 1,
                ;
            }
        }
        // A pass with no pixels may start past a row of no width, so its
        // start is not multiplied.
        let pos = if self.count == 0 {
            0
        } else {
            self.start * w
        };
        Some(
            PassCursor {
                pos,
                stride,
                left: self.count,
                w,
                limit: Ghost(self.width as int * w as int),
                k: Ghost(0),
                start: Ghost(self.start as int),
                step: Ghost(self.step as int),
            },
        )
    }
}

/// The bytes a pixel of the local row has for `png_image_read_and_map`'s
/// processing mode (`PNG_CMAP_GA` 1, `PNG_CMAP_TRANS` 2, `PNG_CMAP_RGB` 3,
/// `PNG_CMAP_RGB_ALPHA` 4), 0 for any other mode.
pub open spec fn spec_map_bytes(mode: u32) -> int {
    if mode == 1 || mode == 2 {
        2
    } else if mode == 3 {
        3
    } else if mode == 4 {
        4
    } else {
        0
    }
}

/// `png_image_read_and_map`'s index for the pixel at byte `at` of the local
/// row in processing mode `mode` (MP1's indices and `rgb_index`).
pub open spec fn spec_map_index(mode: u32, row: Seq<u8>, at: int) -> int {
    if mode == 1 {
        spec_ga_index(row[at], row[at + 1])
    } else if mode == 2 {
        spec_trans_index(row[at], row[at + 1])
    } else if mode == 3 {
        spec_rgb_index(row[at] as u32, row[at + 1] as u32, row[at + 2] as u32)
    } else {
        spec_rgb_alpha_index(row[at], row[at + 1], row[at + 2], row[at + 3])
    }
}

/// `png_image_read_and_map`'s mapping of one row, in place: pixel `k` of
/// the local `row` (`n` bytes a pixel, `n` the mode's `spec_map_bytes`)
/// becomes its colour-map index at byte `k`, for each `k` below `count`.
/// Byte `k` is at or before pixel `k`'s first byte, so each pixel is read
/// before any index is written over it.
///
/// Verified (verus/theorems/MR1.md): `true` exactly when the mode is 1 to
/// 4 and `row` holds `count * n` bytes; then byte `k` below `count` is the
/// index of the row's original pixel `k`, and every later byte is kept.
/// `false` writes nothing. For every argument.
pub fn map_indices(mode: u32, row: &mut [u8], count: usize) -> (r: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        r == (1 <= mode <= 4 && (count as int) * spec_map_bytes(mode) <= old(row)@.len()),
        forall|j: int|
            0 <= j < final(row)@.len() ==> #[trigger] final(row)@[j] == if r && j < count {
                spec_map_index(mode, old(row)@, j * spec_map_bytes(mode)) as u8
            } else {
                old(row)@[j]
            },
{
    let n: usize = if mode == 1 || mode == 2 {
        2
    } else if mode == 3 {
        3
    } else if mode == 4 {
        4
    } else {
        return false;
    };
    if row.len() / n < count {
        proof {
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(row@.len() as int, n as int);
            if row@.len() >= (count as int) * (n as int) {
                vstd::arithmetic::div_mod::lemma_div_is_ordered(
                    (count as int) * (n as int),
                    row@.len() as int,
                    n as int,
                );
                vstd::arithmetic::div_mod::lemma_div_by_multiple(count as int, n as int);
            }
        }
        return false;
    }
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(row@.len() as int, n as int);
        assert((count as int) * (n as int) <= ((row@.len() as int) / (n as int)) * (n as int))
            by (nonlinear_arith)
            requires
                (count as int) <= (row@.len() as int) / (n as int),
                n >= 2,
        ;
    }
    // One walk per mode, each with its mode and pixel size constant, so the
    // per-pixel loop holds no dispatch.
    if mode == 1 {
        map_walk(1, 2, row, count);
    } else if mode == 2 {
        map_walk(2, 2, row, count);
    } else if mode == 3 {
        map_walk(3, 3, row, count);
    } else {
        map_walk(4, 4, row, count);
    }
    true
}

/// `map_indices`' walk, for a mode of 1 to 4, `n` its pixel's bytes, and a
/// row `map_indices` checked.
#[inline(always)]
fn map_walk(mode: u32, n: usize, row: &mut [u8], count: usize)
    requires
        1 <= mode <= 4,
        n as int == spec_map_bytes(mode),
        (count as int) * (n as int) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < final(row)@.len() ==> #[trigger] final(row)@[j] == if j < count {
                spec_map_index(mode, old(row)@, j * (n as int)) as u8
            } else {
                old(row)@[j]
            },
{
    let ghost orig = row@;
    // The row's length, a `usize`, bounds every position.
    let _len = row.len();
    let mut k: usize = 0;
    let mut inpos: usize = 0;
    while k < count
        invariant
            _len == orig.len(),
            1 <= mode <= 4,
            n as int == spec_map_bytes(mode),
            2 <= n <= 4,
            orig == old(row)@,
            k <= count,
            inpos == k * n,
            (count as int) * (n as int) <= orig.len(),
            row@.len() == orig.len(),
            forall|j: int|
                0 <= j < row@.len() ==> #[trigger] row@[j] == if j < k {
                    spec_map_index(mode, orig, j * (n as int)) as u8
                } else {
                    orig[j]
                },
        decreases count - k,
    {
        proof {
            assert(k * n + n <= count * n) by (nonlinear_arith)
                requires
                    k + 1 <= count,
            ;
            assert(k <= k * n) by (nonlinear_arith)
                requires
                    n >= 1,
            ;
        }
        // The pixel's `n` bytes, one range check for all of them, all at or
        // after byte `k`, so still the original row's.
        let p = &row[inpos..inpos + n];
        proof {
            assert(p@ == row@.subrange(inpos as int, inpos + n));
            assert forall|i: int| 0 <= i < n implies p@[i] == orig[inpos + i] by {
                assert(row@[inpos + i] == orig[inpos + i]);
            }
        }
        let e = if n == 2 {
            if mode == 1 {
                ga_index(p[0], p[1])
            } else {
                trans_index(p[0], p[1])
            }
        } else if n == 3 {
            rgb_index(p[0] as u32, p[1] as u32, p[2] as u32)
        } else {
            rgb_alpha_index(p[0], p[1], p[2], p[3])
        };
        row[k] = e;
        k += 1;
        inpos += n;
    }
}

/// The pixels of one pass in a row, one after another: `PassColumns::at`'s
/// positions without its multiply. Only `PassColumns::cursor` makes one;
/// its invariant puts each pixel's `w` bytes within the row's `limit`
/// (`width * w`), and ties the next pixel to PW1's `(start + k * step) *
/// w`.
pub struct PassCursor {
    pos: usize,
    stride: usize,
    left: usize,
    w: usize,
    limit: Ghost<int>,
    #[allow(dead_code, reason = "a ghost field: the proof reads it, the compiled code does not")]
    k: Ghost<int>,
    start: Ghost<int>,
    step: Ghost<int>,
}

impl PassCursor {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.k@ >= 0
        &&& self.limit@ <= usize::MAX
        &&& self.start@ >= 0
        &&& self.step@ >= 1
        &&& self.stride == self.step@ * self.w
        &&& self.left == 0 || {
            &&& self.pos == (self.start@ + self.k@ * self.step@) * self.w
            &&& self.pos + (self.left - 1) * self.stride + self.w <= self.limit@
        }
    }

    /// The bytes of a pixel.
    pub closed spec fn spec_w(&self) -> usize {
        self.w
    }

    /// The row's bytes, `width * w`.
    pub closed spec fn spec_limit(&self) -> int {
        self.limit@
    }

    /// The pixels left.
    pub closed spec fn spec_left(&self) -> usize {
        self.left
    }

    /// The pixels given so far.
    pub closed spec fn spec_k(&self) -> int {
        self.k@
    }

    /// The pass's first column.
    pub closed spec fn spec_start(&self) -> int {
        self.start@
    }

    /// The pass's column step.
    pub closed spec fn spec_step(&self) -> int {
        self.step@
    }

    /// The next pixel's first byte, `(start + k * step) * w` for the `k`th
    /// pixel given, while pixels are left.
    ///
    /// Verified (verus/theorems/PW2.md): exactly that, and the pixel's `w`
    /// bytes end within the row; `None`, and nothing changes, once none
    /// are left.
    #[inline]
    pub fn pixel(&mut self) -> (r: Option<usize>)
        ensures
            final(self).spec_w() == old(self).spec_w(),
            final(self).spec_limit() == old(self).spec_limit(),
            final(self).spec_start() == old(self).spec_start(),
            final(self).spec_step() == old(self).spec_step(),
            old(self).spec_left() == 0 ==> r is None && final(self).spec_left() == 0,
            old(self).spec_left() == 0 ==> final(self).spec_k() == old(self).spec_k(),
            old(self).spec_left() > 0 ==> {
                &&& r == Some(
                    ((old(self).spec_start() + old(self).spec_k() * old(self).spec_step())
                        * old(self).spec_w()) as usize,
                )
                &&& final(self).spec_left() == old(self).spec_left() - 1
                &&& final(self).spec_k() == old(self).spec_k() + 1
            },
            r matches Some(a) ==> a + old(self).spec_w() <= old(self).spec_limit(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.left == 0 {
            return None;
        }
        let at = self.pos;
        proof {
            assert((self.left - 1) * self.stride >= 0) by (nonlinear_arith)
                requires
                    self.left >= 1,
            ;
        }
        let pos = if self.left > 1 {
            proof {
                assert((self.left - 1) * self.stride == self.stride + (self.left - 2)
                    * self.stride) by (nonlinear_arith)
                    requires
                        self.left >= 2,
                ;
                assert((self.start@ + (self.k@ + 1) * self.step@) * self.w == (self.start@
                    + self.k@ * self.step@) * self.w + self.step@ * self.w) by (nonlinear_arith);
                assert((self.left - 2) * self.stride >= 0) by (nonlinear_arith)
                    requires
                        self.left >= 2,
                ;
            }
            at + self.stride
        } else {
            at
        };
        // One assignment, so the invariant is checked on the whole step.
        *self = PassCursor {
            pos,
            stride: self.stride,
            left: self.left - 1,
            w: self.w,
            limit: self.limit,
            k: Ghost(self.k@ + 1),
            start: self.start,
            step: self.step,
        };
        Some(at)
    }
}

/// A pass's pixel count is at least one more than the steps to its last
/// pixel, which is below `n`: `start + (count - 1) * inc < n`.
proof fn lemma_last_column(n: int, start: int, inc: int)
    requires
        inc == 1 || inc == 2 || inc == 4 || inc == 8,
        0 <= start < inc,
        n >= 0,
        crate::interlace::spec_count(n, start, inc) >= 1,
    ensures
        start + (crate::interlace::spec_count(n, start, inc) - 1) * inc < n,
{
    crate::interlace::lemma_count(n, start, inc);
    let c = crate::interlace::spec_count(n, start, inc);
    let top = n + inc - 1 - start;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(top, inc);
    vstd::arithmetic::div_mod::lemma_mod_pos_bound(top, inc);
    assert(c * inc <= top) by {
        let q = top / inc;
        assert(c == q);
        assert(top == inc * q + top % inc);
        assert(inc * q == q * inc) by (nonlinear_arith);
    }
    assert((c - 1) * inc == c * inc - inc) by (nonlinear_arith);
}

/// The pixels pass `pass` puts in a row of `width` pixels: `pass_geometry`'s
/// first column and step, and `pass_width` of them (all `width` when not
/// interlaced).
///
/// Verified (verus/theorems/PW1.md): exactly that; the result's invariant
/// (its last pixel's column is below `width`) holds.
pub fn pass_columns(interlaced: bool, pass: usize, width: u32) -> (r: PassColumns)
    requires
        interlaced ==> pass < 7,
    ensures
        r.spec_width() == width,
        interlaced ==> {
            &&& r.spec_start() == spec_start_col()[pass as int]
            &&& r.spec_step() == spec_col_inc()[pass as int]
            &&& r.spec_count() == crate::interlace::spec_count(
                width as int,
                spec_start_col()[pass as int],
                spec_col_inc()[pass as int],
            )
        },
        !interlaced ==> r.spec_start() == 0 && r.spec_step() == 1 && r.spec_count() == width,
{
    if interlaced {
        let start = PASS_START_COL[pass];
        let step = PASS_COL_INC[pass];
        assert(start as int == spec_start_col()[pass as int]);
        assert(step as int == spec_col_inc()[pass as int]);
        let count = crate::interlace::pass_width(width, pass);
        proof {
            if count >= 1 {
                lemma_last_column(width as int, start as int, step as int);
            }
        }
        PassColumns {
            start: start as usize,
            step: step as usize,
            count: count as usize,
            width: width as usize,
        }
    } else {
        PassColumns { start: 0, step: 1, count: width as usize, width: width as usize }
    }
}

/// Where each pixel's components sit in a row of the application's buffer
/// for `png_write_image_16bit` and `png_write_image_8bit` with an alpha
/// channel: `channels` colour components (1 or 3) and the alpha, the alpha
/// first or last. Only `alpha_pixels` makes one, so the slots are one of
/// the two layouts (the type's invariant) and `at` gives offsets inside the
/// row with no premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlphaPixels {
    channels: usize,
    alpha: usize,
    first: usize,
    width: usize,
}

impl AlphaPixels {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.channels == 1 || self.channels == 3
        &&& (self.alpha == 0 && self.first == 1) || (self.alpha == self.channels && self.first
            == 0)
    }

    /// The colour components of a pixel.
    pub closed spec fn spec_channels(&self) -> usize {
        self.channels
    }

    /// The alpha's offset in a pixel.
    pub closed spec fn spec_alpha(&self) -> usize {
        self.alpha
    }

    /// The first colour component's offset in a pixel.
    pub closed spec fn spec_first(&self) -> usize {
        self.first
    }

    /// The row's width, in pixels.
    pub closed spec fn spec_width(&self) -> usize {
        self.width
    }

    /// The colour components of a pixel, 1 or 3.
    pub fn channels(&self) -> (r: usize)
        ensures
            r == self.spec_channels(),
            r == 1 || r == 3,
    {
        proof {
            use_type_invariant(self);
        }
        self.channels
    }

    /// Pixel `x`'s alpha and first colour component, as offsets in
    /// components from the row's start: `x * (channels + 1)` plus the
    /// alpha's and the first colour's slot, for `x` below the width, when
    /// the pixel's end `(x + 1) * (channels + 1)` fits a `usize`.
    ///
    /// Verified (verus/theorems/WX1.md): exactly that; the alpha and the
    /// `channels` colour components end within the row's `width * (channels
    /// + 1)`, and the alpha is next to the colours, not among them, for
    /// every argument.
    #[inline]
    pub fn at(&self, x: usize) -> (r: Option<(usize, usize)>)
        ensures
            r == if x < self.spec_width() && (x + 1) * (self.spec_channels() + 1) <= usize::MAX {
                Some(
                    (
                        (x * (self.spec_channels() + 1) + self.spec_alpha()) as usize,
                        (x * (self.spec_channels() + 1) + self.spec_first()) as usize,
                    ),
                )
            } else {
                None::<(usize, usize)>
            },
            r matches Some((a, c)) ==> {
                &&& a < self.spec_width() * (self.spec_channels() + 1)
                &&& c + self.spec_channels() <= self.spec_width() * (self.spec_channels() + 1)
                &&& a + 1 == c || c + self.spec_channels() == a
            },
    {
        proof {
            use_type_invariant(self);
        }
        if x >= self.width {
            return None;
        }
        let per = self.channels + 1;
        match (x + 1).checked_mul(per) {
            None => None,
            Some(end) => {
                proof {
                    assert((x + 1) * per == x * per + per) by (nonlinear_arith);
                    assert((x + 1) * per <= self.width * per) by (nonlinear_arith)
                        requires
                            x + 1 <= self.width,
                            per >= 1,
                    ;
                }
                let base = end - per;
                Some((base + self.alpha, base + self.first))
            },
        }
    }
}

/// The pixel layout of `png_write_image_16bit` and `png_write_image_8bit`
/// for `format` in a row of `width` pixels: 3 colour components when
/// `PNG_FORMAT_FLAG_COLOR` is set, else 1; the alpha at 0 and the colours
/// from 1 when `PNG_FORMAT_FLAG_AFIRST` is set, else the colours from 0 and
/// the alpha after them.
///
/// Verified (verus/theorems/WX1.md): exactly that, for every argument.
pub fn alpha_pixels(format: u32, width: u32) -> (r: AlphaPixels)
    ensures
        r.spec_width() == width,
        r.spec_channels() == if format & 0x02 != 0 {
            3usize
        } else {
            1usize
        },
        format & 0x20 != 0 ==> r.spec_alpha() == 0 && r.spec_first() == 1,
        format & 0x20 == 0 ==> r.spec_alpha() == r.spec_channels() && r.spec_first() == 0,
{
    let channels = if format & FORMAT_COLOR != 0 {
        3usize
    } else {
        1
    };
    let (alpha, first) = if format & FORMAT_AFIRST != 0 {
        (0usize, 1usize)
    } else {
        (channels, 0)
    };
    AlphaPixels { channels, alpha, first, width: width as usize }
}

/// The simplified API's 16 bit premultiply, `(component * alpha + 32767) /
/// 65535`: `png_create_colormap_entry` (linear output) and
/// `png_image_read_background` (16 bit).
pub open spec fn spec_premultiply16(component: u32, alpha: u32) -> int {
    (component * alpha + 32767) / 65535
}

/// Verified (verus/theorems/PM1.md): `spec_premultiply16`, at most
/// `component`, with no overflow (the sum peaks at 4,294,868,992).
#[inline]  // per sample of the 16 bit background read
pub fn premultiply16(component: u32, alpha: u32) -> (r: u32)
    requires
        component <= 65535,
        alpha <= 65535,
    ensures
        r == spec_premultiply16(component, alpha),
        r <= component,
{
    assert(component * alpha <= component * 65535) by (nonlinear_arith)
        requires
            alpha <= 65535,
    ;
    assert(component * 65535 <= 65535 * 65535) by (nonlinear_arith)
        requires
            component <= 65535,
    ;
    let x = component * alpha + 32767;
    let r = x / 65535;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x as int, 65535);
        assert(r <= component) by (nonlinear_arith)
            requires
                x == 65535 * r + x % 65535,
                x % 65535 >= 0,
                x <= component * 65535 + 32767,
        ;
    }
    r
}

/// The 8 bit alpha of a 16 bit `alpha`, `PNG_DIV257(alpha)`:
/// `png_write_image_8bit` and `png_image_set_PLTE`.
pub open spec fn spec_alpha_byte(alpha: u16) -> int {
    spec_div257(alpha as u32)
}

/// SV1's `div257` of a 16 bit value, as a byte.
///
/// Verified (verus/theorems/PM1.md): `spec_div257(alpha)`, at most 255
/// (the sum is at most 16,744,320, below `256 * 65536`); the fence's
/// `u8::try_from` fallback is gone.
#[inline]  // per pixel on the 8 bit write path
#[allow(clippy::cast_possible_truncation)]  // at most 255
pub fn alpha_byte(alpha: u16) -> (r: u8)
    ensures
        r == spec_alpha_byte(alpha),
{
    let a = alpha as u32;
    let q = div257(a);
    proof {
        let x: int = a * 255 + 32895;
        assert(x <= 16_744_320) by (nonlinear_arith)
            requires
                a <= 65535,
                x == a * 255 + 32895,
        ;
        assert(q <= 255) by (nonlinear_arith)
            requires
                q == x / 65536,
                0 <= x <= 16_744_320,
        ;
    }
    q as u8
}

/// `png_write_image_16bit`'s reciprocal of a 16 bit alpha:
/// `((0xffff << 15) + alpha / 2) / alpha`, 2^15 times 65535 / alpha,
/// rounded.
pub open spec fn spec_unp_reciprocal16(alpha: u16) -> int {
    (2_147_450_880 + alpha / 2) / (alpha as int)
}

/// Verified (verus/theorems/PM1.md): `spec_unp_reciprocal16(alpha)`, with
/// no overflow.
#[inline]  // per pixel of the 16 bit write
pub fn unp_reciprocal16(alpha: u16) -> (r: u32)
    requires
        alpha > 0,
    ensures
        r == spec_unp_reciprocal16(alpha),
{
    let a = alpha as u32;
    let half = a >> 1;
    assert(half == a / 2) by (bit_vector)
        requires
            half == a >> 1u32,
    ;
    let base: u32 = 0xffff << 15;
    assert(base == 2_147_450_880) by (bit_vector)
        requires
            base == 0xffffu32 << 15u32,
    ;
    (base + half) / a
}

/// `png_write_image_16bit`'s unpremultiply: 65535 for a component at or
/// above its alpha; the component scaled by the reciprocal and rounded
/// `>> 15` for a non-zero component below an alpha under 65535; else the
/// component as it is.
pub open spec fn spec_unpremultiply16(component: u16, alpha: u16) -> int {
    if component >= alpha {
        65535
    } else if component > 0 && alpha < 65535 {
        (component * spec_unp_reciprocal16(alpha) + 16384) / 32768
    } else {
        component as int
    }
}

/// Verified (verus/theorems/PM1.md): `spec_unpremultiply16`, with no
/// overflow and the scaled value at most 65535 (the fence's `u16::try_from`
/// fallback is gone), given the reciprocal `unp_reciprocal16` gives for
/// `0 < alpha < 65535`.
#[inline]  // per component of the 16 bit write
#[allow(clippy::cast_possible_truncation)]  // at most 65535
pub fn unpremultiply16(component: u16, alpha: u16, reciprocal: u32) -> (r: u16)
    requires
        0 < alpha < 65535 ==> reciprocal == spec_unp_reciprocal16(alpha),
    ensures
        r == spec_unpremultiply16(component, alpha),
{
    if component >= alpha {
        65535
    } else if component > 0 && alpha < 65535 {
        let c = component as u32;
        proof {
            let a = alpha as u32;
            let n: int = 2_147_450_880 + a / 2;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, a as int);
            vstd::arithmetic::div_mod::lemma_mod_bound(n, a as int);
            assert(a * reciprocal <= n);
            assert(a * reciprocal > n - a);
            assert(reciprocal >= 32768) by (nonlinear_arith)
                requires
                    a * reciprocal > n - a,
                    n >= 2_147_450_880,
                    a <= 65534,
            ;
            assert(c * reciprocal <= a * reciprocal - reciprocal) by (nonlinear_arith)
                requires
                    c + 1 <= a,
            ;
        }
        let x = c * reciprocal + 16384;
        let s = x >> 15;
        assert(s == x / 32768 && s <= 65535) by (bit_vector)
            requires
                s == x >> 15u32,
                x <= 2_147_467_263u32,
        ;
        s as u16
    } else {
        component
    }
}

/// `UNP_RECIPROCAL(alpha)`: `((0xffff * 0xff) << 7) + (alpha >> 1)) /
/// alpha`, 2^7 times 255 * 65535 / alpha, rounded.
pub open spec fn spec_unp_reciprocal(alpha: u32) -> int {
    (0xffff * 0xff * 128 + alpha / 2) / (alpha as int)
}

/// `UNP_RECIPROCAL`, for a non-zero alpha of 16 bits.
///
/// Verified (verus/theorems/SV1.md): `spec_unp_reciprocal(alpha)`, with no
/// overflow.
pub fn unp_reciprocal(alpha: u32) -> (r: u32)
    requires
        0 < alpha <= 0xffff,
    ensures
        r == spec_unp_reciprocal(alpha),
{
    let base: u32 = (0xffff * 0xff) << 7;
    let half = alpha >> 1;
    assert(base == 0xffff * 0xff * 128 && half == alpha / 2) by (bit_vector)
        requires
            base == 16_711_425u32 << 7u32,
            half == alpha >> 1u32,
    ;
    (base + half) / alpha
}

/// `png_unpremultiply` on the 8 bit write path: 255 for a component at or
/// above its alpha or an alpha below 128; 0 for a zero component; else the
/// sRGB encoding of the component scaled by the reciprocal (below alpha
/// 65407) or by 255.
pub open spec fn spec_unpremultiply(component: u32, alpha: u32, reciprocal: u32) -> int {
    if component >= alpha || alpha < 128 {
        255
    } else if component > 0 {
        if alpha < 65407 {
            spec_from_linear(((component * reciprocal + 64) / 128) as u32)
        } else {
            spec_from_linear((component * 255) as u32)
        }
    } else {
        0
    }
}

/// `png_unpremultiply`. `reciprocal` is 0 or `UNP_RECIPROCAL(alpha)`, as
/// the write path passes it.
///
/// Verified (verus/theorems/SV1.md): `spec_unpremultiply`, with no
/// overflow and the scaled component inside `PNG_sRGB_FROM_LINEAR`'s
/// tables.
#[inline]  // per component on the 8 bit write path
pub fn unpremultiply(component: u32, alpha: u32, reciprocal: u32) -> (r: u8)
    requires
        alpha <= 0xffff,
        reciprocal == 0 || (alpha > 0 && reciprocal == spec_unp_reciprocal(alpha)),
    ensures
        r == spec_unpremultiply(component, alpha, reciprocal),
{
    if component >= alpha || alpha < 128 {
        return 255;
    }
    if component > 0 {
        if alpha < 65407 {
            proof {
                // component < alpha, and alpha * reciprocal is at most
                // n = 0xffff * 0xff * 128 + alpha / 2, so the product and
                // its rounding stay under 2^31.
                if reciprocal != 0 {
                    let n: int = 0xffff * 0xff * 128 + alpha / 2;
                    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(n, alpha as int);
                    vstd::arithmetic::div_mod::lemma_mod_bound(n, alpha as int);
                    assert(alpha * reciprocal <= n);
                    assert(component * reciprocal <= alpha * reciprocal) by (nonlinear_arith)
                        requires
                            component < alpha,
                    ;
                }
            }
            let x = component * reciprocal + 64;
            let c = x >> 7;
            assert(c == x / 128 && c < 512 * 32768) by (bit_vector)
                requires
                    c == x >> 7u32,
                    x < 0x8000_0000u32,
            ;
            srgb::from_linear(c)
        } else {
            proof {
                assert(component * 255 <= 0xffff * 255) by (nonlinear_arith)
                    requires
                        component < alpha <= 0xffff,
                ;
            }
            srgb::from_linear(component * 255)
        }
    } else {
        0
    }
}

/// `png_write_image_16bit`'s pixel: each colour channel of a pixel with
/// 16 bit alpha `alpha`, unpremultiplied (`spec_unpremultiply16`). Only
/// the first channel is made for a gray pixel (`!color`); the others are
/// then 0.
///
/// Verified (verus/theorems/UP1.md): each channel made is
/// `spec_unpremultiply16` of its component and the alpha, for every
/// argument; the reciprocal is the alpha's, made here for an alpha
/// strictly between 0 and 65535.
#[inline(always)]  // per pixel of the 16 bit write
pub fn unpremultiply_pixel16(alpha: u16, c: (u16, u16, u16), color: bool) -> (r: (u16, u16, u16))
    ensures
        r.0 == spec_unpremultiply16(c.0, alpha),
        color ==> r.1 == spec_unpremultiply16(c.1, alpha),
        color ==> r.2 == spec_unpremultiply16(c.2, alpha),
        !color ==> r.1 == 0 && r.2 == 0,
{
    let reciprocal = if alpha > 0 && alpha < 65535 {
        unp_reciprocal16(alpha)
    } else {
        0
    };
    let r0 = unpremultiply16(c.0, alpha, reciprocal);
    if color {
        (r0, unpremultiply16(c.1, alpha, reciprocal), unpremultiply16(c.2, alpha, reciprocal))
    } else {
        (r0, 0, 0)
    }
}

/// The reciprocal `png_write_image_8bit` uses for a pixel's 16 bit alpha:
/// `UNP_RECIPROCAL(alpha)` when the alpha byte is strictly between 0 and
/// 255, else 0.
pub open spec fn spec_write_reciprocal8(alpha: u16) -> u32 {
    if 0 < spec_alpha_byte(alpha) < 255 {
        spec_unp_reciprocal(alpha as u32) as u32
    } else {
        0
    }
}

/// `png_write_image_8bit`'s pixel with alpha: the alpha byte of the 16 bit
/// alpha `alpha` and each colour channel unpremultiplied
/// (`spec_unpremultiply`, with `spec_write_reciprocal8`). Only the first
/// channel is made for a gray pixel (`!color`); the others are then 0.
///
/// Verified (verus/theorems/UP1.md): the alpha byte is
/// `spec_alpha_byte(alpha)` and each channel made is `spec_unpremultiply`
/// of its component, the alpha and that reciprocal, for every argument.
#[inline(always)]  // per pixel of the 8 bit write
pub fn unpremultiply_pixel8(alpha: u16, c: (u16, u16, u16), color: bool) -> (r: (u8, u8, u8, u8))
    ensures
        r.0 == spec_alpha_byte(alpha),
        r.1 == spec_unpremultiply(c.0 as u32, alpha as u32, spec_write_reciprocal8(alpha)),
        color ==> r.2 == spec_unpremultiply(c.1 as u32, alpha as u32, spec_write_reciprocal8(alpha)),
        color ==> r.3 == spec_unpremultiply(c.2 as u32, alpha as u32, spec_write_reciprocal8(alpha)),
        !color ==> r.2 == 0 && r.3 == 0,
{
    let a = alpha as u32;
    let alphabyte = alpha_byte(alpha);
    let reciprocal = if alphabyte > 0 && alphabyte < 255 {
        unp_reciprocal(a)
    } else {
        0
    };
    let r1 = unpremultiply(c.0 as u32, a, reciprocal);
    if color {
        (
            alphabyte,
            r1,
            unpremultiply(c.1 as u32, a, reciprocal),
            unpremultiply(c.2 as u32, a, reciprocal),
        )
    } else {
        (alphabyte, r1, 0, 0)
    }
}

/// `png_image_read_composite`'s sum for a linear 8 bit `component` over
/// the sRGB byte `current` already in the row, at `alpha`: the component
/// scaled to 16 bit and by 255, plus the row's linear value at
/// `255 - alpha`, capped at `255 * 65535`.
pub open spec fn spec_composite_sum(component: u8, alpha: u8, current: u8) -> int {
    let s = component * 65535 + (255 - alpha) * srgb::TABLE[current as int];
    if s < 255 * 65535 {
        s
    } else {
        255 * 65535int
    }
}

/// `png_image_read_composite`'s optimized step (linear 8 bit input): the
/// sRGB byte of `spec_composite_sum`.
///
/// Verified (verus/theorems/RC1.md): exactly `spec_from_linear` of the
/// capped sum, with no overflow; the sum stays inside `from_linear`'s
/// tables (CM1).
#[inline]  // per component of the composited read
pub fn composite_linear(component: u8, alpha: u8, current: u8) -> (r: u8)
    ensures
        r as int == spec_from_linear(spec_composite_sum(component, alpha, current) as u32),
{
    let back = srgb::TABLE[current as usize] as u32;
    let c = component as u32;
    let a = alpha as u32;
    assert(c * 65535 <= 255 * 65535) by (nonlinear_arith)
        requires
            c <= 255,
    ;
    assert((255 - a) * back <= 255 * 65535) by (nonlinear_arith)
        requires
            a <= 255,
            back <= 65535,
    ;
    let mut s = c * (257 * 255);
    s += (255 - a) * back;
    if s > 255 * 65535 {
        s = 255 * 65535;
    }
    srgb::from_linear(s)
}

/// `png_image_read_composite`'s step for data premultiplied on black (the
/// palette path): `component + ((255 - alpha) * current + 127) / 255`,
/// at most 255.
pub open spec fn spec_composite_premultiplied(component: u8, alpha: u8, current: u8) -> int {
    let s = component + ((255 - alpha) * current + 127) / 255;
    if s < 255 {
        s
    } else {
        255int
    }
}

/// Verified (verus/theorems/RC1.md): exactly
/// `spec_composite_premultiplied`, with no overflow.
#[inline]  // per component of the composited read
#[allow(clippy::cast_possible_truncation)]  // below 255
pub fn composite_premultiplied(component: u8, alpha: u8, current: u8) -> (r: u8)
    ensures
        r as int == spec_composite_premultiplied(component, alpha, current),
{
    let a = alpha as u32;
    let cur = current as u32;
    assert((255 - a) * cur <= 255 * 255) by (nonlinear_arith)
        requires
            a <= 255,
            cur <= 255,
    ;
    let s = component as u32 + ((255 - a) * cur + 127) / 255;
    if s < 255 {
        s as u8
    } else {
        255
    }
}

/// `png_image_read_composite`'s channel: the component as it is for an
/// opaque alpha; else composed over `current`, the byte already in the
/// application's row, in linear arithmetic when `optimize`
/// (`PNG_FLAG_OPTIMIZE_ALPHA`), else as premultiplied data.
pub open spec fn spec_composite_channel(component: u8, alpha: u8, current: u8, optimize: bool) -> int {
    if alpha == 255 {
        component as int
    } else if optimize {
        spec_from_linear(spec_composite_sum(component, alpha, current) as u32)
    } else {
        spec_composite_premultiplied(component, alpha, current)
    }
}

/// The byte `png_image_read_composite` stores for a channel of a pixel
/// with a non-zero alpha. The fence reads `current` only when the alpha is
/// below 255 (and passes 0 otherwise, which this ignores).
///
/// Verified (verus/theorems/CQ1.md): `spec_composite_channel`, for every
/// argument.
#[inline(always)]  // per channel of the composited read
pub fn composite_channel(component: u8, alpha: u8, current: u8, optimize: bool) -> (r: u8)
    ensures
        r as int == spec_composite_channel(component, alpha, current, optimize),
{
    if alpha == 255 {
        component
    } else if optimize {
        composite_linear(component, alpha, current)
    } else {
        composite_premultiplied(component, alpha, current)
    }
}

/// `png_image_read_background`'s gray step: the sRGB byte of the linear
/// mix of `gray` at `alpha` over `back`, both sRGB bytes.
pub open spec fn spec_blend_sum(gray: u8, alpha: u8, back: u8) -> int {
    srgb::TABLE[gray as int] * alpha + srgb::TABLE[back as int] * (255 - alpha)
}

/// Verified (verus/theorems/RC1.md): exactly `spec_from_linear` of
/// `spec_blend_sum`, which is at most `255 * 65535`, inside
/// `from_linear`'s tables (CM1), with no overflow.
#[inline]  // per pixel of the gray background read
pub fn blend(gray: u8, alpha: u8, back: u8) -> (r: u8)
    ensures
        r as int == spec_from_linear(spec_blend_sum(gray, alpha, back) as u32),
{
    // CC1's `compose(f, b, alpha, false)` states the same mix, but it is out
    // of line, and calling it per pixel costs about 8% (RC1.md).
    let f = srgb::TABLE[gray as usize] as u32;
    let b = srgb::TABLE[back as usize] as u32;
    let a = alpha as u32;
    assert(f * a + b * (255 - a) <= 65535 * 255) by (nonlinear_arith)
        requires
            a <= 255,
            f <= 65535,
            b <= 65535,
    ;
    srgb::from_linear(f * a + b * (255 - a))
}

/// `png_image_format`: the base format of a file whose IHDR has
/// `color_type` and `bit_depth` and whose struct holds `num_trans` tRNS
/// entries (the struct's count: tRNS sets it, whatever the application
/// did).
///
/// Verified (verus/theorems/SF1.md): COLOR exactly for colour type bit 2,
/// ALPHA exactly for colour type bit 4 or a non-zero `num_trans`, LINEAR
/// exactly for 16 bit, COLORMAP exactly for colour type bit 1, and no
/// other bit.
pub fn file_format(color_type: u8, bit_depth: u8, num_trans: u16) -> (r: u32)
    ensures
        (r & FORMAT_COLOR != 0) == (color_type & 2 != 0),
        (r & FORMAT_ALPHA != 0) == (color_type & 4 != 0 || num_trans > 0),
        (r & FORMAT_LINEAR != 0) == (bit_depth == 16),
        (r & FORMAT_COLORMAP != 0) == (color_type & 1 != 0),
        r <= 15,
{
    let color: u32 = if color_type & 2 != 0 { FORMAT_COLOR } else { 0 };
    let alpha: u32 = if color_type & 4 != 0 || num_trans > 0 { FORMAT_ALPHA } else { 0 };
    let linear: u32 = if bit_depth == 16 { FORMAT_LINEAR } else { 0 };
    let colormap: u32 = if color_type & 1 != 0 { FORMAT_COLORMAP } else { 0 };
    let r = color | alpha | linear | colormap;
    assert(((r & 2u32) != 0) == (color != 0) && ((r & 1u32) != 0) == (alpha != 0) && ((r & 4u32)
        != 0) == (linear != 0) && ((r & 8u32) != 0) == (colormap != 0) && r <= 15) by (bit_vector)
        requires
            r == color | alpha | linear | colormap,
            color == 0 || color == 2,
            alpha == 0 || alpha == 1,
            linear == 0 || linear == 4,
            colormap == 0 || colormap == 8,
    ;
    r
}

/// `png_image_is_not_sRGB` over the chunks `seen` and the cHRM
/// chromaticities `xy` (zeros when unset, as upstream's are): a cICP or
/// mDCV decides by the chromaticities, else an sRGB says sRGB, else a cHRM
/// decides by the chromaticities, else the space is not known to differ.
pub open spec fn spec_is_not_srgb(seen: Seen, xy: Chromaticities) -> bool {
    if seen.spec_has(Known::Cicp) || seen.spec_has(Known::Mdcv) {
        !spec_matches_srgb(xy)
    } else if seen.spec_has(Known::Srgb) {
        false
    } else if seen.spec_has(Known::Chrm) {
        !spec_matches_srgb(xy)
    } else {
        false
    }
}

/// `png_image_is_not_sRGB`. `chromaticities_match_sRGB` is
/// `info::matches_srgb` (FV3).
///
/// Verified (verus/theorems/SF1.md): `spec_is_not_srgb(seen, xy)`, for
/// every input.
pub fn is_not_srgb(seen: Seen, xy: &Chromaticities) -> (r: bool)
    ensures
        r == spec_is_not_srgb(seen, *xy),
{
    if seen.has(Known::Cicp) || seen.has(Known::Mdcv) {
        return !matches_srgb(xy);
    }
    if seen.has(Known::Srgb) {
        return false;
    }
    if seen.has(Known::Chrm) {
        return !matches_srgb(xy);
    }
    false
}

/// `png_image_read_header`'s colour-map entry count before its clamp: `1
/// << bit_depth` for gray (the shift at most 31, where C's would be
/// undefined), the palette's size for a palette, else 256.
pub open spec fn spec_header_entries_unclamped(color_type: u8, bit_depth: u8, num_palette: u16) -> nat {
    if color_type == 0 {
        vstd::arithmetic::power2::pow2(if bit_depth < 31 { bit_depth as nat } else { 31 })
    } else if color_type == 3 {
        num_palette as nat
    } else {
        256
    }
}

/// `png_image_read_header`'s `colormap_entries`: the count, at most 256.
pub open spec fn spec_header_colormap_entries(color_type: u8, bit_depth: u8, num_palette: u16) -> u32 {
    let n = spec_header_entries_unclamped(color_type, bit_depth, num_palette);
    if n > 256 {
        256
    } else {
        n as u32
    }
}

/// `png_image_read_header`'s colour space flag: a colour format whose file
/// is not sRGB (`png_image_is_not_sRGB`). Grayscale has no colour space
/// worth using.
pub open spec fn spec_header_not_srgb(format: u32, seen: Seen, xy: Chromaticities) -> bool {
    format & FORMAT_COLOR != 0 && spec_is_not_srgb(seen, xy)
}

/// `png_image_read_header`'s colour-map entry count (pngread.c): the most
/// entries a colour-map can need, whatever format the application asks
/// for.
///
/// Verified (verus/theorems/HD1.md): `spec_header_colormap_entries`, at
/// most 256, for every argument.
pub fn header_colormap_entries(color_type: u8, bit_depth: u8, num_palette: u16) -> (r: u32)
    ensures
        r == spec_header_colormap_entries(color_type, bit_depth, num_palette),
        r <= 256,
{
    let entries: u32 = if color_type == 0 {
        let shift: u32 = if bit_depth < 31 {
            bit_depth as u32
        } else {
            31
        };
        proof {
            vstd::bits::lemma_u32_pow2_no_overflow(shift as nat);
            vstd::bits::lemma_u32_shl_is_mul(1, shift);
        }
        1u32 << shift
    } else if color_type == 3 {
        num_palette as u32
    } else {
        256
    };
    if entries > 256 {
        256
    } else {
        entries
    }
}

/// `png_image_read_header`'s `PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB`
/// decision.
///
/// Verified (verus/theorems/HD1.md): `spec_header_not_srgb`, for every
/// argument.
pub fn header_not_srgb(format: u32, seen: Seen, xy: &Chromaticities) -> (r: bool)
    ensures
        r == spec_header_not_srgb(format, seen, *xy),
{
    format & FORMAT_COLOR != 0 && is_not_srgb(seen, xy)
}

/// `PNG_FORMAT_FLAG_BGR`.
pub const FORMAT_BGR: u32 = 0x10;
/// `PNG_FORMAT_FLAG_AFIRST`.
pub const FORMAT_AFIRST: u32 = 0x20;

/// Where `png_create_colormap_entry` puts each channel of a colour-map
/// entry: offsets, in samples, from the entry's start.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EntrySlots {
    /// Samples per entry: 1 (gray), 2 (gray, alpha), 3 or 4 (colour).
    pub channels: usize,
    /// The alpha sample, when `channels` is 2 or 4.
    pub alpha: usize,
    /// The red sample (the gray one for 1 or 2 channels).
    pub red: usize,
    /// The green sample (the gray one for 1 or 2 channels).
    pub green: usize,
    /// The blue sample (the gray one for 1 or 2 channels).
    pub blue: usize,
}

/// `png_create_colormap_entry`'s layout for `format`: `afirst` is 1 for
/// an AFIRST format with alpha, `bgr` 2 for a BGR one; a colour entry puts
/// alpha at `afirst ? 0 : 3`, blue at `afirst + (2 ^ bgr)`, green at
/// `afirst + 1` and red at `afirst + bgr`; a gray one puts alpha at
/// `1 ^ afirst` and gray at `afirst`.
pub open spec fn spec_entry_slots(format: u32) -> EntrySlots {
    let channels = ((format & 3) + 1) as usize;
    let afirst: usize = if format & 0x20 != 0 && format & 1 != 0 {
        1
    } else {
        0
    };
    let bgr: usize = if format & 0x10 != 0 {
        2
    } else {
        0
    };
    if channels >= 3 {
        EntrySlots {
            channels,
            alpha: if afirst == 1 {
                0
            } else {
                3
            },
            blue: (afirst + (if bgr == 2 {
                0usize
            } else {
                2usize
            })) as usize,
            green: (afirst + 1) as usize,
            red: (afirst + bgr) as usize,
        }
    } else {
        EntrySlots {
            channels,
            alpha: if afirst == 1 {
                0
            } else {
                1
            },
            red: afirst,
            green: afirst,
            blue: afirst,
        }
    }
}

/// Verified (verus/theorems/ES1.md): `spec_entry_slots(format)`, for every
/// `format`. Every offset in use is below `channels`, and the offsets of
/// one entry are distinct, so a write stays inside its entry and no
/// channel overwrites another.
pub fn entry_slots(format: u32) -> (r: EntrySlots)
    ensures
        r == spec_entry_slots(format),
        1 <= r.channels <= 4,
        r.channels == (format & 3) + 1,
        r.red < r.channels && r.green < r.channels && r.blue < r.channels,
        (r.channels == 2 || r.channels == 4) ==> r.alpha < r.channels,
        r.channels >= 3 ==> r.red != r.green && r.green != r.blue && r.red != r.blue,
        r.channels == 4 ==> r.alpha != r.red && r.alpha != r.green && r.alpha != r.blue,
        r.channels <= 2 ==> r.red == r.green && r.green == r.blue,
        r.channels == 2 ==> r.alpha != r.green,
{
    let c = format & 3;
    assert(c <= 3) by (bit_vector)
        requires
            c == format & 3,
    ;
    let channels = (c + 1) as usize;
    let afirst: usize = if format & FORMAT_AFIRST != 0 && format & FORMAT_ALPHA != 0 {
        1
    } else {
        0
    };
    let bgr: usize = if format & FORMAT_BGR != 0 {
        2
    } else {
        0
    };
    proof {
        // AFIRST counts only with alpha, which makes the count even.
        assert(format & 1 != 0 ==> (format & 3 == 1 || format & 3 == 3)) by (bit_vector);
        assert(format & 1 == 0 ==> (format & 3 == 0 || format & 3 == 2)) by (bit_vector);
    }
    if channels >= 3 {
        EntrySlots {
            channels,
            alpha: if afirst == 1 {
                0
            } else {
                3
            },
            blue: afirst + if bgr == 2 {
                0
            } else {
                2
            },
            green: afirst + 1,
            red: afirst + bgr,
        }
    } else {
        EntrySlots {
            channels,
            alpha: if afirst == 1 {
                0
            } else {
                1
            },
            red: afirst,
            green: afirst,
            blue: afirst,
        }
    }
}

/// The colour-map entries `png_create_colormap_entry` writes and
/// `png_image_set_PLTE` reads: at most 256.
pub const ENTRY_LIMIT: usize = 256;

impl EntrySlots {
    /// The sample offset of `slot` in colour-map entry `entry`:
    /// `entry * channels + slot`, when `entry` is below 256 and `slot`
    /// below `channels` (at most 4, as `entry_slots` makes it); otherwise
    /// `None`.
    ///
    /// Verified (verus/theorems/EX1.md): exactly that, and the offset is
    /// below `256 * channels`, so a colour-map of 256 entries holds it.
    pub fn sample(&self, entry: usize, slot: usize) -> (r: Option<usize>)
        ensures
            r is Some <==> entry < 256 && slot < self.channels && self.channels <= 4,
            r matches Some(at) ==> at == entry * self.channels + slot && at < 256
                * self.channels,
    {
        if entry >= ENTRY_LIMIT || slot >= self.channels || self.channels > 4 {
            return None;
        }
        proof {
            assert(entry * self.channels + slot < 256 * self.channels) by (nonlinear_arith)
                requires
                    entry < 256,
                    slot < self.channels,
                    self.channels <= 4,
            ;
        }
        Some(entry * self.channels + slot)
    }
}

/// The bytes of one colour-map entry of `format`: its channels (1 to 4),
/// times 2 for a linear format.
pub open spec fn spec_entry_bytes(format: u32) -> int {
    ((format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1) * (((format & FORMAT_LINEAR) >> 2u32) + 1)
}

/// The bytes of one colour-map entry, as `png_image_read_colormap`
/// computes them for its background compare.
///
/// Verified (verus/theorems/BE1.md): `spec_entry_bytes`, 1 to 8, for
/// every format.
pub fn entry_bytes(format: u32) -> (r: usize)
    ensures
        r == spec_entry_bytes(format),
        1 <= r <= 8,
{
    let c = format & (FORMAT_COLOR | FORMAT_ALPHA);
    let w = (format & FORMAT_LINEAR) >> 2u32;
    proof {
        assert(FORMAT_COLOR | FORMAT_ALPHA == 3u32) by (compute_only);
        assert(c <= 3) by (bit_vector)
            requires
                c == format & 3u32,
        ;
        assert(w <= 1) by (bit_vector)
            requires
                w == (format & 4u32) >> 2u32,
        ;
        assert(1 <= (c + 1) * (w + 1) <= 8) by (nonlinear_arith)
            requires
                c <= 3,
                w <= 1,
        ;
    }
    ((c + 1) * (w + 1)) as usize
}

/// Colour-map entry `entry` of `format` in a colour-map of `given`
/// entries, as a byte offset and length: `(entry * size, size)` with
/// `size` from `entry_bytes`, when `entry` is below `given` and below 256;
/// otherwise `None`.
///
/// Verified (verus/theorems/BE1.md): exactly that, and the span ends at or
/// before `given * size` bytes, inside the colour-map.
pub fn entry_span(format: u32, entry: u32, given: u32) -> (r: Option<(usize, usize)>)
    ensures
        r is Some <==> entry < given && (entry as usize) < ENTRY_LIMIT,
        r matches Some((at, len)) ==> len == spec_entry_bytes(format) && at == entry
            * spec_entry_bytes(format) && at + len <= given * spec_entry_bytes(format),
{
    let size = entry_bytes(format);
    if entry >= given || entry as usize >= ENTRY_LIMIT {
        return None;
    }
    let e = entry as usize;
    proof {
        assert(e * size + size <= (given as int) * size) by (nonlinear_arith)
            requires
                e < given,
                1 <= size <= 8,
        ;
        assert(e * size <= 256 * 8) by (nonlinear_arith)
            requires
                e < 256,
                size <= 8,
        ;
    }
    Some((e * size, size))
}

/// One palette entry `png_image_set_PLTE` makes: its colour and its tRNS
/// byte (255 for an entry without alpha).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlteEntry {
    /// The palette colour.
    pub color: Color,
    /// The tRNS byte.
    pub trns: u8,
}

/// `png_image_set_PLTE`'s entry from an 8 bit colour-map entry's alpha,
/// red, green and blue (pngwrite.c, libpng 1.6.59): the channels copied,
/// the alpha the tRNS byte when the entry has one.
pub open spec fn spec_plte_entry8(has_alpha: bool, alpha: u8, red: u8, green: u8, blue: u8) -> PlteEntry {
    PlteEntry {
        color: Color { red, green, blue },
        trns: if has_alpha {
            alpha
        } else {
            255
        },
    }
}

/// Verified (verus/theorems/WP1.md): `spec_plte_entry8`, for every
/// argument.
pub fn plte_entry8(has_alpha: bool, alpha: u8, red: u8, green: u8, blue: u8) -> (r: PlteEntry)
    ensures
        r == spec_plte_entry8(has_alpha, alpha, red, green, blue),
{
    PlteEntry {
        color: Color { red, green, blue },
        trns: if has_alpha {
            alpha
        } else {
            255
        },
    }
}

/// The reciprocal `png_image_set_PLTE` passes `png_unpremultiply` for a
/// 16 bit alpha: `UNP_RECIPROCAL(alpha)` when its byte is strictly between
/// 0 and 255, else 0.
pub open spec fn spec_plte_reciprocal(alpha: u16) -> int {
    let b = spec_alpha_byte(alpha);
    if b > 0 && b < 255 {
        spec_unp_reciprocal(alpha as u32)
    } else {
        0
    }
}

/// One channel of a linear entry: `PNG_sRGB_FROM_LINEAR(c * 255)` without
/// alpha, else `png_unpremultiply(c, alpha, reciprocal)`.
pub open spec fn spec_plte_channel16(has_alpha: bool, alpha: u16, c: u16) -> int {
    if has_alpha {
        spec_unpremultiply(c as u32, alpha as u32, spec_plte_reciprocal(alpha) as u32)
    } else {
        spec_from_linear((c * 255) as u32)
    }
}

/// `png_image_set_PLTE`'s entry from a linear (16 bit) colour-map entry's
/// alpha, red, green and blue (pngwrite.c, libpng 1.6.59): each channel
/// converted to sRGB, or for an entry with alpha unpremultiplied, the tRNS
/// byte `PNG_DIV257(alpha)`.
pub open spec fn spec_plte_entry16(has_alpha: bool, alpha: u16, red: u16, green: u16, blue: u16) -> PlteEntry {
    PlteEntry {
        color: Color {
            red: spec_plte_channel16(has_alpha, alpha, red) as u8,
            green: spec_plte_channel16(has_alpha, alpha, green) as u8,
            blue: spec_plte_channel16(has_alpha, alpha, blue) as u8,
        },
        trns: if has_alpha {
            spec_alpha_byte(alpha) as u8
        } else {
            255
        },
    }
}

/// One channel of a linear entry, as `spec_plte_channel16`.
#[inline]  // per channel of a palette entry
fn plte_channel16(has_alpha: bool, alpha: u16, reciprocal: u32, c: u16) -> (r: u8)
    requires
        has_alpha ==> reciprocal == spec_plte_reciprocal(alpha),
    ensures
        r as int == spec_plte_channel16(has_alpha, alpha, c),
{
    if has_alpha {
        unpremultiply(c as u32, alpha as u32, reciprocal)
    } else {
        srgb::from_linear_16(c as u32)
    }
}

/// Verified (verus/theorems/WP1.md): `spec_plte_entry16`, for every
/// argument, with the reciprocal computed only for an alpha byte strictly
/// between 0 and 255 (so for a non-zero alpha) and no overflow.
#[inline]  // per palette entry
pub fn plte_entry16(has_alpha: bool, alpha: u16, red: u16, green: u16, blue: u16) -> (r: PlteEntry)
    ensures
        r == spec_plte_entry16(has_alpha, alpha, red, green, blue),
{
    let (trns, reciprocal) = plte_alpha16(has_alpha, alpha);
    let red = plte_channel16(has_alpha, alpha, reciprocal, red);
    let green = plte_channel16(has_alpha, alpha, reciprocal, green);
    let blue = plte_channel16(has_alpha, alpha, reciprocal, blue);
    PlteEntry { color: Color { red, green, blue }, trns }
}

/// Verified (verus/theorems/WP1.md): a gray linear entry, `plte_entry16`
/// with `gray` for all three channels, converting it once.
#[inline]  // per palette entry
pub fn plte_gray16(has_alpha: bool, alpha: u16, gray: u16) -> (r: PlteEntry)
    ensures
        r == spec_plte_entry16(has_alpha, alpha, gray, gray, gray),
{
    let (trns, reciprocal) = plte_alpha16(has_alpha, alpha);
    let g = plte_channel16(has_alpha, alpha, reciprocal, gray);
    PlteEntry { color: Color { red: g, green: g, blue: g }, trns }
}

/// A linear entry's tRNS byte and reciprocal: `PNG_DIV257(alpha)` and
/// `spec_plte_reciprocal(alpha)` with alpha, else 255 and 0.
#[inline]  // per palette entry
fn plte_alpha16(has_alpha: bool, alpha: u16) -> (r: (u8, u32))
    ensures
        r.0 == if has_alpha {
            spec_alpha_byte(alpha)
        } else {
            255
        },
        has_alpha ==> r.1 == spec_plte_reciprocal(alpha),
{
    if !has_alpha {
        return (255, 0);
    }
    let b = alpha_byte(alpha);
    let mut reciprocal = 0u32;
    if b > 0 && b < 255 {
        assert(alpha > 0) by {
            assert(spec_alpha_byte(0u16) == 0);
        }
        reciprocal = unp_reciprocal(alpha as u32);
    }
    (b, reciprocal)
}

/// Verified (verus/theorems/CK1.md): `png_image_read_colormap`'s overflow
/// check passes, true, exactly when the colour-map of `entries` entries
/// fits in 256 and in the application's `given`.
pub fn colormap_fits(entries: u32, given: u32) -> (r: bool)
    ensures
        r == (entries <= 256 && entries <= given),
{
    !(entries > 256 || entries > given)
}

/// Why `check_background` refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BackgroundRefusal {
    /// "bad processing option (internal error)".
    Processing,
    /// "bad background index (internal error)".
    Index,
}

/// The background index `png_image_read_colormap` expects for processing
/// option `processing` (`PNG_CMAP_NONE` 0, `GA` 1, `TRANS` 2, `RGB` 3,
/// `RGB_ALPHA` 4), none for any other.
pub open spec fn spec_expected_background(processing: u32) -> Option<u32> {
    if processing == 0 {
        Some(256u32)
    } else if processing == 1 {
        Some(231u32)
    } else if processing == 2 {
        Some(254u32)
    } else if processing == 3 {
        Some(256u32)
    } else if processing == 4 {
        Some(216u32)
    } else {
        None
    }
}

/// `png_image_read_colormap`'s final check of the processing option and
/// its background index.
pub open spec fn spec_check_background(processing: u32, background_index: u32, entries: u32) -> Result<(), BackgroundRefusal> {
    match spec_expected_background(processing) {
        None => Err(BackgroundRefusal::Processing),
        Some(e) => if background_index != e || (processing == 2 && background_index >= entries) {
            Err(BackgroundRefusal::Index)
        } else {
            Ok(())
        },
    }
}

/// Verified (verus/theorems/CK1.md): `spec_check_background`, so `Ok`
/// means the option is one of the five, the index is the one it expects,
/// and a TRANS background index lies inside the colour-map.
pub fn check_background(processing: u32, background_index: u32, entries: u32) -> (r: Result<(), BackgroundRefusal>)
    ensures
        r == spec_check_background(processing, background_index, entries),
        r is Ok ==> processing <= 4,
        r is Ok && processing == 2 ==> background_index < entries,
{
    let expected = match processing {
        0 => 256,
        1 => 231,
        2 => 254,
        3 => 256,
        4 => 216,
        _ => return Err(BackgroundRefusal::Processing),
    };
    if background_index != expected || (processing == 2 && background_index >= entries) {
        return Err(BackgroundRefusal::Index);
    }
    Ok(())
}

/// The transforms the end of `png_image_read_colormap` sets, in upstream's
/// order: `png_set_tRNS_to_alpha`, the sRGB alpha mode
/// (`png_set_alpha_mode_fixed(PNG_ALPHA_PNG, PNG_GAMMA_sRGB)`), then
/// `png_set_scale_16`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ColormapTransforms {
    /// `png_set_tRNS_to_alpha`.
    pub expand: bool,
    /// The sRGB alpha mode.
    pub srgb_alpha_mode: bool,
    /// `png_set_scale_16`.
    pub scale_16: bool,
}

/// Upstream's choice: expand the tRNS when the plan asked for it, the image
/// has tRNS entries and no alpha channel; for `P_sRGB` data the sRGB alpha
/// mode, and for `P_sRGB` and `P_FILE` data a 16 to 8 bit scale of a deeper
/// image; any other data encoding is "bad data option (internal error)"
/// (None).
pub open spec fn spec_colormap_transforms(
    expand_trns: bool,
    num_trans: u16,
    color_type: u8,
    bit_depth: u8,
    data_encoding: i32,
) -> Option<ColormapTransforms> {
    if data_encoding == P_SRGB || data_encoding == P_FILE {
        Some(
            ColormapTransforms {
                expand: expand_trns && num_trans > 0 && color_type & 4 == 0,
                srgb_alpha_mode: data_encoding == P_SRGB,
                scale_16: bit_depth > 8,
            },
        )
    } else {
        None
    }
}

/// The transforms `png_image_read_colormap` ends with, or None for its
/// "bad data option (internal error)".
///
/// Verified (verus/theorems/MO1.md): `spec_colormap_transforms`, for every
/// argument.
pub fn colormap_transforms(
    expand_trns: bool,
    num_trans: u16,
    color_type: u8,
    bit_depth: u8,
    data_encoding: i32,
) -> (r: Option<ColormapTransforms>)
    ensures
        r == spec_colormap_transforms(expand_trns, num_trans, color_type, bit_depth, data_encoding),
{
    if data_encoding != P_SRGB && data_encoding != P_FILE {
        return None;
    }
    Some(
        ColormapTransforms {
            expand: expand_trns && num_trans > 0 && color_type & 4 == 0,
            srgb_alpha_mode: data_encoding == P_SRGB,
            scale_16: bit_depth > 8,
        },
    )
}

/// `png_image_read_colormapped`'s check of the processing option
/// (`PNG_CMAP_NONE` 0, `GA` 1, `TRANS` 2, `RGB` 3, `RGB_ALPHA` 4) against
/// the updated info: an 8 bit palette or gray image for NONE; else an 8 bit
/// image of the option's colour type, the sRGB screen gamma (220000) and
/// the option's colour-map size (256 for TRANS and GA, 216 for RGB, 244
/// for RGB_ALPHA). Any other option fails.
pub open spec fn spec_colormapped_ok(
    processing: u32,
    color_type: u8,
    bit_depth: u8,
    screen_gamma: i32,
    entries: u32,
) -> bool {
    if processing == 0 {
        (color_type == 3 || color_type == 0) && bit_depth == 8
    } else if processing == 1 || processing == 2 {
        color_type == 4 && bit_depth == 8 && screen_gamma == 220_000 && entries == 256
    } else if processing == 3 {
        color_type == 2 && bit_depth == 8 && screen_gamma == 220_000 && entries == 216
    } else if processing == 4 {
        color_type == 6 && bit_depth == 8 && screen_gamma == 220_000 && entries == 244
    } else {
        false
    }
}

/// Whether the colour-mapped read's rows are what its processing option
/// expects; false is "bad color-map processing (internal error)".
///
/// Verified (verus/theorems/MO1.md): `spec_colormapped_ok`, for every
/// argument.
pub fn colormapped_ok(
    processing: u32,
    color_type: u8,
    bit_depth: u8,
    screen_gamma: i32,
    entries: u32,
) -> (r: bool)
    ensures
        r == spec_colormapped_ok(processing, color_type, bit_depth, screen_gamma, entries),
{
    match processing {
        0 => (color_type == 3 || color_type == 0) && bit_depth == 8,
        1 | 2 => color_type == 4 && bit_depth == 8 && screen_gamma == 220_000 && entries == 256,
        3 => color_type == 2 && bit_depth == 8 && screen_gamma == 220_000 && entries == 216,
        4 => color_type == 6 && bit_depth == 8 && screen_gamma == 220_000 && entries == 244,
        _ => false,
    }
}

/// The first conversion `png_create_colormap_entry` makes of an entry's
/// channels, from its (resolved) input encoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryDecode {
    /// None: the channels stay as given.
    Keep,
    /// `P_FILE`: gamma-correct to 16 bit linear, alpha times 257.
    FileToLinear,
    /// `P_FILE`: gamma-correct to linear, then to 8 bit sRGB.
    FileToSrgb,
    /// `P_LINEAR8`: every channel, alpha too, times 257.
    Linear8ToLinear,
    /// `P_SRGB`: the sRGB table to 16 bit linear, alpha times 257.
    SrgbToLinear,
}

/// The second conversion `png_create_colormap_entry` makes of a linear
/// entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryFinish {
    /// None.
    Keep,
    /// To gray (`png_do_rgb_to_gray`'s values), and for an sRGB output
    /// alpha divided by 257.
    Gray,
    /// To 8 bit sRGB, alpha divided by 257.
    LinearToSrgb,
}

/// The conversions `png_create_colormap_entry` makes of one entry.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EntryPlan {
    /// The output encoding is `P_LINEAR` (else `P_SRGB`).
    pub output_linear: bool,
    /// The entry converts to gray.
    pub convert_to_y: bool,
    /// The first conversion.
    pub decode: EntryDecode,
    /// The second conversion.
    pub finish: EntryFinish,
    /// The encoding after both.
    pub encoding: i32,
}

/// `png_create_colormap_entry`'s first branch (pngread.c, libpng 1.6.59):
/// the conversion and the encoding after it.
pub open spec fn spec_entry_decode(encoding: i32, convert_to_y: bool, output_linear: bool) -> (EntryDecode, i32) {
    if encoding == P_FILE {
        if convert_to_y || output_linear {
            (EntryDecode::FileToLinear, P_LINEAR)
        } else {
            (EntryDecode::FileToSrgb, P_SRGB)
        }
    } else if encoding == P_LINEAR8 {
        (EntryDecode::Linear8ToLinear, P_LINEAR)
    } else if encoding == P_SRGB && (convert_to_y || output_linear) {
        (EntryDecode::SrgbToLinear, P_LINEAR)
    } else {
        (EntryDecode::Keep, encoding)
    }
}

/// `png_create_colormap_entry`'s second branch, on the encoding the first
/// left.
pub open spec fn spec_entry_finish(encoding: i32, convert_to_y: bool, output_linear: bool) -> (EntryFinish, i32) {
    if encoding == P_LINEAR {
        if convert_to_y {
            (EntryFinish::Gray, if output_linear { P_LINEAR } else { P_SRGB })
        } else if !output_linear {
            (EntryFinish::LinearToSrgb, P_SRGB)
        } else {
            (EntryFinish::Keep, encoding)
        }
    } else {
        (EntryFinish::Keep, encoding)
    }
}

/// `png_create_colormap_entry`'s plan for an image format, the entry's
/// channels and its input encoding after `P_FILE` resolves to the file's.
pub open spec fn spec_entry_plan(format: u32, red: u32, green: u32, blue: u32, encoding: i32) -> EntryPlan {
    let output_linear = format & FORMAT_LINEAR != 0;
    let convert_to_y = format & FORMAT_COLOR == 0 && (red != green || green != blue);
    let (decode, e1) = spec_entry_decode(encoding, convert_to_y, output_linear);
    let (finish, e2) = spec_entry_finish(e1, convert_to_y, output_linear);
    EntryPlan { output_linear, convert_to_y, decode, finish, encoding: e2 }
}

/// Verified (verus/theorems/EP1.md): `spec_entry_plan`, upstream's branch
/// order, for every argument. For every input encoding the callers can
/// pass once `P_FILE` is resolved (`P_FILE`, `P_LINEAR8`, `P_SRGB`,
/// `P_LINEAR`), the final encoding is the output encoding, so the fence's
/// "bad encoding (internal error)" is unreachable from them; a gray entry
/// and a `P_FILE` one always go through linear first.
pub fn entry_plan(format: u32, red: u32, green: u32, blue: u32, encoding: i32) -> (r: EntryPlan)
    ensures
        r == spec_entry_plan(format, red, green, blue, encoding),
        r.output_linear == (format & FORMAT_LINEAR != 0),
        r.convert_to_y == (format & FORMAT_COLOR == 0 && (red != green || green != blue)),
        (encoding == P_FILE || encoding == P_LINEAR8 || encoding == P_SRGB || encoding
            == P_LINEAR) ==> r.encoding == if r.output_linear {
            P_LINEAR
        } else {
            P_SRGB
        },
        r.convert_to_y && r.decode != EntryDecode::Keep ==> r.finish == EntryFinish::Gray,
{
    let output_linear = format & FORMAT_LINEAR != 0;
    let convert_to_y = format & FORMAT_COLOR == 0 && (red != green || green != blue);
    let (decode, e1) = if encoding == P_FILE {
        if convert_to_y || output_linear {
            (EntryDecode::FileToLinear, P_LINEAR)
        } else {
            (EntryDecode::FileToSrgb, P_SRGB)
        }
    } else if encoding == P_LINEAR8 {
        (EntryDecode::Linear8ToLinear, P_LINEAR)
    } else if encoding == P_SRGB && (convert_to_y || output_linear) {
        (EntryDecode::SrgbToLinear, P_LINEAR)
    } else {
        (EntryDecode::Keep, encoding)
    };
    let (finish, e2) = if e1 == P_LINEAR {
        if convert_to_y {
            (
                EntryFinish::Gray,
                if output_linear {
                    P_LINEAR
                } else {
                    P_SRGB
                },
            )
        } else if !output_linear {
            (EntryFinish::LinearToSrgb, P_SRGB)
        } else {
            (EntryFinish::Keep, e1)
        }
    } else {
        (EntryFinish::Keep, e1)
    };
    EntryPlan { output_linear, convert_to_y, decode, finish, encoding: e2 }
}

/// A colour-map entry's red, green, blue and alpha.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EntryValues {
    pub red: u32,
    pub green: u32,
    pub blue: u32,
    pub alpha: u32,
}

/// The entry's channels fit its input encoding: 16 bits for `P_LINEAR`,
/// else 8 (what every caller of `png_create_colormap_entry` passes).
pub open spec fn spec_entry_width_ok(encoding: i32, v: EntryValues) -> bool {
    let max: u32 = if encoding == P_LINEAR {
        65535
    } else {
        255
    };
    v.red <= max && v.green <= max && v.blue <= max && v.alpha <= max
}

/// Every channel at most `max`.
pub open spec fn spec_entry_at_most(v: EntryValues, max: u32) -> bool {
    v.red <= max && v.green <= max && v.blue <= max && v.alpha <= max
}

/// `png_create_colormap_entry`'s first conversion, for every decode but
/// `P_FILE`'s (whose gamma correction is `gamma::correct_16bit`, which
/// Verus does not describe): `P_LINEAR8` every channel times 257, `P_SRGB`
/// the sRGB table and alpha times 257, `Keep` as given.
pub open spec fn spec_entry_decoded(decode: EntryDecode, v: EntryValues) -> EntryValues {
    match decode {
        EntryDecode::Linear8ToLinear => EntryValues {
            red: (v.red * 257) as u32,
            green: (v.green * 257) as u32,
            blue: (v.blue * 257) as u32,
            alpha: (v.alpha * 257) as u32,
        },
        EntryDecode::SrgbToLinear => EntryValues {
            red: srgb::TABLE[(v.red % 256) as int] as u32,
            green: srgb::TABLE[(v.green % 256) as int] as u32,
            blue: srgb::TABLE[(v.blue % 256) as int] as u32,
            alpha: (v.alpha * 257) as u32,
        },
        _ => v,
    }
}

/// GY1's gray of a linear entry.
pub open spec fn spec_entry_gray(d: EntryValues, linear: bool) -> u32 {
    let sum = spec_gray_sum(d.red, d.green, d.blue);
    if linear {
        ((sum + 16384) / 32768) as u32
    } else {
        spec_from_linear(((((sum + 128) / 256) * 255 + 64) / 128) as u32) as u32
    }
}

/// `png_create_colormap_entry`'s second conversion of the decoded entry
/// `d`, then, for a linear output, the colour channels premultiplied by an
/// alpha below 65535 (zeroed by a zero alpha).
pub open spec fn spec_entry_finished(plan: EntryPlan, d: EntryValues) -> EntryValues {
    let f = match plan.finish {
        EntryFinish::Keep => d,
        EntryFinish::Gray => {
            let y = spec_entry_gray(d, plan.output_linear);
            EntryValues {
                red: y,
                green: y,
                blue: y,
                alpha: if plan.output_linear {
                    d.alpha
                } else {
                    spec_div257(d.alpha) as u32
                },
            }
        },
        EntryFinish::LinearToSrgb => EntryValues {
            red: spec_from_linear((d.red * 255) as u32) as u32,
            green: spec_from_linear((d.green * 255) as u32) as u32,
            blue: spec_from_linear((d.blue * 255) as u32) as u32,
            alpha: spec_div257(d.alpha) as u32,
        },
    };
    if plan.output_linear && f.alpha < 65535 {
        if f.alpha > 0 {
            EntryValues {
                red: spec_premultiply16(f.red, f.alpha) as u32,
                green: spec_premultiply16(f.green, f.alpha) as u32,
                blue: spec_premultiply16(f.blue, f.alpha) as u32,
                alpha: f.alpha,
            }
        } else {
            EntryValues { red: 0, green: 0, blue: 0, alpha: f.alpha }
        }
    } else {
        f
    }
}

/// `PNG_DIV257` of a 16 bit value is at most 255.
proof fn lemma_div257_8(v: u32)
    requires
        v <= 65535,
    ensures
        spec_div257(v) <= 255,
{
    assert(v * 255 <= 65535 * 255) by (nonlinear_arith)
        requires
            v <= 65535,
    ;
}

/// The first conversion (`png_create_colormap_entry`'s first branch) of
/// channels that fit `encoding`, the plan's input encoding.
#[inline]  // per colour-map entry; out of line it cost up to 23% of a small colour-map read
fn entry_decode(
    plan: EntryPlan,
    Ghost(encoding): Ghost<i32>,
    v: EntryValues,
    gamma_to_linear: i32,
) -> (r: EntryValues)
    requires
        spec_entry_width_ok(encoding, v),
        (plan.decode, if plan.decode == EntryDecode::Keep {
            encoding
        } else if plan.decode == EntryDecode::FileToSrgb {
            P_SRGB
        } else {
            P_LINEAR
        }) == spec_entry_decode(encoding, plan.convert_to_y, plan.output_linear),
    ensures
        plan.decode != EntryDecode::FileToLinear && plan.decode != EntryDecode::FileToSrgb ==> r
            == spec_entry_decoded(plan.decode, v),
        plan.decode == EntryDecode::FileToLinear ==> r.alpha == v.alpha * 257,
        plan.decode == EntryDecode::FileToSrgb ==> r.alpha == v.alpha,
        plan.decode == EntryDecode::Keep ==> spec_entry_width_ok(encoding, r),
        plan.decode == EntryDecode::FileToSrgb ==> spec_entry_at_most(r, 255),
        plan.decode != EntryDecode::Keep && plan.decode != EntryDecode::FileToSrgb
            ==> spec_entry_at_most(r, 65535),
{
    match plan.decode {
        EntryDecode::Keep => v,
        EntryDecode::FileToLinear => {
            let red = gamma::correct_16bit(v.red * 257, gamma_to_linear) as u32;
            let green = gamma::correct_16bit(v.green * 257, gamma_to_linear) as u32;
            let blue = gamma::correct_16bit(v.blue * 257, gamma_to_linear) as u32;
            EntryValues { red, green, blue, alpha: v.alpha * 257 }
        },
        EntryDecode::FileToSrgb => {
            let red = gamma::correct_16bit(v.red * 257, gamma_to_linear) as u32;
            let green = gamma::correct_16bit(v.green * 257, gamma_to_linear) as u32;
            let blue = gamma::correct_16bit(v.blue * 257, gamma_to_linear) as u32;
            EntryValues {
                red: srgb::from_linear_16(red) as u32,
                green: srgb::from_linear_16(green) as u32,
                blue: srgb::from_linear_16(blue) as u32,
                alpha: v.alpha,
            }
        },
        EntryDecode::Linear8ToLinear => EntryValues {
            red: v.red * 257,
            green: v.green * 257,
            blue: v.blue * 257,
            alpha: v.alpha * 257,
        },
        EntryDecode::SrgbToLinear => {
            proof {
                let (r0, g0, b0) = (v.red, v.green, v.blue);
                assert(r0 & 0xff == r0 % 256 && g0 & 0xff == g0 % 256 && b0 & 0xff == b0 % 256)
                    by (bit_vector);
            }
            EntryValues {
                red: srgb::to_linear(v.red) as u32,
                green: srgb::to_linear(v.green) as u32,
                blue: srgb::to_linear(v.blue) as u32,
                alpha: v.alpha * 257,
            }
        },
    }
}

/// The second conversion and the premultiply (`spec_entry_finished`) of a
/// decoded entry whose channels fit 16 bits.
#[inline]  // as entry_decode
fn entry_finish(plan: EntryPlan, d: EntryValues) -> (r: EntryValues)
    requires
        spec_entry_at_most(d, 65535),
    ensures
        r == spec_entry_finished(plan, d),
        spec_entry_at_most(r, 65535),
        !plan.output_linear && plan.finish != EntryFinish::Keep ==> spec_entry_at_most(r, 255),
        !plan.output_linear && plan.finish == EntryFinish::Keep ==> r == d,
{
    let f = match plan.finish {
        EntryFinish::Keep => d,
        EntryFinish::Gray => {
            let y = gray(d.red, d.green, d.blue, plan.output_linear);
            let alpha = if plan.output_linear {
                d.alpha
            } else {
                div257(d.alpha)
            };
            EntryValues { red: y, green: y, blue: y, alpha }
        },
        EntryFinish::LinearToSrgb => EntryValues {
            red: srgb::from_linear_16(d.red) as u32,
            green: srgb::from_linear_16(d.green) as u32,
            blue: srgb::from_linear_16(d.blue) as u32,
            alpha: div257(d.alpha),
        },
    };
    proof {
        if plan.finish != EntryFinish::Keep {
            lemma_div257_8(d.alpha);
        }
    }
    if plan.output_linear && f.alpha < 65535 {
        if f.alpha > 0 {
            EntryValues {
                red: premultiply16(f.red, f.alpha),
                green: premultiply16(f.green, f.alpha),
                blue: premultiply16(f.blue, f.alpha),
                alpha: f.alpha,
            }
        } else {
            EntryValues { red: 0, green: 0, blue: 0, alpha: f.alpha }
        }
    } else {
        f
    }
}

/// `png_create_colormap_entry`'s values: the entry `v` in `encoding` (the
/// caller's, `P_FILE` resolved to the file's) converted to the output
/// encoding of `format`, and for a linear output premultiplied. None when
/// the plan's final encoding is not the output encoding (upstream's "bad
/// encoding (internal error)") or a channel is wider than its encoding
/// (16 bits for `P_LINEAR`, else 8), which no caller passes.
///
/// Verified (verus/theorems/EV1.md): for every argument, with no
/// overflow; each value at most 65535 for a linear output and 255
/// otherwise; exactly `spec_entry_finished` of `spec_entry_decoded` but for
/// `P_FILE`'s gamma correction, whose decoded alpha is exact, its colour
/// channels 16 bit (8 bit once taken to sRGB).
#[inline]  // per colour-map entry, as the fence's code was
pub fn entry_values(format: u32, v: EntryValues, encoding: i32, gamma_to_linear: i32) -> (r: Option<
    EntryValues,
>)
    ensures
        r is Some <==> spec_entry_width_ok(encoding, v) && spec_entry_plan(
            format,
            v.red,
            v.green,
            v.blue,
            encoding,
        ).encoding == (if format & FORMAT_LINEAR != 0 {
            P_LINEAR
        } else {
            P_SRGB
        }),
        r matches Some(o) ==> spec_entry_at_most(
            o,
            if format & FORMAT_LINEAR != 0 {
                65535
            } else {
                255
            },
        ),
        r matches Some(o) ==> ({
            let plan = spec_entry_plan(format, v.red, v.green, v.blue, encoding);
            plan.decode != EntryDecode::FileToLinear && plan.decode != EntryDecode::FileToSrgb
                ==> o == spec_entry_finished(plan, spec_entry_decoded(plan.decode, v))
        }),
        r matches Some(o) ==> ({
            let plan = spec_entry_plan(format, v.red, v.green, v.blue, encoding);
            plan.decode == EntryDecode::FileToLinear ==> exists|d: EntryValues|
                d.alpha == v.alpha * 257 && spec_entry_at_most(d, 65535) && o
                    == #[trigger] spec_entry_finished(plan, d)
        }),
        r matches Some(o) ==> ({
            let plan = spec_entry_plan(format, v.red, v.green, v.blue, encoding);
            plan.decode == EntryDecode::FileToSrgb ==> o.alpha == v.alpha && spec_entry_at_most(
                o,
                255,
            )
        }),
{
    let plan = entry_plan(format, v.red, v.green, v.blue, encoding);
    let output = if plan.output_linear {
        P_LINEAR
    } else {
        P_SRGB
    };
    let max = if encoding == P_LINEAR {
        65535
    } else {
        255
    };
    if plan.encoding != output || v.red > max || v.green > max || v.blue > max || v.alpha > max {
        return None;
    }
    let d = entry_decode(plan, Ghost(encoding), v, gamma_to_linear);
    let o = entry_finish(plan, d);
    assert(o == spec_entry_finished(plan, d));
    Some(o)
}

/// Why `png_image_read_background` refuses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GrayBackgroundRefusal {
    /// "lost rgb to gray".
    LostRgbToGray,
    /// "unexpected compose".
    UnexpectedCompose,
    /// "lost/gained channels".
    Channels,
    /// "unexpected 8-bit transformation".
    EightBit,
    /// "unexpected bit depth".
    BitDepth,
}

/// `png_image_read_background`'s checks (pngread.c, libpng 1.6.59), in its
/// order, of the struct's `transformations`, the updated info's `channels`
/// and `bit_depth` and the image's `format`; `Ok(true)` for the 16 bit
/// rows, `Ok(false)` for the 8 bit rows.
pub open spec fn spec_gray_background_check(
    transformations: u32,
    channels: u8,
    bit_depth: u8,
    format: u32,
) -> Result<bool, GrayBackgroundRefusal> {
    if transformations & flag::RGB_TO_GRAY == 0 {
        Err(GrayBackgroundRefusal::LostRgbToGray)
    } else if transformations & flag::COMPOSE != 0 {
        Err(GrayBackgroundRefusal::UnexpectedCompose)
    } else if channels != 2 {
        Err(GrayBackgroundRefusal::Channels)
    } else if format & FORMAT_LINEAR == 0 && format & FORMAT_ALPHA != 0 {
        Err(GrayBackgroundRefusal::EightBit)
    } else if bit_depth == 8 {
        Ok(false)
    } else if bit_depth == 16 {
        Ok(true)
    } else {
        Err(GrayBackgroundRefusal::BitDepth)
    }
}

/// Verified (verus/theorems/BG1.md): `spec_gray_background_check`, for
/// every argument, so `Ok` means the rows are gray and alpha, 2 channels,
/// of 8 or 16 bits, uncomposed, and an 8 bit format has no alpha.
pub fn gray_background_check(transformations: u32, channels: u8, bit_depth: u8, format: u32) -> (r: Result<bool, GrayBackgroundRefusal>)
    ensures
        r == spec_gray_background_check(transformations, channels, bit_depth, format),
        r matches Ok(sixteen) ==> {
            &&& channels == 2
            &&& sixteen == (bit_depth == 16)
            &&& (bit_depth == 8 || bit_depth == 16)
            &&& (format & FORMAT_LINEAR == 0 ==> format & FORMAT_ALPHA == 0)
        },
{
    if transformations & flag::RGB_TO_GRAY == 0 {
        return Err(GrayBackgroundRefusal::LostRgbToGray);
    }
    if transformations & flag::COMPOSE != 0 {
        return Err(GrayBackgroundRefusal::UnexpectedCompose);
    }
    if channels != 2 {
        return Err(GrayBackgroundRefusal::Channels);
    }
    if format & FORMAT_LINEAR == 0 && format & FORMAT_ALPHA != 0 {
        return Err(GrayBackgroundRefusal::EightBit);
    }
    match bit_depth {
        8 => Ok(false),
        16 => Ok(true),
        _ => Err(GrayBackgroundRefusal::BitDepth),
    }
}

/// `png_image_read_background`'s 8 bit value of a pixel of `gray` at
/// `alpha` over `back`: `back` for a zero alpha, RC1's blend below 255,
/// `gray` at 255.
pub open spec fn spec_gray_pixel8(gray: u8, alpha: u8, back: u8) -> u8 {
    if alpha == 0 {
        back
    } else if alpha < 255 {
        spec_from_linear(spec_blend_sum(gray, alpha, back) as u32) as u8
    } else {
        gray
    }
}

/// Verified (verus/theorems/BG1.md): `png_image_read_background`'s 8 bit
/// pixels over the application's background `back`, in place. `local`
/// holds the gray and alpha bytes of the pass's `count` pixels; afterwards
/// byte `k` of it, for each pixel `k`, is the pixel's value,
/// `spec_gray_pixel8` of its gray and alpha over `back`. Every index is in
/// bounds and nothing overflows. The fence writes these bytes to the
/// application's row, which upstream only writes on this path (so it may
/// be uninitialised, and no slice of it is made).
pub fn gray_background_pixels8(local: &mut [u8], count: usize, back: u8)
    requires
        2 * count <= old(local)@.len(),
    ensures
        final(local)@.len() == old(local)@.len(),
        forall|k: int|
            0 <= k < count ==> #[trigger] final(local)@[k] == spec_gray_pixel8(
                old(local)@[2 * k],
                old(local)@[2 * k + 1],
                back,
            ),
{
    let ghost l = local@;
    let mut k: usize = 0;
    while k < count
        invariant
            2 * count <= l.len(),
            local@.len() == l.len(),
            k <= count,
            forall|j: int|
                0 <= j < k ==> #[trigger] local@[j] == spec_gray_pixel8(l[2 * j], l[2 * j + 1], back),
            forall|j: int| k <= j < l.len() ==> #[trigger] local@[j] == l[j],
        decreases count - k,
    {
        // Pixel `k`'s bytes are at `2k` and `2k + 1`, at or past `k`, so
        // the values written below `k` have not reached them.
        assert(local@.len() == local.len());
        let gray = local[2 * k];
        let alpha = local[2 * k + 1];
        let value = if alpha > 0 {
            if alpha < 255 {
                blend(gray, alpha, back)
            } else {
                gray
            }
        } else {
            back
        };
        local[k] = value;
        k += 1;
    }
}

/// The 16 bit sample of bytes `b0`, `b1` in memory order, native-endian
/// for `little` (little-endian) or not.
pub open spec fn spec_ne16(b0: u8, b1: u8, little: bool) -> u16 {
    if little {
        (b0 + 256 * b1) as u16
    } else {
        (256 * b0 + b1) as u16
    }
}

/// Byte `b` (0 or 1, in memory order) of the 16 bit sample `v`,
/// native-endian for `little` or not.
pub open spec fn spec_ne16_byte(v: u16, b: int, little: bool) -> u8 {
    if (b == 0) == little {
        (v % 256) as u8
    } else {
        (v / 256) as u8
    }
}

/// `png_image_read_background`'s 16 bit gray of `component` at `alpha`:
/// 0 for a zero alpha, PM1's premultiply below 65535, `component` at
/// 65535.
pub open spec fn spec_gray_value16(component: u16, alpha: u16) -> u16 {
    if alpha == 0 {
        0
    } else if alpha < 65535 {
        spec_premultiply16(component as u32, alpha as u32) as u16
    } else {
        component
    }
}

/// Byte `r` of `png_image_read_background`'s 16 bit output for the pixel
/// of bytes `b0` to `b3` (its native-endian gray and alpha samples): the
/// gray value at bytes 0 and 1 and the alpha at 2 and 3, or the alpha
/// first with `swap`.
pub open spec fn spec_gray_px16(b0: u8, b1: u8, b2: u8, b3: u8, r: int, swap: bool, little: bool) -> u8 {
    let component = spec_ne16(b0, b1, little);
    let alpha = spec_ne16(b2, b3, little);
    let gray_at: int = if swap {
        2
    } else {
        0
    };
    let v = if r - r % 2 == gray_at {
        spec_gray_value16(component, alpha)
    } else {
        alpha
    };
    spec_ne16_byte(v, r % 2, little)
}

/// `png_image_read_background`'s 16 bit pixel: the four output bytes, in
/// the application's layout, of the pixel whose gray and alpha samples are
/// bytes `b0` to `b3` of the transformed row. The gray is premultiplied by
/// its alpha (PM1; 0 for a zero alpha, unchanged at 65535); the alpha is
/// beside it, first with `swap` (`AFIRST`). `little` is that the target is
/// little-endian. The fence writes the first 2 bytes, or all 4 when the
/// format keeps the alpha, to the pixel's column through the pointer:
/// upstream only writes this row, which may be uninitialised.
///
/// Verified (verus/theorems/BG2.md): `spec_gray_px16` at 0 to 3, for every
/// argument, with no overflow.
#[inline(always)]  // per pixel of the 16 bit background read
pub fn gray_px16(b0: u8, b1: u8, b2: u8, b3: u8, swap: bool, little: bool) -> (r: (u8, u8, u8, u8))
    ensures
        r.0 == spec_gray_px16(b0, b1, b2, b3, 0, swap, little),
        r.1 == spec_gray_px16(b0, b1, b2, b3, 1, swap, little),
        r.2 == spec_gray_px16(b0, b1, b2, b3, 2, swap, little),
        r.3 == spec_gray_px16(b0, b1, b2, b3, 3, swap, little),
{
    let component = ne16(b0, b1, little);
    let alpha = ne16(b2, b3, little);
    let mut value = component;
    if alpha > 0 {
        if alpha < 65535 {
            #[allow(clippy::cast_possible_truncation)]  // PM1: at most the component
            let p = premultiply16(component as u32, alpha as u32) as u16;
            value = p;
        }
    } else {
        value = 0;
    }
    assert(value == spec_gray_value16(component, alpha));
    let (g0, g1) = ne16_bytes(value, little);
    let (a0, a1) = ne16_bytes(alpha, little);
    if swap {
        (a0, a1, g0, g1)
    } else {
        (g0, g1, a0, a1)
    }
}

/// The 16 bit sample of bytes `b0`, `b1` in memory order.
///
/// Verified (verus/theorems/BG2.md): `spec_ne16`.
#[inline(always)]  // per sample of the 16 bit background read
pub fn ne16(b0: u8, b1: u8, little: bool) -> (r: u16)
    ensures
        r == spec_ne16(b0, b1, little),
{
    if little {
        b0 as u16 + (b1 as u16) * 256
    } else {
        (b0 as u16) * 256 + b1 as u16
    }
}

/// The two bytes of the 16 bit sample `v` in memory order.
///
/// Verified (verus/theorems/BG2.md): `spec_ne16_byte` of 0 and of 1.
#[inline(always)]  // per sample of the 16 bit background read
pub fn ne16_bytes(v: u16, little: bool) -> (r: (u8, u8))
    ensures
        r.0 == spec_ne16_byte(v, 0, little),
        r.1 == spec_ne16_byte(v, 1, little),
{
    #[allow(clippy::cast_possible_truncation)]  // a remainder of 256
    let lo = (v % 256) as u8;
    #[allow(clippy::cast_possible_truncation)]  // at most 255
    let hi = (v / 256) as u8;
    if little {
        (lo, hi)
    } else {
        (hi, lo)
    }
}

/// `png_image_read_colormap`'s need for the application's background: an
/// input with alpha (colour type bit 4, or a tRNS count) whose alpha an
/// sRGB output without `PNG_FORMAT_FLAG_ALPHA` removes.
pub open spec fn spec_colormap_needs_background(color_type: u8, num_trans: u32, format: u32) -> bool {
    (color_type & 4 != 0 || num_trans > 0) && format & FORMAT_ALPHA == 0 && format
        & FORMAT_LINEAR == 0
}

/// `png_image_read_colormap`'s background colour, red, green and blue, or
/// `None` where it needs the application's background and `bg` (the
/// application's, read only when needed) is NULL. With alpha removed: black
/// for a linear output, else the application's green, or its red, green
/// and blue for a colour output. Otherwise white at the output's depth.
pub open spec fn spec_colormap_background(
    color_type: u8,
    num_trans: u32,
    format: u32,
    bg: Option<Color>,
) -> Option<(u32, u32, u32)> {
    let linear = format & FORMAT_LINEAR != 0;
    if (color_type & 4 != 0 || num_trans > 0) && format & FORMAT_ALPHA == 0 {
        if linear {
            Some((0, 0, 0))
        } else {
            match bg {
                None => None,
                Some(c) => if format & FORMAT_COLOR != 0 {
                    Some((c.red as u32, c.green as u32, c.blue as u32))
                } else {
                    Some((c.green as u32, c.green as u32, c.green as u32))
                },
            }
        }
    } else if linear {
        Some((65535, 65535, 65535))
    } else {
        Some((255, 255, 255))
    }
}

/// `png_image_read_colormap`'s default gamma: linear for a 16 bit file
/// without `PNG_IMAGE_FLAG_16BIT_sRGB`, else the sRGB inverse.
pub open spec fn spec_colormap_default_gamma(bit_depth: u8, flags: u32) -> i32 {
    if bit_depth == 16 && flags & 0x04 == 0 {
        gamma::FP_1
    } else {
        gamma::GAMMA_SRGB_INVERSE
    }
}

/// Whether `png_image_read_colormap` reads the application's background:
/// the fence reads it only then.
///
/// Verified (verus/theorems/BK1.md): `spec_colormap_needs_background`, for
/// every argument.
pub fn colormap_needs_background(color_type: u8, num_trans: u32, format: u32) -> (r: bool)
    ensures
        r == spec_colormap_needs_background(color_type, num_trans, format),
{
    (color_type & 4 != 0 || num_trans > 0) && format & FORMAT_ALPHA == 0 && format & FORMAT_LINEAR
        == 0
}

/// `png_image_read_colormap`'s background colour (pngread.c); `None` is
/// its "background color must be supplied to remove alpha/transparency"
/// error.
///
/// Verified (verus/theorems/BK1.md): `spec_colormap_background`, for every
/// argument; `None` exactly when the background is needed and `bg` is
/// `None`, and every channel at most 65535.
pub fn colormap_background(color_type: u8, num_trans: u32, format: u32, bg: Option<Color>) -> (r:
    Option<(u32, u32, u32)>)
    ensures
        r == spec_colormap_background(color_type, num_trans, format, bg),
        r is None <==> (spec_colormap_needs_background(color_type, num_trans, format)
            && bg is None),
        r matches Some((red, green, blue)) ==> red <= 65535 && green <= 65535 && blue <= 65535,
{
    let linear = format & FORMAT_LINEAR != 0;
    if (color_type & 4 != 0 || num_trans > 0) && format & FORMAT_ALPHA == 0 {
        if linear {
            Some((0, 0, 0))
        } else {
            match bg {
                None => None,
                Some(c) => {
                    let green = c.green as u32;
                    if format & FORMAT_COLOR != 0 {
                        Some((c.red as u32, green, c.blue as u32))
                    } else {
                        Some((green, green, green))
                    }
                },
            }
        }
    } else if linear {
        Some((65535, 65535, 65535))
    } else {
        Some((255, 255, 255))
    }
}

/// `png_image_read_colormap`'s default gamma.
///
/// Verified (verus/theorems/BK1.md): `spec_colormap_default_gamma`, for
/// every argument.
pub fn colormap_default_gamma(bit_depth: u8, flags: u32) -> (r: i32)
    ensures
        r == spec_colormap_default_gamma(bit_depth, flags),
{
    if bit_depth == 16 && flags & 0x04 == 0 {
        gamma::FP_1
    } else {
        gamma::GAMMA_SRGB_INVERSE
    }
}

/// `png_image_read_colormap`'s plan for a gray file of 8 bits or fewer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Gray8Plan {
    /// The colour-map's entries, `1 << bit_depth`.
    pub entries: u32,
    /// The gray step from one entry to the next, `255 / (entries - 1)`.
    pub step: u32,
    /// The tRNS gray's entry, which takes the background, or 256 (none).
    pub trans: u32,
    /// That entry's alpha: 0 with an `ALPHA` output, else opaque at the
    /// output's depth; 0 with no tRNS.
    pub back_alpha: u32,
}

/// `png_image_read_colormap`'s plan for a gray file of 8 bits or fewer
/// (pngread.c), or `None` for its `"gray[8] color-map: too few entries"`
/// error.
pub open spec fn spec_gray8_plan(
    bit_depth: u8,
    num_trans: u32,
    trans_gray: u32,
    format: u32,
    entries_given: u32,
) -> Option<Gray8Plan> {
    let entries = vstd::arithmetic::power2::pow2(bit_depth as nat);
    if entries > entries_given {
        None
    } else {
        Some(
            Gray8Plan {
                entries: entries as u32,
                step: (255int / (entries - 1)) as u32,
                trans: if num_trans > 0 {
                    trans_gray
                } else {
                    256
                },
                back_alpha: if num_trans > 0 && format & FORMAT_ALPHA == 0 {
                    if format & FORMAT_LINEAR != 0 {
                        65535
                    } else {
                        255
                    }
                } else {
                    0
                },
            },
        )
    }
}

/// `png_image_read_colormap`'s plan for a gray file of 8 bits or fewer;
/// `None` is its `"gray[8] color-map: too few entries"` error. The fence
/// makes entry `i` of `entries` from gray `i * step` (or the background for
/// entry `trans`).
///
/// Verified (verus/theorems/GM1.md): `spec_gray8_plan`, for a bit depth of
/// 1 to 8; the plan has 2 to 256 entries and `step * (entries - 1)` is at
/// most 255, so every entry's gray fits a byte.
pub fn gray8_plan(
    bit_depth: u8,
    num_trans: u32,
    trans_gray: u32,
    format: u32,
    entries_given: u32,
) -> (r: Option<Gray8Plan>)
    requires
        1 <= bit_depth <= 8,
    ensures
        r == spec_gray8_plan(bit_depth, num_trans, trans_gray, format, entries_given),
        r matches Some(p) ==> 2 <= p.entries <= 256 && p.step * (p.entries - 1) <= 255,
{
    proof {
        vstd::bits::lemma_u32_pow2_no_overflow(bit_depth as nat);
        vstd::bits::lemma_u32_shl_is_mul(1, bit_depth as u32);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(0, bit_depth as nat);
        vstd::arithmetic::power2::lemma2_to64();
        if bit_depth < 8 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(bit_depth as nat, 8);
        }
    }
    let entries: u32 = 1u32 << bit_depth as u32;
    if entries > entries_given {
        return None;
    }
    let step = 255 / (entries - 1);
    proof {
        let d = (entries - 1) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(255, d);
        vstd::arithmetic::div_mod::lemma_mod_pos_bound(255, d);
        assert(step * (entries - 1) <= 255) by (nonlinear_arith)
            requires
                255 == d * (255int / d) + 255int % d,
                255int % d >= 0,
                step == 255int / d,
                d == entries - 1,
        ;
    }
    let trans = if num_trans > 0 {
        trans_gray
    } else {
        256
    };
    let back_alpha = if num_trans > 0 && format & FORMAT_ALPHA == 0 {
        if format & FORMAT_LINEAR != 0 {
            65535
        } else {
            255
        }
    } else {
        0
    };
    Some(Gray8Plan { entries, step, trans, back_alpha })
}

/// The colour-map plan `png_image_read_colormap` (pngread.c) chooses.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ColormapArm {
    /// Gray of 8 bits or fewer: one entry per gray (GM1).
    Gray8,
    /// 16 bit gray: the 256 entry gray ramp.
    Gray16,
    /// Gray and alpha, alpha kept: the 256 entry gray-alpha map.
    GaAlpha,
    /// Gray and alpha, alpha removed onto a gray background (or a gray
    /// output): the 256 entry gray ramp.
    GaGray,
    /// Gray and alpha, alpha removed onto a colour background: 231 grays,
    /// the background and 24 mixes.
    GaCompose,
    /// RGB to gray, alpha kept: the 256 entry gray-alpha map.
    RgbGa,
    /// RGB to gray, no alpha kept: the 256 entry gray ramp.
    RgbGray,
    /// RGB with alpha, alpha kept: the 216 entry cube, a transparent white
    /// and 27 half-alpha entries.
    RgbAlpha,
    /// RGB with alpha, alpha removed: the cube, the background and up to
    /// 27 mixes.
    RgbBackground,
    /// RGB without alpha: the 216 entry cube.
    Rgb,
    /// A palette: the palette's entries.
    Palette,
    /// Any other colour type: "invalid PNG color type".
    Invalid,
}

/// `png_image_read_colormap`'s choice of plan (pngread.c) from the IHDR
/// colour type and bit depth, the tRNS count, the output format and the
/// background (BK1's red, green and blue).
pub open spec fn spec_colormap_arm(
    color_type: u8,
    bit_depth: u8,
    num_trans: u32,
    format: u32,
    back: (u32, u32, u32),
) -> ColormapArm {
    let input_alpha = color_type & 4 != 0 || num_trans > 0;
    let alpha = format & FORMAT_ALPHA != 0;
    let color = format & FORMAT_COLOR != 0;
    if color_type == 0 {
        if bit_depth <= 8 {
            ColormapArm::Gray8
        } else {
            ColormapArm::Gray16
        }
    } else if color_type == 4 {
        if alpha {
            ColormapArm::GaAlpha
        } else if !color || (back.0 == back.1 && back.1 == back.2) {
            ColormapArm::GaGray
        } else {
            ColormapArm::GaCompose
        }
    } else if color_type == 2 || color_type == 6 {
        if !color {
            if input_alpha && alpha {
                ColormapArm::RgbGa
            } else {
                ColormapArm::RgbGray
            }
        } else if input_alpha {
            if alpha {
                ColormapArm::RgbAlpha
            } else {
                ColormapArm::RgbBackground
            }
        } else {
            ColormapArm::Rgb
        }
    } else if color_type == 3 {
        ColormapArm::Palette
    } else {
        ColormapArm::Invalid
    }
}

/// The entries a plan needs (upstream's `PNG_GRAY_COLORMAP_ENTRIES`,
/// `PNG_GA_COLORMAP_ENTRIES`, and `PNG_RGB_COLORMAP_ENTRIES` with the 28
/// entries after the cube), or `None` for the plans that count their own
/// (GM1's gray, the palette) and for an invalid colour type.
pub open spec fn spec_colormap_arm_entries(arm: ColormapArm) -> Option<u32> {
    match arm {
        ColormapArm::Gray16 | ColormapArm::GaAlpha | ColormapArm::GaGray | ColormapArm::GaCompose
        | ColormapArm::RgbGa | ColormapArm::RgbGray => Some(256),
        // The cube, one more entry and the 27 after it.
        ColormapArm::RgbAlpha | ColormapArm::RgbBackground => Some(244),
        ColormapArm::Rgb => Some(216),
        ColormapArm::Gray8 | ColormapArm::Palette | ColormapArm::Invalid => None,
    }
}

/// `png_image_read_colormap`'s choice of plan (pngread.c); the fence builds
/// the plan's entries and sets its transforms.
///
/// Verified (verus/theorems/CS1.md): `spec_colormap_arm`, for every
/// argument.
pub fn colormap_arm(
    color_type: u8,
    bit_depth: u8,
    num_trans: u32,
    format: u32,
    back: (u32, u32, u32),
) -> (r: ColormapArm)
    ensures
        r == spec_colormap_arm(color_type, bit_depth, num_trans, format, back),
{
    let input_alpha = color_type & 4 != 0 || num_trans > 0;
    let alpha = format & FORMAT_ALPHA != 0;
    let color = format & FORMAT_COLOR != 0;
    match color_type {
        0 => if bit_depth <= 8 {
            ColormapArm::Gray8
        } else {
            ColormapArm::Gray16
        },
        4 => if alpha {
            ColormapArm::GaAlpha
        } else if !color || (back.0 == back.1 && back.1 == back.2) {
            ColormapArm::GaGray
        } else {
            ColormapArm::GaCompose
        },
        2 | 6 => if !color {
            if input_alpha && alpha {
                ColormapArm::RgbGa
            } else {
                ColormapArm::RgbGray
            }
        } else if input_alpha {
            if alpha {
                ColormapArm::RgbAlpha
            } else {
                ColormapArm::RgbBackground
            }
        } else {
            ColormapArm::Rgb
        },
        3 => ColormapArm::Palette,
        _ => ColormapArm::Invalid,
    }
}

/// The entries `arm` needs; the fence refuses with the plan's "too few
/// entries" error when the application's `colormap_entries` is smaller.
///
/// Verified (verus/theorems/CS1.md): `spec_colormap_arm_entries`, for every
/// plan; a size is 216, 244 or 256.
pub fn colormap_arm_entries(arm: ColormapArm) -> (r: Option<u32>)
    ensures
        r == spec_colormap_arm_entries(arm),
        r matches Some(n) ==> 216 <= n <= 256,
{
    match arm {
        ColormapArm::Gray16 | ColormapArm::GaAlpha | ColormapArm::GaGray | ColormapArm::GaCompose
        | ColormapArm::RgbGa | ColormapArm::RgbGray => Some(256),
        ColormapArm::RgbAlpha | ColormapArm::RgbBackground => Some(216 + 1 + 27),
        ColormapArm::Rgb => Some(216),
        ColormapArm::Gray8 | ColormapArm::Palette | ColormapArm::Invalid => None,
    }
}

/// The 16 bit gray plan's tRNS decision in `png_image_read_colormap`
/// (pngread.c).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Gray16Trans {
    /// No tRNS: the gray ramp alone.
    Opaque,
    /// tRNS removed onto a gray background: libpng substitutes the
    /// background (`colormap_gray_background`) and the plan ends there.
    Substitute,
    /// tRNS kept as entry 254, the background with this alpha, and
    /// `PNG_CMAP_TRANS`.
    Entry { back_alpha: u32 },
}

/// Upstream's 16 bit gray tRNS decision from the tRNS count, the output
/// format and the background (BK1's red, green and blue).
pub open spec fn spec_gray16_trans(num_trans: u32, format: u32, back: (u32, u32, u32)) -> Gray16Trans {
    if num_trans == 0 {
        Gray16Trans::Opaque
    } else if format & FORMAT_ALPHA != 0 {
        Gray16Trans::Entry { back_alpha: 0 }
    } else if back.0 == back.1 && back.1 == back.2 {
        Gray16Trans::Substitute
    } else if format & FORMAT_LINEAR != 0 {
        Gray16Trans::Entry { back_alpha: 65535 }
    } else {
        Gray16Trans::Entry { back_alpha: 255 }
    }
}

/// The 16 bit gray plan's tRNS decision; the fence makes the entry or the
/// substitution.
///
/// Verified (verus/theorems/GS1.md): `spec_gray16_trans`, for every
/// argument.
pub fn gray16_trans(num_trans: u32, format: u32, back: (u32, u32, u32)) -> (r: Gray16Trans)
    ensures
        r == spec_gray16_trans(num_trans, format, back),
{
    if num_trans == 0 {
        Gray16Trans::Opaque
    } else if format & FORMAT_ALPHA != 0 {
        Gray16Trans::Entry { back_alpha: 0 }
    } else if back.0 == back.1 && back.1 == back.2 {
        Gray16Trans::Substitute
    } else {
        Gray16Trans::Entry {
            back_alpha: if format & FORMAT_LINEAR != 0 {
                65535
            } else {
                255
            },
        }
    }
}

/// The palette plan of `png_image_read_colormap` (pngread.c): the entries
/// it makes, the tRNS count it uses and whether it composes the
/// transparent entries onto the background.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PalettePlan {
    /// `num_palette`, at most 256.
    pub entries: u32,
    /// The tRNS count, or 0 when there is no tRNS array.
    pub num_trans: u32,
    /// tRNS present and no alpha in the output format.
    pub do_background: bool,
}

/// Upstream's palette plan from the palette size, the tRNS count, the
/// length of the tRNS array and the output format.
pub open spec fn spec_palette_plan(num_palette: u16, num_trans: u32, trans_len: usize, format: u32) -> PalettePlan {
    let nt: u32 = if num_trans > 0 && trans_len > 0 {
        num_trans
    } else {
        0
    };
    PalettePlan {
        entries: if num_palette > 256 {
            256
        } else {
            num_palette as u32
        },
        num_trans: nt,
        do_background: nt > 0 && format & FORMAT_ALPHA == 0,
    }
}

/// The palette plan; the fence checks the entries against the
/// application's colour-map.
///
/// Verified (verus/theorems/PP1.md): `spec_palette_plan`, for every
/// argument, with at most 256 entries.
pub fn palette_plan(num_palette: u16, num_trans: u32, trans_len: usize, format: u32) -> (r: PalettePlan)
    ensures
        r == spec_palette_plan(num_palette, num_trans, trans_len, format),
        r.entries <= 256,
{
    let nt = if num_trans > 0 && trans_len > 0 {
        num_trans
    } else {
        0
    };
    PalettePlan {
        entries: if num_palette > 256 {
            256
        } else {
            num_palette as u32
        },
        num_trans: nt,
        do_background: nt > 0 && format & FORMAT_ALPHA == 0,
    }
}

/// The entry the palette plan makes for one palette index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PaletteEntry {
    /// The background, alpha 0, in the output encoding.
    Background,
    /// The palette colour composed onto the background with `alpha`; the
    /// entry's alpha is `out_alpha`, in the output encoding.
    Compose { alpha: u32, out_alpha: u32 },
    /// The palette colour with `alpha`, in the file encoding.
    Copy { alpha: u32 },
}

/// Entry `i`'s tRNS alpha: `trans` (the tRNS array's byte `i`, 255 past
/// its end) below the plan's tRNS count, else 255.
pub open spec fn spec_palette_alpha(plan: PalettePlan, i: u32, trans: Option<u8>) -> u32 {
    if i < plan.num_trans {
        match trans {
            Some(t) => t as u32,
            None => 255,
        }
    } else {
        255
    }
}

/// Upstream's choice for entry `i`.
pub open spec fn spec_palette_entry(plan: PalettePlan, i: u32, trans: Option<u8>, linear: bool) -> PaletteEntry {
    let t = spec_palette_alpha(plan, i, trans);
    if plan.do_background && i < plan.num_trans && t < 255 {
        if t == 0 {
            PaletteEntry::Background
        } else {
            PaletteEntry::Compose {
                alpha: t,
                out_alpha: if linear {
                    (t * 257) as u32
                } else {
                    t
                },
            }
        }
    } else {
        PaletteEntry::Copy { alpha: t }
    }
}

/// The palette plan's entry `i`; the fence reads the palette and tRNS
/// arrays, composes and writes the entry.
///
/// Verified (verus/theorems/PP1.md): `spec_palette_entry`, for every
/// argument; every alpha at most 255, a composed alpha from 1 to 254 and
/// its output alpha at most 65535.
pub fn palette_entry(plan: PalettePlan, i: u32, trans: Option<u8>, linear: bool) -> (r: PaletteEntry)
    ensures
        r == spec_palette_entry(plan, i, trans, linear),
        r matches PaletteEntry::Compose { alpha, out_alpha } ==> 1 <= alpha <= 254 && out_alpha
            <= 65535,
        r matches PaletteEntry::Copy { alpha } ==> alpha <= 255,
{
    let t: u32 = if i < plan.num_trans {
        match trans {
            Some(t) => t as u32,
            None => 255,
        }
    } else {
        255
    };
    if plan.do_background && i < plan.num_trans && t < 255 {
        if t == 0 {
            PaletteEntry::Background
        } else {
            PaletteEntry::Compose { alpha: t, out_alpha: if linear { t * 257 } else { t } }
        }
    } else {
        PaletteEntry::Copy { alpha: t }
    }
}

/// The gray `png_image_read_colormap` gives `png_set_background` when it
/// substitutes a gray background: the background's green, or for a linear
/// output its 8 bit sRGB value, `PNG_sRGB_FROM_LINEAR(green * 255)`.
pub open spec fn spec_colormap_gray_background(back_g: u32, linear: bool) -> u32 {
    if linear {
        spec_from_linear((back_g * 255) as u32) as u32
    } else {
        back_g
    }
}

/// The substituted gray background; for a linear output it is also the
/// index of the extra entry the fence writes with the linear green.
///
/// Verified (verus/theorems/GS1.md): `spec_colormap_gray_background`, and
/// a linear result is at most 255, a colour-map index.
pub fn colormap_gray_background(back_g: u32, linear: bool) -> (r: u32)
    requires
        back_g <= 65535,
    ensures
        r == spec_colormap_gray_background(back_g, linear),
        linear ==> r <= 255,
{
    if linear {
        srgb::from_linear_16(back_g) as u32
    } else {
        back_g
    }
}

/// The ga-alpha plan's gray for entry `i` (pngread.c), over the integers.
pub open spec fn spec_ga_compose_gray(i: u32) -> int {
    (i * 256 + 115) / 231
}

/// The gray of entry `i` of the ga-alpha plan's 231 grays,
/// `(i * 256 + 115) / 231`.
///
/// Verified (verus/theorems/GC1.md): `spec_ga_compose_gray(i)` for every
/// `i` up to `0xff_ffff` (where upstream's `i * 256` fits 32 bits), with
/// no overflow for any `i`; at most 255 for `i` below 231.
pub fn ga_compose_gray(i: u32) -> (r: u32)
    ensures
        i <= 0xff_ffff ==> r == spec_ga_compose_gray(i),
        i < 231 ==> r <= 255,
{
    let n = i as u64 * 256 + 115;
    assert(i <= 0xff_ffff ==> n / 231 <= u32::MAX) by (nonlinear_arith)
        requires
            n == i * 256 + 115,
    ;
    assert(i < 231 ==> n / 231 <= 255) by (nonlinear_arith)
        requires
            n == i * 256 + 115,
    ;
    #[allow(clippy::cast_possible_truncation)]  // exact up to `0xff_ffff`
    let r = (n / 231) as u32;
    r
}

/// The RGB-to-gray plan's choice of map (pngread.c): the file-gamma gray
/// map, with its data in `P_FILE`, for an input with alpha and a gamma that
/// is not sRGB's.
pub open spec fn spec_rgb_gray_file_map(input_alpha: bool, g: i32) -> bool {
    input_alpha && spec_gamma_not_srgb(g)
}

/// Whether the RGB-to-gray plan uses the file-gamma gray map.
///
/// Verified (verus/theorems/RG1.md): `spec_rgb_gray_file_map`, for every
/// argument.
pub fn rgb_gray_file_map(input_alpha: bool, g: i32) -> (r: bool)
    ensures
        r == spec_rgb_gray_file_map(input_alpha, g),
{
    input_alpha && gamma_not_srgb(g)
}

/// The 16 bit linear green the RGB-to-gray plan corrects to the file's
/// gamma for a `P_FILE` background: the green for a linear output, else
/// `png_sRGB_table[green]`.
pub open spec fn spec_rgb_gray_file_linear(back_g: u32, linear: bool) -> u32 {
    if linear {
        back_g
    } else {
        srgb::TABLE[(back_g & 0xff) as int] as u32
    }
}

/// The linear green of a `P_FILE` background.
///
/// Verified (verus/theorems/RG1.md): `spec_rgb_gray_file_linear`, at most
/// 65535, for every argument (a green of at most 65535).
pub fn rgb_gray_file_linear(back_g: u32, linear: bool) -> (r: u32)
    requires
        back_g <= 65535,
    ensures
        r == spec_rgb_gray_file_linear(back_g, linear),
        r <= 65535,
{
    if linear {
        back_g
    } else {
        srgb::to_linear(back_g) as u32
    }
}

/// The RGB-to-gray plan's background for an input with alpha: the gray it
/// gives `png_set_background`, and whether the fence writes an extra entry
/// at that index (the background's green at the output's encoding, alpha
/// 0). For the file-gamma map (`file`) the gray is
/// `PNG_DIV257(png_gamma_16bit_correct(rgb_gray_file_linear(green), g))`
/// with an entry; otherwise it is GS1's substituted gray, with an entry
/// exactly for a linear output.
///
/// Verified (verus/theorems/RG1.md): without `file`, exactly that; with
/// `file`, an entry whose index is at most 255, inside the 256 entry ramp
/// (`correct_16bit` trusted, S-cm3), for every argument (a green of at
/// most 65535).
pub fn rgb_gray_background(back_g: u32, file: bool, linear: bool, g: i32) -> (r: (u32, bool))
    requires
        back_g <= 65535,
    ensures
        !file ==> r == (spec_colormap_gray_background(back_g, linear), linear),
        file ==> r.1 && r.0 <= 255,
        r.1 ==> r.0 <= 255,
{
    if file {
        let v = gamma::correct_16bit(rgb_gray_file_linear(back_g, linear), g) as u32;
        let gray = div257(v);
        assert(spec_div257(v) <= 255) by (nonlinear_arith)
            requires
                v <= 65535,
        ;
        (gray, true)
    } else {
        (colormap_gray_background(back_g, linear), linear)
    }
}

/// The entries `make_ga_colormap` makes (pngread.c).
pub const GA_COLORMAP_ENTRIES: u32 = 256;

/// The entries `make_rgb_colormap` makes (pngread.c).
pub const RGB_COLORMAP_ENTRIES: u32 = 216;

/// Entry `i` of `make_ga_colormap`'s map, as its gray and alpha: 231
/// opaque grays (GC1), a transparent white at 231, then for `a` in 1 to 4
/// and `g` in 0 to 5 the gray `g * 51` at alpha `a * 51`.
pub open spec fn spec_ga_colormap_entry(i: u32) -> (u32, u32) {
    if i < 231 {
        (spec_ga_compose_gray(i) as u32, 255)
    } else if i == 231 {
        (255, 0)
    } else {
        ((((i - 232) % 6) * 51) as u32, ((((i - 232) / 6) + 1) * 51) as u32)
    }
}

/// Entry `i` of the gray-alpha map; the fence makes the entries `0` to
/// `GA_COLORMAP_ENTRIES - 1` in order.
///
/// Verified (verus/theorems/MK1.md): `spec_ga_colormap_entry(i)`, each
/// value at most 255, for every `i` below 256.
pub fn ga_colormap_entry(i: u32) -> (r: (u32, u32))
    requires
        i < GA_COLORMAP_ENTRIES,
    ensures
        r == spec_ga_colormap_entry(i),
        r.0 <= 255,
        r.1 <= 255,
{
    if i < 231 {
        (ga_compose_gray(i), 255)
    } else if i == 231 {
        (255, 0)
    } else {
        let k = i - 232;
        (k % 6 * 51, (k / 6 + 1) * 51)
    }
}

/// Entry `i` of `make_rgb_colormap`'s 6x6x6 cube: red `i / 36`, green
/// `i / 6 % 6` and blue `i % 6`, each times 51, opaque.
pub open spec fn spec_rgb_colormap_entry(i: u32) -> (u32, u32, u32) {
    (((i / 36) * 51) as u32, (((i / 6) % 6) * 51) as u32, ((i % 6) * 51) as u32)
}

/// Entry `i` of the RGB cube; the fence makes the entries `0` to
/// `RGB_COLORMAP_ENTRIES - 1` in order, each with alpha 255.
///
/// Verified (verus/theorems/MK1.md): `spec_rgb_colormap_entry(i)`, each
/// channel at most 255, for every `i` below 216.
pub fn rgb_colormap_entry(i: u32) -> (r: (u32, u32, u32))
    requires
        i < RGB_COLORMAP_ENTRIES,
    ensures
        r == spec_rgb_colormap_entry(i),
        r.0 <= 255,
        r.1 <= 255,
        r.2 <= 255,
{
    (i / 36 * 51, i / 6 % 6 * 51, i % 6 * 51)
}

/// The half-alpha entries `png_image_read_colormap`'s `RgbAlpha` and
/// `RgbBackground` plans make after the cube (pngread.c).
pub const HALF_ALPHA_ENTRIES: u32 = 27;

/// Level `j` of the half-alpha entries' channels: 0, 127 or 255.
pub open spec fn spec_half_level(j: u32) -> u32 {
    if j == 0 {
        0
    } else if j == 1 {
        127
    } else {
        255
    }
}

/// Half-alpha entry `k`'s red, green and blue: levels `k / 9`, `k / 3 % 3`
/// and `k % 3`, red outermost as upstream's nested loops.
pub open spec fn spec_half_alpha_entry(k: u32) -> (u32, u32, u32) {
    (spec_half_level(k / 9), spec_half_level((k / 3) % 3), spec_half_level(k % 3))
}

/// Level `j` (below 3) of the half-alpha entries' channels.
fn half_level(j: u32) -> (r: u32)
    requires
        j < 3,
    ensures
        r == spec_half_level(j),
        r <= 255,
{
    if j == 0 {
        0
    } else if j == 1 {
        127
    } else {
        255
    }
}

/// Half-alpha entry `k`; the fence makes the entries `0` to
/// `HALF_ALPHA_ENTRIES - 1` in order after the cube.
///
/// Verified (verus/theorems/HA1.md): `spec_half_alpha_entry(k)`, each
/// channel 0, 127 or 255, for every `k` below 27.
pub fn half_alpha_entry(k: u32) -> (r: (u32, u32, u32))
    requires
        k < HALF_ALPHA_ENTRIES,
    ensures
        r == spec_half_alpha_entry(k),
        r.0 <= 255,
        r.1 <= 255,
        r.2 <= 255,
{
    (half_level(k / 9), half_level(k / 3 % 3), half_level(k % 3))
}

/// The mixed entries `png_image_read_colormap`'s `GaCompose` plan makes
/// after its 231 grays and the background entry (pngread.c).
pub const GA_COMPOSE_MIXES: u32 = 24;

/// Mixed entry `k`'s linear gray: `png_sRGB_table[g * 51]` for `g` the
/// inner loop's `k % 6`.
pub open spec fn spec_ga_compose_mix_gray(k: u32) -> u32 {
    srgb::TABLE[((k % 6) * 51) as int] as u32
}

/// Mixed entry `k`'s alpha: `51 * a` for `a` the outer loop's `k / 6 + 1`.
pub open spec fn spec_ga_compose_mix_alpha(k: u32) -> u32 {
    (((k / 6) + 1) * 51) as u32
}

/// Mixed entry `k`'s channels: the gray composed over each background
/// channel at the alpha, in sRGB (`compose`, CC1).
pub open spec fn spec_ga_compose_mix(k: u32, back: (u32, u32, u32)) -> (u32, u32, u32) {
    let f = spec_ga_compose_mix_gray(k);
    let a = spec_ga_compose_mix_alpha(k);
    (
        spec_from_linear(spec_mix(f, back.0, a) as u32) as u32,
        spec_from_linear(spec_mix(f, back.1, a) as u32) as u32,
        spec_from_linear(spec_mix(f, back.2, a) as u32) as u32,
    )
}

/// Mixed entry `k` of the `GaCompose` map over the linear background
/// `back`; the fence makes the entries `0` to `GA_COMPOSE_MIXES - 1` in
/// order, opaque, after the background entry.
///
/// Verified (verus/theorems/GX1.md): `spec_ga_compose_mix(k, back)`, each
/// channel at most 255, with `compose`'s premises met (a 16 bit gray and
/// an 8 bit alpha), for every `k` below 24 and every 16 bit background.
pub fn ga_compose_mix(k: u32, back: (u32, u32, u32)) -> (r: (u32, u32, u32))
    requires
        k < GA_COMPOSE_MIXES,
        back.0 <= 65535,
        back.1 <= 65535,
        back.2 <= 65535,
    ensures
        r == spec_ga_compose_mix(k, back),
        r.0 <= 255,
        r.1 <= 255,
        r.2 <= 255,
{
    // `k % 6 * 51` is at most 255, its own low byte.
    let g = k % 6 * 51;
    assert(g & 0xff == g) by (bit_vector)
        requires
            g <= 255,
    ;
    let gray = srgb::to_linear(g) as u32;
    let alpha = (k / 6 + 1) * 51;
    (
        compose(gray, back.0, alpha, false),
        compose(gray, back.1, alpha, false),
        compose(gray, back.2, alpha, false),
    )
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// The fence's earlier `read_direct` choices, as a plan.
    fn direct_fence(
        mut format: u32,
        base_format: u32,
        srgb16: bool,
        gamma_insignificant: bool,
        interlaced: bool,
        has_background: bool,
        little_endian: bool,
    ) -> DirectPlan {
        let linear = format & FORMAT_LINEAR != 0;
        let mut p = DirectPlan {
            input: DirectInput {
                gray_to_rgb: false,
                rgb_to_gray: false,
                local_background: false,
                input_gamma_linear: false,
            },
            output_linear: linear,
            mode: 0,
            local_background: 0,
            expand_16: false,
            scale_16: false,
            local_scale: false,
            strip_alpha: false,
            set_background: false,
            local_compose: false,
            add_alpha: false,
            add_alpha_first: false,
            bgr: false,
            swap_alpha: false,
            swap: false,
            format: 0,
            change: 0,
        };
        let mut do_local_background = 0u8;
        let mut change = format ^ base_format;
        if change & FORMAT_COLOR != 0 {
            if format & FORMAT_COLOR != 0 {
                p.input.gray_to_rgb = true;
            } else {
                if base_format & FORMAT_ALPHA != 0 {
                    do_local_background = 1;
                    p.input.local_background = true;
                }
                p.input.rgb_to_gray = true;
            }
            change &= !FORMAT_COLOR;
        }
        p.input.input_gamma_linear = base_format & FORMAT_LINEAR != 0 && !srgb16;
        let mut mode = if linear && base_format & FORMAT_ALPHA != 0 {
            ALPHA_STANDARD
        } else {
            ALPHA_PNG
        };
        if change & FORMAT_ASSOCIATED_ALPHA != 0 {
            mode = ALPHA_OPTIMIZED;
            change &= !FORMAT_ASSOCIATED_ALPHA;
        }
        if do_local_background != 0 {
            if gamma_insignificant {
                do_local_background = 0;
            } else if mode == ALPHA_STANDARD {
                do_local_background = 2;
                mode = ALPHA_PNG;
            }
        }
        if change & FORMAT_LINEAR != 0 {
            if linear {
                p.expand_16 = true;
            } else {
                p.scale_16 = true;
                p.local_scale = interlaced;
            }
            change &= !FORMAT_LINEAR;
        }
        if change & FORMAT_ALPHA != 0 {
            if base_format & FORMAT_ALPHA != 0 {
                if do_local_background != 0 {
                    do_local_background = 2;
                } else if linear {
                    p.strip_alpha = true;
                } else if has_background {
                    p.set_background = true;
                } else {
                    p.local_compose = true;
                    mode = ALPHA_OPTIMIZED;
                }
            } else {
                p.add_alpha = true;
                if format & FORMAT_AFIRST != 0 {
                    change &= !FORMAT_AFIRST;
                    p.add_alpha_first = true;
                }
            }
            change &= !FORMAT_ALPHA;
        }
        p.mode = mode;
        if change & FORMAT_BGR != 0 {
            if format & FORMAT_COLOR != 0 {
                p.bgr = true;
            } else {
                format &= !FORMAT_BGR;
            }
            change &= !FORMAT_BGR;
        }
        if change & FORMAT_AFIRST != 0 {
            if format & FORMAT_ALPHA != 0 {
                p.swap_alpha = do_local_background != 2;
            } else {
                format &= !FORMAT_AFIRST;
            }
            change &= !FORMAT_AFIRST;
        }
        p.swap = linear && little_endian;
        p.local_background = do_local_background;
        p.format = format;
        p.change = change;
        p
    }

    #[test]
    fn memory_sink_is_the_fences() {
        // The fence's earlier `memory_write` and result test, with
        // wrapping arithmetic where it computed `ob + len` unchecked (its
        // guards kept those sums in range).
        const N: [usize; 9] = [
            0,
            1,
            2,
            255,
            4096,
            usize::MAX - 2,
            usize::MAX - 1,
            usize::MAX,
            77,
        ];
        let mut seen = [false; 3];
        for ob in N {
            for len in N {
                for memory_bytes in N {
                    for has_memory in [false, true] {
                        let earlier = if len <= usize::MAX - ob {
                            if len > 0 && memory_bytes >= ob.wrapping_add(len) && has_memory {
                                SinkStep::Store(ob.wrapping_add(len))
                            } else {
                                SinkStep::Count(ob.wrapping_add(len))
                            }
                        } else {
                            SinkStep::TooBig
                        };
                        let now = sink_step(ob, len, memory_bytes, has_memory);
                        assert_eq!(now, earlier, "{ob} {len} {memory_bytes} {has_memory}");
                        seen[match now {
                            SinkStep::TooBig => 0,
                            SinkStep::Count(_) => 1,
                            SinkStep::Store(_) => 2,
                        }] = true;
                        assert_eq!(
                            sink_overrun(has_memory, ob, memory_bytes),
                            has_memory && ob > memory_bytes
                        );
                    }
                }
            }
        }
        assert_eq!(seen, [true; 3]);
    }

    #[test]
    fn local_row_len_is_the_product() {
        for width in [0u32, 1, 2, 7, 0x7fff_ffff, u32::MAX] {
            for channels in [0usize, 1, 3, 4, usize::MAX / 2, usize::MAX] {
                for alpha in [false, true] {
                    for wide in [false, true] {
                        let want = (u128::from(width)
                            * (channels as u128 + u128::from(alpha))
                            * if wide { 2 } else { 1 })
                        .try_into()
                        .ok();
                        assert_eq!(local_row_len(width, channels, alpha, wide), want);
                    }
                }
            }
        }
        // The fence's earlier sizes, for the channel counts it passes.
        for width in [0u32, 1, 2, 7, 0x7fff_ffff, u32::MAX] {
            let w = width as usize;
            for channels in [1usize, 3] {
                assert_eq!(
                    local_row_len(width, channels, true, true),
                    Some(w * (channels + 1) * 2)
                );
                for alpha in [false, true] {
                    assert_eq!(
                        local_row_len(width, channels, alpha, false),
                        Some(w * (channels + usize::from(alpha)))
                    );
                }
            }
        }
    }

    #[test]
    fn pass_columns_are_the_fences() {
        // The fence's earlier walks: `x` from the pass's first column by its
        // step while below `width` (times the bytes of a pixel, `w`).
        let widths = (0u32..=40).chain([255, 256, 257, 0x7fff_ffff, u32::MAX]);
        for width in widths {
            for (interlaced, passes) in [(false, 1usize), (true, 7)] {
                for pass in 0..passes {
                    let (start, step, _, _) = pass_geometry(interlaced, pass);
                    let columns = pass_columns(interlaced, pass, width);
                    let expect_count = if interlaced {
                        crate::interlace::pass_width(width, pass) as usize
                    } else {
                        width as usize
                    };
                    assert_eq!(columns.count(), expect_count, "{width} {interlaced} {pass}");
                    for w in [1usize, 2, 3, 4] {
                        // The first and last few pixels, and one past.
                        let ks = (0..expect_count.min(20))
                            .chain(expect_count.saturating_sub(3)..expect_count + 2);
                        for k in ks {
                            let x = start + k * step;
                            let want = if x < width as usize {
                                Some(x * w)
                            } else {
                                None
                            };
                            let got = columns.at(k, w);
                            assert_eq!(got, want, "{width} {interlaced} {pass} {k} {w}");
                            if let Some(a) = got {
                                assert!(a + w <= width as usize * w);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn pass_cursor_is_at() {
        // The cursor gives `at(0, w)`, `at(1, w)`, ... `at(count - 1, w)`,
        // then nothing.
        let widths = (0u32..=40).chain([255, 256, 257, 4096]);
        for width in widths {
            for (interlaced, passes) in [(false, 1usize), (true, 7)] {
                for pass in 0..passes {
                    let columns = pass_columns(interlaced, pass, width);
                    for w in [1usize, 2, 3, 4] {
                        let mut cursor = columns.cursor(w).expect("fits");
                        for k in 0..columns.count() {
                            assert_eq!(cursor.pixel(), columns.at(k, w), "{width} {pass} {w} {k}");
                        }
                        assert_eq!(cursor.pixel(), None, "{width} {interlaced} {pass} {w}");
                        assert_eq!(cursor.pixel(), None);
                    }
                }
            }
        }
        // A row or a stride past `usize::MAX` has no cursor.
        let wide = pass_columns(false, 0, u32::MAX);
        assert!(wide.cursor(usize::MAX / 2).is_none());
        assert!(wide.cursor(1).is_some());
        let one = pass_columns(true, 1, 5);
        assert!(one.cursor(usize::MAX / 4).is_none());
        // The row's `1 * w` fits, but the step of 8 times `w` does not.
        let narrow = pass_columns(true, 0, 1);
        assert_eq!(narrow.count(), 1);
        assert!(narrow.cursor(usize::MAX / 4).is_none());
        assert!(narrow.cursor(usize::MAX / 8).is_some());
        let empty = pass_columns(true, 1, 0);
        let mut none = empty.cursor(usize::MAX / 8).expect("fits");
        assert_eq!(none.pixel(), None);
    }

    /// MR1's in-place mapping, with the fence's store through the pass
    /// cursor, against the fence's earlier `map_pixels`: from the pass's
    /// first column by its step while below `width`, the next `n` bytes of
    /// the local row through the mode's index; nothing for another mode;
    /// and nothing at all when the local row is short.
    #[test]
    #[allow(clippy::cast_possible_truncation)] // test patterns, masked to a byte
    fn map_rows_are_the_fences() {
        fn index(mode: u32, p: &[u8]) -> u8 {
            match mode {
                1 => ga_index(p[0], p[1]),
                2 => trans_index(p[0], p[1]),
                3 => rgb_index(u32::from(p[0]), u32::from(p[1]), u32::from(p[2])),
                _ => rgb_alpha_index(p[0], p[1], p[2], p[3]),
            }
        }
        let widths = (0u32..=33).chain([255, 256, 257]);
        for width in widths {
            let w = width as usize;
            for (interlaced, passes) in [(false, 1usize), (true, 7)] {
                for pass in 0..passes {
                    let (start, step, _, _) = pass_geometry(interlaced, pass);
                    let columns = pass_columns(interlaced, pass, width);
                    for mode in 0u32..=5 {
                        let n = match mode {
                            1 | 2 => 2,
                            3 => 3,
                            4 => 4,
                            _ => 0,
                        };
                        let row: Vec<u8> = (0..w * 4 + 3)
                            .map(|i| (i * 89 + w * 7 + pass) as u8)
                            .collect();
                        let first: Vec<u8> = (0..w + 2).map(|i| (i * 13 + 1) as u8).collect();
                        let mut want = first.clone();
                        if n > 0 {
                            let (mut x, mut inpos) = (start, 0);
                            while x < w {
                                want[x] = index(mode, &row[inpos..inpos + n]);
                                inpos += n;
                                x += step;
                            }
                        }
                        let count = columns.count();
                        // The fence: map in place, then index `k` to the
                        // cursor's `k`th column.
                        let mut local = row.clone();
                        let ok = map_indices(mode, &mut local, count);
                        assert_eq!(ok, n > 0, "{width} {pass} {mode}");
                        let mut got = first.clone();
                        if ok {
                            let mut pixels = columns.cursor(1).expect("fits");
                            let mut k = 0;
                            while let Some(x) = pixels.pixel() {
                                got[x] = local[k];
                                k += 1;
                            }
                            assert_eq!(k, count);
                            // The bytes past the indices are kept.
                            assert_eq!(local[count..], row[count..]);
                        } else {
                            assert_eq!(local, row);
                        }
                        assert_eq!(got, want, "{width} {interlaced} {pass} {mode}");
                        // The exact size, and one byte short, which maps
                        // nothing.
                        if n > 0 {
                            let mut exact = row[..count * n].to_vec();
                            assert!(map_indices(mode, &mut exact, count));
                            assert_eq!(exact[..count], local[..count]);
                            if count > 0 {
                                let mut short = row[..count * n - 1].to_vec();
                                assert!(!map_indices(mode, &mut short, count));
                                assert_eq!(short, row[..count * n - 1]);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn alpha_pixels_are_the_fences() {
        // The fence's earlier arithmetic: `channels` 3 with COLOR, else 1;
        // `(aindex, first)` `(0, 1)` with AFIRST, else `(channels, 0)`; pixel
        // `x` at `x * (channels + 1)` for `x` below `width`.
        let formats = (0..256u32).chain([0x100, 0x8000_0077]);
        let widths = (0u32..=12).chain([255, 256, 0x7fff_ffff, u32::MAX]);
        for format in formats {
            let channels = if format & FORMAT_COLOR != 0 {
                3usize
            } else {
                1
            };
            let (aindex, first) = if format & FORMAT_AFIRST != 0 {
                (0usize, 1usize)
            } else {
                (channels, 0)
            };
            for width in widths.clone() {
                let pixels = alpha_pixels(format, width);
                assert_eq!(pixels.channels(), channels, "{format:#x}");
                let w = width as usize;
                let row = w * (channels + 1);
                let xs = (0..w.min(20)).chain(w.saturating_sub(3)..w + 2);
                for x in xs {
                    let got = pixels.at(x);
                    if x < w {
                        let base = x * (channels + 1);
                        assert_eq!(
                            got,
                            Some((base + aindex, base + first)),
                            "{format:#x} {width} {x}"
                        );
                        let (a, c) = got.unwrap_or_default();
                        assert!(a < row && c + channels <= row);
                        assert!(a + 1 == c || c + channels == a);
                    } else {
                        assert_eq!(got, None, "{format:#x} {width} {x}");
                    }
                }
            }
        }
    }

    #[test]
    fn direct_plan_is_the_fences() {
        // Every format of the low eight flag bits, plus a high bit, against
        // every file format (`png_image_format` gives ALPHA, COLOR and
        // LINEAR only), and every flag.
        let formats = (0..256u32).chain([0x100, 0x8000_0077]);
        for format in formats {
            for base_format in 0..8u32 {
                for bits in 0..32u32 {
                    let args = (
                        bits & 1 != 0,
                        bits & 2 != 0,
                        bits & 4 != 0,
                        bits & 8 != 0,
                        bits & 16 != 0,
                    );
                    let (s, g, i, b, l) = args;
                    let r = direct_plan(format, base_format, s, g, i, b, l);
                    assert_eq!(
                        r,
                        direct_fence(format, base_format, s, g, i, b, l),
                        "{format:#x} {base_format:#x} {bits:#x}"
                    );
                    assert_eq!(r.input, direct_input(format, base_format, s));
                }
            }
        }
    }

    /// The fence's `info_format` check before DI1, as it raised.
    fn direct_info_fence(
        color_type: u8,
        bit_depth: u8,
        transformations: u32,
        filler_after: bool,
        format: u32,
        local_compose: bool,
        local_background: u8,
    ) -> Result<(), DirectInfoRefusal> {
        let mut info_format = 0u32;
        if color_type & 2 != 0 {
            info_format |= FORMAT_COLOR;
        }
        if color_type & 4 != 0 {
            if !local_compose && (local_background != 2 || format & FORMAT_ALPHA != 0) {
                info_format |= FORMAT_ALPHA;
            }
        } else if local_compose {
            return Err(DirectInfoRefusal::AlphaLost);
        }
        if format & FORMAT_ASSOCIATED_ALPHA != 0 {
            info_format |= FORMAT_ASSOCIATED_ALPHA;
        }
        if bit_depth == 16 {
            info_format |= FORMAT_LINEAR;
        }
        if transformations & flag::BGR != 0 {
            info_format |= FORMAT_BGR;
        }
        if local_background == 2 && format & FORMAT_AFIRST != 0 {
            info_format |= FORMAT_AFIRST;
        }
        let swap = transformations & flag::SWAP_ALPHA != 0
            || (transformations & flag::ADD_ALPHA != 0 && !filler_after);
        if swap {
            if local_background == 2 {
                return Err(DirectInfoRefusal::UnexpectedSwap);
            }
            info_format |= FORMAT_AFIRST;
        }
        if info_format != format {
            return Err(DirectInfoRefusal::Invalid);
        }
        Ok(())
    }

    #[test]
    fn direct_info_check_is_the_fences() {
        // Every format of the low eight flag bits plus two with high bits,
        // every colour type bit pattern 0 to 7, bit depths 8 and 16 and two
        // others, the three transformation bits with a neighbour, and every
        // value of the local choices.
        let formats = (0..256u32).chain([0x100, 0x8000_0077]);
        let t_bits = [flag::BGR, flag::SWAP_ALPHA, flag::ADD_ALPHA, 0x2];
        let mut ok = 0u32;
        for format in formats {
            for color_type in 0..8u8 {
                for bit_depth in [1u8, 8, 15, 16] {
                    for t in 0..16usize {
                        let mut transformations = 0u32;
                        for (k, bit) in t_bits.iter().enumerate() {
                            if t & (1 << k) != 0 {
                                transformations |= bit;
                            }
                        }
                        for bits in 0..16u8 {
                            let filler_after = bits & 1 != 0;
                            let local_compose = bits & 2 != 0;
                            let local_background = bits >> 2;
                            let r = direct_info_check(
                                color_type,
                                bit_depth,
                                transformations,
                                filler_after,
                                format,
                                local_compose,
                                local_background,
                            );
                            assert_eq!(
                                r,
                                direct_info_fence(
                                    color_type,
                                    bit_depth,
                                    transformations,
                                    filler_after,
                                    format,
                                    local_compose,
                                    local_background,
                                ),
                                "{format:#x} {color_type} {bit_depth} {transformations:#x} {bits:#x}"
                            );
                            if r.is_ok() {
                                ok += 1;
                            }
                        }
                    }
                }
            }
        }
        // The check accepts some combinations: the test is not vacuous.
        assert!(ok > 0);
    }

    /// `spec_direct_row_bytes`, written out.
    fn direct_row(width: u32, format: u32, color_type: u8) -> usize {
        let color = if format & FORMAT_COLOR != 0 { 3 } else { 1 };
        let alpha = usize::from(color_type & 4 != 0);
        let size = if format & FORMAT_LINEAR != 0 { 2 } else { 1 };
        width as usize * (color + alpha) * size
    }

    #[test]
    fn the_direct_reads_transforms_give_the_direct_row_bytes() {
        // DL1's oracle: for every IHDR colour type and bit depth, every
        // subset of the transforms png_image_read_direct can set on top of
        // expand, with and without transparency, `transform_info` (RT5, the
        // producer) gives a `rowbytes` that is `spec_direct_row_bytes`
        // wherever DI1's check accepts the format.
        let shapes: &[(u8, &[u8])] = &[
            (0, &[1, 2, 4, 8, 16]),
            (2, &[8, 16]),
            (3, &[1, 2, 4, 8]),
            (4, &[8, 16]),
            (6, &[8, 16]),
        ];
        let optional = [
            flag::EXPAND_16,
            flag::SCALE_16,
            flag::STRIP_ALPHA,
            flag::GRAY_TO_RGB,
            flag::RGB_TO_GRAY,
            flag::ADD_ALPHA | flag::FILLER,
            flag::BGR,
            flag::SWAP_ALPHA,
            flag::EXPAND_TRNS,
        ];
        let mut ok = 0u32;
        for &(color_type, depths) in shapes {
            for &bit_depth in depths {
                for num_trans in [0u16, 1] {
                    for set in 0..(1usize << optional.len()) {
                        let mut flags = flag::EXPAND;
                        for (k, bit) in optional.iter().enumerate() {
                            if set & (1 << k) != 0 {
                                flags |= bit;
                            }
                        }
                        for width in [1u32, 3, 1000] {
                            let mut shape = crate::rtran::Shape {
                                width,
                                color_type,
                                bit_depth,
                                channels: 0,
                                pixel_depth: 0,
                                rowbytes: 0,
                                num_trans,
                            };
                            assert!(
                                crate::rtran::transform_info(
                                    flags,
                                    num_trans,
                                    true,
                                    (0, 0),
                                    false,
                                    &mut shape
                                )
                                .is_ok()
                            );
                            for format in 0..128u32 {
                                for bits in 0..16u8 {
                                    let filler_after = bits & 1 != 0;
                                    let local_compose = bits & 2 != 0;
                                    let local_background = bits >> 2;
                                    if direct_info_check(
                                        shape.color_type,
                                        shape.bit_depth,
                                        flags,
                                        filler_after,
                                        format,
                                        local_compose,
                                        local_background,
                                    )
                                    .is_err()
                                    {
                                        continue;
                                    }
                                    ok += 1;
                                    assert_eq!(
                                        shape.rowbytes,
                                        direct_row(width, format, shape.color_type),
                                        "ct {color_type} bd {bit_depth} nt {num_trans} flags {flags:#x} format {format:#x} bits {bits:#x} width {width}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(ok > 0);
    }

    // Upstream's macros and functions, written out in 32 bit arithmetic as
    // the C has them (and as the fence had them).
    fn c_div51(v: u32) -> u32 {
        (v * 5 + 130) >> 8
    }

    fn c_div257(v: u32) -> u32 {
        (v * 255 + 32895) >> 16
    }

    fn c_unpremultiply(component: u32, alpha: u32, reciprocal: u32) -> u8 {
        if component >= alpha || alpha < 128 {
            return 255;
        }
        if component > 0 {
            let c = if alpha < 65407 {
                (component * reciprocal + 64) >> 7
            } else {
                component * 255
            };
            srgb::from_linear(c)
        } else {
            0
        }
    }

    #[test]
    fn index_macros_are_upstreams() {
        for v in 0..=0xffff {
            assert_eq!(div51(v), c_div51(v));
            assert_eq!(div257(v), c_div257(v));
        }
        for r in (0..=255).step_by(5) {
            for g in (0..=255).step_by(17) {
                for b in 0..=255 {
                    let want = (6 * (6 * c_div51(r) + c_div51(g)) + c_div51(b)) & 0xff;
                    assert_eq!(u32::from(rgb_index(r, g, b)), want);
                }
            }
        }
        // The cube's corners.
        assert_eq!(rgb_index(0, 0, 0), 0);
        assert_eq!(rgb_index(255, 255, 255), 215);
        // Values past 8 bits keep the formula, without wrapping.
        assert_eq!(div51(u32::MAX), 83_886_080);
        assert_eq!(div257(u32::MAX), 16_711_680);
    }

    #[test]
    fn gamma_not_srgb_is_upstreams() {
        // 45455 is sRGB's 1/2.2; within 5000 of 1.0 after * 2.2 is not
        // significant.
        assert!(!gamma_not_srgb(45455));
        assert!(!gamma_not_srgb(0));
        assert!(!gamma_not_srgb(999));
        assert!(!gamma_not_srgb(10_000_001));
        assert!(gamma_not_srgb(100_000));
        assert!(gamma_not_srgb(1_000));
        assert!(gamma_not_srgb(10_000_000));
        for g in [43_181, 43_182, 47_727, 47_728, 50_000] {
            let want = !(95_000..=105_000).contains(&((g * 11 + 2) / 5));
            assert_eq!(gamma_not_srgb(g), want, "{g}");
        }
    }

    #[test]
    fn background_colours_truncate_to_16_bits() {
        let c = colour(0x1_2345, 0x6789, 0xffff_abcd);
        assert_eq!(
            (c.index, c.red, c.green, c.blue, c.gray),
            (0, 0x2345, 0x6789, 0xabcd, 0x6789)
        );
        let g = gray_colour(0x10_0001);
        assert_eq!((g.index, g.red, g.green, g.blue, g.gray), (0, 1, 1, 1, 1));
    }

    #[test]
    fn pixel_layout_is_pngs_macros() {
        for format in 0..32u32 {
            let colormap = format & 8 != 0;
            assert_eq!(
                pixel_channels(format),
                if colormap { 1 } else { (format & 3) + 1 }
            );
            assert_eq!(
                pixel_component_size(format),
                if colormap { 1 } else { ((format & 4) >> 2) + 1 }
            );
        }
    }

    #[test]
    fn pass_geometry_is_adam7() {
        let want = [
            (0, 8, 0, 8),
            (4, 8, 0, 8),
            (0, 4, 4, 8),
            (2, 4, 0, 4),
            (0, 2, 2, 4),
            (1, 2, 0, 2),
            (0, 1, 1, 2),
        ];
        for (pass, w) in want.iter().enumerate() {
            assert_eq!(pass_geometry(true, pass), *w);
            assert_eq!(pass_geometry(false, pass), (0, 1, 0, 1));
        }
    }

    // The fence's earlier `colormap_compose` after the decoding.
    fn c_compose(f: u32, b: u32, alpha: u32, linear: bool) -> u32 {
        let mut f = f * alpha + b * (255 - alpha);
        if linear {
            f *= 257;
            f += f >> 16;
            f = (f + 32768) >> 16;
        } else {
            f = u32::from(srgb::from_linear(f));
        }
        f
    }

    #[test]
    fn decode_is_the_fences() {
        // The fence's earlier match, for the known encodings.
        let c_decode = |value: u32, encoding: i32, g: i32| match encoding {
            P_FILE => Some(u32::from(gamma::correct_16bit(value * 257, g))),
            P_SRGB => Some(u32::from(srgb::TABLE[(value & 0xff) as usize])),
            P_LINEAR => Some(value),
            P_LINEAR8 => Some(value * 257),
            _ => None,
        };
        for g in [gamma::FP_1, 45_455, 220_000] {
            for value in 0..=255u32 {
                for encoding in [P_FILE, P_SRGB, P_LINEAR, P_LINEAR8] {
                    let r = decode(value, encoding, g);
                    assert_eq!(r, c_decode(value, encoding, g), "{value} {encoding} {g}");
                    assert!(r.is_some_and(|v| v <= 65535));
                }
            }
        }
        for value in (0..=65535u32).step_by(97).chain([65535]) {
            assert_eq!(decode(value, P_LINEAR, 0), Some(value));
            // sRGB takes the low byte, whatever the width.
            assert_eq!(
                decode(value, P_SRGB, 0),
                Some(u32::from(srgb::TABLE[(value & 0xff) as usize]))
            );
        }
        for encoding in [P_NOTSET, 5, -1] {
            assert_eq!(decode(7, encoding, gamma::FP_1), None);
        }
    }

    #[test]
    fn gray_is_the_fences() {
        // The fence's earlier arithmetic in create_colormap_entry.
        let c_gray = |red: u32, green: u32, blue: u32, linear: bool| {
            let mut y = 6968 * red + 23434 * green + 2366 * blue;
            if linear {
                y = (y + 16384) >> 15;
            } else {
                y = (y + 128) >> 8;
                y *= 255;
                y = u32::from(srgb::from_linear((y + 64) >> 7));
            }
            y
        };
        let values: Vec<u32> = (0..=65535u32)
            .step_by(2053)
            .chain([1, 127, 128, 255, 256, 32767, 32768, 65534, 65535])
            .collect();
        for &r in &values {
            for &g in &values {
                for &b in &values {
                    for linear in [false, true] {
                        let y = gray(r, g, b, linear);
                        assert_eq!(y, c_gray(r, g, b, linear), "{r} {g} {b} {linear}");
                        assert!(y <= if linear { 65535 } else { 255 });
                    }
                }
            }
        }
        // White: the coefficients sum to 32768.
        assert_eq!(gray(65535, 65535, 65535, true), 65535);
        assert_eq!(gray(65535, 65535, 65535, false), 255);
    }

    #[test]
    fn composite_and_blend_are_the_fences() {
        // The fence's earlier arithmetic in simplified_read, over every
        // byte triple.
        let t = |v: u8| u32::from(srgb::TABLE[usize::from(v)]);
        for alpha in 0..=255u8 {
            let a = u32::from(alpha);
            for c in 0..=255u8 {
                for cur in 0..=255u8 {
                    let mut l = u32::from(c) * (257 * 255);
                    l += (255 - a) * t(cur);
                    let l = srgb::from_linear(l.min(255 * 65535));
                    assert_eq!(composite_linear(c, alpha, cur), l, "{c} {alpha} {cur}");
                    let p = (u32::from(c) + ((255 - a) * u32::from(cur) + 127) / 255).min(255);
                    assert_eq!(u32::from(composite_premultiplied(c, alpha, cur)), p);
                    let b = srgb::from_linear(t(c) * a + t(cur) * (255 - a));
                    assert_eq!(blend(c, alpha, cur), b, "{c} {alpha} {cur}");
                }
            }
        }
    }

    #[test]
    fn composite_channel_is_the_fences() {
        // read_composite's channel before CQ1: the component kept for an
        // opaque alpha (the row's byte not read: any value here), else the
        // linear or premultiplied composite.
        for optimize in [false, true] {
            for alpha in 1..=255u8 {
                for c in 0..=255u8 {
                    for cur in 0..=255u8 {
                        let mut component = c;
                        if alpha < 255 {
                            component = if optimize {
                                composite_linear(component, alpha, cur)
                            } else {
                                composite_premultiplied(component, alpha, cur)
                            };
                        }
                        let current = if alpha < 255 { cur } else { 0 };
                        assert_eq!(
                            composite_channel(c, alpha, current, optimize),
                            component,
                            "{optimize} {c} {alpha} {cur}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn compose_is_the_fences() {
        let values: Vec<u32> = (0..=65535u32)
            .step_by(1031)
            .chain([1, 254, 255, 256, 32767, 32768, 65534, 65535])
            .collect();
        for &f in &values {
            for &b in &values {
                for alpha in 0..=255u32 {
                    for linear in [false, true] {
                        let r = compose(f, b, alpha, linear);
                        assert_eq!(r, c_compose(f, b, alpha, linear), "{f} {b} {alpha}");
                        assert!(r <= if linear { 65535 } else { 255 });
                    }
                }
            }
        }
        // The linear peak: both 65535 at any alpha.
        assert_eq!(compose(65535, 65535, 128, true), 65535);
        assert_eq!(compose(65535, 65535, 128, false), 255);
    }

    #[test]
    fn unpremultiply_is_upstreams() {
        for alpha in 1..=0xffffu32 {
            let reciprocal = unp_reciprocal(alpha);
            assert_eq!(
                reciprocal,
                ((((0xffff * 0xff) << 7) + (alpha >> 1)) / alpha)
            );
            if alpha % 97 == 0 || !(300..=65300).contains(&alpha) {
                for component in (0..=alpha + 1).step_by(1 + (alpha as usize) / 512) {
                    assert_eq!(
                        unpremultiply(component, alpha, reciprocal),
                        c_unpremultiply(component, alpha, reciprocal),
                        "{component} {alpha}"
                    );
                }
                assert_eq!(
                    unpremultiply(alpha - 1, alpha, reciprocal),
                    c_unpremultiply(alpha - 1, alpha, reciprocal)
                );
            }
        }
        // The write path passes 0 when the alpha byte is 0 or 255.
        assert_eq!(unpremultiply(100, 128, 0), c_unpremultiply(100, 128, 0));
        assert_eq!(
            unpremultiply(65000, 65500, 0),
            c_unpremultiply(65000, 65500, 0)
        );
    }

    // The fence's earlier `file_format`.
    fn c_file_format(color_type: u8, bit_depth: u8, num_trans: u16) -> u32 {
        let mut format = 0;
        if color_type & 2 != 0 {
            format |= FORMAT_COLOR;
        }
        if color_type & 4 != 0 || num_trans > 0 {
            format |= FORMAT_ALPHA;
        }
        if bit_depth == 16 {
            format |= FORMAT_LINEAR;
        }
        if color_type & 1 != 0 {
            format |= FORMAT_COLORMAP;
        }
        format
    }

    #[test]
    fn file_format_is_the_fences() {
        for color_type in 0..=u8::MAX {
            for bit_depth in 0..=u8::MAX {
                for num_trans in [0, 1, 2, 255, 256, u16::MAX] {
                    assert_eq!(
                        file_format(color_type, bit_depth, num_trans),
                        c_file_format(color_type, bit_depth, num_trans),
                        "{color_type} {bit_depth} {num_trans}"
                    );
                }
            }
        }
    }

    // The fence's earlier `is_not_srgb`, over the same arguments.
    fn c_is_not_srgb(seen: Seen, xy: &Chromaticities) -> bool {
        if seen.has(Known::Cicp) || seen.has(Known::Mdcv) {
            return !matches_srgb(xy);
        }
        if seen.has(Known::Srgb) {
            return false;
        }
        if seen.has(Known::Chrm) {
            return !matches_srgb(xy);
        }
        false
    }

    #[test]
    fn is_not_srgb_is_the_fences() {
        let srgb = Chromaticities {
            white_x: 31270,
            white_y: 32900,
            red_x: 64000,
            red_y: 33000,
            green_x: 30000,
            green_y: 60000,
            blue_x: 15000,
            blue_y: 6000,
        };
        let other = Chromaticities {
            red_x: 70000,
            ..srgb
        };
        let chunks = [
            Known::Cicp,
            Known::Mdcv,
            Known::Srgb,
            Known::Chrm,
            Known::Gama,
        ];
        for mask in 0..32u32 {
            let mut seen = Seen::empty();
            for (bit, k) in chunks.iter().enumerate() {
                if mask & (1 << bit) != 0 {
                    seen.add(*k);
                }
            }
            for xy in [srgb, other, Chromaticities::default()] {
                assert_eq!(
                    is_not_srgb(seen, &xy),
                    c_is_not_srgb(seen, &xy),
                    "{mask} {xy:?}"
                );
            }
        }
        // Upstream's order: an sRGB chunk does not hide a cICP's primaries,
        // and it does hide a cHRM's.
        let mut seen = Seen::empty();
        seen.add(Known::Srgb);
        seen.add(Known::Chrm);
        assert!(!is_not_srgb(seen, &other));
        seen.add(Known::Cicp);
        assert!(is_not_srgb(seen, &other));
    }

    #[test]
    fn header_fields_are_the_fences() {
        // The fence's read_header before HD1.
        fn fence_entries(color_type: u8, bit_depth: u8, num_palette: u16) -> u32 {
            let entries = match color_type {
                0 => 1u32 << bit_depth.min(31),
                3 => u32::from(num_palette),
                _ => 256,
            };
            entries.min(256)
        }
        for color_type in 0..=255u8 {
            for bit_depth in 0..=255u8 {
                for num_palette in [0u16, 1, 2, 16, 255, 256, 257, 1000, u16::MAX] {
                    let got = header_colormap_entries(color_type, bit_depth, num_palette);
                    assert_eq!(
                        got,
                        fence_entries(color_type, bit_depth, num_palette),
                        "{color_type} {bit_depth} {num_palette}"
                    );
                }
            }
        }
        // Upstream's values for valid headers.
        for (bit_depth, want) in [(1u8, 2u32), (2, 4), (4, 16), (8, 256), (16, 256)] {
            assert_eq!(header_colormap_entries(0, bit_depth, 0), want);
        }
        assert_eq!(header_colormap_entries(3, 8, 17), 17);
        assert_eq!(header_colormap_entries(2, 8, 17), 256);
        assert_eq!(header_colormap_entries(6, 16, 0), 256);

        let other = Chromaticities {
            red_x: 70000,
            ..Chromaticities::default()
        };
        for mask in 0..4u32 {
            let mut seen = Seen::empty();
            if mask & 1 != 0 {
                seen.add(Known::Chrm);
            }
            if mask & 2 != 0 {
                seen.add(Known::Srgb);
            }
            for xy in [other, Chromaticities::default()] {
                for format in 0..64u32 {
                    assert_eq!(
                        header_not_srgb(format, seen, &xy),
                        format & FORMAT_COLOR != 0 && is_not_srgb(seen, &xy),
                        "{format} {mask}"
                    );
                }
            }
        }
    }

    #[test]
    fn write_checks_are_the_fences() {
        // The fence's earlier size checks in write_main.
        fn fence(
            format: u32,
            width: u32,
            height: u32,
            row_stride: i32,
        ) -> Result<WriteGeometry, WriteRefusal> {
            let channels = pixel_channels(format);
            if width > 0x7fff_ffff / channels {
                return Err(WriteRefusal::RowStrideTooLarge);
            }
            let png_row_stride = width * channels;
            let row_stride = if row_stride == 0 {
                i32::try_from(png_row_stride).unwrap_or(0)
            } else {
                row_stride
            };
            if row_stride.unsigned_abs() < png_row_stride {
                return Err(WriteRefusal::RowStrideTooSmall);
            }
            if png_row_stride == 0 || height > 0xffff_ffff / png_row_stride {
                return Err(WriteRefusal::ImageTooLarge);
            }
            Ok(WriteGeometry {
                png_row_stride,
                row_stride,
            })
        }
        let sizes = [
            0u32,
            1,
            2,
            3,
            0x1fff_ffff,
            0x2000_0000,
            0x2aaa_aaaa,
            0x2aaa_aaab,
            0x7fff_ffff,
        ];
        let sizes = sizes
            .iter()
            .chain(&[0x8000_0000, 0xffff, 0x10000, 0x10001, u32::MAX]);
        let strides = [
            0i32,
            1,
            -1,
            3,
            -3,
            4,
            -4,
            0x7fff_ffff,
            -0x7fff_ffff,
            i32::MIN,
            i32::MAX,
        ];
        for format in 0..16u32 {
            for &width in sizes.clone() {
                for &height in sizes.clone() {
                    for &row_stride in &strides {
                        assert_eq!(
                            write_geometry(format, width, height, row_stride),
                            fence(format, width, height, row_stride),
                            "{format:#x} {width} {height} {row_stride}"
                        );
                    }
                    let channels = pixel_channels(format);
                    if let Some(s) = width
                        .checked_mul(channels)
                        .and_then(|s| i32::try_from(s).ok())
                    {
                        assert_eq!(
                            write_geometry(format, width, height, s),
                            fence(format, width, height, s)
                        );
                    }
                }
            }
        }
        // The fence's earlier header and transform choices.
        for format in (0..256u32).chain([0x100, 0x8000_0000]) {
            for entries in [0u32, 1, 2, 3, 4, 5, 16, 17, 256, u32::MAX] {
                for bits in 0..4u32 {
                    let (convert, little) = (bits & 1 != 0, bits & 2 != 0);
                    let colormap = format & FORMAT_COLORMAP != 0;
                    let linear = !colormap && format & FORMAT_LINEAR != 0;
                    let write_16bit = linear && !convert;
                    let (bit_depth, color_type) = if colormap {
                        let d = if entries > 16 {
                            8
                        } else if entries > 4 {
                            4
                        } else if entries > 2 {
                            2
                        } else {
                            1
                        };
                        (d, 3)
                    } else {
                        (
                            if write_16bit { 16 } else { 8 },
                            (if format & FORMAT_COLOR != 0 { 2 } else { 0 })
                                + (if format & FORMAT_ALPHA != 0 { 4 } else { 0 }),
                        )
                    };
                    let mut f = format;
                    let mut bgr = false;
                    let mut swap_alpha = false;
                    if f & FORMAT_BGR != 0 {
                        bgr = !colormap && f & FORMAT_COLOR != 0;
                        f &= !FORMAT_BGR;
                    }
                    if f & FORMAT_AFIRST != 0 {
                        swap_alpha = !colormap && f & FORMAT_ALPHA != 0;
                        f &= !FORMAT_AFIRST;
                    }
                    let expected = WriteHeader {
                        colormap,
                        linear,
                        alpha: !colormap && format & FORMAT_ALPHA != 0,
                        write_16bit,
                        bit_depth,
                        color_type,
                        swap: write_16bit && little,
                        bgr,
                        swap_alpha,
                        unsupported: f & !(FORMAT_COLOR
                            | FORMAT_LINEAR
                            | FORMAT_ALPHA
                            | FORMAT_COLORMAP)
                            != 0,
                        // pngwrite.c 2191-2201.
                        walk: match (
                            linear && (format & FORMAT_ALPHA != 0 || convert),
                            write_16bit,
                        ) {
                            (false, _) => RowWalk::Rows,
                            (true, true) => RowWalk::Walk16,
                            (true, false) => RowWalk::Walk8,
                        },
                    };
                    assert_eq!(
                        write_header(format, entries, convert, little),
                        expected,
                        "{format:#x} {entries} {bits}"
                    );
                }
            }
        }
    }

    #[test]
    fn alpha16_is_the_fences() {
        // The fence's earlier arithmetic.
        for a in 0..=65535u16 {
            let alpha = u32::from(a);
            assert_eq!(
                u32::from(alpha_byte(a)),
                ((alpha * 255 + 32895) >> 16).min(255),
                "{a}"
            );
        }
        let values: Vec<u32> = (0..=65535u32)
            .step_by(257)
            .chain([1, 127, 128, 254, 256, 32767, 32768, 65534, 65535])
            .collect();
        for a in 0..=65535u16 {
            let alpha = u32::from(a);
            let reciprocal = if a > 0 && a < 65535 {
                unp_reciprocal16(a)
            } else {
                0
            };
            if a > 0 {
                assert_eq!(unp_reciprocal16(a), ((0xffff << 15) + (alpha >> 1)) / alpha);
            }
            for &v in &values {
                let p = premultiply16(v, alpha);
                assert_eq!(p, (v * alpha + 32767) / 65535, "{v} {a}");
                assert!(p <= v);
                let c = u16::try_from(v).unwrap();
                let expect = if c >= a {
                    65535
                } else if c > 0 && a < 65535 {
                    let calc = v * reciprocal + 16384;
                    u16::try_from(calc >> 15).unwrap()
                } else {
                    c
                };
                assert_eq!(unpremultiply16(c, a, reciprocal), expect, "{c} {a}");
            }
        }
    }

    #[test]
    fn map_indices_are_the_fences() {
        // The fence's earlier arms in read_and_map.
        for gray in 0..=255u8 {
            for alpha in 0..=255u8 {
                let (g, a) = (u32::from(gray), u32::from(alpha));
                let e = if a > 229 {
                    (231 * g + 128) >> 8
                } else if a < 26 {
                    231
                } else {
                    226 + 6 * div51(a) + div51(g)
                };
                assert!(e <= 255);
                assert_eq!(u32::from(ga_index(gray, alpha)), e, "{gray} {alpha}");
                let t = if alpha == 0 {
                    254
                } else if gray != 254 {
                    gray
                } else {
                    255
                };
                assert_eq!(trans_index(gray, alpha), t, "{gray} {alpha}");
            }
        }
        let values: Vec<u8> = (0..=255u8)
            .step_by(17)
            .chain([0x3f, 0x40, 0x7f, 0x80, 0xbf, 0xc0, 0xfe])
            .collect();
        for alpha in 0..=255u8 {
            for &r in &values {
                for &g in &values {
                    for &b in &values {
                        let e = if alpha >= 196 {
                            u32::from(rgb_index(u32::from(r), u32::from(g), u32::from(b)))
                        } else if alpha < 64 {
                            216
                        } else {
                            let mut back_i = 217;
                            for (v, w) in [(r, 9), (g, 3), (b, 1)] {
                                if v & 0x80 != 0 {
                                    back_i += w;
                                }
                                if v & 0x40 != 0 {
                                    back_i += w;
                                }
                            }
                            back_i
                        };
                        let got = rgb_alpha_index(r, g, b, alpha);
                        assert_eq!(u32::from(got), e, "{r} {g} {b} {alpha}");
                        assert!(got <= 243);
                    }
                }
            }
        }
    }

    #[test]
    fn entry_slots_is_the_fences() {
        // The fence's earlier arithmetic in create_colormap_entry.
        let formats = (0..=255u32).chain([0x100, 0x133, 0xffff_ff3f, u32::MAX]);
        for format in formats {
            let afirst = usize::from(format & 0x20 != 0 && format & FORMAT_ALPHA != 0);
            let bgr = if format & 0x10 != 0 { 2usize } else { 0 };
            let channels = ((format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1) as usize;
            let s = entry_slots(format);
            assert_eq!(s.channels, channels, "{format:#x}");
            let mut used = vec![];
            if channels >= 3 {
                if channels == 4 {
                    assert_eq!(s.alpha, if afirst != 0 { 0 } else { 3 });
                    used.push(s.alpha);
                }
                assert_eq!(s.blue, afirst + (2 ^ bgr));
                assert_eq!(s.green, afirst + 1);
                assert_eq!(s.red, afirst + bgr);
                used.extend([s.red, s.green, s.blue]);
            } else {
                if channels == 2 {
                    assert_eq!(s.alpha, 1 ^ afirst);
                    used.push(s.alpha);
                }
                assert_eq!(s.green, afirst);
                used.push(s.green);
            }
            // In the entry, and one sample each.
            assert!(used.iter().all(|&i| i < channels));
            let mut sorted = used.clone();
            sorted.sort_unstable();
            sorted.dedup();
            assert_eq!(sorted.len(), used.len(), "{format:#x}");
        }
    }

    /// The fence's row walk before RW1: the first row and step in `isize`,
    /// row `y` at `first + y * step`, as an offset from the buffer; `None`
    /// where its doubling refused.
    fn old_row_offset(row_stride: i32, linear: bool, height: u32, y: usize) -> Option<isize> {
        let mut step = row_stride as isize;
        if linear {
            step = step.checked_mul(2)?;
        }
        let first = if step < 0 {
            isize::try_from(height.saturating_sub(1))
                .unwrap_or(0)
                .wrapping_mul(step)
                .wrapping_neg()
        } else {
            0
        };
        Some(first.wrapping_add(isize::try_from(y).unwrap_or(0).wrapping_mul(step)))
    }

    #[test]
    fn row_offsets_are_the_fences_rows() {
        let strides = [
            1,
            -1,
            3,
            -3,
            35,
            -35,
            1 << 20,
            -(1 << 20),
            (1 << 30) - 1,
            1 << 30,
            -(1 << 30),
            i32::MAX,
            i32::MIN,
            i32::MIN + 1,
        ];
        for &stride in &strides {
            for linear in [false, true] {
                for height in [1u32, 2, 6, 1000, u32::MAX] {
                    // A 64 bit usize: nothing is refused.
                    let rows = row_offsets(stride, linear, height).expect("64 bit");
                    let last = height as usize - 1;
                    for y in [0, 1, 2, last / 2, last.saturating_sub(1), last] {
                        if y > last {
                            continue;
                        }
                        let old = old_row_offset(stride, linear, height, y).unwrap();
                        let at = rows.at(y).unwrap();
                        // The old walk wrapped past isize::MAX; so does this cast.
                        assert_eq!(at.cast_signed(), old, "{stride} {linear} {height} {y}");
                        assert!(at <= last * rows.step);
                    }
                    assert_eq!(rows.at(height as usize), None);
                    assert_eq!(rows.at(usize::MAX), None);
                }
            }
        }
        // Bottom up: row 0 is the last in memory, the last row at 0.
        let up = row_offsets(-10, true, 4).unwrap();
        assert_eq!(
            (0..5).map(|y| up.at(y)).collect::<Vec<_>>(),
            [Some(60), Some(40), Some(20), Some(0), None]
        );
        let down = row_offsets(10, false, 4).unwrap();
        assert_eq!(
            (0..5).map(|y| down.at(y)).collect::<Vec<_>>(),
            [Some(0), Some(10), Some(20), Some(30), None]
        );
        assert_eq!(row_offsets(7, false, 0).unwrap().at(0), None);
        assert_eq!(RowOffsets::none().at(0), None);
    }

    #[test]
    fn sample_is_the_fences_offset() {
        // The fence's earlier `ip * channels + i`, for every entry and slot
        // it can name, and None past the 256th entry or the entry's end.
        for format in 0..=3u32 {
            let s = entry_slots(format);
            let channels = s.channels;
            for entry in 0..256 {
                for slot in 0..channels {
                    assert_eq!(s.sample(entry, slot), Some(entry * channels + slot));
                }
                assert_eq!(s.sample(entry, channels), None);
            }
            assert_eq!(s.sample(255, channels - 1), Some(256 * channels - 1));
            assert_eq!(s.sample(256, 0), None);
            assert_eq!(s.sample(usize::MAX, 0), None);
        }
        let wide = EntrySlots {
            channels: 5,
            alpha: 0,
            red: 0,
            green: 0,
            blue: 0,
        };
        assert_eq!(wide.sample(0, 0), None);
    }

    /// The fence's `set_plte` loop before WP1, over a colour-map of 8 bit
    /// (`cmap8`) or 16 bit (`cmap16`) components.
    #[allow(clippy::cast_possible_truncation)]
    fn set_plte_fence(
        format: u32,
        entries: usize,
        cmap8: &[u8],
        cmap16: &[u16],
    ) -> (Vec<Color>, Vec<u8>, usize) {
        let channels = ((format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1) as usize;
        let afirst = usize::from(format & FORMAT_AFIRST != 0 && format & FORMAT_ALPHA != 0);
        let bgr = if format & FORMAT_BGR != 0 { 2usize } else { 0 };
        let mut palette = vec![Color::default(); 256];
        let mut trns = vec![255u8; 256];
        let mut num_trans = 0usize;
        for i in 0..entries {
            if format & FORMAT_LINEAR != 0 {
                let e = |k: usize| u32::from(cmap16[i * channels + k]);
                if channels & 1 != 0 {
                    if channels >= 3 {
                        palette[i].blue = srgb::from_linear_16(e(2 ^ bgr));
                        palette[i].green = srgb::from_linear_16(e(1));
                        palette[i].red = srgb::from_linear_16(e(bgr));
                    } else {
                        let g = srgb::from_linear_16(e(0));
                        palette[i] = Color {
                            red: g,
                            green: g,
                            blue: g,
                        };
                    }
                } else {
                    let alpha16 = cmap16[i * channels + if afirst != 0 { 0 } else { channels - 1 }];
                    let alpha = u32::from(alpha16);
                    let alphabyte = alpha_byte(alpha16);
                    let mut reciprocal = 0;
                    if alphabyte > 0 && alphabyte < 255 {
                        reciprocal = unp_reciprocal(alpha);
                    }
                    trns[i] = alphabyte;
                    if alphabyte < 255 {
                        num_trans = i + 1;
                    }
                    if channels >= 3 {
                        palette[i].blue = unpremultiply(e(afirst + (2 ^ bgr)), alpha, reciprocal);
                        palette[i].green = unpremultiply(e(afirst + 1), alpha, reciprocal);
                        palette[i].red = unpremultiply(e(afirst + bgr), alpha, reciprocal);
                    } else {
                        let g = unpremultiply(e(afirst), alpha, reciprocal);
                        palette[i] = Color {
                            red: g,
                            green: g,
                            blue: g,
                        };
                    }
                }
            } else {
                let e = |k: usize| cmap8[i * channels + k];
                match channels {
                    4 | 3 => {
                        if channels == 4 {
                            trns[i] = e(if afirst != 0 { 0 } else { 3 });
                            if trns[i] < 255 {
                                num_trans = i + 1;
                            }
                        }
                        palette[i].blue = e(afirst + (2 ^ bgr));
                        palette[i].green = e(afirst + 1);
                        palette[i].red = e(afirst + bgr);
                    }
                    2 | 1 => {
                        if channels == 2 {
                            trns[i] = e(1 ^ afirst);
                            if trns[i] < 255 {
                                num_trans = i + 1;
                            }
                        }
                        let g = e(afirst);
                        palette[i] = Color {
                            red: g,
                            green: g,
                            blue: g,
                        };
                    }
                    _ => {}
                }
            }
        }
        (palette, trns, num_trans)
    }

    /// The fence's `set_plte` loop with WP1, as it now reads.
    fn set_plte_now(
        format: u32,
        entries: usize,
        cmap8: &[u8],
        cmap16: &[u16],
    ) -> (Vec<Color>, Vec<u8>, usize) {
        let slots = entry_slots(format);
        let channels = slots.channels;
        let has_alpha = channels & 1 == 0;
        let mut palette = vec![Color::default(); 256];
        let mut trns = vec![255u8; 256];
        let mut num_trans = 0usize;
        for i in 0..entries {
            let base = i * channels;
            let entry = if format & FORMAT_LINEAR != 0 {
                let e = |k: usize| cmap16[base + k];
                let alpha = if has_alpha { e(slots.alpha) } else { 0 };
                if channels <= 2 {
                    plte_gray16(has_alpha, alpha, e(slots.green))
                } else {
                    plte_entry16(
                        has_alpha,
                        alpha,
                        e(slots.red),
                        e(slots.green),
                        e(slots.blue),
                    )
                }
            } else {
                let e = |k: usize| cmap8[base + k];
                let alpha = if has_alpha { e(slots.alpha) } else { 0 };
                plte_entry8(
                    has_alpha,
                    alpha,
                    e(slots.red),
                    e(slots.green),
                    e(slots.blue),
                )
            };
            palette[i] = entry.color;
            trns[i] = entry.trns;
            if entry.trns < 255 {
                num_trans = i + 1;
            }
        }
        (palette, trns, num_trans)
    }

    #[test]
    #[allow(clippy::cast_possible_truncation)]
    fn plte_entries_are_the_fences() {
        // A colour-map of 256 entries of 4 components each, from a simple
        // generator, with edge values mixed in: 0, 255, 256, 32767,
        // 65407 (the reciprocal's limit) and 65535.
        let edges16 = [
            0u16, 1, 127, 128, 255, 256, 32767, 32768, 65406, 65407, 65534, 65535,
        ];
        let mut cmap16 = Vec::with_capacity(1024);
        let mut x = 0x1234_5678u32;
        for k in 0..1024usize {
            x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
            cmap16.push(if k % 3 == 0 {
                edges16[(x as usize >> 8) % edges16.len()]
            } else {
                (x >> 16) as u16
            });
        }
        let cmap8: Vec<u8> = cmap16.iter().map(|v| (v >> 8) as u8 ^ (*v as u8)).collect();
        // Every format of the six flags the layout reads (ALPHA, COLOR,
        // LINEAR, COLORMAP, BGR, AFIRST) plus a high bit.
        for format in (0..64u32).chain([0x40, 0x8000_0003]) {
            for entries in [0usize, 1, 7, 256] {
                assert_eq!(
                    set_plte_now(format, entries, &cmap8, &cmap16),
                    set_plte_fence(format, entries, &cmap8, &cmap16),
                    "{format:#x} {entries}"
                );
            }
        }
        // Every 16 bit alpha against edge and spread components, and every
        // 16 bit component without alpha.
        for alpha in 0..=65535u16 {
            for c in edges16
                .iter()
                .copied()
                .chain([alpha, alpha.wrapping_sub(1), alpha / 2])
            {
                let r = plte_entry16(true, alpha, c, alpha / 3, 65535 - c);
                let a = u32::from(alpha);
                let ab = alpha_byte(alpha);
                let rec = if ab > 0 && ab < 255 {
                    unp_reciprocal(a)
                } else {
                    0
                };
                assert_eq!(r.trns, ab);
                assert_eq!(r.color.red, unpremultiply(u32::from(c), a, rec));
                assert_eq!(r.color.green, unpremultiply(u32::from(alpha / 3), a, rec));
                assert_eq!(r.color.blue, unpremultiply(u32::from(65535 - c), a, rec));
            }
            for has_alpha in [false, true] {
                for c in [0, alpha / 2, alpha, 65535 - alpha] {
                    assert_eq!(
                        plte_gray16(has_alpha, alpha, c),
                        plte_entry16(has_alpha, alpha, c, c, c)
                    );
                }
            }
            let r = plte_entry16(false, 0, alpha, alpha, 65535 - alpha);
            assert_eq!(r.trns, 255);
            assert_eq!(r.color.red, srgb::from_linear_16(u32::from(alpha)));
            assert_eq!(r.color.blue, srgb::from_linear_16(u32::from(65535 - alpha)));
        }
    }

    /// The fence's `png_image_finish_read` checks before FR1, as it
    /// refused.
    fn read_geometry_fence(
        format: u32,
        width: u32,
        height: u32,
        row_stride: i32,
        has_args: bool,
        entries: u32,
        has_colormap: bool,
    ) -> Result<i32, ReadRefusal> {
        let channels = pixel_channels(format);
        if width > 0x7fff_ffff / channels {
            return Err(ReadRefusal::RowStrideTooLarge);
        }
        let png_row_stride = width * channels;
        let row_stride = if row_stride == 0 {
            i32::try_from(png_row_stride).unwrap_or(0)
        } else {
            row_stride
        };
        let check = row_stride.unsigned_abs();
        if !(has_args && check >= png_row_stride) {
            return Err(ReadRefusal::InvalidArgument);
        }
        if check == 0 || height > 0xffff_ffff / pixel_component_size(format) / check {
            return Err(ReadRefusal::ImageTooLarge);
        }
        if format & FORMAT_COLORMAP != 0 && !(entries > 0 && has_colormap) {
            return Err(ReadRefusal::NoColormap);
        }
        Ok(row_stride)
    }

    #[test]
    fn read_geometry_is_the_fences() {
        // Edge widths, heights and strides around each limit, for every
        // format of ALPHA, COLOR, LINEAR and COLORMAP plus AFIRST, and every
        // value of the flags.
        let widths = [
            0u32,
            1,
            2,
            3,
            0x1fff_ffff,
            0x2000_0000,
            0x2aaa_aaaa,
            0x2aaa_aaab,
            0x3fff_ffff,
            0x4000_0000,
            0x7fff_ffff,
            0x8000_0000,
            u32::MAX,
        ];
        let heights = [
            0u32,
            1,
            2,
            0x7fff,
            0x8000,
            0x1_0000,
            0x7fff_ffff,
            0x8000_0000,
            u32::MAX,
        ];
        let strides = [
            0i32,
            1,
            -1,
            2,
            3,
            4,
            8,
            -8,
            0x7fff,
            0x8000,
            -0x8000,
            0x1_0000,
            0x7fff_ffff,
            -0x7fff_ffff,
            i32::MIN,
            i32::MAX - 1,
        ];
        let mut ok = 0u32;
        for format in (0..16u32).chain([0x20, 0x21, 0x2f, 0x8000_0008]) {
            for &width in &widths {
                for &height in &heights {
                    for &stride in &strides {
                        for bits in 0..12u32 {
                            let has_args = bits & 1 != 0;
                            let has_colormap = bits & 2 != 0;
                            let entries = [0u32, 1, 256][(bits >> 2) as usize];
                            let r = read_geometry(
                                format,
                                width,
                                height,
                                stride,
                                has_args,
                                entries,
                                has_colormap,
                            );
                            assert_eq!(
                                r,
                                read_geometry_fence(
                                    format,
                                    width,
                                    height,
                                    stride,
                                    has_args,
                                    entries,
                                    has_colormap
                                ),
                                "{format:#x} {width} {height} {stride} {bits}"
                            );
                            if r.is_ok() {
                                ok += 1;
                            }
                        }
                    }
                }
            }
        }
        assert!(ok > 0);
    }

    #[test]
    fn colormap_checks_are_the_fences() {
        // The fence's earlier checks in finish_colormap.
        let edges = [
            0u32,
            1,
            215,
            216,
            217,
            230,
            231,
            232,
            253,
            254,
            255,
            256,
            257,
            u32::MAX,
        ];
        for entries in edges {
            for given in edges {
                let fence = !(entries > 256 || entries > given);
                assert_eq!(colormap_fits(entries, given), fence);
            }
        }
        for processing in 0..8u32 {
            for background_index in edges {
                for entries in edges {
                    let fence = match processing {
                        0 => Some(256),
                        1 => Some(231),
                        2 => Some(254),
                        3 => Some(256),
                        4 => Some(216),
                        _ => None,
                    }
                    .map_or(Err(BackgroundRefusal::Processing), |expected| {
                        if background_index != expected
                            || (processing == 2 && background_index >= entries)
                        {
                            Err(BackgroundRefusal::Index)
                        } else {
                            Ok(())
                        }
                    });
                    assert_eq!(
                        check_background(processing, background_index, entries),
                        fence,
                        "{processing} {background_index} {entries}"
                    );
                }
            }
        }
    }

    #[test]
    fn entry_plan_is_the_fences() {
        // The fence's earlier branches in create_colormap_entry, after
        // P_FILE resolved, as (decode, finish, encoding).
        fn fence(
            format: u32,
            red: u32,
            green: u32,
            blue: u32,
            mut encoding: i32,
        ) -> (EntryDecode, EntryFinish, i32) {
            let output_encoding = if format & FORMAT_LINEAR != 0 {
                P_LINEAR
            } else {
                P_SRGB
            };
            let convert_to_y = format & FORMAT_COLOR == 0 && (red != green || green != blue);
            let mut decode = EntryDecode::Keep;
            let mut finish = EntryFinish::Keep;
            if encoding == P_FILE {
                if convert_to_y || output_encoding == P_LINEAR {
                    decode = EntryDecode::FileToLinear;
                    encoding = P_LINEAR;
                } else {
                    decode = EntryDecode::FileToSrgb;
                    encoding = P_SRGB;
                }
            } else if encoding == P_LINEAR8 {
                decode = EntryDecode::Linear8ToLinear;
                encoding = P_LINEAR;
            } else if encoding == P_SRGB && (convert_to_y || output_encoding == P_LINEAR) {
                decode = EntryDecode::SrgbToLinear;
                encoding = P_LINEAR;
            }
            if encoding == P_LINEAR {
                if convert_to_y {
                    finish = EntryFinish::Gray;
                    if output_encoding != P_LINEAR {
                        encoding = P_SRGB;
                    }
                } else if output_encoding == P_SRGB {
                    finish = EntryFinish::LinearToSrgb;
                    encoding = P_SRGB;
                }
            }
            (decode, finish, encoding)
        }
        let channels = [
            (0u32, 0u32, 0u32),
            (7, 7, 7),
            (1, 2, 2),
            (2, 2, 1),
            (3, 1, 3),
        ];
        for format in 0..64u32 {
            for &(red, green, blue) in &channels {
                for encoding in -1..=6i32 {
                    let p = entry_plan(format, red, green, blue, encoding);
                    assert_eq!(
                        (p.decode, p.finish, p.encoding),
                        fence(format, red, green, blue, encoding),
                        "{format:#x} {red} {green} {blue} {encoding}"
                    );
                    assert_eq!(p.output_linear, format & FORMAT_LINEAR != 0);
                    assert_eq!(
                        p.convert_to_y,
                        format & FORMAT_COLOR == 0 && (red != green || green != blue)
                    );
                    if (P_SRGB..=P_LINEAR8).contains(&encoding) {
                        let out = if p.output_linear { P_LINEAR } else { P_SRGB };
                        assert_eq!(p.encoding, out, "{format:#x} {encoding}");
                    }
                }
            }
        }
    }

    #[test]
    fn entry_values_is_the_fences() {
        // The fence's earlier create_colormap_entry after P_FILE resolved:
        // the conversions, the encoding test and the linear premultiply
        // (applied to all three colour channels; a gray entry writes only
        // green).
        fn fence(format: u32, v: EntryValues, encoding: i32, g: i32) -> Option<EntryValues> {
            let EntryValues {
                mut red,
                mut green,
                mut blue,
                mut alpha,
            } = v;
            let plan = entry_plan(format, red, green, blue, encoding);
            let output_linear = plan.output_linear;
            match plan.decode {
                EntryDecode::Keep => {}
                EntryDecode::FileToLinear | EntryDecode::FileToSrgb => {
                    red = u32::from(gamma::correct_16bit(red * 257, g));
                    green = u32::from(gamma::correct_16bit(green * 257, g));
                    blue = u32::from(gamma::correct_16bit(blue * 257, g));
                    if plan.decode == EntryDecode::FileToLinear {
                        alpha *= 257;
                    } else {
                        red = u32::from(srgb::from_linear_16(red));
                        green = u32::from(srgb::from_linear_16(green));
                        blue = u32::from(srgb::from_linear_16(blue));
                    }
                }
                EntryDecode::Linear8ToLinear => {
                    red *= 257;
                    green *= 257;
                    blue *= 257;
                    alpha *= 257;
                }
                EntryDecode::SrgbToLinear => {
                    red = u32::from(srgb::to_linear(red));
                    green = u32::from(srgb::to_linear(green));
                    blue = u32::from(srgb::to_linear(blue));
                    alpha *= 257;
                }
            }
            match plan.finish {
                EntryFinish::Keep => {}
                EntryFinish::Gray => {
                    let y = gray(red, green, blue, output_linear);
                    if !output_linear {
                        alpha = div257(alpha);
                    }
                    (red, green, blue) = (y, y, y);
                }
                EntryFinish::LinearToSrgb => {
                    red = u32::from(srgb::from_linear_16(red));
                    green = u32::from(srgb::from_linear_16(green));
                    blue = u32::from(srgb::from_linear_16(blue));
                    alpha = div257(alpha);
                }
            }
            let out = if output_linear { P_LINEAR } else { P_SRGB };
            if plan.encoding != out {
                return None;
            }
            if output_linear && alpha < 65535 {
                if alpha > 0 {
                    blue = premultiply16(blue, alpha);
                    green = premultiply16(green, alpha);
                    red = premultiply16(red, alpha);
                } else {
                    (red, green, blue) = (0, 0, 0);
                }
            }
            Some(EntryValues {
                red,
                green,
                blue,
                alpha,
            })
        }
        let narrow = [0u32, 1, 7, 128, 254, 255];
        let wide = [0u32, 1, 255, 256, 32768, 65534, 65535];
        let mut n = 0u32;
        for format in 0..8u32 {
            for encoding in [P_FILE, P_SRGB, P_LINEAR, P_LINEAR8] {
                let set: &[u32] = if encoding == P_LINEAR { &wide } else { &narrow };
                for g in [45_455, 100_000, 220_000] {
                    for &red in set {
                        for &green in set {
                            for &blue in set {
                                for &alpha in set {
                                    let v = EntryValues {
                                        red,
                                        green,
                                        blue,
                                        alpha,
                                    };
                                    let got = entry_values(format, v, encoding, g);
                                    assert_eq!(
                                        got,
                                        fence(format, v, encoding, g),
                                        "{format} {encoding} {g} {v:?}"
                                    );
                                    let max = if format & FORMAT_LINEAR != 0 {
                                        65535
                                    } else {
                                        255
                                    };
                                    let o = got.expect("callers' encodings resolve");
                                    assert!(o.red.max(o.green).max(o.blue).max(o.alpha) <= max);
                                    n += 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(n > 100_000);
        // Too wide for the encoding, or an encoding no caller passes.
        let v = EntryValues {
            red: 256,
            green: 0,
            blue: 0,
            alpha: 255,
        };
        assert_eq!(entry_values(2, v, P_SRGB, 45_455), None);
        let v = EntryValues {
            red: 0,
            green: 0,
            blue: 0,
            alpha: 65536,
        };
        assert_eq!(entry_values(6, v, P_LINEAR, 45_455), None);
        let v = EntryValues {
            red: 1,
            green: 1,
            blue: 1,
            alpha: 1,
        };
        assert_eq!(entry_values(6, v, P_NOTSET, 45_455), None);
    }

    #[test]
    fn gray_background_check_is_the_fences() {
        // The fence's checks before BG1, in their order.
        fn fence(
            transformations: u32,
            channels: u8,
            depth: u8,
            format: u32,
        ) -> Result<bool, GrayBackgroundRefusal> {
            if transformations & flag::RGB_TO_GRAY == 0 {
                return Err(GrayBackgroundRefusal::LostRgbToGray);
            }
            if transformations & flag::COMPOSE != 0 {
                return Err(GrayBackgroundRefusal::UnexpectedCompose);
            }
            if channels != 2 {
                return Err(GrayBackgroundRefusal::Channels);
            }
            if format & FORMAT_LINEAR == 0 && format & FORMAT_ALPHA != 0 {
                return Err(GrayBackgroundRefusal::EightBit);
            }
            match depth {
                8 => Ok(false),
                16 => Ok(true),
                _ => Err(GrayBackgroundRefusal::BitDepth),
            }
        }
        let transforms = [
            0,
            flag::RGB_TO_GRAY,
            flag::RGB_TO_GRAY_ERR,
            flag::RGB_TO_GRAY_WARN,
            flag::COMPOSE,
            flag::RGB_TO_GRAY | flag::COMPOSE,
            flag::RGB_TO_GRAY_ERR | flag::COMPOSE,
            !flag::COMPOSE,
            u32::MAX,
        ];
        for &t in &transforms {
            for channels in [0u8, 1, 2, 3, 4, 255] {
                for depth in [0u8, 1, 2, 4, 8, 15, 16, 32, 255] {
                    for format in 0..64u32 {
                        assert_eq!(
                            gray_background_check(t, channels, depth, format),
                            fence(t, channels, depth, format),
                            "{t:#x} {channels} {depth} {format:#x}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn gray_background_pixels8_is_the_fences() {
        // The fence's 8 bit row loop over a background before BG1.
        fn fence(local: &[u8], out: &mut [u8], startx: usize, stepx: usize, background8: u8) {
            let width = out.len();
            let mut x = startx;
            let mut inpos = 0usize;
            while x < width {
                let alpha = local[inpos + 1];
                let gray = local[inpos];
                out[x] = if alpha > 0 {
                    if alpha < 255 {
                        blend(gray, alpha, background8)
                    } else {
                        gray
                    }
                } else {
                    background8
                };
                inpos += 2;
                x += stepx;
            }
        }
        let alphas = [0u8, 1, 2, 127, 128, 254, 255];
        for width in [0usize, 1, 2, 7, 8, 9, 17, 64] {
            // Gray and alpha pairs running through every listed alpha.
            let local: Vec<u8> = (0..2 * width)
                .map(|i| {
                    if i % 2 == 1 {
                        alphas[(i / 2) % alphas.len()]
                    } else {
                        u8::try_from((i * 37) % 256).unwrap_or(0)
                    }
                })
                .collect();
            let before: Vec<u8> = (0..width)
                .map(|i| u8::try_from((i * 91 + 13) % 256).unwrap_or(0))
                .collect();
            for (start, step) in [
                (0usize, 1usize),
                (0, 8),
                (4, 8),
                (0, 4),
                (2, 4),
                (0, 2),
                (1, 2),
                (9, 1),
            ] {
                for back in [0u8, 1, 128, 255] {
                    // As the fence: the values in place, then written to
                    // the pass's columns.
                    let count = (start..width).step_by(step).count();
                    let mut scratch = local.clone();
                    gray_background_pixels8(&mut scratch, count, back);
                    let mut got = before.clone();
                    for (k, &value) in scratch[..count].iter().enumerate() {
                        got[start + k * step] = value;
                    }
                    let mut want = before.clone();
                    fence(&local, &mut want, start, step, back);
                    assert_eq!(got, want, "{width} {start} {step} {back}");
                }
            }
        }
    }

    #[test]
    fn gray_px16_is_the_fences() {
        // The fence's 16 bit row loop before BG2, writing native-endian
        // samples at sample offsets of the row.
        fn fence(local: &[u8], out: &mut [u8], start_col: usize, col_step: usize, format: u32) {
            let preserve_alpha = format & FORMAT_ALPHA != 0;
            let out_channels = 1 + usize::from(preserve_alpha);
            let swap_alpha = preserve_alpha && format & FORMAT_AFIRST != 0;
            let (startx, stepx) = (start_col * out_channels, col_step * out_channels);
            let end = out.len() / 2;
            let mut put16 =
                |at: usize, v: u16| out[2 * at..2 * at + 2].copy_from_slice(&v.to_ne_bytes());
            let mut x = startx;
            let mut inpos = 0usize;
            while x < end {
                let sample =
                    |k: usize| u16::from_ne_bytes([local[inpos + 2 * k], local[inpos + 2 * k + 1]]);
                let mut component = u32::from(sample(0));
                let alpha = sample(1);
                if alpha > 0 {
                    if alpha < 65535 {
                        component = premultiply16(component, u32::from(alpha));
                    }
                } else {
                    component = 0;
                }
                put16(
                    x + usize::from(swap_alpha),
                    u16::try_from(component & 0xffff).unwrap_or(0),
                );
                if preserve_alpha {
                    put16(x + usize::from(!swap_alpha), alpha);
                }
                inpos += 4;
                x += stepx;
            }
        }
        let alphas = [0u16, 1, 2, 255, 256, 32767, 32768, 65534, 65535];
        for width in [0usize, 1, 2, 7, 8, 9, 17, 64] {
            // Gray and alpha samples running through every listed alpha.
            let mut local = Vec::new();
            for i in 0..width {
                let gray = u16::try_from((i * 40503 + 11) % 65536).unwrap_or(0);
                local.extend_from_slice(&gray.to_ne_bytes());
                local.extend_from_slice(&alphas[i % alphas.len()].to_ne_bytes());
            }
            let formats = [
                FORMAT_LINEAR,
                FORMAT_LINEAR | FORMAT_ALPHA,
                FORMAT_LINEAR | FORMAT_ALPHA | FORMAT_AFIRST,
                FORMAT_LINEAR | FORMAT_AFIRST,
                0x7f,
            ];
            for format in formats {
                let w = 2 * (1 + usize::from(format & FORMAT_ALPHA != 0));
                let before: Vec<u8> = (0..w * width)
                    .map(|i| u8::try_from((i * 91 + 13) % 256).unwrap_or(0))
                    .collect();
                for (start, step) in [
                    (0usize, 1usize),
                    (0, 8),
                    (4, 8),
                    (0, 4),
                    (2, 4),
                    (0, 2),
                    (1, 2),
                    (9, 1),
                ] {
                    // As the fence: each pixel's output bytes, the first
                    // `w` of them written to its column.
                    let count = (start..width).step_by(step).count();
                    let swap = format & FORMAT_ALPHA != 0 && format & FORMAT_AFIRST != 0;
                    let mut got = before.clone();
                    let (pixels, _) = local[..4 * count].as_chunks::<4>();
                    for (k, &[b0, b1, b2, b3]) in pixels.iter().enumerate() {
                        let (o0, o1, o2, o3) =
                            gray_px16(b0, b1, b2, b3, swap, cfg!(target_endian = "little"));
                        let at = (start + k * step) * w;
                        got[at..at + w].copy_from_slice(&[o0, o1, o2, o3][..w]);
                    }
                    let mut want = before.clone();
                    fence(&local, &mut want, start, step, format);
                    assert_eq!(got, want, "{width} {format:#x} {start} {step}");
                }
            }
        }
    }

    #[test]
    fn ne16_is_from_ne_bytes() {
        for v in [0u16, 1, 0xff, 0x100, 0x1234, 0xfffe, 0xffff] {
            let [b0, b1] = v.to_ne_bytes();
            assert_eq!(ne16(b0, b1, cfg!(target_endian = "little")), v);
            assert_eq!(ne16_bytes(v, cfg!(target_endian = "little")), (b0, b1));
            let [l0, l1] = v.to_le_bytes();
            assert_eq!(ne16(l0, l1, true), v);
            assert_eq!(ne16_bytes(v, true), (l0, l1));
            let [h0, h1] = v.to_be_bytes();
            assert_eq!(ne16(h0, h1, false), v);
            assert_eq!(ne16_bytes(v, false), (h0, h1));
        }
    }

    #[test]
    fn colormap_background_is_the_fences() {
        // The fence's read_colormap before BK1: whether it read the
        // background, and the colour (`None` for its error).
        fn fence(
            color_type: u8,
            num_trans: u32,
            format: u32,
            bg: Option<Color>,
        ) -> (bool, Option<(u32, u32, u32)>) {
            let linear = format & FORMAT_LINEAR != 0;
            let input_alpha = color_type & 4 != 0 || num_trans > 0;
            if input_alpha && format & FORMAT_ALPHA == 0 {
                if linear {
                    (false, Some((0, 0, 0)))
                } else {
                    let Some(bg) = bg else {
                        return (true, None);
                    };
                    let g = u32::from(bg.green);
                    if format & FORMAT_COLOR != 0 {
                        (true, Some((u32::from(bg.red), g, u32::from(bg.blue))))
                    } else {
                        (true, Some((g, g, g)))
                    }
                }
            } else if linear {
                (false, Some((65535, 65535, 65535)))
            } else {
                (false, Some((255, 255, 255)))
            }
        }
        let backgrounds = [
            None,
            Some(Color {
                red: 1,
                green: 2,
                blue: 3,
            }),
            Some(Color {
                red: 255,
                green: 0,
                blue: 128,
            }),
        ];
        for color_type in 0..=255u8 {
            for num_trans in [0u32, 1, 256] {
                for format in 0..0x80u32 {
                    for bg in backgrounds {
                        let needs = colormap_needs_background(color_type, num_trans, format);
                        // As the fence: the background read only when needed.
                        let given = if needs { bg } else { None };
                        let got = colormap_background(color_type, num_trans, format, given);
                        let (read, want) = fence(color_type, num_trans, format, bg);
                        assert_eq!(
                            (needs, got),
                            (read, want),
                            "{color_type} {num_trans} {format:#x} {bg:?}"
                        );
                    }
                }
            }
        }
        for bit_depth in 0..=255u8 {
            for flags in 0..8u32 {
                let want = if bit_depth == 16 && flags & 0x04 == 0 {
                    gamma::FP_1
                } else {
                    gamma::GAMMA_SRGB_INVERSE
                };
                assert_eq!(colormap_default_gamma(bit_depth, flags), want);
            }
        }
    }

    #[test]
    fn gray8_plan_is_the_fences() {
        // The fence's gray[8] plan before GM1: the entries, the step, the
        // tRNS entry and its alpha, or `None` for its error.
        fn fence(
            bit_depth: u8,
            num_trans: u32,
            trans_gray: u32,
            format: u32,
            entries_given: u32,
        ) -> Option<(u32, u32, u32, u32)> {
            let mut trans = 256u32;
            let mut back_alpha = 0u32;
            let cmap_entries = 1u32 << bit_depth;
            if cmap_entries > entries_given {
                return None;
            }
            let step = 255 / (cmap_entries - 1);
            if num_trans > 0 {
                trans = trans_gray;
                if format & FORMAT_ALPHA == 0 {
                    back_alpha = if format & FORMAT_LINEAR != 0 {
                        65535
                    } else {
                        255
                    };
                }
            }
            Some((cmap_entries, step, trans, back_alpha))
        }
        for bit_depth in 1..=8u8 {
            for num_trans in [0u32, 1, 3] {
                for trans_gray in [0u32, 1, 3, 255, 65535] {
                    for format in 0..0x80u32 {
                        for entries_given in [0u32, 1, 2, 3, 4, 15, 16, 17, 255, 256, 257] {
                            let got =
                                gray8_plan(bit_depth, num_trans, trans_gray, format, entries_given)
                                    .map(|p| (p.entries, p.step, p.trans, p.back_alpha));
                            assert_eq!(
                                got,
                                fence(bit_depth, num_trans, trans_gray, format, entries_given),
                                "{bit_depth} {num_trans} {trans_gray} {format:#x} {entries_given}"
                            );
                        }
                    }
                }
            }
        }
        // Upstream's plans for the valid gray depths.
        for (bit_depth, entries, step) in
            [(1u8, 2u32, 255u32), (2, 4, 85), (4, 16, 17), (8, 256, 1)]
        {
            let p = gray8_plan(bit_depth, 0, 0, 0, 256);
            assert_eq!(p.map(|p| (p.entries, p.step)), Some((entries, step)));
        }
    }

    #[test]
    fn colormap_arm_is_the_fences() {
        use ColormapArm as A;
        // The fence's decision tree before CS1: the plan, and the entries
        // its "too few entries" test compared with (none where the plan
        // counts its own or the colour type is invalid).
        fn fence(
            color_type: u8,
            bit_depth: u8,
            num_trans: u32,
            format: u32,
            back: (u32, u32, u32),
        ) -> (ColormapArm, Option<u32>) {
            let input_alpha = color_type & 4 != 0 || num_trans > 0;
            let (back_r, back_g, back_b) = back;
            match color_type {
                0 => {
                    if bit_depth <= 8 {
                        (A::Gray8, None)
                    } else {
                        (A::Gray16, Some(256))
                    }
                }
                4 => {
                    if format & FORMAT_ALPHA != 0 {
                        (A::GaAlpha, Some(256))
                    } else if format & FORMAT_COLOR == 0 || (back_r == back_g && back_g == back_b) {
                        (A::GaGray, Some(256))
                    } else {
                        (A::GaCompose, Some(256))
                    }
                }
                2 | 6 => {
                    if format & FORMAT_COLOR == 0 {
                        if input_alpha && format & FORMAT_ALPHA != 0 {
                            (A::RgbGa, Some(256))
                        } else {
                            (A::RgbGray, Some(256))
                        }
                    } else if input_alpha {
                        if format & FORMAT_ALPHA != 0 {
                            (A::RgbAlpha, Some(216 + 1 + 27))
                        } else {
                            (A::RgbBackground, Some(216 + 1 + 27))
                        }
                    } else {
                        (A::Rgb, Some(216))
                    }
                }
                3 => (A::Palette, None),
                _ => (A::Invalid, None),
            }
        }
        let backs = [
            (0u32, 0u32, 0u32),
            (255, 255, 255),
            (65535, 65535, 65535),
            (1, 1, 2),
            (1, 2, 1),
            (2, 1, 1),
            (0, 128, 255),
        ];
        for color_type in 0..=8u8 {
            for bit_depth in [0u8, 1, 2, 4, 8, 9, 16, 255] {
                for num_trans in [0u32, 1, 256] {
                    for format in 0..0x80u32 {
                        for back in backs {
                            let arm = colormap_arm(color_type, bit_depth, num_trans, format, back);
                            assert_eq!(
                                (arm, colormap_arm_entries(arm)),
                                fence(color_type, bit_depth, num_trans, format, back),
                                "{color_type} {bit_depth} {num_trans} {format:#x} {back:?}"
                            );
                        }
                    }
                }
            }
        }
        // Every plan is reachable.
        assert_eq!(colormap_arm(0, 8, 0, 0, (0, 0, 0)), A::Gray8);
        assert_eq!(colormap_arm(0, 16, 0, 0, (0, 0, 0)), A::Gray16);
        assert_eq!(colormap_arm(4, 8, 0, FORMAT_ALPHA, (0, 0, 0)), A::GaAlpha);
        assert_eq!(colormap_arm(4, 8, 0, FORMAT_COLOR, (1, 1, 1)), A::GaGray);
        assert_eq!(colormap_arm(4, 8, 0, FORMAT_COLOR, (1, 2, 1)), A::GaCompose);
        assert_eq!(colormap_arm(2, 8, 1, FORMAT_ALPHA, (0, 0, 0)), A::RgbGa);
        assert_eq!(colormap_arm(2, 8, 0, FORMAT_ALPHA, (0, 0, 0)), A::RgbGray);
        assert_eq!(colormap_arm(6, 8, 0, 3, (0, 0, 0)), A::RgbAlpha);
        assert_eq!(
            colormap_arm(6, 8, 0, FORMAT_COLOR, (0, 0, 0)),
            A::RgbBackground
        );
        assert_eq!(colormap_arm(2, 8, 0, FORMAT_COLOR, (0, 0, 0)), A::Rgb);
        assert_eq!(colormap_arm(3, 8, 0, 0, (0, 0, 0)), A::Palette);
        assert_eq!(colormap_arm(5, 8, 0, 0, (0, 0, 0)), A::Invalid);
    }

    #[test]
    fn gray16_trans_is_the_fences() {
        use Gray16Trans as T;
        // The fence's gray[16] tRNS decision before GS1.
        fn fence(num_trans: u32, format: u32, back: (u32, u32, u32)) -> Gray16Trans {
            let (back_r, back_g, back_b) = back;
            if num_trans > 0 {
                // The fence's chain, with its early return for a gray
                // background.
                let back_alpha = if format & FORMAT_ALPHA != 0 {
                    0
                } else if back_r == back_g && back_g == back_b {
                    return T::Substitute;
                } else if format & FORMAT_LINEAR != 0 {
                    65535
                } else {
                    255
                };
                T::Entry { back_alpha }
            } else {
                T::Opaque
            }
        }
        let backs = [
            (0u32, 0u32, 0u32),
            (255, 255, 255),
            (65535, 65535, 65535),
            (1, 2, 1),
            (2, 1, 1),
            (1, 1, 2),
            (7, 7, 0),
        ];
        for num_trans in [0u32, 1, 2, 256] {
            for format in 0..0x80u32 {
                for back in backs {
                    assert_eq!(
                        gray16_trans(num_trans, format, back),
                        fence(num_trans, format, back),
                        "{num_trans} {format:#x} {back:?}"
                    );
                }
            }
        }
        assert_eq!(
            gray16_trans(1, FORMAT_LINEAR, (0, 1, 0)),
            T::Entry { back_alpha: 65535 }
        );
        assert_eq!(gray16_trans(1, 0, (0, 1, 0)), T::Entry { back_alpha: 255 });
    }

    #[test]
    fn colormap_gray_background_is_the_fences() {
        for back_g in 0..=65535u32 {
            assert_eq!(colormap_gray_background(back_g, false), back_g);
            let linear = colormap_gray_background(back_g, true);
            assert_eq!(linear, u32::from(srgb::from_linear_16(back_g)), "{back_g}");
            assert!(linear <= 255);
        }
        assert_eq!(colormap_gray_background(0, true), 0);
        assert_eq!(colormap_gray_background(65535, true), 255);
    }

    #[test]
    fn entry_span_is_the_fences() {
        // The fence's entry size before BE1.
        let fence_size = |format: u32| {
            (((format & (FORMAT_COLOR | FORMAT_ALPHA)) + 1) * (((format & FORMAT_LINEAR) >> 2) + 1))
                as usize
        };
        for format in (0..0x80u32).chain([0xffff_ffff, 0x8000_0007]) {
            let size = entry_bytes(format);
            assert_eq!(size, fence_size(format), "{format:#x}");
            assert!((1..=8).contains(&size));
            for given in [0u32, 1, 216, 243, 244, 256, 300, u32::MAX] {
                for entry in [0u32, 1, 215, 216, 243, 244, 255, 256, 299, u32::MAX] {
                    let got = entry_span(format, entry, given);
                    if entry < given && entry < 256 {
                        let e = entry as usize;
                        assert_eq!(got, Some((e * size, size)), "{format:#x} {entry} {given}");
                        assert!(e * size + size <= given as usize * size);
                    } else {
                        assert_eq!(got, None, "{format:#x} {entry} {given}");
                    }
                }
            }
        }
        // The two entries the fence compares, for a 244 entry colour-map.
        assert_eq!(
            entry_span(FORMAT_COLOR | FORMAT_LINEAR, 216, 244),
            Some((216 * 6, 6))
        );
        assert_eq!(entry_span(FORMAT_COLOR, 215, 244), Some((215 * 3, 3)));
        assert_eq!(entry_span(FORMAT_COLOR, 216, 216), None);
    }

    #[test]
    fn palette_plan_is_the_fences() {
        // The fence's palette plan before PP1.
        fn fence(num_palette: u16, num_trans: u32, trans_len: usize, format: u32) -> PalettePlan {
            let num_trans_p = if num_trans > 0 && trans_len != 0 {
                num_trans
            } else {
                0
            };
            PalettePlan {
                entries: u32::from(num_palette).min(256),
                num_trans: num_trans_p,
                do_background: num_trans_p > 0 && format & FORMAT_ALPHA == 0,
            }
        }
        for num_palette in [0u16, 1, 2, 16, 255, 256, 257, 1000, u16::MAX] {
            for num_trans in [0u32, 1, 2, 255, 256, 257, u32::MAX] {
                for trans_len in [0usize, 1, 2, 256] {
                    for format in 0..0x80u32 {
                        let got = palette_plan(num_palette, num_trans, trans_len, format);
                        assert_eq!(
                            got,
                            fence(num_palette, num_trans, trans_len, format),
                            "{num_palette} {num_trans} {trans_len} {format:#x}"
                        );
                        assert!(got.entries <= 256);
                    }
                }
            }
        }
        let p = palette_plan(300, 3, 3, FORMAT_COLOR);
        assert_eq!(
            p,
            PalettePlan {
                entries: 256,
                num_trans: 3,
                do_background: true
            }
        );
        assert!(!palette_plan(4, 3, 3, FORMAT_ALPHA).do_background);
        assert_eq!(palette_plan(4, 3, 0, 0).num_trans, 0);
    }

    #[test]
    fn palette_entry_is_the_fences() {
        use PaletteEntry as E;
        // The fence's per-entry branch before PP1.
        fn fence(plan: PalettePlan, i: u32, trans: Option<u8>, linear: bool) -> PaletteEntry {
            let t = if i < plan.num_trans {
                u32::from(trans.unwrap_or(255))
            } else {
                255
            };
            if plan.do_background && i < plan.num_trans && t < 255 {
                if t == 0 {
                    E::Background
                } else {
                    E::Compose {
                        alpha: t,
                        out_alpha: if linear { t * 257 } else { t },
                    }
                }
            } else {
                E::Copy { alpha: t }
            }
        }
        let mut trans_values: Vec<Option<u8>> = (0..=255u8).map(Some).collect();
        trans_values.push(None);
        for num_trans in [0u32, 1, 2, 255, 256, u32::MAX] {
            for do_background in [false, true] {
                let plan = PalettePlan {
                    entries: 256,
                    num_trans,
                    do_background,
                };
                for i in [0u32, 1, 2, 254, 255, 256, u32::MAX] {
                    for &trans in &trans_values {
                        for linear in [false, true] {
                            let got = palette_entry(plan, i, trans, linear);
                            assert_eq!(
                                got,
                                fence(plan, i, trans, linear),
                                "{num_trans} {do_background} {i} {trans:?} {linear}"
                            );
                            match got {
                                E::Compose { alpha, out_alpha } => {
                                    assert!((1..=254).contains(&alpha) && out_alpha <= 65535);
                                }
                                E::Copy { alpha } => assert!(alpha <= 255),
                                E::Background => {}
                            }
                        }
                    }
                }
            }
        }
        let plan = palette_plan(4, 3, 3, 0);
        assert_eq!(palette_entry(plan, 0, Some(0), false), E::Background);
        assert_eq!(
            palette_entry(plan, 1, Some(128), true),
            E::Compose {
                alpha: 128,
                out_alpha: 128 * 257
            }
        );
        assert_eq!(
            palette_entry(plan, 1, Some(128), false),
            E::Compose {
                alpha: 128,
                out_alpha: 128
            }
        );
        assert_eq!(
            palette_entry(plan, 2, Some(255), true),
            E::Copy { alpha: 255 }
        );
        assert_eq!(
            palette_entry(plan, 3, Some(7), true),
            E::Copy { alpha: 255 }
        );
        assert_eq!(palette_entry(plan, 2, None, false), E::Copy { alpha: 255 });
        let keep = palette_plan(4, 3, 3, FORMAT_ALPHA);
        assert_eq!(palette_entry(keep, 0, Some(0), false), E::Copy { alpha: 0 });
    }

    #[test]
    fn ga_compose_gray_is_the_fences() {
        // The fence's gray before GC1, for the entries it makes.
        for i in 0..231u32 {
            let got = ga_compose_gray(i);
            assert_eq!(got, (i * 256 + 115) / 231, "{i}");
            assert!(got <= 255);
        }
        assert_eq!((ga_compose_gray(0), ga_compose_gray(230)), (0, 255));
        // Past the entries: the formula up to `0xff_ffff`, and no
        // overflow panic beyond it.
        for i in [231u32, 0xff_fffe, 0xff_ffff] {
            let want = (u64::from(i) * 256 + 115) / 231;
            assert_eq!(u64::from(ga_compose_gray(i)), want, "{i}");
        }
        let _ = ga_compose_gray(u32::MAX);
    }

    /// The fence's RGB-to-gray map choice and background before RG1.
    fn rgb_gray_fence(back_g: u32, input_alpha: bool, linear: bool, g: i32) -> (bool, u32, bool) {
        let file = input_alpha && gamma_not_srgb(g);
        let mut gray = back_g;
        let mut entry = false;
        if file {
            if !linear {
                gray = u32::from(srgb::to_linear(gray));
            }
            gray = div257(u32::from(gamma::correct_16bit(gray, g)));
            entry = true;
        } else if linear {
            gray = u32::from(srgb::from_linear_16(back_g));
            entry = true;
        }
        (file, gray, entry)
    }

    #[test]
    fn rgb_gray_plan_is_the_fences() {
        let gammas = [
            0,
            1,
            9_999,
            10_000,
            45_455,
            45_000,
            46_000,
            50_000,
            100_000,
            220_000,
            10_000_000,
            10_000_001,
            -1,
            i32::MAX,
        ];
        for g in gammas {
            for input_alpha in [false, true] {
                assert_eq!(
                    rgb_gray_file_map(input_alpha, g),
                    input_alpha && gamma_not_srgb(g),
                    "{g}"
                );
            }
        }
        // The file map for some gamma not sRGB's, and not for sRGB's.
        assert!(rgb_gray_file_map(true, 100_000) && !rgb_gray_file_map(true, 45_455));
        let mut file_seen = 0;
        for g in gammas {
            for linear in [false, true] {
                for back_g in (0..=65535u32).step_by(97).chain([255, 256, 65535]) {
                    let (file, gray, entry) = rgb_gray_fence(back_g, true, linear, g);
                    let got = rgb_gray_background(back_g, file, linear, g);
                    assert_eq!(got, (gray, entry), "{back_g} {linear} {g}");
                    if entry {
                        assert!(got.0 <= 255);
                    }
                    file_seen += u32::from(file);
                }
            }
        }
        assert!(file_seen > 0);
        // An sRGB output's green stays as it is, with no entry.
        assert_eq!(rgb_gray_background(200, false, false, 45_455), (200, false));
    }

    #[test]
    fn colormap_makers_are_the_fences() {
        // The fence's make_ga_colormap before MK1, as (index, gray, alpha).
        let mut ga = Vec::new();
        let mut i = 0u32;
        while i < 231 {
            ga.push((i, (i * 256 + 115) / 231, 255));
            i += 1;
        }
        ga.push((i, 255, 0));
        i += 1;
        for a in 1..5u32 {
            for g in 0..6u32 {
                ga.push((i, g * 51, a * 51));
                i += 1;
            }
        }
        assert_eq!(i, GA_COLORMAP_ENTRIES);
        for &(i, gray, alpha) in &ga {
            assert_eq!(ga_colormap_entry(i), (gray, alpha), "{i}");
        }
        // make_rgb_colormap before MK1.
        let mut i = 0u32;
        for r in 0..6u32 {
            for g in 0..6u32 {
                for b in 0..6u32 {
                    assert_eq!(rgb_colormap_entry(i), (r * 51, g * 51, b * 51), "{i}");
                    i += 1;
                }
            }
        }
        assert_eq!(i, RGB_COLORMAP_ENTRIES);
    }

    #[test]
    fn half_alpha_entries_are_the_fences() {
        // The fence's RgbAlpha and RgbBackground loops before HA1.
        const HALVES: [u32; 3] = [0, 127, 255];
        let mut k = 0u32;
        for r in HALVES {
            for g in HALVES {
                for b in HALVES {
                    assert_eq!(half_alpha_entry(k), (r, g, b), "{k}");
                    k += 1;
                }
            }
        }
        assert_eq!(k, HALF_ALPHA_ENTRIES);
        // The RgbAlpha plan's entries: the cube, the background, the
        // half-alpha entries.
        assert_eq!(
            colormap_arm_entries(ColormapArm::RgbAlpha),
            Some(RGB_COLORMAP_ENTRIES + 1 + HALF_ALPHA_ENTRIES)
        );
    }

    #[test]
    fn ga_compose_mixes_are_the_fences() {
        // Backgrounds: black, white, a mid gray and two colours, each
        // already linear (16 bit) as the fence passes them.
        let backs = [
            (0, 0, 0),
            (65535, 65535, 65535),
            (
                u32::from(srgb::TABLE[128]),
                u32::from(srgb::TABLE[128]),
                u32::from(srgb::TABLE[128]),
            ),
            (65535, 0, 12345),
            (1, 40000, 65534),
        ];
        for back in backs {
            // The fence's GaCompose loops before GX1.
            let mut k = 0u32;
            for a in 1..5u32 {
                let alpha = 51 * a;
                for g in 0..6u32 {
                    let gray = u32::from(srgb::to_linear(g * 51));
                    let want = (
                        compose(gray, back.0, alpha, false),
                        compose(gray, back.1, alpha, false),
                        compose(gray, back.2, alpha, false),
                    );
                    assert_eq!(ga_compose_mix(k, back), want, "{k} {back:?}");
                    k += 1;
                }
            }
            assert_eq!(k, GA_COMPOSE_MIXES);
        }
        // The GaCompose plan's entries: the grays, the background, the
        // mixes.
        assert_eq!(
            colormap_arm_entries(ColormapArm::GaCompose),
            Some(231 + 1 + GA_COMPOSE_MIXES)
        );
    }

    #[test]
    fn unpremultiply_pixels_are_the_fences() {
        // The fence's write_image_16bit and write_image_8bit pixels before
        // UP1, per component.
        let fence16 = |alpha: u16, c: u16| {
            let mut reciprocal = 0u32;
            if alpha > 0 && alpha < 65535 {
                reciprocal = unp_reciprocal16(alpha);
            }
            unpremultiply16(c, alpha, reciprocal)
        };
        let fence8 = |alpha16: u16, c: u16| {
            let alpha = u32::from(alpha16);
            let alphabyte = alpha_byte(alpha16);
            let mut reciprocal = 0;
            if alphabyte > 0 && alphabyte < 255 {
                reciprocal = unp_reciprocal(alpha);
            }
            (alphabyte, unpremultiply(u32::from(c), alpha, reciprocal))
        };
        let mut comps: Vec<u16> = (0..=u16::MAX).step_by(997).collect();
        comps.extend([
            1, 2, 127, 128, 129, 255, 256, 32767, 32768, 65406, 65407, 65534, 65535,
        ]);
        for alpha in 0..=65535u16 {
            for (i, &c0) in comps.iter().enumerate() {
                let c1 = comps[(i + 7) % comps.len()];
                let c2 = alpha.wrapping_sub(c0);
                let a16 = fence16(alpha, c0);
                assert_eq!(
                    unpremultiply_pixel16(alpha, (c0, c1, c2), false),
                    (a16, 0, 0)
                );
                assert_eq!(
                    unpremultiply_pixel16(alpha, (c0, c1, c2), true),
                    (a16, fence16(alpha, c1), fence16(alpha, c2)),
                    "{alpha} {c0} {c1} {c2}"
                );
                let (ab, b0) = fence8(alpha, c0);
                assert_eq!(
                    unpremultiply_pixel8(alpha, (c0, c1, c2), false),
                    (ab, b0, 0, 0)
                );
                assert_eq!(
                    unpremultiply_pixel8(alpha, (c0, c1, c2), true),
                    (ab, b0, fence8(alpha, c1).1, fence8(alpha, c2).1),
                    "{alpha} {c0} {c1} {c2}"
                );
            }
        }
    }

    #[test]
    fn colormap_read_checks_are_the_fences() {
        // finish_colormap's transforms before MO1, as the calls it made in
        // order: 'e' expand, 'a' sRGB alpha mode, 's' scale 16; None is the
        // bad data option.
        let fence_transforms = |expand_trns: bool, num_trans: u16, ct: u8, depth: u8, enc: i32| {
            let mut calls = Vec::new();
            if expand_trns && num_trans > 0 && ct & 4 == 0 {
                calls.push('e');
            }
            match enc {
                P_SRGB => {
                    calls.push('a');
                    if depth > 8 {
                        calls.push('s');
                    }
                }
                P_FILE => {
                    if depth > 8 {
                        calls.push('s');
                    }
                }
                _ => return None,
            }
            Some(calls)
        };
        let ours = |t: ColormapTransforms| {
            let mut calls = Vec::new();
            for (on, c) in [(t.expand, 'e'), (t.srgb_alpha_mode, 'a'), (t.scale_16, 's')] {
                if on {
                    calls.push(c);
                }
            }
            calls
        };
        for expand_trns in [false, true] {
            for num_trans in [0u16, 1, 2, 255, 256, u16::MAX] {
                for ct in 0..=u8::MAX {
                    for depth in [0u8, 1, 2, 4, 8, 9, 16, 255] {
                        for enc in -1..=6 {
                            assert_eq!(
                                colormap_transforms(expand_trns, num_trans, ct, depth, enc)
                                    .map(ours),
                                fence_transforms(expand_trns, num_trans, ct, depth, enc),
                                "{expand_trns} {num_trans} {ct} {depth} {enc}"
                            );
                        }
                    }
                }
            }
        }
        // read_colormapped's processing check before MO1 (CMAP_NONE 0,
        // GA 1, TRANS 2, RGB 3, RGB_ALPHA 4).
        let fence_ok = |proc: u32, ct: u8, depth: u8, screen: i32, entries: u32| match proc {
            0 => (ct == 3 || ct == 0) && depth == 8,
            2 | 1 => ct == 4 && depth == 8 && screen == 220_000 && entries == 256,
            3 => ct == 2 && depth == 8 && screen == 220_000 && entries == 216,
            4 => ct == 6 && depth == 8 && screen == 220_000 && entries == 244,
            _ => false,
        };
        for proc in [0u32, 1, 2, 3, 4, 5, 99, u32::MAX] {
            for ct in 0..=u8::MAX {
                for depth in [0u8, 1, 4, 8, 16] {
                    for screen in [0, 1, 219_999, 220_000, 220_001, 100_000, -220_000] {
                        for entries in [0u32, 1, 215, 216, 217, 243, 244, 245, 255, 256, 257] {
                            assert_eq!(
                                colormapped_ok(proc, ct, depth, screen, entries),
                                fence_ok(proc, ct, depth, screen, entries),
                                "{proc} {ct} {depth} {screen} {entries}"
                            );
                        }
                    }
                }
            }
        }
    }
}
