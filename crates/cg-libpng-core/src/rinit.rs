//! The first half of `png_init_read_transformations` (pngrtran.c, libpng
//! 1.6.59): what the transforms imply for each other, for the palette and
//! for the background, up to the decision about the gamma tables.
//!
//! The fence copies the read struct's values into a [`Phase1State`], runs
//! [`phase1`] over it, the palette and the tRNS alphas, and writes the
//! state back; it raises the coefficients' internal error.
//!
//! Verified (verus/theorems/IT1.md): the state and the result are
//! upstream's chain of the steps in order (`spec_phase1`), given the gamma
//! resolution (CM1) and the RGB-to-gray coefficients (CP1, SM1), whose own
//! contracts the `ensures` carry; the tRNS alphas change only by PX1's
//! inversion.

use crate::alpha;
#[cfg(verus_keep_ghost)]
use crate::alpha::spec_palette_alpha;
use crate::compose::{self, CoefficientsInternal};
use crate::gamma;
use crate::gplan;
#[cfg(verus_keep_ghost)]
use crate::gplan::{
    spec_background_depth, spec_background_gray, spec_expand_gray_background, spec_need_tables,
};
use crate::info::{Chromaticities, Color, Color16};
use crate::palette;
#[cfg(verus_keep_ghost)]
use crate::palette::spec_palette_background;
use vstd::prelude::*;

verus! {

/// The read struct's values the first half reads and writes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Phase1State {
    /// `png_ptr->transformations`.
    pub flags: u32,
    /// The image's colour type and bit depth, once the IHDR is read.
    pub image: Option<(u8, u8)>,
    pub file_gamma: i32,
    pub chunk_gamma: i32,
    pub default_gamma: i32,
    pub screen_gamma: i32,
    pub optimize_alpha: bool,
    pub num_trans: u16,
    /// Whether the application set the RGB-to-gray coefficients.
    pub rgb_to_gray_set: bool,
    pub rgb_to_gray_red: u16,
    pub rgb_to_gray_green: u16,
    /// The mDCV, sRGB and cHRM chunks seen.
    pub seen_mdcv: bool,
    pub seen_srgb: bool,
    pub seen_chrm: bool,
    pub chromaticities: Option<Chromaticities>,
    pub background: Color16,
    pub background_1: Color16,
    pub background_is_gray: bool,
    pub trans_color: Color16,
    pub background_gamma_type: u8,
    pub background_gamma: i32,
}

/// What the first half leaves for the second: the flags so far, the gamma,
/// and whether the tables are needed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Phase1Result {
    pub flags: u32,
    pub file: i32,
    pub screen: i32,
    pub need_tables: bool,
    pub image_known: bool,
}

/// `png_ptr->transformations` after the gamma step (PH1): `PNG_GAMMA`
/// (0x2000) set exactly when the correction is worth doing.
pub open spec fn spec_gamma_flag(flags: u32, correct: bool) -> u32 {
    if correct {
        flags | 0x2000u32
    } else {
        flags & !0x2000u32
    }
}

/// Stripping the alpha channel without composing cancels the alpha
/// handling and the tRNS (PT1).
pub open spec fn spec_strip_alpha_flags(flags: u32) -> (u32, bool) {
    if flags & 0x4_0000u32 != 0 && flags & 0x80u32 == 0 {
        (flags & !(0x100u32 | 0x80_0000u32 | 0x200_0000u32), true)
    } else {
        (flags, false)
    }
}

/// A screen gamma of about 1.0 makes encoding the alpha pointless (PT1).
pub open spec fn spec_screen_alpha_flags(flags: u32, screen: i32) -> (u32, bool) {
    if 95_000 <= screen <= 105_000 {
        (flags & !0x80_0000u32, true)
    } else {
        (flags, false)
    }
}

/// Without alpha, the alpha encoding goes; without transparency too, the
/// composing and the tRNS expansion (PT1).
pub open spec fn spec_alpha_presence_flags(flags: u32, has_alpha: bool, has_transparency: bool) -> (u32, bool) {
    if has_alpha {
        (flags, false)
    } else if has_transparency {
        (flags & !0x80_0000u32, true)
    } else {
        (flags & !0x80_0000u32 & !(0x80u32 | 0x100u32), true)
    }
}

/// Whether the coefficients come from the primaries (CO1): `Some(have)`
/// when RGB to gray is asked for and the application set none, `have`
/// whether the chunks give primaries.
pub open spec fn spec_rgb_to_gray_source(flags: u32, app_set: bool, mdcv: bool, srgb: bool, chrm: bool) -> Option<bool> {
    if flags & 0x60_0000u32 != 0 && !app_set {
        Some(
            if mdcv {
                true
            } else if srgb {
                false
            } else {
                chrm
            },
        )
    } else {
        None
    }
}

/// The palette's background lookup and the alphas' inversion (PX1).
pub open spec fn spec_palette_expand_steps(flags: u32) -> (bool, bool) {
    let lookup = flags & 0x100u32 != 0 && flags & 0x1000u32 != 0;
    (lookup, lookup && flags & 0x8_0000u32 != 0 && flags & 0x200_0000u32 == 0)
}

/// The first `n` alphas inverted (PX1).
pub open spec fn spec_inverted(alpha: Seq<u8>, n: int) -> Seq<u8> {
    Seq::new(alpha.len(), |i: int| if i < n { (255 - alpha[i]) as u8 } else { alpha[i] })
}

/// The gamma resolution's results stored, the gamma flag, and the two
/// alpha cancellations (PH1, PT1): the state and the flags afterwards.
pub open spec fn spec_early(s: Phase1State, file: i32, screen: i32, correct: bool) -> (Phase1State, u32) {
    let f1 = spec_gamma_flag(s.flags, correct);
    let (f2, cancel) = spec_strip_alpha_flags(f1);
    let optimize1 = if cancel {
        false
    } else {
        s.optimize_alpha
    };
    let num_trans = if cancel {
        0u16
    } else {
        s.num_trans
    };
    let (f3, drop) = spec_screen_alpha_flags(f2, screen);
    let optimize2 = if drop {
        false
    } else {
        optimize1
    };
    (
        Phase1State {
            file_gamma: file,
            screen_gamma: screen,
            optimize_alpha: optimize2,
            num_trans,
            ..s
        },
        f3,
    )
}

/// Upstream's chain for an image whose IHDR is read, given the resolved
/// file and screen gammas and whether the correction is worth doing, and
/// the RGB-to-gray coefficients the state ends with: the state, the result
/// and the tRNS alphas afterwards.
pub open spec fn spec_phase1(
    s: Phase1State,
    color_type: u8,
    bit_depth: u8,
    palette: Seq<Color>,
    trans: Seq<u8>,
    file: i32,
    screen: i32,
    correct: bool,
    coefficients: (u16, u16),
) -> (Phase1State, Phase1Result, Seq<u8>) {
    let (s1, f3) = spec_early(s, file, screen, correct);
    spec_tail(
        Phase1State { rgb_to_gray_red: coefficients.0, rgb_to_gray_green: coefficients.1, ..s1 },
        f3,
        color_type,
        bit_depth,
        palette,
        trans,
    )
}

/// The rest, after the coefficients (BX1, PT1, PX1, BD1): the gray
/// background, the palette's or the RGB image's alpha and background steps,
/// the background's depth and the gamma-table decision.
pub open spec fn spec_tail(
    s: Phase1State,
    f3: u32,
    color_type: u8,
    bit_depth: u8,
    palette: Seq<Color>,
    trans: Seq<u8>,
) -> (Phase1State, Phase1Result, Seq<u8>) {
    let file = s.file_gamma;
    let screen = s.screen_gamma;
    let optimize2 = s.optimize_alpha;
    let num_trans = s.num_trans;
    let (is_gray, bg1) = spec_background_gray(f3, color_type, s.background);
    let nt = num_trans as int;
    let (f4, optimize3, bg2, trans_color, trans2) = if color_type == 3 {
        let (has_alpha, has_transparency) = spec_palette_alpha(trans, nt);
        let (f4, drop2) = spec_alpha_presence_flags(f3, has_alpha, has_transparency);
        let (lookup, invert) = spec_palette_expand_steps(f4);
        (
            f4,
            if drop2 {
                false
            } else {
                optimize2
            },
            if lookup {
                spec_palette_background(bg1, palette)
            } else {
                bg1
            },
            s.trans_color,
            if invert {
                spec_inverted(trans, nt)
            } else {
                trans
            },
        )
    } else {
        let (f4, drop2) = spec_alpha_presence_flags(f3, color_type & 4 != 0, nt != 0);
        let (bg2, tc) = spec_expand_gray_background(f4, color_type, bit_depth, bg1, s.trans_color);
        (
            f4,
            if drop2 {
                false
            } else {
                optimize2
            },
            bg2,
            tc,
            trans,
        )
    };
    let bg3 = spec_background_depth(bg2, f4, bit_depth);
    (
        Phase1State {
            optimize_alpha: optimize3,
            background: bg3,
            background_1: bg3,
            background_is_gray: s.background_is_gray || is_gray,
            trans_color,
            ..s
        },
        Phase1Result {
            flags: f4,
            file,
            screen,
            need_tables: spec_need_tables(
                f4,
                file,
                screen,
                s.background_gamma_type,
                s.background_gamma,
            ),
            image_known: true,
        },
        trans2,
    )
}

/// The alpha steps (PT1) leave `PNG_GAMMA` and the RGB-to-gray flags
/// (`0x60_2000`) alone.
proof fn lemma_kept(prev: u32, next: u32)
    requires
        next == prev || next == prev & !(0x100u32 | 0x80_0000u32 | 0x200_0000u32) || next == prev
            & !0x80_0000u32 || next == prev & !0x80_0000u32 & !(0x80u32 | 0x100u32),
    ensures
        next & 0x60_2000u32 == prev & 0x60_2000u32,
{
    assert(next & 0x60_2000u32 == prev & 0x60_2000u32) by (bit_vector)
        requires
            next == prev || next == prev & !(0x100u32 | 0x80_0000u32 | 0x200_0000u32) || next
                == prev & !0x80_0000u32 || next == prev & !0x80_0000u32 & !(0x80u32 | 0x100u32),
    ;
}

/// PH1's gamma flag says whether the correction is worth doing, and keeps
/// the RGB-to-gray flags.
proof fn lemma_gamma_flag(prev: u32, correct: bool)
    ensures
        (spec_gamma_flag(prev, correct) & 0x2000u32 != 0) == correct,
        spec_gamma_flag(prev, correct) & 0x60_0000u32 == prev & 0x60_0000u32,
{
    let n = spec_gamma_flag(prev, correct);
    if correct {
        assert(n & 0x2000u32 != 0 && n & 0x60_0000u32 == prev & 0x60_0000u32) by (bit_vector)
            requires
                n == prev | 0x2000u32,
        ;
    } else {
        assert(n & 0x2000u32 == 0 && n & 0x60_0000u32 == prev & 0x60_0000u32) by (bit_vector)
            requires
                n == prev & !0x2000u32,
        ;
    }
}

/// Equal RGB-to-gray flags give the same CO1 answer.
proof fn lemma_same_rgb_to_gray(a: u32, b: u32)
    requires
        a & 0x60_2000u32 == b & 0x60_2000u32,
    ensures
        a & 0x60_0000u32 == b & 0x60_0000u32,
        (a & 0x2000u32 != 0) == (b & 0x2000u32 != 0),
{
    assert(a & 0x60_0000u32 == b & 0x60_0000u32 && (a & 0x2000u32 != 0) == (b & 0x2000u32
        != 0)) by (bit_vector)
        requires
            a & 0x60_2000u32 == b & 0x60_2000u32,
    ;
}

/// The first half of `png_init_read_transformations` over `s`, the palette
/// and the tRNS alphas; `Err` is the coefficients' internal error
/// ("internal error handling cHRM coefficients"), which the fence raises.
///
/// Verified (verus/theorems/IT1.md), for every argument:
/// - with no IHDR, nothing changes and the result is the flags, no gamma,
///   no tables, not known;
/// - otherwise, on `Ok`, the state, the result and the alphas are
///   `spec_phase1` of the resolved gammas `init_values` gave (whose CM1
///   contract the `ensures` carry), the `PNG_GAMMA` flag saying whether
///   the correction is worth doing, and the coefficients the state ends
///   with: the state's own unless CO1 asks for the primaries' pair, which
///   is then the Rec. 709 pair for no primaries and sums to at most 32768
///   otherwise (CP1, SM1), or the state's own when the primaries give none;
/// - `Err` only when CO1 asks for the primaries' pair.
pub fn phase1(s: &mut Phase1State, palette: &[Color], trans_alpha: &mut [u8]) -> (r: Result<
    Phase1Result,
    CoefficientsInternal,
>)
    ensures
        old(s).image is None ==> *final(s) == *old(s) && final(trans_alpha)@ == old(trans_alpha)@
            && r == Ok::<Phase1Result, CoefficientsInternal>(
            Phase1Result {
                flags: old(s).flags,
                file: 0,
                screen: 0,
                need_tables: false,
                image_known: false,
            },
        ),
        old(s).image matches Some((color_type, bit_depth)) ==> {
            let file = final(s).file_gamma;
            let screen = final(s).screen_gamma;
            // The steps before it leave the RGB-to-gray flags alone.
            let src = spec_rgb_to_gray_source(
                old(s).flags,
                old(s).rgb_to_gray_set,
                old(s).seen_mdcv,
                old(s).seen_srgb,
                old(s).seen_chrm,
            );
            &&& r is Err ==> src is Some
            &&& r matches Ok(res) ==> {
                let c = res.flags & 0x2000u32 != 0;
                let (st, out, tr) = spec_phase1(
                    *old(s),
                    color_type,
                    bit_depth,
                    palette@,
                    old(trans_alpha)@,
                    file,
                    screen,
                    c,
                    (final(s).rgb_to_gray_red, final(s).rgb_to_gray_green),
                );
                &&& *final(s) == st
                &&& res == out
                &&& final(trans_alpha)@ == tr
                // CM1's contract on the resolved gammas.
                &&& c ==> file > 0 && screen == old(s).screen_gamma && screen > 0
                &&& old(s).file_gamma == 0 && old(s).chunk_gamma == 0 && old(s).default_gamma
                    == 0 && old(s).screen_gamma == 0 ==> file == gamma::FP_1 && screen
                    == gamma::FP_1 && !c
                // The coefficients: the state's own unless CO1 asks for the
                // primaries' pair; the Rec. 709 pair without primaries, and
                // any computed pair sums to at most 32768 (CP1, SM1).
                &&& src is None ==> final(s).rgb_to_gray_red == old(s).rgb_to_gray_red
                    && final(s).rgb_to_gray_green == old(s).rgb_to_gray_green
                &&& (src == Some(false) || (src == Some(true) && old(s).chromaticities is None))
                    ==> final(s).rgb_to_gray_red == 6968 && final(s).rgb_to_gray_green == 23434
                &&& src is Some ==> (final(s).rgb_to_gray_red as int
                    + final(s).rgb_to_gray_green as int <= 32768) || (final(s).rgb_to_gray_red
                    == old(s).rgb_to_gray_red && final(s).rgb_to_gray_green
                    == old(s).rgb_to_gray_green)
            }
        },
{
    let Some((color_type, bit_depth)) = s.image else {
        return Ok(
            Phase1Result {
                flags: s.flags,
                file: 0,
                screen: 0,
                need_tables: false,
                image_known: false,
            },
        );
    };
    // The file to screen gamma: `png_init_gamma_values` (CM1).
    let resolved = gamma::init_values(
        s.file_gamma,
        s.chunk_gamma,
        s.default_gamma,
        s.screen_gamma,
    );
    let flags = early(s, resolved);
    // The RGB to gray coefficients, from the primaries when none were set
    // (CO1, CP1, SM1).
    if let Some(have) = alpha::rgb_to_gray_source(
        flags,
        s.rgb_to_gray_set,
        s.seen_mdcv,
        s.seen_srgb,
        s.seen_chrm,
    ) {
        // The primaries when the chunks give them, by a match rather than
        // `Option::as_ref`, which would add vstd's contract for it.
        let xy = match (have, &s.chromaticities) {
            (true, Some(c)) => Some(c),
            _ => None,
        };
        let coefficients = match compose::default_coefficients(xy) {
            Ok(c) => c,
            Err(e) => {
                return Err(e);
            },
        };
        if let Some((red, green)) = coefficients {
            s.rgb_to_gray_red = red;
            s.rgb_to_gray_green = green;
        }
    }
    let ghost s1 = *s;
    let r = tail(s, flags, color_type, bit_depth, palette, trans_alpha);
    proof {
        assert(s1 == (Phase1State {
            rgb_to_gray_red: s1.rgb_to_gray_red,
            rgb_to_gray_green: s1.rgb_to_gray_green,
            ..spec_early(*old(s), resolved.file_gamma, resolved.screen_gamma, resolved.correct).0
        }));
    }
    Ok(r)
}

/// The gamma resolution's results stored, the gamma flag and the two alpha
/// cancellations (`spec_early`); the flags keep the RGB-to-gray bits and
/// say whether the correction is worth doing.
fn early(s: &mut Phase1State, resolved: gamma::Resolved) -> (f3: u32)
    ensures
        (*final(s), f3) == spec_early(
            *old(s),
            resolved.file_gamma,
            resolved.screen_gamma,
            resolved.correct,
        ),
        f3 & 0x60_0000u32 == old(s).flags & 0x60_0000u32,
        (f3 & 0x2000u32 != 0) == resolved.correct,
{
    s.file_gamma = resolved.file_gamma;
    s.screen_gamma = resolved.screen_gamma;
    let ghost f0 = s.flags;
    // PH1.
    let mut flags = gplan::gamma_flag(s.flags, resolved.correct);
    let ghost f1 = flags;
    proof {
        lemma_gamma_flag(f0, resolved.correct);
    }
    // Stripping the alpha channel cancels the alpha handling and the tRNS
    // (PT1).
    let (f, cancel) = alpha::strip_alpha_flags(flags);
    proof {
        lemma_kept(flags, f);
    }
    flags = f;
    if cancel {
        s.optimize_alpha = false;
        s.num_trans = 0;
    }
    // A screen gamma of about 1.0 makes encoding the alpha pointless (PT1).
    let (f, drop) = alpha::screen_alpha_flags(flags, s.screen_gamma);
    proof {
        lemma_kept(flags, f);
        lemma_same_rgb_to_gray(f, f1);
    }
    flags = f;
    if drop {
        s.optimize_alpha = false;
    }
    flags
}

/// The rest (`spec_tail`); the flags keep `PNG_GAMMA`.
fn tail(
    s: &mut Phase1State,
    f3: u32,
    color_type: u8,
    bit_depth: u8,
    palette: &[Color],
    trans_alpha: &mut [u8],
) -> (r: Phase1Result)
    ensures
        (*final(s), r, final(trans_alpha)@) == spec_tail(
            *old(s),
            f3,
            color_type,
            bit_depth,
            palette@,
            old(trans_alpha)@,
        ),
        (r.flags & 0x2000u32 != 0) == (f3 & 0x2000u32 != 0),
{
    let mut flags = f3;
    let palette_image = color_type == 3;
    // A gray background lets the gray to RGB step wait (BX1).
    let (is_gray, bg) = gplan::background_gray(flags, color_type, s.background);
    if is_gray {
        s.background_is_gray = true;
    }
    s.background = bg;
    let num_trans = s.num_trans as usize;
    if palette_image {
        // `png_init_palette_transformations` (PT1, PX1).
        let (has_alpha, has_transparency) = alpha::palette_alpha(trans_alpha, num_trans);
        let (f, drop) = alpha::alpha_presence_flags(flags, has_alpha, has_transparency);
        proof {
            lemma_kept(flags, f);
        }
        flags = f;
        if drop {
            s.optimize_alpha = false;
        }
        let (lookup, invert) = palette::palette_expand_steps(flags);
        if lookup {
            s.background = palette::palette_background(s.background, palette);
        }
        if invert {
            palette::invert_alphas(trans_alpha, num_trans);
            proof {
                assert(trans_alpha@ =~= spec_inverted(old(trans_alpha)@, num_trans as int));
            }
        }
    } else {
        // `png_init_rgb_transformations` (PT1, BX1).
        let (f, drop) = alpha::alpha_presence_flags(flags, color_type & 4 != 0, num_trans != 0);
        proof {
            lemma_kept(flags, f);
        }
        flags = f;
        if drop {
            s.optimize_alpha = false;
        }
        let (bg, trans) = gplan::expand_gray_background(
            flags,
            color_type,
            bit_depth,
            s.background,
            s.trans_color,
        );
        s.background = bg;
        s.trans_color = trans;
    }
    proof {
        lemma_same_rgb_to_gray(flags, f3);
    }
    // The background is in the depth the composing happens at (BD1).
    s.background = gplan::background_depth(s.background, flags, bit_depth);
    s.background_1 = s.background;
    let (file, screen) = (s.file_gamma, s.screen_gamma);
    // BD1.
    let need_tables = gplan::need_tables(
        flags,
        file,
        screen,
        s.background_gamma_type,
        s.background_gamma,
    );
    Phase1Result { flags, file, screen, need_tables, image_known: true }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// The fence's `init_phase1` before IT1, over the same state.
    fn fence(
        s: &mut Phase1State,
        palette: &[Color],
        trans_alpha: &mut [u8],
    ) -> Result<Phase1Result, CoefficientsInternal> {
        let mut flags = s.flags;
        let Some((color_type, bit_depth)) = s.image else {
            return Ok(Phase1Result {
                flags,
                file: 0,
                screen: 0,
                need_tables: false,
                image_known: false,
            });
        };
        let resolved =
            gamma::init_values(s.file_gamma, s.chunk_gamma, s.default_gamma, s.screen_gamma);
        s.file_gamma = resolved.file_gamma;
        s.screen_gamma = resolved.screen_gamma;
        flags = gplan::gamma_flag(flags, resolved.correct);
        let (f, cancel) = alpha::strip_alpha_flags(flags);
        flags = f;
        if cancel {
            s.optimize_alpha = false;
            s.num_trans = 0;
        }
        let (f, drop) = alpha::screen_alpha_flags(flags, s.screen_gamma);
        flags = f;
        if drop {
            s.optimize_alpha = false;
        }
        if let Some(have) = alpha::rgb_to_gray_source(
            flags,
            s.rgb_to_gray_set,
            s.seen_mdcv,
            s.seen_srgb,
            s.seen_chrm,
        ) {
            let xy = if have { s.chromaticities } else { None };
            if let Some((red, green)) = compose::default_coefficients(xy.as_ref())? {
                s.rgb_to_gray_red = red;
                s.rgb_to_gray_green = green;
            }
        }
        let (is_gray, bg) = gplan::background_gray(flags, color_type, s.background);
        if is_gray {
            s.background_is_gray = true;
        }
        s.background = bg;
        let num_trans = usize::from(s.num_trans);
        if color_type == 3 {
            let (has_alpha, has_transparency) = alpha::palette_alpha(trans_alpha, num_trans);
            let (f, drop) = alpha::alpha_presence_flags(flags, has_alpha, has_transparency);
            flags = f;
            if drop {
                s.optimize_alpha = false;
            }
            let (lookup, invert) = palette::palette_expand_steps(flags);
            if lookup {
                s.background = palette::palette_background(s.background, palette);
            }
            if invert {
                palette::invert_alphas(trans_alpha, num_trans);
            }
        } else {
            let (f, drop) = alpha::alpha_presence_flags(flags, color_type & 4 != 0, num_trans != 0);
            flags = f;
            if drop {
                s.optimize_alpha = false;
            }
            let (bg, trans) = gplan::expand_gray_background(
                flags,
                color_type,
                bit_depth,
                s.background,
                s.trans_color,
            );
            s.background = bg;
            s.trans_color = trans;
        }
        s.background = gplan::background_depth(s.background, flags, bit_depth);
        s.background_1 = s.background;
        let (file, screen) = (s.file_gamma, s.screen_gamma);
        let need_tables = gplan::need_tables(
            flags,
            file,
            screen,
            s.background_gamma_type,
            s.background_gamma,
        );
        Ok(Phase1Result {
            flags,
            file,
            screen,
            need_tables,
            image_known: true,
        })
    }

    #[test]
    fn phase1_is_the_fences() {
        // The flags the chain reads or writes.
        const BITS: [u32; 14] = [
            0x80, 0x100, 0x1000, 0x2000, 0x4_0000, 0x8_0000, 0x20_0000, 0x40_0000, 0x80_0000,
            0x200_0000, 0x4000, 0x0200, 0x0002, 0x0001,
        ];
        // Adobe RGB's primaries: coefficients that differ from Rec. 709's.
        let primaries = Chromaticities {
            white_x: 31270,
            white_y: 32900,
            red_x: 64000,
            red_y: 33000,
            green_x: 21000,
            green_y: 71000,
            blue_x: 15000,
            blue_y: 6000,
        };
        let gammas = [0, 45455, 100_000, 220_000, -1];
        let palette = [
            Color {
                red: 10,
                green: 20,
                blue: 30,
            },
            Color {
                red: 200,
                green: 100,
                blue: 50,
            },
            Color {
                red: 7,
                green: 8,
                blue: 9,
            },
        ];
        let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = || {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            seed >> 33
        };
        for _ in 0..200_000 {
            let mut flags = 0u32;
            for b in BITS {
                if next() & 1 == 1 {
                    flags |= b;
                }
            }
            let types = [0u8, 2, 3, 4, 6];
            let depths = [1u8, 2, 8, 16];
            let color_type = types[(next() % 5) as usize];
            let bit_depth = depths[(next() % 4) as usize];
            let g = |n: u64| gammas[(n % 5) as usize];
            let c16 = |n: u64| Color16 {
                pad: 0,
                index: (n % 3) as u8,
                red: (n % 300) as u16,
                green: ((n >> 3) % 300) as u16,
                blue: ((n >> 6) % 300) as u16,
                gray: ((n >> 9) % 300) as u16,
            };
            let mut s = Phase1State {
                flags,
                image: if next() % 16 == 0 {
                    None
                } else {
                    Some((color_type, bit_depth))
                },
                file_gamma: g(next()),
                chunk_gamma: g(next()),
                default_gamma: g(next()),
                screen_gamma: g(next()),
                optimize_alpha: next() & 1 == 1,
                num_trans: (next() % 4) as u16,
                rgb_to_gray_set: next() & 1 == 1,
                rgb_to_gray_red: 1000,
                rgb_to_gray_green: 2000,
                seen_mdcv: next() & 1 == 1,
                seen_srgb: next() & 1 == 1,
                seen_chrm: next() & 1 == 1,
                chromaticities: if next() & 1 == 1 {
                    Some(primaries)
                } else {
                    None
                },
                background: c16(next()),
                background_1: c16(next()),
                background_is_gray: next() & 1 == 1,
                trans_color: c16(next()),
                background_gamma_type: (next() % 4) as u8,
                background_gamma: g(next()),
            };
            let mut trans = [0u8, 128, 255, 40];
            let n = (next() % 5) as usize;
            let mut s2 = s;
            let mut trans2 = trans;
            let want = fence(&mut s2, &palette, &mut trans2[..n]);
            let got = phase1(&mut s, &palette, &mut trans[..n]);
            assert_eq!(got, want, "{s2:?}");
            assert_eq!(s, s2);
            assert_eq!(trans, trans2);
        }
    }
}
