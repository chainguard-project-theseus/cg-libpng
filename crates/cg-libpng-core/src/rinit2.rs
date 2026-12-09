//! The second half of `png_init_read_transformations` (pngrtran.c, libpng
//! 1.6.59): with the gamma tables built, the palette and the background.
//!
//! The fence copies the read struct's values into a [`Phase2State`], asks
//! [`phase2_plan`] which gammas the background needs correcting by, makes
//! those corrections (floating point, which Verus does not reason about),
//! runs [`phase2`] over the state, the palette, the tRNS alphas and the
//! three gamma tables, and writes the state back; it raises the warning
//! and the error the result names.
//!
//! Verified (verus/theorems/IT2.md): the state, the palette and the result
//! are upstream's chain of the steps in order (`spec_phase2`), given the
//! background gammas (GP1) and the fence's corrections of the background by
//! them.

use crate::compose;
#[cfg(verus_keep_ghost)]
use crate::compose::{
    spec_entry_alpha, spec_palette_back, spec_palette_back_table, spec_palette_compose,
    spec_palette_compose_gamma, spec_palette_gamma, spec_palette_shift,
};
use crate::gamma;
use crate::gplan::{self, BACKGROUND_GAMMA_FILE, BACKGROUND_GAMMA_SCREEN, Phase2Step};
#[cfg(verus_keep_ghost)]
use crate::gplan::{BACKGROUND_GAMMA_UNIQUE, spec_compose_backgrounds, spec_phase2_step};
use crate::info::{Color, Color8, Color16};
use crate::palette;
use crate::rinit::Phase1Result;
use vstd::prelude::*;

verus! {

/// The read struct's values the second half reads and writes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Phase2State {
    /// `png_ptr->transformations`, written once the chain is done.
    pub flags: u32,
    /// The image's colour type and bit depth, once the IHDR is read.
    pub image: Option<(u8, u8)>,
    pub num_palette: u16,
    pub num_trans: u16,
    pub optimize_alpha: bool,
    pub background: Color16,
    pub background_1: Color16,
    pub background_gamma_type: u8,
    pub background_gamma: i32,
    /// `png_ptr->sig_bit`, the sBIT chunk's bits.
    pub sig_bit: Color8,
}

/// Which corrections of the background the fence makes: `gammas` are
/// GP1's `(g, gs)` when the step uses them (None for an invalid background
/// gamma type, or when the step does not use them), and `depth` the bit
/// depth the corrections are at (8 for a palette image's background).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Phase2Plan {
    pub gammas: Option<(i32, i32)>,
    pub depth: u8,
}

/// `png_gamma_significant` (CM1).
pub open spec fn spec_significant(gv: i32) -> bool {
    !(gamma::FP_1 - gamma::GAMMA_THRESHOLD_FIXED <= gv <= gamma::FP_1
        + gamma::GAMMA_THRESHOLD_FIXED)
}

/// The fence's correction by `gv`, used only when `gv` is significant.
pub open spec fn spec_by(fixed: Option<Color16>, gv: i32) -> Option<Color16> {
    if spec_significant(gv) {
        fixed
    } else {
        None
    }
}

/// A palette image's background correction: its samples' low bytes (the
/// fence corrects them at depth 8, so they fit).
pub open spec fn spec_low(by: Option<Color16>) -> Option<Color> {
    match by {
        Some(c) => Some(
            Color { red: (c.red % 256) as u8, green: (c.green % 256) as u8, blue: (c.blue % 256) as u8 },
        ),
        None => None,
    }
}

/// `alpha_copy`: the tRNS alphas padded to 256 with opaque entries.
pub open spec fn spec_alpha_copy(alpha: Seq<u8>) -> Seq<u8> {
    Seq::new(256, |i: int| if i < alpha.len() { alpha[i] } else { 255u8 })
}

/// Whether the step uses GP1's background gammas.
pub open spec fn spec_uses_gammas(step: Phase2Step, gamma_type: u8) -> bool {
    step == Phase2Step::BackgroundGammas || (step == Phase2Step::PaletteComposeGamma && gamma_type
        != BACKGROUND_GAMMA_FILE)
}

/// The palette and the backgrounds `back`, `back_1` (PB1) of a palette
/// image's compose through the gamma tables.
pub open spec fn spec_palette_backs(
    s: Phase2State,
    gammas: Option<(i32, i32)>,
    fixed: (Option<Color16>, Option<Color16>),
    table: Seq<u8>,
    to_1: Seq<u8>,
) -> (Color, Color) {
    if s.background_gamma_type == BACKGROUND_GAMMA_FILE {
        (spec_palette_back_table(s.background, table), spec_palette_back_table(s.background, to_1))
    } else {
        let (g, gs) = match gammas {
            Some(x) => x,
            None => (gamma::FP_1, gamma::FP_1),
        };
        (
            spec_palette_back(s.background, spec_low(spec_by(fixed.1, gs))),
            spec_palette_back(s.background, spec_low(spec_by(fixed.0, g))),
        )
    }
}

/// PL1's entries of each palette step, over the whole palette.
pub open spec fn spec_compose_gamma_seq(
    pal: Seq<Color>,
    n: usize,
    alpha: Seq<u8>,
    num_trans: usize,
    back: Color,
    back_1: Color,
    table: Seq<u8>,
    to_1: Seq<u8>,
    from_1: Seq<u8>,
    optimize: bool,
) -> Seq<Color> {
    Seq::new(
        pal.len(),
        |i: int|
            if i < n {
                spec_palette_compose_gamma(
                    pal[i],
                    spec_entry_alpha(alpha, num_trans, i),
                    back,
                    back_1,
                    table,
                    to_1,
                    from_1,
                    optimize,
                )
            } else {
                pal[i]
            },
    )
}

pub open spec fn spec_gamma_seq(pal: Seq<Color>, n: usize, table: Seq<u8>) -> Seq<Color> {
    Seq::new(pal.len(), |i: int| if i < n { spec_palette_gamma(pal[i], table) } else { pal[i] })
}

pub open spec fn spec_compose_seq(pal: Seq<Color>, alpha: Seq<u8>, n: usize, back: Color) -> Seq<
    Color,
> {
    Seq::new(
        pal.len(),
        |i: int|
            if i < n && i < alpha.len() {
                spec_palette_compose(pal[i], alpha[i], back)
            } else {
                pal[i]
            },
    )
}

pub open spec fn spec_shift_seq(pal: Seq<Color>, n: usize, sig: Color8) -> Seq<Color> {
    Seq::new(
        pal.len(),
        |i: int|
            if i < n {
                spec_palette_shift(pal[i], sig.red, sig.green, sig.blue)
            } else {
                pal[i]
            },
    )
}

/// PH1's step's work: the state and the palette after it, or `None` for an
/// invalid background gamma type.
pub open spec fn spec_step(
    s: Phase2State,
    step: Phase2Step,
    gammas: Option<(i32, i32)>,
    fixed: (Option<Color16>, Option<Color16>),
    pal: Seq<Color>,
    alpha: Seq<u8>,
    table: Seq<u8>,
    to_1: Seq<u8>,
    from_1: Seq<u8>,
) -> Option<(Phase2State, Seq<Color>)> {
    let num = s.num_palette as usize;
    let num_trans = s.num_trans as usize;
    match step {
        Phase2Step::PaletteComposeGamma => {
            let (back, back_1) = spec_palette_backs(s, gammas, fixed, table, to_1);
            Some(
                (
                    Phase2State { optimize_alpha: false, ..s },
                    spec_compose_gamma_seq(
                        pal,
                        num,
                        spec_alpha_copy(alpha),
                        num_trans,
                        back,
                        back_1,
                        table,
                        to_1,
                        from_1,
                        s.optimize_alpha,
                    ),
                ),
            )
        },
        Phase2Step::BackgroundGammas => match gammas {
            None => None,
            Some((g, gs)) => {
                let (back, bg1) = spec_compose_backgrounds(
                    s.background,
                    s.background_1,
                    spec_by(fixed.0, g),
                    spec_by(fixed.1, gs),
                );
                Some(
                    (
                        Phase2State {
                            background: back,
                            background_1: bg1,
                            background_gamma_type: BACKGROUND_GAMMA_SCREEN,
                            ..s
                        },
                        pal,
                    ),
                )
            },
        },
        Phase2Step::PaletteGamma => Some((s, spec_gamma_seq(pal, num, table))),
        Phase2Step::PaletteCompose => Some(
            (
                s,
                spec_compose_seq(
                    pal,
                    spec_alpha_copy(alpha),
                    num_trans,
                    spec_palette_back(s.background, None),
                ),
            ),
        ),
        Phase2Step::Nothing => Some((s, pal)),
    }
}

/// The second half of `png_init_read_transformations`, given the background
/// gammas `gammas` and the fence's corrections `fixed` of the background by
/// `g` and `gs`: the state, the palette and the result (`Ok` of whether to
/// warn about gamma, background and RGB to gray; `Err` of the same for an
/// invalid background gamma type, which upstream raises after the warning).
pub open spec fn spec_phase2(
    s: Phase2State,
    ph: Phase1Result,
    gammas: Option<(i32, i32)>,
    fixed: (Option<Color16>, Option<Color16>),
    pal: Seq<Color>,
    alpha: Seq<u8>,
    table: Seq<u8>,
    to_1: Seq<u8>,
    from_1: Seq<u8>,
) -> (Phase2State, Seq<Color>, Result<bool, bool>) {
    match s.image {
        None => (s, pal, Ok(false)),
        Some((color_type, _)) => {
            let palette_image = color_type == 3;
            let (step, flags, warn) = spec_phase2_step(ph.flags, ph.need_tables, palette_image);
            match spec_step(s, step, gammas, fixed, pal, alpha, table, to_1, from_1) {
                None => (s, pal, Err(warn)),
                Some((s1, p1)) => {
                    // PH1's palette shift by sBIT.
                    let shift = flags & 0x8u32 != 0 && flags & 0x1000u32 == 0 && palette_image;
                    let f = if shift {
                        flags & !0x8u32
                    } else {
                        flags
                    };
                    let p2 = if shift {
                        spec_shift_seq(p1, s.num_palette as usize, s.sig_bit)
                    } else {
                        p1
                    };
                    (Phase2State { flags: f, ..s1 }, p2, Ok(warn))
                },
            }
        },
    }
}

/// Which gammas the fence corrects the background by, and at which depth.
///
/// Verified (verus/theorems/IT2.md): no gammas with no IHDR or when PH1's
/// step does not use them; otherwise GP1's `background_gammas` of the
/// state's gamma type and gamma and the first half's gammas (whose GP1
/// contract the `ensures` carry), at depth 8 for a palette image and the
/// image's own otherwise.
pub fn phase2_plan(s: &Phase2State, ph: Phase1Result) -> (r: Phase2Plan)
    ensures
        match s.image {
            None => r.gammas is None,
            Some((color_type, bit_depth)) => {
                let (step, _, _) = spec_phase2_step(ph.flags, ph.need_tables, color_type == 3);
                &&& !spec_uses_gammas(step, s.background_gamma_type) ==> r.gammas is None
                &&& spec_uses_gammas(step, s.background_gamma_type) ==> {
                    let t = s.background_gamma_type;
                    &&& r.gammas.is_none() <==> !(t == BACKGROUND_GAMMA_SCREEN || t
                        == BACKGROUND_GAMMA_FILE || t == BACKGROUND_GAMMA_UNIQUE)
                    &&& t == BACKGROUND_GAMMA_SCREEN ==> r.gammas == Some((ph.screen, gamma::FP_1))
                    &&& t == BACKGROUND_GAMMA_FILE && ph.file == 0 ==> r.gammas == Some(
                        (0i32, 0i32),
                    )
                    &&& t == BACKGROUND_GAMMA_UNIQUE && s.background_gamma == 0 ==> r.gammas
                        == Some((0i32, 0i32))
                }
                &&& r.depth == if step == Phase2Step::PaletteComposeGamma {
                    8u8
                } else {
                    bit_depth
                }
            },
        },
{
    let Some((color_type, bit_depth)) = s.image else {
        return Phase2Plan { gammas: None, depth: 8 };
    };
    let (step, _, _) = gplan::phase2_step(ph.flags, ph.need_tables, color_type == 3);
    let uses = matches!(step, Phase2Step::BackgroundGammas) || (matches!(
        step,
        Phase2Step::PaletteComposeGamma
    ) && s.background_gamma_type != BACKGROUND_GAMMA_FILE);
    let gammas = if uses {
        gplan::background_gammas(s.background_gamma_type, s.background_gamma, ph.file, ph.screen)
    } else {
        None
    };
    let depth = if matches!(step, Phase2Step::PaletteComposeGamma) {
        8u8
    } else {
        bit_depth
    };
    Phase2Plan { gammas, depth }
}

/// The fence's correction by `gv` when it is significant.
fn by(fixed: Option<Color16>, gv: i32) -> (r: Option<Color16>)
    ensures
        r == spec_by(fixed, gv),
{
    if gamma::significant(gv) {
        fixed
    } else {
        None
    }
}

/// The low bytes of a palette image's corrected background.
#[allow(clippy::cast_possible_truncation)]  // the low bytes, which the depth-8 corrections are
#[allow(clippy::manual_map)]  // a match, so that Verus reads it without vstd's closure contract
fn low(by: Option<Color16>) -> (r: Option<Color>)
    ensures
        r == spec_low(by),
{
    match by {
        Some(c) => Some(
            Color { red: (c.red % 256) as u8, green: (c.green % 256) as u8, blue: (c.blue % 256) as u8 },
        ),
        None => None,
    }
}

/// The second half of `png_init_read_transformations` over the state, the
/// palette, the tRNS alphas and the gamma tables (`table`, `to_1`,
/// `from_1`), given the plan's gammas and the fence's corrections `fixed`
/// of the background by `g` and `gs` (each used only when that gamma is
/// significant). Returns whether to warn about gamma, background and RGB to
/// gray; `Err` (of the same) for an invalid background gamma type, which
/// the fence raises after the warning.
///
/// Verified (verus/theorems/IT2.md), for every argument: the state, the
/// palette and the result are `spec_phase2`: PH1's step (PB1's backgrounds
/// and PL1's composed entries; BA1's backgrounds in the screen gamma; PL1's
/// entries through the gamma table; PL1's entries composed without gamma;
/// or nothing), then PH1's palette shift by sBIT (PL1's entries), each
/// upstream's, in upstream's order. With no IHDR nothing changes.
#[allow(clippy::too_many_arguments)]  // the state, the first half's result, the gammas, the corrections, the palette, the alphas, three tables
pub fn phase2(
    s: &mut Phase2State,
    ph: Phase1Result,
    gammas: Option<(i32, i32)>,
    fixed: (Option<Color16>, Option<Color16>),
    palette: &mut [Color],
    trans_alpha: &[u8],
    table: &[u8],
    to_1: &[u8],
    from_1: &[u8],
) -> (r: Result<bool, bool>)
    ensures
        ({
            let (st, pal, res) = spec_phase2(
                *old(s),
                ph,
                gammas,
                fixed,
                old(palette)@,
                trans_alpha@,
                table@,
                to_1@,
                from_1@,
            );
            *final(s) == st && final(palette)@ == pal && r == res
        }),
{
    let Some((color_type, _)) = s.image else {
        return Ok(false);
    };
    let ghost s0 = *s;
    let ghost p0 = palette@;
    let palette_image = color_type == 3;
    let num = s.num_palette as usize;
    let num_trans = s.num_trans as usize;
    // PH1: the step, the flags it leaves and the background warning.
    let (step, flags, warn) = gplan::phase2_step(ph.flags, ph.need_tables, palette_image);
    match step {
        Phase2Step::PaletteComposeGamma => {
            // PB1: the backgrounds at the screen gamma and at 1.0.
            let bg = s.background;
            let (back, back_1) = if s.background_gamma_type == BACKGROUND_GAMMA_FILE {
                (compose::palette_back_table(bg, table), compose::palette_back_table(bg, to_1))
            } else {
                let (g, gs) = match gammas {
                    Some(x) => x,
                    None => (gamma::FP_1, gamma::FP_1),
                };
                (
                    compose::palette_back(bg, low(by(fixed.1, gs))),
                    compose::palette_back(bg, low(by(fixed.0, g))),
                )
            };
            let alpha = palette::alpha_copy(trans_alpha);
            // PL1, each entry PE1.
            compose::palette_compose_gamma_entries(
                palette,
                num,
                &alpha,
                num_trans,
                back,
                back_1,
                table,
                to_1,
                from_1,
                s.optimize_alpha,
            );
            s.optimize_alpha = false;
            proof {
                assert(alpha@ =~= spec_alpha_copy(trans_alpha@));
                assert(palette@ =~= spec_compose_gamma_seq(
                    p0,
                    num,
                    spec_alpha_copy(trans_alpha@),
                    num_trans,
                    back,
                    back_1,
                    table@,
                    to_1@,
                    from_1@,
                    s0.optimize_alpha,
                ));
            }
        },
        Phase2Step::BackgroundGammas => {
            let Some((g, gs)) = gammas else {
                return Err(warn);
            };
            // BA1: the backgrounds, now in the screen gamma.
            let (back, bg1) = gplan::compose_backgrounds(
                s.background,
                s.background_1,
                by(fixed.0, g),
                by(fixed.1, gs),
            );
            s.background = back;
            s.background_1 = bg1;
            s.background_gamma_type = BACKGROUND_GAMMA_SCREEN;
        },
        Phase2Step::PaletteGamma => {
            // PL1, each entry PE1: the palette through the gamma table.
            compose::palette_gamma_entries(palette, num, table);
            proof {
                assert(palette@ =~= spec_gamma_seq(p0, num, table@));
            }
        },
        Phase2Step::PaletteCompose => {
            // PL1, each entry PE1: the transparent entries composed directly.
            let back = compose::palette_back(s.background, None);
            let alpha = palette::alpha_copy(trans_alpha);
            compose::palette_compose_entries(palette, &alpha, num_trans, back);
            proof {
                assert(alpha@ =~= spec_alpha_copy(trans_alpha@));
                assert(palette@ =~= spec_compose_seq(
                    p0,
                    spec_alpha_copy(trans_alpha@),
                    num_trans,
                    back,
                ));
            }
        },
        Phase2Step::Nothing => {},
    }
    let ghost p1 = palette@;
    // PH1: a palette shifted when it is not expanded takes the sBIT
    // chunk's bits, and the shift is done.
    let (f, shift_palette) = gplan::palette_shift_step(flags, palette_image);
    if shift_palette {
        let sig = s.sig_bit;
        // PL1, each entry PS1.
        compose::palette_shift_entries(palette, num, sig.red, sig.green, sig.blue);
        proof {
            assert(palette@ =~= spec_shift_seq(p1, num, s0.sig_bit));
        }
    }
    s.flags = f;
    Ok(warn)
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    /// `png_gamma_correct`, as the fence makes it.
    fn gamma_correct(bit_depth: u8, value: u16, gv: i32) -> u16 {
        if bit_depth == 8 {
            u16::from(gamma::correct_8bit(u32::from(value), gv))
        } else {
            gamma::correct_16bit(u32::from(value), gv)
        }
    }

    /// The fence's corrections for a plan.
    fn corrections(s: &Phase2State, plan: Phase2Plan) -> (Option<Color16>, Option<Color16>) {
        let bg = s.background;
        let by = |gv: i32| Color16 {
            red: gamma_correct(plan.depth, bg.red, gv),
            green: gamma_correct(plan.depth, bg.green, gv),
            blue: gamma_correct(plan.depth, bg.blue, gv),
            gray: gamma_correct(plan.depth, bg.gray, gv),
            ..bg
        };
        match plan.gammas {
            Some((g, gs)) => (
                gamma::significant(g).then(|| by(g)),
                gamma::significant(gs).then(|| by(gs)),
            ),
            None => (None, None),
        }
    }

    struct Tables<'a> {
        table: &'a [u8],
        to_1: &'a [u8],
        from_1: &'a [u8],
    }

    /// The fence's `init_phase2` (with `palette_backs` and
    /// `compose_palette_with_gamma`) before IT2, over the same state.
    fn fence(
        s: &mut Phase2State,
        ph: Phase1Result,
        palette: &mut [Color],
        trans_alpha: &[u8],
        t: &Tables<'_>,
    ) -> Result<bool, bool> {
        let Some((color_type, bit_depth)) = s.image else {
            return Ok(false);
        };
        let (file, screen, need_tables) = (ph.file, ph.screen, ph.need_tables);
        let palette_image = color_type == 3;
        let num_trans = usize::from(s.num_trans);
        let num = usize::from(s.num_palette);
        let (step, mut flags, warn_background) =
            gplan::phase2_step(ph.flags, need_tables, palette_image);
        match step {
            Phase2Step::PaletteComposeGamma => {
                let bg = s.background;
                let (back, back_1) = if s.background_gamma_type == BACKGROUND_GAMMA_FILE {
                    (
                        compose::palette_back_table(bg, t.table),
                        compose::palette_back_table(bg, t.to_1),
                    )
                } else {
                    let (g, gs) = gplan::background_gammas(
                        s.background_gamma_type,
                        s.background_gamma,
                        file,
                        screen,
                    )
                    .unwrap_or((gamma::FP_1, gamma::FP_1));
                    let make = |gv: i32| {
                        let by = gamma::significant(gv).then(|| Color {
                            red: gamma::correct_8bit(u32::from(bg.red), gv),
                            green: gamma::correct_8bit(u32::from(bg.green), gv),
                            blue: gamma::correct_8bit(u32::from(bg.blue), gv),
                        });
                        compose::palette_back(bg, by)
                    };
                    (make(gs), make(g))
                };
                let alpha = palette::alpha_copy(trans_alpha);
                compose::palette_compose_gamma_entries(
                    palette,
                    num,
                    &alpha,
                    num_trans,
                    back,
                    back_1,
                    t.table,
                    t.to_1,
                    t.from_1,
                    s.optimize_alpha,
                );
                s.optimize_alpha = false;
            }
            Phase2Step::BackgroundGammas => {
                let Some((g, gs)) = gplan::background_gammas(
                    s.background_gamma_type,
                    s.background_gamma,
                    file,
                    screen,
                ) else {
                    return Err(warn_background);
                };
                let bg = s.background;
                let by = |gv: i32| {
                    gamma::significant(gv).then(|| Color16 {
                        red: gamma_correct(bit_depth, bg.red, gv),
                        green: gamma_correct(bit_depth, bg.green, gv),
                        blue: gamma_correct(bit_depth, bg.blue, gv),
                        gray: gamma_correct(bit_depth, bg.gray, gv),
                        ..bg
                    })
                };
                let (back, bg1) = gplan::compose_backgrounds(bg, s.background_1, by(g), by(gs));
                s.background_1 = bg1;
                s.background = back;
                s.background_gamma_type = BACKGROUND_GAMMA_SCREEN;
            }
            Phase2Step::PaletteGamma => {
                compose::palette_gamma_entries(palette, num, t.table);
            }
            Phase2Step::PaletteCompose => {
                let bg = s.background;
                let byte = |v: u16| u8::try_from(v & 0xff).unwrap_or(0);
                let back = Color {
                    red: byte(bg.red),
                    green: byte(bg.green),
                    blue: byte(bg.blue),
                };
                let alpha = palette::alpha_copy(trans_alpha);
                compose::palette_compose_entries(palette, &alpha, num_trans, back);
            }
            Phase2Step::Nothing => {}
        }
        let (f, shift_palette) = gplan::palette_shift_step(flags, palette_image);
        flags = f;
        if shift_palette {
            let sig = s.sig_bit;
            compose::palette_shift_entries(palette, num, sig.red, sig.green, sig.blue);
        }
        s.flags = flags;
        Ok(warn_background)
    }

    #[test]
    fn phase2_is_the_fences() {
        // The flags the chain reads or writes.
        const BITS: [u32; 6] = [0x8, 0x80, 0x1000, 0x2000, 0x20_0000, 0x40_0000];
        let gammas = [0, 45455, 100_000, 103_000, 220_000, -1];
        let base: Vec<Color> = (0u8..=255)
            .map(|i| Color {
                red: i,
                green: i.wrapping_mul(7),
                blue: 255 - i,
            })
            .collect();
        let alphas: Vec<u8> = (0u8..=255).map(|i| i.wrapping_mul(37)).collect();
        // Tables of the shapes the fence builds (8-bit, 256 entries) and
        // empty ones (not built).
        let t8: Vec<u8> = (0u8..=255).map(|i| i.wrapping_mul(3)).collect();
        let to8: Vec<u8> = (0u8..=255).map(|i| i / 2).collect();
        let from8: Vec<u8> = (0u8..=255).map(|i| i.saturating_add(9)).collect();
        let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = || {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            seed >> 33
        };
        for _ in 0..100_000 {
            let mut flags = 0u32;
            for b in BITS {
                if next() & 1 == 1 {
                    flags |= b;
                }
            }
            let pick = |v: u64, n: usize| usize::try_from(v).unwrap_or(0) % n;
            let color_type = [0u8, 2, 3, 4, 6][pick(next(), 5)];
            let bit_depth = [1u8, 2, 4, 8, 16][pick(next(), 5)];
            let sample = |v: u64| -> u16 {
                if v & 1 == 0 {
                    u16::try_from((v >> 1) & 0xff).unwrap_or(0)
                } else {
                    u16::try_from((v >> 1) & 0xffff).unwrap_or(0)
                }
            };
            let gray_bg = next() & 3 == 0;
            let r = sample(next());
            let bg = Color16 {
                pad: 0,
                index: u8::try_from(next() & 0xff).unwrap_or(0),
                red: r,
                green: if gray_bg { r } else { sample(next()) },
                blue: if gray_bg { r } else { sample(next()) },
                gray: if gray_bg && next() & 1 == 0 {
                    r
                } else {
                    sample(next())
                },
            };
            let bg1 = Color16 {
                pad: 0,
                index: 1,
                red: sample(next()),
                green: sample(next()),
                blue: sample(next()),
                gray: sample(next()),
            };
            let mut s = Phase2State {
                flags: u32::try_from(next()).unwrap_or(0),
                image: if next() % 16 == 0 {
                    None
                } else {
                    Some((color_type, bit_depth))
                },
                num_palette: u16::try_from(next() % 300).unwrap_or(0),
                num_trans: u16::try_from(next() % 300).unwrap_or(0),
                optimize_alpha: next() & 1 == 1,
                background: bg,
                background_1: bg1,
                background_gamma_type: u8::try_from(next() % 5).unwrap_or(0),
                background_gamma: gammas[pick(next(), gammas.len())],
                sig_bit: Color8 {
                    red: u8::try_from(next() % 10).unwrap_or(0),
                    green: u8::try_from(next() % 10).unwrap_or(0),
                    blue: u8::try_from(next() % 10).unwrap_or(0),
                    gray: 0,
                    alpha: 0,
                },
            };
            let ph = Phase1Result {
                flags,
                file: gammas[pick(next(), gammas.len())],
                screen: gammas[pick(next(), gammas.len())],
                need_tables: next() & 1 == 1,
                image_known: true,
            };
            let built = next() & 7 != 0;
            let t = if built {
                Tables {
                    table: &t8,
                    to_1: &to8,
                    from_1: &from8,
                }
            } else {
                Tables {
                    table: &[],
                    to_1: &[],
                    from_1: &[],
                }
            };
            let len = pick(next(), 257);
            let alen = pick(next(), 257);
            let mut want_pal = base[..len].to_vec();
            let mut got_pal = want_pal.clone();
            let alpha = &alphas[..alen];
            let mut want = s;
            let want_r = fence(&mut want, ph, &mut want_pal, alpha, &t);
            let plan = phase2_plan(&s, ph);
            let fixed = corrections(&s, plan);
            let got_r = phase2(
                &mut s,
                ph,
                plan.gammas,
                fixed,
                &mut got_pal,
                alpha,
                t.table,
                t.to_1,
                t.from_1,
            );
            assert_eq!(got_r, want_r, "{want:?} {ph:?}");
            assert_eq!(s, want, "{ph:?}");
            assert_eq!(got_pal, want_pal, "{want:?} {ph:?}");
        }
    }
}
