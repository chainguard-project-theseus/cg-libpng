//! The read side's gamma decisions that come before any table is built:
//! what `png_build_gamma_table` makes for an image, and which corrections
//! the background's gamma type asks for.
//!
//! Upstream: `png_build_gamma_table` (png.c) and the background part of
//! `png_init_read_transformations` (pngrtran.c).
//!
//! Every function here is verified (verus/theorems/GP1.md). The
//! reciprocals they pass on come from `gamma::reciprocal` and
//! `gamma::reciprocal2`, which are trusted (seams S-cm2 and S-cm5,
//! discharged by Kani; verus/theorems/CM1.md). `gamma_flag`,
//! `phase2_step` and `palette_shift_step` (the rest of
//! `png_init_read_transformations`' flag choices) are verified in
//! verus/theorems/PH1.md.

#[cfg(verus_keep_ghost)]
use crate::gamma::MAX_GAMMA_8;
use crate::gamma::{self, FP_1};
use crate::ihdr::Ihdr;
use crate::info::{Color8, Color16};
use crate::rtran::flag;
use vstd::prelude::*;

verus! {

/// What `png_build_gamma_table` makes for an image: the sizes and the
/// gammas, worked out before anything is allocated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TablePlan {
    /// The image's bit depth: the 8 bit tables up to 8, else the 16 bit ones.
    pub bit_depth: u8,
    /// Whether the tables to and from linear are built (compose or RGB to
    /// gray).
    pub linear: bool,
    /// Whether 16 bit data is reduced to 8 bits (strip or scale).
    pub reducing: bool,
    /// The 16 bit table's `gamma_shift`.
    pub shift: u32,
    /// The file to screen correction (`gamma::correction`).
    pub correction: i32,
    /// File to linear: the reciprocal of the file gamma.
    pub file_to_linear: i32,
    /// Linear to screen: the reciprocal of the screen gamma, or the file
    /// gamma when the screen gamma is unknown.
    pub linear_to_screen: i32,
}

/// The significant bits `png_build_gamma_table` reads from sBIT: the
/// largest of red, green and blue for a colour image, the gray otherwise.
pub open spec fn spec_sig_bit(color_type: u8, sig: Color8) -> u8 {
    if color_type & 2 != 0 {
        let rg = if sig.red >= sig.green {
            sig.red
        } else {
            sig.green
        };
        if rg >= sig.blue {
            rg
        } else {
            sig.blue
        }
    } else {
        sig.gray
    }
}

/// `gamma::shift_16`'s result (CM1): the insignificant bits, at least
/// `16 - PNG_MAX_GAMMA_8` when reducing to 8 bits, at most 8.
pub open spec fn spec_shift_16(sig_bit: u8, reducing_to_8: bool) -> u32 {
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
}

/// `png_build_gamma_table`'s plan for an image with IHDR `image`, sBIT
/// `sig`, file and screen gammas `file` and `screen`, and the
/// transformations `flags`; None before the IHDR is read.
///
/// Verified (verus/theorems/GP1.md): the bit depth is the image's;
/// `linear` and `reducing` are the flag tests; the shift is `shift_16` of
/// the significant bits; the correction is `FP_1` with no screen gamma
/// and 0 for a file gamma of 0 (`gamma::correction`); file to linear is 0
/// for a file gamma of 0; linear to screen is the file gamma with no
/// screen gamma.
#[allow(clippy::question_mark)]  // the match is the form Verus reads
pub fn plan_gamma_tables(
    image: Option<Ihdr>,
    sig: Color8,
    file: i32,
    screen: i32,
    flags: u32,
) -> (r: Option<TablePlan>)
    ensures
        image.is_none() <==> r.is_none(),
        r matches Some(p) ==> {
            let i = image.unwrap();
            &&& p.bit_depth == i.bit_depth
            &&& p.linear == (flags & (flag::COMPOSE | flag::RGB_TO_GRAY) != 0)
            &&& p.reducing == (flags & (flag::STRIP_16 | flag::SCALE_16) != 0)
            &&& p.shift == spec_shift_16(spec_sig_bit(i.color_type, sig), p.reducing)
            &&& p.shift <= 8
            &&& screen <= 0 ==> p.correction == FP_1
            &&& screen > 0 && file == 0 ==> p.correction == 0
            &&& file == 0 ==> p.file_to_linear == 0
            &&& screen <= 0 ==> p.linear_to_screen == file
        },
{
    let i = match image {
        Some(i) => i,
        None => return None,
    };
    let sig_bit = if i.color_type & 2 != 0 {
        let rg = if sig.red >= sig.green {
            sig.red
        } else {
            sig.green
        };
        if rg >= sig.blue {
            rg
        } else {
            sig.blue
        }
    } else {
        sig.gray
    };
    let reducing = flags & (flag::STRIP_16 | flag::SCALE_16) != 0;
    Some(
        TablePlan {
            bit_depth: i.bit_depth,
            linear: flags & (flag::COMPOSE | flag::RGB_TO_GRAY) != 0,
            reducing,
            shift: gamma::shift_16(sig_bit, reducing),
            correction: gamma::correction(file, screen),
            file_to_linear: gamma::reciprocal(file),
            linear_to_screen: if screen > 0 {
                gamma::reciprocal(screen)
            } else {
                file
            },
        },
    )
}

/// `PNG_BACKGROUND_GAMMA_SCREEN`.
pub const BACKGROUND_GAMMA_SCREEN: u8 = 1;

/// `PNG_BACKGROUND_GAMMA_FILE`.
pub const BACKGROUND_GAMMA_FILE: u8 = 2;

/// `PNG_BACKGROUND_GAMMA_UNIQUE`.
pub const BACKGROUND_GAMMA_UNIQUE: u8 = 3;

/// The correction to linear (`g`) and to the screen (`gs`) that a
/// background of gamma type `gamma_type` (and gamma `background_gamma`,
/// for a unique one) asks for, with file and screen gammas `file` and
/// `screen`: `(screen, FP_1)` for the screen's; the reciprocal of the file
/// gamma and of the file and screen gammas' product for the file's; the
/// same with the background's own gamma for a unique one; None for any
/// other type.
///
/// Verified (verus/theorems/GP1.md): None exactly for the other types;
/// `(screen, FP_1)` for the screen type; for the file and unique types,
/// the gamma whose reciprocals are taken is the file's or the
/// background's, so a zero gamma gives `(0, 0)`.
pub fn background_gammas(gamma_type: u8, background_gamma: i32, file: i32, screen: i32) -> (r:
    Option<(i32, i32)>)
    ensures
        r.is_none() <==> !(gamma_type == BACKGROUND_GAMMA_SCREEN || gamma_type
            == BACKGROUND_GAMMA_FILE || gamma_type == BACKGROUND_GAMMA_UNIQUE),
        gamma_type == BACKGROUND_GAMMA_SCREEN ==> r == Some((screen, FP_1)),
        gamma_type == BACKGROUND_GAMMA_FILE && file == 0 ==> r == Some((0i32, 0i32)),
        gamma_type == BACKGROUND_GAMMA_UNIQUE && background_gamma == 0 ==> r == Some((0i32, 0i32)),
{
    if gamma_type == BACKGROUND_GAMMA_SCREEN {
        Some((screen, FP_1))
    } else if gamma_type == BACKGROUND_GAMMA_FILE {
        Some((gamma::reciprocal(file), gamma::reciprocal2(file, screen)))
    } else if gamma_type == BACKGROUND_GAMMA_UNIQUE {
        Some((gamma::reciprocal(background_gamma), gamma::reciprocal2(background_gamma, screen)))
    } else {
        None
    }
}

/// `png_init_read_transformations`' background for a non-palette compose
/// with gamma (pngrtran.c): `by_g` and `by_gs` are the background `bg`'s
/// channels corrected by `g` and by `gs`, each present exactly when that
/// gamma is significant. The grays are corrected first; then a colour
/// background (red differing from green, from blue, or from the corrected
/// gray) has its colour channels corrected, and a gray one takes its gray
/// in each colour channel. Gives the new `background` and `background_1`.
pub open spec fn spec_compose_backgrounds(
    bg: Color16,
    bg1: Color16,
    by_g: Option<Color16>,
    by_gs: Option<Color16>,
) -> (Color16, Color16) {
    let g1 = match by_g {
        Some(c) => c.gray,
        None => bg1.gray,
    };
    let gb = match by_gs {
        Some(c) => c.gray,
        None => bg.gray,
    };
    if bg.red != bg.green || bg.red != bg.blue || bg.red != gb {
        let back = match by_gs {
            Some(c) => Color16 { red: c.red, green: c.green, blue: c.blue, gray: gb, ..bg },
            None => Color16 { gray: gb, ..bg },
        };
        let one = match by_g {
            Some(c) => Color16 { red: c.red, green: c.green, blue: c.blue, gray: g1, ..bg1 },
            None => Color16 { gray: g1, ..bg1 },
        };
        (back, one)
    } else {
        (
            Color16 { red: gb, green: gb, blue: gb, gray: gb, ..bg },
            Color16 { red: g1, green: g1, blue: g1, gray: g1, ..bg1 },
        )
    }
}

/// `spec_compose_backgrounds`.
///
/// Verified (verus/theorems/BA1.md).
pub fn compose_backgrounds(
    bg: Color16,
    bg1: Color16,
    by_g: Option<Color16>,
    by_gs: Option<Color16>,
) -> (r: (Color16, Color16))
    ensures
        r == spec_compose_backgrounds(bg, bg1, by_g, by_gs),
{
    let mut one = bg1;
    let mut back = bg;
    if let Some(c) = by_g {
        one.gray = c.gray;
    }
    if let Some(c) = by_gs {
        back.gray = c.gray;
    }
    if bg.red != bg.green || bg.red != bg.blue || bg.red != back.gray {
        if let Some(c) = by_g {
            one.red = c.red;
            one.green = c.green;
            one.blue = c.blue;
        }
        if let Some(c) = by_gs {
            back.red = c.red;
            back.green = c.green;
            back.blue = c.blue;
        }
    } else {
        one.red = one.gray;
        one.green = one.gray;
        one.blue = one.gray;
        back.red = back.gray;
        back.green = back.gray;
        back.blue = back.gray;
    }
    (back, one)
}

/// A 16 bit background sample taken to 8 bits for `PNG_EXPAND_16`'s
/// compose: `(v * 255 + 32895) >> 16`.
pub open spec fn spec_chop(v: u16) -> u16 {
    ((v as int * 255 + 32895) / 65536) as u16
}

/// `png_init_read_transformations`' background depth (pngrtran.c): when
/// composing (`PNG_COMPOSE` set, `PNG_BACKGROUND_EXPAND` clear),
/// `PNG_EXPAND_16` on an image under 16 bits takes each sample down by
/// `spec_chop`, and `PNG_STRIP_16` or `PNG_SCALE_16` on a 16 bit image
/// takes each up by 257 (modulo 2^16); else the background is kept. The
/// index is kept.
pub open spec fn spec_background_depth(bg: Color16, flags: u32, bit_depth: u8) -> Color16 {
    let composing = flags & 0x0080u32 != 0 && flags & 0x0100u32 == 0;
    if composing && flags & 0x0200u32 != 0 && bit_depth != 16 {
        Color16 {
            red: spec_chop(bg.red),
            green: spec_chop(bg.green),
            blue: spec_chop(bg.blue),
            gray: spec_chop(bg.gray),
            ..bg
        }
    } else if composing && flags & (0x0400u32 | 0x400_0000u32) != 0 && bit_depth == 16 {
        Color16 {
            red: ((bg.red as int * 257) % 65536) as u16,
            green: ((bg.green as int * 257) % 65536) as u16,
            blue: ((bg.blue as int * 257) % 65536) as u16,
            gray: ((bg.gray as int * 257) % 65536) as u16,
            ..bg
        }
    } else {
        bg
    }
}

/// `spec_chop`.
#[allow(clippy::cast_possible_truncation)]  // at most 255
fn chop(v: u16) -> (r: u16)
    ensures
        r == spec_chop(v),
{
    let x = v as u32 * 255 + 32895;
    assert(x / 65536 <= 255) by (nonlinear_arith)
        requires
            x == v as u32 * 255 + 32895,
            v <= 65535,
    ;
    (x / 65536) as u16
}

/// `v * 257` modulo 2^16.
#[allow(clippy::cast_possible_truncation)]  // the low 16 bits
fn times257(v: u16) -> (r: u16)
    ensures
        r == ((v as int * 257) % 65536) as u16,
{
    ((v as u32 * 257) % 65536) as u16
}

/// `spec_background_depth`.
///
/// Verified (verus/theorems/BD1.md).
pub fn background_depth(bg: Color16, flags: u32, bit_depth: u8) -> (r: Color16)
    ensures
        r == spec_background_depth(bg, flags, bit_depth),
{
    let composing = flags & flag::COMPOSE != 0 && flags & flag::BACKGROUND_EXPAND == 0;
    if composing && flags & flag::EXPAND_16 != 0 && bit_depth != 16 {
        Color16 {
            red: chop(bg.red),
            green: chop(bg.green),
            blue: chop(bg.blue),
            gray: chop(bg.gray),
            ..bg
        }
    } else if composing && flags & (flag::STRIP_16 | flag::SCALE_16) != 0 && bit_depth == 16 {
        Color16 {
            red: times257(bg.red),
            green: times257(bg.green),
            blue: times257(bg.blue),
            gray: times257(bg.gray),
            ..bg
        }
    } else {
        bg
    }
}

/// Whether `png_init_read_transformations` needs the gamma tables
/// (pngrtran.c): `PNG_GAMMA`; or RGB to gray with a significant file or
/// screen gamma; or compose with a significant file or screen gamma, or a
/// unique background gamma that is significant; or alpha encoding with a
/// significant screen gamma.
pub open spec fn spec_need_tables(
    flags: u32,
    file: i32,
    screen: i32,
    gamma_type: u8,
    background_gamma: i32,
) -> bool {
    flags & 0x2000u32 != 0 || (flags & 0x60_0000u32 != 0 && (spec_sig(file) || spec_sig(screen)))
        || (flags & 0x0080u32 != 0 && (spec_sig(file) || spec_sig(screen) || (gamma_type == 3
        && spec_sig(background_gamma)))) || (flags & 0x80_0000u32 != 0 && spec_sig(screen))
}

/// `png_gamma_significant` (`gamma::significant`, CM1): outside
/// `FP_1 +- PNG_GAMMA_THRESHOLD_FIXED` (5000).
pub open spec fn spec_sig(g: i32) -> bool {
    !(100_000 - 5_000 <= g <= 100_000 + 5_000)
}

/// `spec_need_tables`.
///
/// Verified (verus/theorems/BD1.md).
pub fn need_tables(flags: u32, file: i32, screen: i32, gamma_type: u8, background_gamma: i32) -> (r:
    bool)
    ensures
        r == spec_need_tables(flags, file, screen, gamma_type, background_gamma),
{
    let (sf, ss) = (gamma::significant(file), gamma::significant(screen));
    flags & flag::GAMMA != 0 || (flags & flag::RGB_TO_GRAY != 0 && (sf || ss)) || (flags
        & flag::COMPOSE != 0 && (sf || ss || (gamma_type == BACKGROUND_GAMMA_UNIQUE
        && gamma::significant(background_gamma)))) || (flags & flag::ENCODE_ALPHA != 0 && ss)
}

/// `png_init_read_transformations` (pngrtran.c): whether the background is
/// gray, and the background. With `PNG_BACKGROUND_EXPAND` (0x100) it is
/// gray exactly when the colour type has no colour bit (2); else, with
/// `PNG_COMPOSE` (0x80) and `PNG_GRAY_TO_RGB` (0x4000), when its red,
/// green and blue are equal, and then its gray becomes its red. Otherwise
/// it is not gray. The background changes only in that one case.
pub open spec fn spec_background_gray(flags: u32, color_type: u8, bg: Color16) -> (bool, Color16) {
    if flags & 0x100u32 != 0 {
        (color_type & 2u8 == 0, bg)
    } else if flags & 0x80u32 != 0 && flags & 0x4000u32 != 0 && bg.red == bg.green && bg.red
        == bg.blue {
        (true, Color16 { gray: bg.red, ..bg })
    } else {
        (false, bg)
    }
}

/// `spec_background_gray`.
///
/// Verified (verus/theorems/BX1.md).
pub fn background_gray(flags: u32, color_type: u8, bg: Color16) -> (r: (bool, Color16))
    ensures
        r == spec_background_gray(flags, color_type, bg),
{
    if flags & flag::BACKGROUND_EXPAND != 0 {
        (color_type & 2 == 0, bg)
    } else if flags & flag::COMPOSE != 0 && flags & flag::GRAY_TO_RGB != 0 && bg.red == bg.green
        && bg.red == bg.blue {
        (true, Color16 { gray: bg.red, ..bg })
    } else {
        (false, bg)
    }
}

/// The factor that takes a gray sample of `bit_depth` bits to 8 bits:
/// 0xff for 1, 0x55 for 2, 0x11 for 4, else 1.
pub open spec fn spec_gray_scale(bit_depth: u8) -> u16 {
    if bit_depth == 1 {
        0xff
    } else if bit_depth == 2 {
        0x55
    } else if bit_depth == 4 {
        0x11
    } else {
        1
    }
}

/// `v * k` modulo 2^16, as upstream's 16 bit store.
pub open spec fn spec_mul16(v: u16, k: u16) -> u16 {
    ((v as int * k as int) % 65536) as u16
}

/// `png_init_rgb_transformations` (pngrtran.c): for a gray image expanded
/// with `PNG_BACKGROUND_EXPAND` (0x100) and `PNG_EXPAND` (0x1000), the
/// background's red, green and blue become its gray scaled to 8 bits
/// (`spec_gray_scale`), and without `PNG_EXPAND_tRNS` (0x200_0000) the
/// tRNS colour's do too from its gray. Otherwise both are kept.
pub open spec fn spec_expand_gray_background(
    flags: u32,
    color_type: u8,
    bit_depth: u8,
    bg: Color16,
    trans: Color16,
) -> (Color16, Color16) {
    if flags & 0x100u32 != 0 && flags & 0x1000u32 != 0 && color_type & 2u8 == 0 {
        let g = spec_mul16(bg.gray, spec_gray_scale(bit_depth));
        let t = spec_mul16(trans.gray, spec_gray_scale(bit_depth));
        (
            Color16 { red: g, green: g, blue: g, ..bg },
            if flags & 0x200_0000u32 == 0 {
                Color16 { red: t, green: t, blue: t, ..trans }
            } else {
                trans
            },
        )
    } else {
        (bg, trans)
    }
}

/// `spec_mul16`.
#[allow(clippy::cast_possible_truncation)]  // the low 16 bits
fn mul16(v: u16, k: u16) -> (r: u16)
    ensures
        r == spec_mul16(v, k),
{
    assert(v as u32 * k as u32 <= 65535 * 65535) by (nonlinear_arith)
        requires
            v <= 65535,
            k <= 65535,
    ;
    ((v as u32 * k as u32) % 65536) as u16
}

/// `spec_expand_gray_background`.
///
/// Verified (verus/theorems/BX1.md).
pub fn expand_gray_background(
    flags: u32,
    color_type: u8,
    bit_depth: u8,
    bg: Color16,
    trans: Color16,
) -> (r: (Color16, Color16))
    ensures
        r == spec_expand_gray_background(flags, color_type, bit_depth, bg, trans),
{
    if flags & flag::BACKGROUND_EXPAND != 0 && flags & flag::EXPAND != 0 && color_type & 2 == 0 {
        let scale: u16 = match bit_depth {
            1 => 0xff,
            2 => 0x55,
            4 => 0x11,
            _ => 1,
        };
        let g = mul16(bg.gray, scale);
        let t = mul16(trans.gray, scale);
        (
            Color16 { red: g, green: g, blue: g, ..bg },
            if flags & flag::EXPAND_TRNS == 0 {
                Color16 { red: t, green: t, blue: t, ..trans }
            } else {
                trans
            },
        )
    } else {
        (bg, trans)
    }
}

/// `png_init_read_transformations` after `png_init_gamma_values`:
/// `PNG_GAMMA` (0x2000) set when the gammas ask for a correction, else
/// cleared.
///
/// Verified (verus/theorems/PH1.md).
pub fn gamma_flag(flags: u32, correct: bool) -> (r: u32)
    ensures
        r == (if correct {
            flags | 0x2000u32
        } else {
            flags & !0x2000u32
        }),
{
    if correct {
        flags | flag::GAMMA
    } else {
        flags & !flag::GAMMA
    }
}

/// The step `png_init_read_transformations` takes once it knows whether
/// it needs the gamma tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase2Step {
    /// Compose the transparent palette entries through the gamma tables
    /// (`png_ptr->palette` and the background, `PNG_COMPOSE` with tables).
    PaletteComposeGamma,
    /// Bring the background into the screen gamma (`PNG_COMPOSE` with
    /// tables, not a palette).
    BackgroundGammas,
    /// Put the palette through the gamma table (tables, no `PNG_COMPOSE`).
    PaletteGamma,
    /// Compose the transparent palette entries with no gamma (no tables).
    PaletteCompose,
    /// None of these.
    Nothing,
}

/// `png_init_read_transformations` (pngrtran.c, libpng 1.6.59): with the
/// tables and `PNG_COMPOSE` (0x80), a palette is composed through them
/// and loses `PNG_COMPOSE | PNG_GAMMA` (0x2080), else the background's
/// gammas are composed; either warns when `PNG_RGB_TO_GRAY` (0x60_0000)
/// is on too. With the tables and no `PNG_COMPOSE`, a palette that is not
/// both expanded (`PNG_EXPAND`, 0x1000) and turned gray goes through the
/// gamma table and loses `PNG_GAMMA` (0x2000). With no tables, a palette
/// with `PNG_COMPOSE` is composed directly and loses `PNG_COMPOSE`.
/// The tuple is the step, the new flags and the background warning.
pub open spec fn spec_phase2_step(flags: u32, need_tables: bool, palette: bool) -> (
    Phase2Step,
    u32,
    bool,
) {
    if need_tables {
        if flags & 0x80u32 != 0 {
            let warn = flags & 0x60_0000u32 != 0;
            if palette {
                (Phase2Step::PaletteComposeGamma, flags & !0x2080u32, warn)
            } else {
                (Phase2Step::BackgroundGammas, flags, warn)
            }
        } else if palette && (flags & 0x1000u32 == 0 || flags & 0x60_0000u32 == 0) {
            (Phase2Step::PaletteGamma, flags & !0x2000u32, false)
        } else {
            (Phase2Step::Nothing, flags, false)
        }
    } else if flags & 0x80u32 != 0 && palette {
        (Phase2Step::PaletteCompose, flags & !0x80u32, false)
    } else {
        (Phase2Step::Nothing, flags, false)
    }
}

/// `spec_phase2_step`.
///
/// Verified (verus/theorems/PH1.md).
pub fn phase2_step(flags: u32, need_tables: bool, palette: bool) -> (r: (Phase2Step, u32, bool))
    ensures
        r == spec_phase2_step(flags, need_tables, palette),
{
    if need_tables {
        if flags & flag::COMPOSE != 0 {
            let warn = flags & flag::RGB_TO_GRAY != 0;
            if palette {
                assert(flags & !(0x80u32 | 0x2000u32) == flags & !0x2080u32) by (bit_vector);
                (Phase2Step::PaletteComposeGamma, flags & !(flag::COMPOSE | flag::GAMMA), warn)
            } else {
                (Phase2Step::BackgroundGammas, flags, warn)
            }
        } else if palette && (flags & flag::EXPAND == 0 || flags & flag::RGB_TO_GRAY == 0) {
            (Phase2Step::PaletteGamma, flags & !flag::GAMMA, false)
        } else {
            (Phase2Step::Nothing, flags, false)
        }
    } else if flags & flag::COMPOSE != 0 && palette {
        (Phase2Step::PaletteCompose, flags & !flag::COMPOSE, false)
    } else {
        (Phase2Step::Nothing, flags, false)
    }
}

/// `png_init_read_transformations`' palette shift: with `PNG_SHIFT` (0x8)
/// and no `PNG_EXPAND` (0x1000) on a palette image, the palette entries
/// are shifted once and `PNG_SHIFT` is cleared. The bool is whether to
/// shift them.
///
/// Verified (verus/theorems/PH1.md).
pub fn palette_shift_step(flags: u32, palette: bool) -> (r: (u32, bool))
    ensures
        r == (if flags & 0x8u32 != 0 && flags & 0x1000u32 == 0 && palette {
            (flags & !0x8u32, true)
        } else {
            (flags, false)
        }),
{
    if flags & flag::SHIFT != 0 && flags & flag::EXPAND == 0 && palette {
        (flags & !flag::SHIFT, true)
    } else {
        (flags, false)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gamma::MAX_GAMMA_8;

    fn ihdr(bit_depth: u8, color_type: u8) -> Ihdr {
        Ihdr {
            width: 1,
            height: 1,
            bit_depth,
            color_type,
            ..Ihdr::default()
        }
    }

    #[test]
    fn no_header_no_plan() {
        assert_eq!(
            plan_gamma_tables(None, Color8::default(), 45455, 220_000, 0),
            None
        );
    }

    #[test]
    fn the_plan_follows_the_image_and_the_flags() {
        let sig = Color8 {
            red: 5,
            green: 12,
            blue: 9,
            gray: 3,
            alpha: 0,
        };
        let p = plan_gamma_tables(Some(ihdr(16, 2)), sig, 45455, 220_000, flag::COMPOSE).unwrap();
        assert_eq!(p.bit_depth, 16);
        assert!(p.linear && !p.reducing);
        // Colour: the largest of the colour bits, 12, leaves 4.
        assert_eq!(p.shift, 4);
        assert_eq!(p.correction, gamma::correction(45455, 220_000));
        assert_eq!(p.file_to_linear, gamma::reciprocal(45455));
        assert_eq!(p.linear_to_screen, gamma::reciprocal(220_000));
        // Gray: the gray bits, 3, leave 13, at most 8.
        let g = plan_gamma_tables(Some(ihdr(16, 0)), sig, 45455, 0, flag::STRIP_16).unwrap();
        assert!(!g.linear && g.reducing);
        assert_eq!(g.shift, 8);
        assert_eq!(g.correction, FP_1);
        assert_eq!(g.linear_to_screen, 45455);
        let s = plan_gamma_tables(
            Some(ihdr(8, 6)),
            sig,
            45455,
            220_000,
            flag::RGB_TO_GRAY | flag::SCALE_16,
        );
        let s = s.unwrap();
        assert!(s.linear && s.reducing);
        assert_eq!(s.bit_depth, 8);
        // Reducing to 8 bits keeps at least 16 - PNG_MAX_GAMMA_8 of shift.
        let full = Color8 {
            red: 16,
            green: 16,
            blue: 16,
            gray: 16,
            alpha: 0,
        };
        assert_eq!(
            plan_gamma_tables(Some(ihdr(16, 2)), full, 1, 1, 0)
                .unwrap()
                .shift,
            0
        );
        assert_eq!(
            plan_gamma_tables(Some(ihdr(16, 2)), full, 1, 1, flag::SCALE_16)
                .unwrap()
                .shift,
            (16 - MAX_GAMMA_8).min(8)
        );
    }

    #[test]
    fn background_gammas_by_type() {
        assert_eq!(background_gammas(0, 1, 45455, 220_000), None);
        assert_eq!(background_gammas(4, 1, 45455, 220_000), None);
        assert_eq!(
            background_gammas(BACKGROUND_GAMMA_SCREEN, 1, 45455, 220_000),
            Some((220_000, FP_1))
        );
        assert_eq!(
            background_gammas(BACKGROUND_GAMMA_FILE, 1, 45455, 220_000),
            Some((gamma::reciprocal(45455), gamma::reciprocal2(45455, 220_000)))
        );
        assert_eq!(
            background_gammas(BACKGROUND_GAMMA_UNIQUE, 50_000, 45455, 220_000),
            Some((
                gamma::reciprocal(50_000),
                gamma::reciprocal2(50_000, 220_000)
            ))
        );
        assert_eq!(
            background_gammas(BACKGROUND_GAMMA_FILE, 1, 0, 220_000),
            Some((0, 0))
        );
        assert_eq!(
            background_gammas(BACKGROUND_GAMMA_UNIQUE, 0, 45455, 220_000),
            Some((0, 0))
        );
    }

    /// `compose_backgrounds` against the fence's earlier form of
    /// pngrtran.c's background step, with stand-in corrections (distinct
    /// for `g` and `gs`), over gray and colour backgrounds, each pair of
    /// significance flags, and a gray the correction moves.
    #[test]
    fn compose_backgrounds_follow_png_init_read_transformations() {
        let fix = |v: u16, k: u16| v.wrapping_mul(3).wrapping_add(k);
        let by = |bg: Color16, k: u16| Color16 {
            red: fix(bg.red, k),
            green: fix(bg.green, k),
            blue: fix(bg.blue, k),
            gray: fix(bg.gray, k),
            ..bg
        };
        let c = |index, red, green, blue, gray| Color16 {
            pad: 0,
            index,
            red,
            green,
            blue,
            gray,
        };
        let backgrounds = [
            c(1, 100, 100, 100, 100),
            c(2, 100, 100, 100, 7),
            c(3, 100, 150, 200, 9),
            c(4, 5, 5, 6, 5),
            c(5, 0, 0, 0, 0),
            c(6, 65535, 65535, 65535, 65535),
            // Gray equals red only after the gs correction: 33 * 3 + 1 = 100.
            c(7, 100, 100, 100, 33),
        ];
        let bg1_in = c(9, 11, 22, 33, 44);
        for bg in backgrounds {
            for g_sig in [false, true] {
                for gs_sig in [false, true] {
                    // The fence's earlier code, `gamma_correct` as `fix`.
                    let (mut bg1, mut back) = (bg1_in, bg);
                    if g_sig {
                        bg1.gray = fix(bg.gray, 2);
                    }
                    if gs_sig {
                        back.gray = fix(bg.gray, 1);
                    }
                    if bg.red != bg.green || bg.red != bg.blue || bg.red != back.gray {
                        if g_sig {
                            bg1.red = fix(bg.red, 2);
                            bg1.green = fix(bg.green, 2);
                            bg1.blue = fix(bg.blue, 2);
                        }
                        if gs_sig {
                            back.red = fix(bg.red, 1);
                            back.green = fix(bg.green, 1);
                            back.blue = fix(bg.blue, 1);
                        }
                    } else {
                        (bg1.red, bg1.green, bg1.blue) = (bg1.gray, bg1.gray, bg1.gray);
                        (back.red, back.green, back.blue) = (back.gray, back.gray, back.gray);
                    }
                    let got = compose_backgrounds(
                        bg,
                        bg1_in,
                        g_sig.then(|| by(bg, 2)),
                        gs_sig.then(|| by(bg, 1)),
                    );
                    assert_eq!(got, (back, bg1), "bg {bg:?} g {g_sig} gs {gs_sig}");
                }
            }
        }
        // Pinned: red 100 against gray 7 is a colour background, left as
        // it is with neither gamma significant; a gray of 33 that `gs`
        // corrects to 100 makes a gray one, every channel the corrected
        // gray, and background_1 takes its own gray.
        let bg = c(2, 100, 100, 100, 7);
        assert_eq!(compose_backgrounds(bg, bg1_in, None, None), (bg, bg1_in));
        let bg = c(7, 100, 100, 100, 33);
        assert_eq!(
            compose_backgrounds(bg, bg1_in, None, Some(by(bg, 1))),
            (c(7, 100, 100, 100, 100), c(9, 44, 44, 44, 44))
        );
    }

    /// `background_depth` and `need_tables` against the fence's earlier
    /// forms of pngrtran.c's steps, over flag combinations, bit depths,
    /// samples at the ends of their range, and gammas around the
    /// significance threshold; the flag values pinned to pngpriv.h's.
    #[test]
    fn background_depth_and_need_tables_follow_png_init_read_transformations() {
        use flag::{
            BACKGROUND_EXPAND, COMPOSE, ENCODE_ALPHA, EXPAND_16, GAMMA, RGB_TO_GRAY, SCALE_16,
            STRIP_16,
        };
        assert_eq!(
            (
                COMPOSE,
                BACKGROUND_EXPAND,
                EXPAND_16,
                STRIP_16,
                GAMMA,
                RGB_TO_GRAY,
                ENCODE_ALPHA,
                SCALE_16
            ),
            (
                0x80, 0x100, 0x200, 0x400, 0x2000, 0x60_0000, 0x80_0000, 0x400_0000
            )
        );
        let parts = [COMPOSE, BACKGROUND_EXPAND, EXPAND_16, STRIP_16, SCALE_16];
        let c = |index, red, green, blue, gray| Color16 {
            pad: 0,
            index,
            red,
            green,
            blue,
            gray,
        };
        for mask in 0..32u32 {
            let flags = (0..5)
                .filter(|i| mask & (1 << i) != 0)
                .fold(0, |f, i| f | parts[i]);
            for depth in [1u8, 2, 4, 8, 16] {
                for bg in [c(3, 0, 1, 255, 65535), c(9, 128, 32768, 200, 7)] {
                    // The fence's earlier code.
                    let mut want = bg;
                    let composing = flags & COMPOSE != 0 && flags & BACKGROUND_EXPAND == 0;
                    if flags & EXPAND_16 != 0 && composing && depth != 16 {
                        let chop = |v: u16| {
                            u16::try_from(((u32::from(v) * 255) + 32895) >> 16 & 0xffff).unwrap()
                        };
                        want = c(
                            bg.index,
                            chop(bg.red),
                            chop(bg.green),
                            chop(bg.blue),
                            chop(bg.gray),
                        );
                    }
                    if flags & (STRIP_16 | SCALE_16) != 0 && composing && depth == 16 {
                        let up = |v: u16| v.wrapping_mul(257);
                        want = c(bg.index, up(bg.red), up(bg.green), up(bg.blue), up(bg.gray));
                    }
                    assert_eq!(
                        background_depth(bg, flags, depth),
                        want,
                        "{flags:#x} {depth}"
                    );
                }
            }
        }
        // Pinned: 65535 chops to 255 and 32768 to 128; 255 * 257 is 65535.
        assert_eq!(
            background_depth(c(0, 65535, 32768, 0, 1), COMPOSE | EXPAND_16, 8),
            c(0, 255, 128, 0, 0)
        );
        assert_eq!(
            background_depth(c(0, 255, 256, 1, 0), COMPOSE | SCALE_16, 16),
            c(0, 65535, 256, 257, 0)
        );
        let gammas = [
            0,
            94_999,
            95_000,
            100_000,
            105_000,
            105_001,
            45_455,
            -1,
            i32::MAX,
        ];
        let bits = [
            0,
            GAMMA,
            RGB_TO_GRAY,
            0x20_0000,
            COMPOSE,
            ENCODE_ALPHA,
            COMPOSE | ENCODE_ALPHA,
        ];
        for flags in bits {
            for file in gammas {
                for screen in gammas {
                    for gamma_type in [0u8, 1, 2, 3] {
                        for bgg in [100_000, 220_000] {
                            let sig = gamma::significant;
                            let want = flags & GAMMA != 0
                                || (flags & RGB_TO_GRAY != 0 && (sig(file) || sig(screen)))
                                || (flags & COMPOSE != 0
                                    && (sig(file)
                                        || sig(screen)
                                        || (gamma_type == BACKGROUND_GAMMA_UNIQUE && sig(bgg))))
                                || (flags & ENCODE_ALPHA != 0 && sig(screen));
                            assert_eq!(need_tables(flags, file, screen, gamma_type, bgg), want);
                        }
                    }
                }
            }
        }
        // Pinned: 95000 and 105000 are not significant, 94999 and 105001 are.
        assert!(!need_tables(ENCODE_ALPHA, 0, 95_000, 0, 0));
        assert!(!need_tables(ENCODE_ALPHA, 0, 105_000, 0, 0));
        assert!(need_tables(ENCODE_ALPHA, 0, 94_999, 0, 0));
        assert!(need_tables(COMPOSE, 100_000, 100_000, 3, 105_001));
        assert!(!need_tables(COMPOSE, 100_000, 100_000, 2, 105_001));
    }

    /// `background_gray` and `expand_gray_background` against the fence's
    /// earlier forms of pngrtran.c's steps, over the flags that matter,
    /// every colour type and bit depth, gray and colour backgrounds; the
    /// flags pinned to pngpriv.h's.
    #[test]
    fn gray_background_choices_follow_png_init_read_transformations() {
        use flag::{BACKGROUND_EXPAND, COMPOSE, EXPAND, EXPAND_TRNS, GRAY_TO_RGB};
        assert_eq!(
            (BACKGROUND_EXPAND, COMPOSE, EXPAND, EXPAND_TRNS, GRAY_TO_RGB),
            (0x100, 0x80, 0x1000, 0x200_0000, 0x4000)
        );
        let parts = [BACKGROUND_EXPAND, COMPOSE, EXPAND, EXPAND_TRNS, GRAY_TO_RGB];
        let c = |index, red, green, blue, gray| Color16 {
            pad: 0,
            index,
            red,
            green,
            blue,
            gray,
        };
        let backgrounds = [
            c(1, 7, 7, 7, 3),
            c(2, 7, 8, 7, 3),
            c(3, 7, 7, 9, 0),
            c(4, 0, 0, 0, 65535),
        ];
        let trans = c(5, 11, 12, 13, 1);
        for mask in 0..32u32 {
            let flags = (0..5)
                .filter(|i| mask & (1 << i) != 0)
                .fold(0, |f, i| f | parts[i]);
            for color_type in [0u8, 2, 3, 4, 6] {
                for bg in backgrounds {
                    // The fence's earlier code.
                    let (mut gray, mut want) = (false, bg);
                    if flags & BACKGROUND_EXPAND != 0 {
                        gray = color_type & 2 == 0;
                    } else if flags & COMPOSE != 0
                        && flags & GRAY_TO_RGB != 0
                        && bg.red == bg.green
                        && bg.red == bg.blue
                    {
                        gray = true;
                        want.gray = bg.red;
                    }
                    assert_eq!(background_gray(flags, color_type, bg), (gray, want));
                    for depth in [1u8, 2, 4, 8, 16] {
                        let (mut b, mut t) = (bg, trans);
                        if flags & BACKGROUND_EXPAND != 0
                            && flags & EXPAND != 0
                            && color_type & 2 == 0
                        {
                            let scale: u16 = match depth {
                                1 => 0xff,
                                2 => 0x55,
                                4 => 0x11,
                                _ => 1,
                            };
                            let g = bg.gray.wrapping_mul(scale);
                            (b.red, b.green, b.blue) = (g, g, g);
                            if flags & EXPAND_TRNS == 0 {
                                let tg = trans.gray.wrapping_mul(scale);
                                (t.red, t.green, t.blue) = (tg, tg, tg);
                            }
                        }
                        assert_eq!(
                            expand_gray_background(flags, color_type, depth, bg, trans),
                            (b, t),
                            "{flags:#x} {color_type} {depth}"
                        );
                    }
                }
            }
        }
        // Pinned: 1 bit gray 1 is 255, 2 bit gray 2 is 170, 4 bit 3 is 51.
        let f = BACKGROUND_EXPAND | EXPAND;
        assert_eq!(
            expand_gray_background(f, 0, 1, c(0, 0, 0, 0, 1), trans).0,
            c(0, 255, 255, 255, 1)
        );
        assert_eq!(
            expand_gray_background(f, 0, 2, c(0, 0, 0, 0, 2), trans).0,
            c(0, 170, 170, 170, 2)
        );
        assert_eq!(
            expand_gray_background(f, 4, 4, c(0, 0, 0, 0, 3), trans).0,
            c(0, 51, 51, 51, 3)
        );
        assert_eq!(
            background_gray(COMPOSE | GRAY_TO_RGB, 2, c(0, 9, 9, 9, 1)),
            (true, c(0, 9, 9, 9, 9))
        );
    }

    #[test]
    fn phase2_choices_follow_pngrtran() {
        use Phase2Step::*;
        use flag::{COMPOSE, EXPAND, GAMMA, RGB_TO_GRAY, SHIFT};
        assert_eq!(
            (SHIFT, COMPOSE, EXPAND, GAMMA, RGB_TO_GRAY),
            (0x8, 0x80, 0x1000, 0x2000, 0x60_0000)
        );
        let warn = 0x20_0000; // one of PNG_RGB_TO_GRAY's two bits
        for base in [0u32, 0x1, 0x4000, 0x8_0000] {
            assert_eq!(gamma_flag(base, true), base | GAMMA);
            assert_eq!(gamma_flag(base | GAMMA, false), base);
            assert_eq!(gamma_flag(base, false), base);
            let f = base | GAMMA;
            // Tables and PNG_COMPOSE.
            assert_eq!(
                phase2_step(f | COMPOSE, true, true),
                (PaletteComposeGamma, base, false)
            );
            assert_eq!(
                phase2_step(f | COMPOSE | warn, true, true),
                (PaletteComposeGamma, base | warn, true)
            );
            assert_eq!(
                phase2_step(f | COMPOSE, true, false),
                (BackgroundGammas, f | COMPOSE, false)
            );
            assert_eq!(
                phase2_step(f | COMPOSE | RGB_TO_GRAY, true, false),
                (BackgroundGammas, f | COMPOSE | RGB_TO_GRAY, true)
            );
            // Tables, no PNG_COMPOSE: a palette not both expanded and gray.
            assert_eq!(phase2_step(f, true, true), (PaletteGamma, base, false));
            assert_eq!(
                phase2_step(f | EXPAND, true, true),
                (PaletteGamma, base | EXPAND, false)
            );
            assert_eq!(
                phase2_step(f | warn, true, true),
                (PaletteGamma, base | warn, false)
            );
            assert_eq!(
                phase2_step(f | EXPAND | warn, true, true),
                (Nothing, f | EXPAND | warn, false)
            );
            assert_eq!(phase2_step(f, true, false), (Nothing, f, false));
            // No tables.
            assert_eq!(
                phase2_step(f | COMPOSE, false, true),
                (PaletteCompose, f, false)
            );
            assert_eq!(
                phase2_step(f | COMPOSE | warn, false, true),
                (PaletteCompose, f | warn, false)
            );
            assert_eq!(
                phase2_step(f | COMPOSE, false, false),
                (Nothing, f | COMPOSE, false)
            );
            assert_eq!(phase2_step(f, false, true), (Nothing, f, false));
            // The palette shift.
            assert_eq!(palette_shift_step(base | SHIFT, true), (base, true));
            assert_eq!(
                palette_shift_step(base | SHIFT | EXPAND, true),
                (base | SHIFT | EXPAND, false)
            );
            assert_eq!(
                palette_shift_step(base | SHIFT, false),
                (base | SHIFT, false)
            );
            assert_eq!(palette_shift_step(base, true), (base, false));
        }
    }
}
