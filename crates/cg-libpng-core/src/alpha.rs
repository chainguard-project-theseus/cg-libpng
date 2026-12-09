//! `png_set_alpha_mode_fixed` (pngrtran.c): what each `PNG_ALPHA_*` mode
//! sets; and the bits `png_set_background_fixed` and
//! `png_set_rgb_to_gray_fixed` set.
//!
//! Verified (verus/theorems/AM1.md): `alpha_mode` is exactly upstream's
//! switch on the mode. Verified (verus/theorems/TF1.md):
//! `background_flags` and `rgb_to_gray_flags` are upstream's bits.

use crate::rtran::flag;

use vstd::prelude::*;

verus! {

/// `PNG_ALPHA_PNG`: the alpha is left as stored.
pub const ALPHA_PNG: i32 = 0;
/// `PNG_ALPHA_ASSOCIATED`: premultiplied, the colour channels linear.
pub const ALPHA_ASSOCIATED: i32 = 1;
/// `PNG_ALPHA_OPTIMIZED`: premultiplied, opaque pixels left encoded.
pub const ALPHA_OPTIMIZED: i32 = 2;
/// `PNG_ALPHA_BROKEN`: premultiplied, the alpha encoded too.
pub const ALPHA_BROKEN: i32 = 3;

/// What one `PNG_ALPHA_*` mode sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlphaMode {
    /// The new `transformations` bits.
    pub transformations: u32,
    /// `png_struct::optimize_alpha`.
    pub optimize_alpha: bool,
    /// Whether the mode composes on black.
    pub compose: bool,
    /// The new screen gamma.
    pub screen_gamma: i32,
}

/// `png_set_alpha_mode_fixed`'s switch on the mode: the bits it sets, its
/// `optimize_alpha`, whether it composes, and the screen gamma, or none
/// for a mode upstream rejects with "invalid alpha mode" (the caller stores
/// none of these then).
///
/// Verified (verus/theorems/AM1.md): exactly pngrtran.c's four cases;
/// only `PNG_ENCODE_ALPHA` of the bits changes, set for `PNG_ALPHA_BROKEN`
/// and cleared otherwise; only `PNG_ALPHA_OPTIMIZED` optimizes; every mode
/// but `PNG_ALPHA_PNG` composes; only `PNG_ALPHA_ASSOCIATED` replaces the
/// output gamma, with `PNG_FP_1`.
pub fn alpha_mode(mode: i32, transformations: u32, output_gamma: i32) -> (r: Option<AlphaMode>)
    ensures
        (r is None) == !(mode == ALPHA_PNG || mode == ALPHA_ASSOCIATED || mode
            == ALPHA_OPTIMIZED || mode == ALPHA_BROKEN),
        r matches Some(m) ==> {
            &&& m.transformations == (if mode == ALPHA_BROKEN {
                transformations | flag::ENCODE_ALPHA
            } else {
                transformations & !flag::ENCODE_ALPHA
            })
            &&& m.optimize_alpha == (mode == ALPHA_OPTIMIZED)
            &&& m.compose == (mode != ALPHA_PNG)
            &&& m.screen_gamma == (if mode == ALPHA_ASSOCIATED {
                crate::gamma::FP_1
            } else {
                output_gamma
            })
        },
{
    let cleared = transformations & !flag::ENCODE_ALPHA;
    if mode == ALPHA_PNG {
        Some(
            AlphaMode {
                transformations: cleared,
                optimize_alpha: false,
                compose: false,
                screen_gamma: output_gamma,
            },
        )
    } else if mode == ALPHA_ASSOCIATED {
        Some(
            AlphaMode {
                transformations: cleared,
                optimize_alpha: false,
                compose: true,
                screen_gamma: crate::gamma::FP_1,
            },
        )
    } else if mode == ALPHA_OPTIMIZED {
        Some(
            AlphaMode {
                transformations: cleared,
                optimize_alpha: true,
                compose: true,
                screen_gamma: output_gamma,
            },
        )
    } else if mode == ALPHA_BROKEN {
        Some(
            AlphaMode {
                transformations: transformations | flag::ENCODE_ALPHA,
                optimize_alpha: false,
                compose: true,
                screen_gamma: output_gamma,
            },
        )
    } else {
        None
    }
}

/// The bits `png_set_background_fixed` names.
pub const BACKGROUND_BITS: u32 = flag::COMPOSE | flag::STRIP_ALPHA | flag::ENCODE_ALPHA
    | flag::BACKGROUND_EXPAND;

/// `png_set_background_fixed`'s new `transformations`: it composes and
/// strips the alpha (`PNG_COMPOSE | PNG_STRIP_ALPHA`), stops encoding the
/// alpha (`PNG_ENCODE_ALPHA` cleared), and sets `PNG_BACKGROUND_EXPAND`
/// exactly when the caller asks for the expansion.
///
/// Verified (verus/theorems/TF1.md): those four bits as stated, and every
/// other bit as it was.
pub fn background_flags(transformations: u32, need_expand: bool) -> (r: u32)
    ensures
        r & flag::COMPOSE == flag::COMPOSE,
        r & flag::STRIP_ALPHA == flag::STRIP_ALPHA,
        r & flag::ENCODE_ALPHA == 0,
        r & flag::BACKGROUND_EXPAND == (if need_expand {
            flag::BACKGROUND_EXPAND
        } else {
            0
        }),
        r & !BACKGROUND_BITS == transformations & !BACKGROUND_BITS,
{
    let t = (transformations | flag::COMPOSE | flag::STRIP_ALPHA) & !flag::ENCODE_ALPHA;
    assert(BACKGROUND_BITS == 0x84_0180u32) by (compute);
    if need_expand {
        let r = t | flag::BACKGROUND_EXPAND;
        assert(r & 0x0080u32 == 0x0080u32 && r & 0x4_0000u32 == 0x4_0000u32 && r & 0x80_0000u32
            == 0 && r & 0x0100u32 == 0x0100u32 && r & !0x84_0180u32 == transformations
            & !0x84_0180u32) by (bit_vector)
            requires
                t == (transformations | 0x0080u32 | 0x4_0000u32) & !0x80_0000u32,
                r == t | 0x0100u32,
        ;
        r
    } else {
        let r = t & !flag::BACKGROUND_EXPAND;
        assert(r & 0x0080u32 == 0x0080u32 && r & 0x4_0000u32 == 0x4_0000u32 && r & 0x80_0000u32
            == 0 && r & 0x0100u32 == 0 && r & !0x84_0180u32 == transformations & !0x84_0180u32)
            by (bit_vector)
            requires
                t == (transformations | 0x0080u32 | 0x4_0000u32) & !0x80_0000u32,
                r == t & !0x0100u32,
        ;
        r
    }
}

/// `PNG_ERROR_ACTION_NONE`: RGB to gray says nothing of colour pixels.
pub const ERROR_ACTION_NONE: i32 = 1;
/// `PNG_ERROR_ACTION_WARN`: a colour pixel raises a warning.
pub const ERROR_ACTION_WARN: i32 = 2;
/// `PNG_ERROR_ACTION_ERROR`: a colour pixel is an error.
pub const ERROR_ACTION_ERROR: i32 = 3;

/// `png_set_rgb_to_gray_fixed`'s new `transformations`: the switch on
/// `error_action` (`PNG_RGB_TO_GRAY`, `PNG_RGB_TO_GRAY_WARN` or
/// `PNG_RGB_TO_GRAY_ERR` added), then `PNG_EXPAND` for a palette image, or
/// none for an action upstream rejects with "invalid error action to
/// rgb_to_gray" (the caller stores nothing then).
///
/// Verified (verus/theorems/TF1.md): exactly pngrtran.c's three cases and
/// the palette test; no bit is cleared.
pub fn rgb_to_gray_flags(error_action: i32, transformations: u32, palette: bool) -> (r: Option<
    u32,
>)
    ensures
        (r is None) == !(error_action == ERROR_ACTION_NONE || error_action == ERROR_ACTION_WARN
            || error_action == ERROR_ACTION_ERROR),
        r matches Some(t) ==> t == (transformations | (if error_action == ERROR_ACTION_NONE {
            flag::RGB_TO_GRAY
        } else if error_action == ERROR_ACTION_WARN {
            flag::RGB_TO_GRAY_WARN
        } else {
            flag::RGB_TO_GRAY_ERR
        }) | (if palette {
            flag::EXPAND
        } else {
            0
        })),
{
    let action = if error_action == ERROR_ACTION_NONE {
        flag::RGB_TO_GRAY
    } else if error_action == ERROR_ACTION_WARN {
        flag::RGB_TO_GRAY_WARN
    } else if error_action == ERROR_ACTION_ERROR {
        flag::RGB_TO_GRAY_ERR
    } else {
        return None;
    };
    let expand = if palette {
        flag::EXPAND
    } else {
        0
    };
    Some(transformations | action | expand)
}

/// `png_set_alpha_mode_fixed`'s bits when the mode composes: the new
/// `transformations` (`PNG_BACKGROUND_EXPAND` cleared, `PNG_COMPOSE` set)
/// and whether `PNG_COMPOSE` was set already, which upstream raises as
/// "conflicting calls to set alpha mode and background".
///
/// Verified (verus/theorems/AC1.md): exactly that; every other bit stays.
pub fn compose_flags(transformations: u32) -> (r: (u32, bool))
    ensures
        r.0 == (transformations & !flag::BACKGROUND_EXPAND) | flag::COMPOSE,
        r.1 == (transformations & flag::COMPOSE != 0),
{
    (
        (transformations & !flag::BACKGROUND_EXPAND) | flag::COMPOSE,
        transformations & flag::COMPOSE != 0,
    )
}

/// `png_init_read_transformations` (pngrtran.c): `PNG_STRIP_ALPHA`
/// (0x4_0000) without `PNG_COMPOSE` (0x80) clears `PNG_BACKGROUND_EXPAND`
/// (0x100), `PNG_ENCODE_ALPHA` (0x80_0000) and `PNG_EXPAND_tRNS`
/// (0x200_0000), and asks the caller to drop the alpha optimisation and
/// the tRNS entries (`.1`); else nothing changes.
///
/// Verified (verus/theorems/PT1.md).
pub fn strip_alpha_flags(flags: u32) -> (r: (u32, bool))
    ensures
        r == (if flags & 0x4_0000u32 != 0 && flags & 0x80u32 == 0 {
            (flags & !(0x100u32 | 0x80_0000u32 | 0x200_0000u32), true)
        } else {
            (flags, false)
        }),
{
    if flags & flag::STRIP_ALPHA != 0 && flags & flag::COMPOSE == 0 {
        (flags & !(flag::BACKGROUND_EXPAND | flag::ENCODE_ALPHA | flag::EXPAND_TRNS), true)
    } else {
        (flags, false)
    }
}

/// `png_init_read_transformations`: a screen gamma that is not significant
/// (within 100000 +- 5000) clears `PNG_ENCODE_ALPHA` and asks the caller
/// to drop the alpha optimisation (`.1`); else nothing changes.
///
/// Verified (verus/theorems/PT1.md).
pub fn screen_alpha_flags(flags: u32, screen: i32) -> (r: (u32, bool))
    ensures
        r == (if 95_000 <= screen <= 105_000 {
            (flags & !0x80_0000u32, true)
        } else {
            (flags, false)
        }),
{
    if !crate::gamma::significant(screen) {
        (flags & !flag::ENCODE_ALPHA, true)
    } else {
        (flags, false)
    }
}

/// Whether some of the first `n` tRNS entries is partial (neither 0 nor
/// 255), and whether some is not opaque.
pub open spec fn spec_palette_alpha(alpha: Seq<u8>, n: int) -> (bool, bool) {
    (
        exists|i: int| 0 <= i < n && i < alpha.len() && alpha[i] != 0 && alpha[i] != 255,
        exists|i: int| 0 <= i < n && i < alpha.len() && alpha[i] != 255,
    )
}

/// `png_init_palette_transformations`' scan of the tRNS entries (the first
/// `num_trans`, at most the slice): whether one has a partial alpha, and
/// whether one is not opaque.
///
/// Verified (verus/theorems/PT1.md).
pub fn palette_alpha(alpha: &[u8], num_trans: usize) -> (r: (bool, bool))
    ensures
        r == spec_palette_alpha(alpha@, num_trans as int),
{
    let n = if num_trans < alpha.len() {
        num_trans
    } else {
        alpha.len()
    };
    let mut has_alpha = false;
    let mut has_transparency = false;
    let mut i = 0;
    while i < n
        invariant
            n <= alpha.len(),
            n <= num_trans,
            n == num_trans || n == alpha.len(),
            i <= n,
            has_alpha == exists|j: int| 0 <= j < i && alpha@[j] != 0 && alpha@[j] != 255,
            has_transparency == exists|j: int| 0 <= j < i && alpha@[j] != 255,
        decreases n - i,
    {
        let a = alpha[i];
        if a != 0 && a != 255 {
            has_alpha = true;
        }
        if a != 255 {
            has_transparency = true;
        }
        i += 1;
    }
    proof {
        let s = spec_palette_alpha(alpha@, num_trans as int);
        assert(has_alpha == s.0) by {
            if has_alpha {
                let j = choose|j: int| 0 <= j < n && alpha@[j] != 0 && alpha@[j] != 255;
                assert(0 <= j < num_trans && j < alpha@.len());
            }
            if s.0 {
                let j = choose|j: int|
                    0 <= j < num_trans && j < alpha@.len() && alpha@[j] != 0 && alpha@[j] != 255;
                assert(j < n);
            }
        }
        assert(has_transparency == s.1) by {
            if has_transparency {
                let j = choose|j: int| 0 <= j < n && alpha@[j] != 255;
                assert(0 <= j < num_trans && j < alpha@.len());
            }
            if s.1 {
                let j = choose|j: int| 0 <= j < num_trans && j < alpha@.len() && alpha@[j] != 255;
                assert(j < n);
            }
        }
    }
    (has_alpha, has_transparency)
}

/// `png_init_palette_transformations` and `png_init_rgb_transformations`:
/// with no partial alpha, `PNG_ENCODE_ALPHA` (0x80_0000) is cleared and the
/// caller drops the alpha optimisation (`.1`); with no transparency either,
/// `PNG_COMPOSE` (0x80) and `PNG_BACKGROUND_EXPAND` (0x100) go too.
///
/// Verified (verus/theorems/PT1.md).
pub fn alpha_presence_flags(flags: u32, has_alpha: bool, has_transparency: bool) -> (r: (
    u32,
    bool,
))
    ensures
        r == (if has_alpha {
            (flags, false)
        } else if has_transparency {
            (flags & !0x80_0000u32, true)
        } else {
            (flags & !0x80_0000u32 & !(0x80u32 | 0x100u32), true)
        }),
{
    if has_alpha {
        (flags, false)
    } else if has_transparency {
        (flags & !flag::ENCODE_ALPHA, true)
    } else {
        (flags & !flag::ENCODE_ALPHA & !(flag::COMPOSE | flag::BACKGROUND_EXPAND), true)
    }
}

/// `png_init_read_transformations` (pngrtran.c): whether the RGB to gray
/// coefficients are worked out, and if so whether from the image's
/// primaries (`Some(true)`) or the sRGB defaults (`Some(false)`). Only
/// with `PNG_RGB_TO_GRAY` (either bit of 0x60_0000) and no coefficients
/// from the application; then the primaries count when an mDCV chunk was
/// read, not when an sRGB chunk was (and no mDCV), else when a cHRM chunk
/// was.
///
/// Verified (verus/theorems/CO1.md).
pub fn rgb_to_gray_source(flags: u32, app_set: bool, mdcv: bool, srgb: bool, chrm: bool) -> (r:
    Option<bool>)
    ensures
        r == (if flags & 0x60_0000u32 != 0 && !app_set {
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
            None::<bool>
        }),
{
    if flags & flag::RGB_TO_GRAY != 0 && !app_set {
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

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use flag::*;

    #[test]
    fn alpha_mode_follows_upstreams_switch() {
        let fp1 = crate::gamma::FP_1;
        for bits in [0, ENCODE_ALPHA, COMPOSE | BACKGROUND_EXPAND, u32::MAX] {
            let off = bits & !ENCODE_ALPHA;
            let want = |transformations, optimize_alpha, compose, screen_gamma| {
                Some(AlphaMode {
                    transformations,
                    optimize_alpha,
                    compose,
                    screen_gamma,
                })
            };
            assert_eq!(alpha_mode(0, bits, 45_455), want(off, false, false, 45_455));
            assert_eq!(alpha_mode(1, bits, 45_455), want(off, false, true, fp1));
            assert_eq!(alpha_mode(2, bits, 45_455), want(off, true, true, 45_455));
            assert_eq!(
                alpha_mode(3, bits, 45_455),
                want(bits | ENCODE_ALPHA, false, true, 45_455)
            );
            for mode in [-1, 4, i32::MIN, i32::MAX] {
                assert_eq!(alpha_mode(mode, bits, 45_455), None);
            }
        }
    }

    #[test]
    fn background_flags_follow_png_set_background_fixed() {
        assert_eq!(
            BACKGROUND_BITS,
            COMPOSE | STRIP_ALPHA | ENCODE_ALPHA | BACKGROUND_EXPAND
        );
        for bits in [0, ENCODE_ALPHA, BACKGROUND_EXPAND, GAMMA | EXPAND, u32::MAX] {
            let set = (bits | COMPOSE | STRIP_ALPHA) & !ENCODE_ALPHA;
            assert_eq!(background_flags(bits, true), set | BACKGROUND_EXPAND);
            assert_eq!(background_flags(bits, false), set & !BACKGROUND_EXPAND);
        }
    }

    #[test]
    fn compose_flags_follow_png_set_alpha_mode_fixed() {
        for bits in [
            0,
            COMPOSE,
            BACKGROUND_EXPAND,
            COMPOSE | BACKGROUND_EXPAND,
            ENCODE_ALPHA | GAMMA,
            u32::MAX,
        ] {
            let had = bits & COMPOSE != 0;
            assert_eq!(
                compose_flags(bits),
                ((bits & !BACKGROUND_EXPAND) | COMPOSE, had)
            );
        }
        assert_eq!(compose_flags(0), (COMPOSE, false));
        assert_eq!(compose_flags(COMPOSE | BACKGROUND_EXPAND), (COMPOSE, true));
    }

    #[test]
    fn rgb_to_gray_flags_follow_upstreams_switch() {
        for bits in [0, EXPAND, RGB_TO_GRAY_ERR, u32::MAX] {
            for palette in [false, true] {
                let expand = if palette { EXPAND } else { 0 };
                assert_eq!(
                    rgb_to_gray_flags(1, bits, palette),
                    Some(bits | RGB_TO_GRAY | expand)
                );
                assert_eq!(
                    rgb_to_gray_flags(2, bits, palette),
                    Some(bits | RGB_TO_GRAY_WARN | expand)
                );
                assert_eq!(
                    rgb_to_gray_flags(3, bits, palette),
                    Some(bits | RGB_TO_GRAY_ERR | expand)
                );
                for action in [0, 4, -1, i32::MIN, i32::MAX] {
                    assert_eq!(rgb_to_gray_flags(action, bits, palette), None);
                }
            }
        }
    }

    /// The alpha and transparency flag choices of
    /// `png_init_read_transformations` and its palette and RGB helpers,
    /// against the fence's earlier forms; flags pinned to pngpriv.h.
    #[test]
    fn alpha_flag_choices_follow_png_init_read_transformations() {
        assert_eq!(
            (
                STRIP_ALPHA,
                COMPOSE,
                BACKGROUND_EXPAND,
                ENCODE_ALPHA,
                EXPAND_TRNS
            ),
            (0x4_0000, 0x80, 0x100, 0x80_0000, 0x200_0000)
        );
        let sets = [
            0,
            STRIP_ALPHA,
            STRIP_ALPHA | COMPOSE,
            STRIP_ALPHA | BACKGROUND_EXPAND | ENCODE_ALPHA | EXPAND_TRNS,
            COMPOSE | BACKGROUND_EXPAND | ENCODE_ALPHA,
            u32::MAX,
            !COMPOSE,
        ];
        for flags in sets {
            let mut want = (flags, false);
            if flags & STRIP_ALPHA != 0 && flags & COMPOSE == 0 {
                want = (
                    flags & !(BACKGROUND_EXPAND | ENCODE_ALPHA | EXPAND_TRNS),
                    true,
                );
            }
            assert_eq!(strip_alpha_flags(flags), want);
            for screen in [0, 94_999, 95_000, 100_000, 105_000, 105_001, 220_000, -1] {
                let sig = crate::gamma::significant(screen);
                let want = if sig {
                    (flags, false)
                } else {
                    (flags & !ENCODE_ALPHA, true)
                };
                assert_eq!(screen_alpha_flags(flags, screen), want, "{screen}");
            }
            for has_alpha in [false, true] {
                for has_transparency in [false, true] {
                    let mut want = (flags, false);
                    if !has_alpha {
                        want = (flags & !ENCODE_ALPHA, true);
                        if !has_transparency {
                            want.0 &= !(COMPOSE | BACKGROUND_EXPAND);
                        }
                    }
                    assert_eq!(
                        alpha_presence_flags(flags, has_alpha, has_transparency),
                        want
                    );
                }
            }
        }
        let tables: [&[u8]; 6] = [
            &[],
            &[255, 255],
            &[0, 255],
            &[255, 128],
            &[0, 0, 255, 1],
            &[255; 4],
        ];
        for t in tables {
            for n in 0..6 {
                let seen = &t[..n.min(t.len())];
                let want = (
                    seen.iter().any(|&a| a != 0 && a != 255),
                    seen.iter().any(|&a| a != 255),
                );
                assert_eq!(palette_alpha(t, n), want, "{t:?} {n}");
            }
        }
        // Pinned: a partial alpha past num_trans is not seen.
        assert_eq!(palette_alpha(&[0, 128], 1), (false, true));
        assert_eq!(palette_alpha(&[0, 128], 2), (true, true));
        assert_eq!(palette_alpha(&[255, 255], 2), (false, false));
    }

    /// The RGB to gray coefficients' source against the fence's earlier
    /// form, over each RGB to gray bit, the application's setting and
    /// every combination of the three chunks.
    #[test]
    fn rgb_to_gray_source_follows_png_init_read_transformations() {
        assert_eq!(
            (RGB_TO_GRAY, RGB_TO_GRAY_ERR, RGB_TO_GRAY_WARN),
            (0x60_0000, 0x20_0000, 0x40_0000)
        );
        for flags in [
            0,
            RGB_TO_GRAY_ERR,
            RGB_TO_GRAY_WARN,
            RGB_TO_GRAY,
            !RGB_TO_GRAY,
        ] {
            for app in [false, true] {
                for chunks in 0..8 {
                    let (mdcv, srgb, chrm) = (chunks & 1 != 0, chunks & 2 != 0, chunks & 4 != 0);
                    let want = if flags & RGB_TO_GRAY != 0 && !app {
                        Some(if mdcv {
                            true
                        } else if srgb {
                            false
                        } else {
                            chrm
                        })
                    } else {
                        None
                    };
                    assert_eq!(rgb_to_gray_source(flags, app, mdcv, srgb, chrm), want);
                }
            }
        }
        // Pinned: mDCV wins over sRGB; sRGB over cHRM.
        assert_eq!(
            rgb_to_gray_source(RGB_TO_GRAY, false, true, true, false),
            Some(true)
        );
        assert_eq!(
            rgb_to_gray_source(RGB_TO_GRAY, false, false, true, true),
            Some(false)
        );
        assert_eq!(
            rgb_to_gray_source(RGB_TO_GRAY, true, true, false, true),
            None
        );
    }
}
