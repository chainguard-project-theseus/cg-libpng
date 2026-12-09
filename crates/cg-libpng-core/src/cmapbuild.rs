//! `png_image_read_colormap`'s entry sequence: the colour-map entries each
//! plan makes, in upstream's order, as the calls of
//! `png_create_colormap_entry` it makes (pngread.c, libpng 1.6.59).
//!
//! The fence builds a [`CmapBuild`] once per colour-mapped read, takes
//! request `k` for `k` from 0 until there is none, resolves each request's
//! values ([`CmapRequest::resolve`], which runs `png_colormap_compose`'s
//! decoding and arithmetic for a composed entry) and writes the entry.
//!
//! Verified (verus/theorems/CE1.md): the sequence is upstream's for each
//! plan; every index is below the plan's entries, which are at most 256 and
//! at most the application's `colormap_entries`; every value fits its
//! encoding, so `decode`'s and `compose`'s premises are met here.

use crate::info::Color;
use crate::simplified::{
    ColormapArm, FORMAT_LINEAR, GA_COLORMAP_ENTRIES, Gray8Plan, Gray16Trans, HALF_ALPHA_ENTRIES,
    P_FILE, P_LINEAR, P_SRGB, PaletteEntry, PalettePlan, RGB_COLORMAP_ENTRIES, colormap_arm,
    colormap_arm_entries, colormap_background, colormap_gray_background, compose, decode,
    ga_colormap_entry, ga_compose_gray, ga_compose_mix, gray8_plan, gray16_trans, half_alpha_entry,
    palette_entry, palette_plan, rgb_colormap_entry, rgb_gray_background, rgb_gray_file_map,
    rgb_index,
};
#[cfg(verus_keep_ghost)]
use crate::simplified::{
    P_LINEAR8, spec_colormap_arm, spec_colormap_arm_entries, spec_colormap_background,
    spec_colormap_gray_background, spec_ga_colormap_entry, spec_ga_compose_gray,
    spec_ga_compose_mix, spec_gray8_plan, spec_gray16_trans, spec_half_alpha_entry,
    spec_palette_entry, spec_palette_plan, spec_rgb_colormap_entry, spec_rgb_gray_file_map,
    spec_rgb_index,
};
use crate::srgb;
#[cfg(verus_keep_ghost)]
use crate::srgb::spec_from_linear;
use vstd::prelude::*;

verus! {

/// `PNG_CMAP_*`, the processing option of the colour-mapped read.
pub const CMAP_NONE: u32 = 0;
pub const CMAP_GA: u32 = 1;
pub const CMAP_TRANS: u32 = 2;
pub const CMAP_RGB: u32 = 3;
pub const CMAP_RGB_ALPHA: u32 = 4;

/// The background index each processing option expects.
pub const CMAP_NONE_BACKGROUND: u32 = 256;
pub const CMAP_GA_BACKGROUND: u32 = 231;
pub const CMAP_TRANS_BACKGROUND: u32 = 254;
pub const CMAP_RGB_BACKGROUND: u32 = 256;
pub const CMAP_RGB_ALPHA_BACKGROUND: u32 = 216;

/// One `png_create_colormap_entry` call: the entry's index, its red,
/// green, blue and alpha, and their encoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CmapEntry {
    pub index: u32,
    pub red: u32,
    pub green: u32,
    pub blue: u32,
    pub alpha: u32,
    pub encoding: i32,
}

/// Entry `k` of a plan's sequence.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmapStep {
    /// The entry, as given.
    Entry(CmapEntry),
    /// The entry with each colour channel `png_colormap_compose(foreground
    /// channel, foreground, mix, background channel, entry encoding)`:
    /// `entry`'s red, green and blue are the foreground's.
    Compose { entry: CmapEntry, foreground: i32, mix: u32, back: (u32, u32, u32) },
}

/// The widest value of `encoding`: 16 bit for `P_LINEAR`, else 8 bit.
pub open spec fn spec_width(encoding: i32) -> u32 {
    if encoding == P_LINEAR {
        65535
    } else {
        255
    }
}

/// An entry `png_create_colormap_entry` accepts: an index below 256, an
/// encoding the callers pass, and every value inside its encoding.
pub open spec fn spec_entry_fits(e: CmapEntry) -> bool {
    &&& e.index <= 255
    &&& e.encoding == P_FILE || e.encoding == P_SRGB || e.encoding == P_LINEAR
    &&& e.red <= spec_width(e.encoding)
    &&& e.green <= spec_width(e.encoding)
    &&& e.blue <= spec_width(e.encoding)
    &&& e.alpha <= spec_width(e.encoding)
}

/// A step whose entry fits, and whose compose has an 8 bit foreground in
/// `P_FILE` or `P_SRGB`, an 8 bit mix and a 16 bit background, in the
/// output encoding.
pub open spec fn spec_step_fits(s: CmapStep) -> bool {
    match s {
        CmapStep::Entry(e) => spec_entry_fits(e),
        CmapStep::Compose { entry, foreground, mix, back } => {
            &&& entry.index <= 255
            &&& entry.encoding == P_SRGB || entry.encoding == P_LINEAR
            &&& entry.red <= 255 && entry.green <= 255 && entry.blue <= 255
            &&& entry.alpha <= spec_width(entry.encoding)
            &&& foreground == P_FILE || foreground == P_SRGB
            &&& mix <= 255
            &&& back.0 <= 65535 && back.1 <= 65535 && back.2 <= 65535
        },
    }
}

/// The index a step writes.
pub open spec fn spec_step_index(s: CmapStep) -> u32 {
    match s {
        CmapStep::Entry(e) => e.index,
        CmapStep::Compose { entry, .. } => entry.index,
    }
}

/// The entry `(index, v, v, v, alpha, encoding)`.
pub open spec fn spec_gray_entry(index: u32, v: u32, alpha: u32, encoding: i32) -> CmapEntry {
    CmapEntry { index, red: v, green: v, blue: v, alpha, encoding }
}

/// The entry `(index, back, alpha, encoding)`.
pub open spec fn spec_back_entry(index: u32, back: (u32, u32, u32), alpha: u32, encoding: i32) -> CmapEntry {
    CmapEntry { index, red: back.0, green: back.1, blue: back.2, alpha, encoding }
}

/// The background made linear for the `GaCompose` mixes: `png_sRGB_table`
/// of each channel for an sRGB output, as given for a linear one.
pub open spec fn spec_linear_back(back: (u32, u32, u32), linear: bool) -> (u32, u32, u32) {
    if linear {
        back
    } else {
        (
            srgb::TABLE[(back.0 & 0xff) as int] as u32,
            srgb::TABLE[(back.1 & 0xff) as int] as u32,
            srgb::TABLE[(back.2 & 0xff) as int] as u32,
        )
    }
}

/// Palette entry `k`, or a black one past the palette's end (as the
/// fence's copy of the palette reads).
pub open spec fn spec_palette_colour(palette: Seq<Color>, k: u32) -> Color {
    if (k as int) < palette.len() {
        palette[k as int]
    } else {
        Color { red: 0, green: 0, blue: 0 }
    }
}

/// tRNS byte `k`, or none past the array's end.
pub open spec fn spec_trans_byte(trans: Seq<u8>, k: u32) -> Option<u8> {
    if (k as int) < trans.len() {
        Some(trans[k as int])
    } else {
        None
    }
}

/// Why there is no build: upstream's "background color must be supplied
/// to remove alpha/transparency", the plan's "too few entries", or "invalid
/// PNG color type" (also for a gray depth of 0, which `png_read_info`
/// never allows).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmapRefusal {
    NoBackground,
    TooFew,
    Invalid,
}

/// What `png_image_read_colormap` leaves for its final checks and
/// transforms: the colour-map's entries, the processing option, the data
/// encoding, the background index and whether tRNS is expanded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CmapOutcome {
    pub entries: u32,
    pub processing: u32,
    pub encoding: i32,
    pub background_index: u32,
    pub expand_trns: bool,
}

/// A colour-map plan with what its entries need: the plan, the background,
/// the output encoding, each plan's own values (GM1, GS1, RG1, PP1) and,
/// for the RGB plan onto a background, whether its composed entries
/// follow. Only [`CmapBuild::new`] makes one. `given`, the application's
/// `colormap_entries`, is ghost: only the proofs read it.
#[derive(Clone, Copy)]
pub struct CmapBuild {
    arm: ColormapArm,
    back: (u32, u32, u32),
    linear: bool,
    #[allow(dead_code, reason = "a ghost field: the proof reads it, the compiled code does not")]
    given: Ghost<u32>,
    gray8: Gray8Plan,
    gray16: Gray16Trans,
    gray: u32,
    gray_entry: bool,
    file_map: bool,
    input_alpha: bool,
    palette: PalettePlan,
    mixed: bool,
}

/// A step of a build, its values inside their widths. Only
/// [`CmapBuild::request`] makes one.
#[derive(Clone, Copy, Debug)]
pub struct CmapRequest {
    step: CmapStep,
}

impl CmapRequest {
    /// Every request fits (`spec_step_fits`).
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        spec_step_fits(self.step)
    }

    /// The step.
    pub closed spec fn view(&self) -> CmapStep {
        self.step
    }

    /// Whether resolving reads the file encoding: a compose of a `P_FILE`
    /// foreground. The fence sets the file encoding first when it is not
    /// set, as upstream's `decode_gamma` does.
    #[inline]
    pub fn needs_file_encoding(&self) -> (r: bool)
        ensures
            r == (self@ matches CmapStep::Compose { foreground, .. } && foreground == P_FILE),
    {
        match self.step {
            CmapStep::Entry(_) => false,
            CmapStep::Compose { foreground, .. } => foreground == P_FILE,
        }
    }

    /// The entry to write: a plain entry as it is, or a composed one with
    /// each channel `compose(decode(foreground channel), decode(background
    /// channel), mix)` in the entry's encoding, the foreground's `P_FILE`
    /// read as `file_encoding`. `None` is `decode_gamma`'s "unexpected
    /// encoding (internal error)": a `file_encoding` that is not one.
    ///
    /// Verified (verus/theorems/CE1.md): a plain entry is returned as it
    /// is; a composed one keeps the index, alpha and encoding, and every
    /// value fits the encoding; `decode`'s and `compose`'s premises hold.
    #[inline]
    pub fn resolve(&self, file_encoding: i32, gamma_to_linear: i32) -> (r: Option<CmapEntry>)
        ensures
            self@ matches CmapStep::Entry(e) ==> r == Some(e),
            self@ matches CmapStep::Compose { entry, foreground, .. } ==> {
                let fe = if foreground == P_FILE {
                    file_encoding
                } else {
                    foreground
                };
                &&& r is Some <==> (fe == P_FILE || fe == P_SRGB || fe == P_LINEAR || fe
                    == P_LINEAR8)
                &&& r matches Some(e) ==> e.index == entry.index && e.alpha == entry.alpha
                    && e.encoding == entry.encoding
            },
            r matches Some(e) ==> spec_entry_fits(e),
    {
        proof {
            use_type_invariant(self);
        }
        match self.step {
            CmapStep::Entry(e) => Some(e),
            CmapStep::Compose { entry, foreground, mix, back } => {
                let fe = if foreground == P_FILE {
                    file_encoding
                } else {
                    foreground
                };
                let linear = entry.encoding == P_LINEAR;
                let (Some(fr), Some(fg), Some(fb)) = (
                    decode(entry.red, fe, gamma_to_linear),
                    decode(entry.green, fe, gamma_to_linear),
                    decode(entry.blue, fe, gamma_to_linear),
                ) else {
                    return None;
                };
                let (Some(br), Some(bg), Some(bb)) = (
                    decode(back.0, entry.encoding, gamma_to_linear),
                    decode(back.1, entry.encoding, gamma_to_linear),
                    decode(back.2, entry.encoding, gamma_to_linear),
                ) else {
                    return None;
                };
                Some(
                    CmapEntry {
                        index: entry.index,
                        red: compose(fr, br, mix, linear),
                        green: compose(fg, bg, mix, linear),
                        blue: compose(fb, bb, mix, linear),
                        alpha: entry.alpha,
                        encoding: entry.encoding,
                    },
                )
            },
        }
    }
}

/// The output encoding: `P_LINEAR` for a linear format, else `P_SRGB`.
pub open spec fn spec_out(linear: bool) -> i32 {
    if linear {
        P_LINEAR
    } else {
        P_SRGB
    }
}

/// A background channel as the RGB plan onto a background compares it:
/// `PNG_sRGB_FROM_LINEAR(v * 255)` for a linear output, else as it is.
pub open spec fn spec_cube_channel(v: u32, linear: bool) -> u32 {
    if linear {
        spec_from_linear((v * 255) as u32) as u32
    } else {
        v
    }
}

/// Whether `back` fits the output encoding (BK1's background does).
pub open spec fn spec_back_fits(back: (u32, u32, u32), linear: bool) -> bool {
    back.0 <= spec_width(spec_out(linear)) && back.1 <= spec_width(spec_out(linear)) && back.2
        <= spec_width(spec_out(linear))
}

/// BK1's background fits the output encoding: 8 bit channels or white for
/// sRGB, black or white for linear.
proof fn lemma_background_fits(color_type: u8, num_trans: u32, format: u32, bg: Option<Color>)
    requires
        spec_colormap_background(color_type, num_trans, format, bg) is Some,
    ensures
        spec_back_fits(
            spec_colormap_background(color_type, num_trans, format, bg)->Some_0,
            format & FORMAT_LINEAR != 0,
        ),
{
}

impl CmapBuild {
    /// What every build holds: a valid plan whose entries are at most 256
    /// and at most the application's, a background inside the output
    /// encoding, each extra entry's index below 256, each alpha inside its
    /// encoding, and the composed entries only for the RGB plan onto a
    /// background.
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.arm != ColormapArm::Invalid
        &&& self.spec_entries() <= 256
        &&& self.spec_entries() <= self.given@
        &&& spec_back_fits(self.back, self.linear)
        &&& self.arm == ColormapArm::Gray8 ==> {
            &&& 2 <= self.gray8.entries
            &&& self.gray8.step * (self.gray8.entries - 1) <= 255
            &&& self.gray8.back_alpha <= spec_width(spec_out(self.linear))
        }
        &&& self.gray16 matches Gray16Trans::Entry { back_alpha } ==> back_alpha <= spec_width(
            spec_out(self.linear),
        )
        &&& self.gray <= 255
        &&& self.mixed ==> self.arm == ColormapArm::RgbBackground
    }

    /// The plan.
    pub closed spec fn spec_arm(&self) -> ColormapArm {
        self.arm
    }

    /// The background.
    pub closed spec fn spec_back(&self) -> (u32, u32, u32) {
        self.back
    }

    /// The plan's entries, checked against the application's: GM1's for
    /// gray of 8 bits or fewer, PP1's for a palette, else CS1's fixed size.
    pub closed spec fn spec_entries(&self) -> u32 {
        match self.arm {
            ColormapArm::Gray8 => self.gray8.entries,
            ColormapArm::Palette => self.palette.entries,
            _ => match spec_colormap_arm_entries(self.arm) {
                Some(n) => n,
                None => 0,
            },
        }
    }

    /// The application's `colormap_entries`.
    pub closed spec fn spec_given(&self) -> u32 {
        self.given@
    }

    /// The gray the plan gives `png_set_background`: the 16 bit gray plan
    /// substituting a gray background, the gray-alpha plan onto gray, and
    /// the RGB-to-gray plan of an input with alpha (GS1, RG1).
    pub closed spec fn spec_background_gray(&self) -> Option<u32> {
        match self.arm {
            ColormapArm::Gray16 => if self.gray16 == Gray16Trans::Substitute {
                Some(self.gray)
            } else {
                None
            },
            ColormapArm::GaGray => Some(self.gray),
            ColormapArm::RgbGray => if self.input_alpha {
                Some(self.gray)
            } else {
                None
            },
            _ => None,
        }
    }

    /// The number of requests: each plan's map, then its extra entries
    /// (pngread.c).
    pub closed spec fn spec_requests(&self) -> u32 {
        match self.arm {
            ColormapArm::Gray8 => self.gray8.entries,
            ColormapArm::Gray16 => match self.gray16 {
                Gray16Trans::Opaque => 256,
                Gray16Trans::Substitute => if self.linear {
                    257
                } else {
                    256
                },
                Gray16Trans::Entry { .. } => 257,
            },
            ColormapArm::GaAlpha | ColormapArm::RgbGa | ColormapArm::GaCompose => 256,
            ColormapArm::GaGray => if self.linear {
                257
            } else {
                256
            },
            ColormapArm::RgbGray => if self.input_alpha && self.gray_entry {
                257
            } else {
                256
            },
            ColormapArm::RgbAlpha => 244,
            ColormapArm::RgbBackground => if self.mixed {
                244
            } else {
                217
            },
            ColormapArm::Rgb => 216,
            ColormapArm::Palette => self.palette.entries,
            ColormapArm::Invalid => 0,
        }
    }

    /// Step `k` (below `spec_requests`) of the plan, upstream's
    /// `png_create_colormap_entry` call, in order (pngread.c):
    /// - gray of 8 bits or fewer: entry `k` gray `k * step` in `P_FILE`, or
    ///   the background for the tRNS gray's entry (GM1);
    /// - gray of 16 bits, gray-alpha onto gray, RGB to gray: the 256 entry
    ///   ramp (`P_FILE` for RGB-to-gray's file map, else `P_SRGB`), then
    ///   the extra entry its tRNS or background needs (GS1, RG1);
    /// - gray-alpha kept, RGB to gray-alpha: the gray-alpha map (MK1);
    /// - gray-alpha composed: 231 grays (GC1), the background, 24 mixes
    ///   over the linear background (GX1);
    /// - RGB: the cube (MK1); with alpha kept, a transparent white and 27
    ///   half-alpha entries (HA1); onto a background, the background and,
    ///   when mixed, 27 half-alpha entries composed onto it, alpha 0;
    /// - palette: each entry's choice (PP1): the background, the colour
    ///   composed onto it, or the colour.
    pub closed spec fn spec_step(&self, k: u32, palette: Seq<Color>, trans: Seq<u8>) -> CmapStep {
        let out = spec_out(self.linear);
        let back = self.back;
        match self.arm {
            ColormapArm::Gray8 => if k == self.gray8.trans {
                CmapStep::Entry(spec_back_entry(k, back, self.gray8.back_alpha, out))
            } else {
                CmapStep::Entry(spec_gray_entry(k, (k * self.gray8.step) as u32, 255, P_FILE))
            },
            ColormapArm::Gray16 => if k < 256 {
                CmapStep::Entry(spec_gray_entry(k, k, 255, P_SRGB))
            } else {
                match self.gray16 {
                    Gray16Trans::Entry { back_alpha } => CmapStep::Entry(
                        spec_back_entry(CMAP_TRANS_BACKGROUND, back, back_alpha, out),
                    ),
                    _ => CmapStep::Entry(spec_gray_entry(self.gray, back.1, 65535, P_LINEAR)),
                }
            },
            ColormapArm::GaAlpha | ColormapArm::RgbGa => {
                let (g, a) = spec_ga_colormap_entry(k);
                CmapStep::Entry(spec_gray_entry(k, g, a, P_SRGB))
            },
            ColormapArm::GaGray => if k < 256 {
                CmapStep::Entry(spec_gray_entry(k, k, 255, P_SRGB))
            } else {
                CmapStep::Entry(spec_gray_entry(self.gray, back.1, 65535, P_LINEAR))
            },
            ColormapArm::GaCompose => if k < 231 {
                CmapStep::Entry(spec_gray_entry(k, spec_ga_compose_gray(k) as u32, 255, P_SRGB))
            } else if k == 231 {
                CmapStep::Entry(
                    spec_back_entry(
                        k,
                        back,
                        if self.linear {
                            65535
                        } else {
                            255
                        },
                        out,
                    ),
                )
            } else {
                let m = spec_ga_compose_mix(
                    (k - 232) as u32,
                    spec_linear_back(back, self.linear),
                );
                CmapStep::Entry(spec_back_entry(k, m, 255, P_SRGB))
            },
            ColormapArm::RgbGray => if k < 256 {
                CmapStep::Entry(
                    spec_gray_entry(
                        k,
                        k,
                        255,
                        if self.file_map {
                            P_FILE
                        } else {
                            P_SRGB
                        },
                    ),
                )
            } else {
                CmapStep::Entry(spec_gray_entry(self.gray, back.1, 0, out))
            },
            ColormapArm::RgbAlpha => if k < 216 {
                CmapStep::Entry(spec_back_entry(k, spec_rgb_colormap_entry(k), 255, P_SRGB))
            } else if k == 216 {
                CmapStep::Entry(spec_gray_entry(k, 255, 0, P_SRGB))
            } else {
                CmapStep::Entry(
                    spec_back_entry(k, spec_half_alpha_entry((k - 217) as u32), 128, P_SRGB),
                )
            },
            ColormapArm::RgbBackground => if k < 216 {
                CmapStep::Entry(spec_back_entry(k, spec_rgb_colormap_entry(k), 255, P_SRGB))
            } else if k == 216 {
                CmapStep::Entry(spec_back_entry(k, back, 0, out))
            } else {
                CmapStep::Compose {
                    entry: spec_back_entry(k, spec_half_alpha_entry((k - 217) as u32), 0, out),
                    foreground: P_SRGB,
                    mix: 128,
                    back,
                }
            },
            ColormapArm::Rgb => CmapStep::Entry(
                spec_back_entry(k, spec_rgb_colormap_entry(k), 255, P_SRGB),
            ),
            ColormapArm::Palette => {
                let c = spec_palette_colour(palette, k);
                let rgb = (c.red as u32, c.green as u32, c.blue as u32);
                match spec_palette_entry(self.palette, k, spec_trans_byte(trans, k), self.linear) {
                    PaletteEntry::Background => CmapStep::Entry(spec_back_entry(k, back, 0, out)),
                    PaletteEntry::Compose { alpha, out_alpha } => CmapStep::Compose {
                        entry: spec_back_entry(k, rgb, out_alpha, out),
                        foreground: P_FILE,
                        mix: alpha,
                        back,
                    },
                    PaletteEntry::Copy { alpha } => CmapStep::Entry(
                        spec_back_entry(k, rgb, alpha, P_FILE),
                    ),
                }
            },
            ColormapArm::Invalid => CmapStep::Entry(spec_gray_entry(0, 0, 0, P_SRGB)),
        }
    }

    /// The plan's entries for an argument set, upstream's sizes (CS1, GM1,
    /// PP1).
    pub open spec fn spec_new_entries(
        arm: ColormapArm,
        bit_depth: u8,
        num_trans: u32,
        trans_gray: u32,
        format: u32,
        entries_given: u32,
        num_palette: u16,
        trans_len: usize,
    ) -> u32 {
        match arm {
            ColormapArm::Gray8 => vstd::arithmetic::power2::pow2(bit_depth as nat) as u32,
            ColormapArm::Palette => spec_palette_plan(num_palette, num_trans, trans_len, format).entries,
            _ => match spec_colormap_arm_entries(arm) {
                Some(n) => n,
                None => 0,
            },
        }
    }

    /// The build of `png_image_read_colormap`'s plan for the file's colour
    /// type, bit depth and tRNS (count and gray), the output format, the
    /// application's entry count and background, the palette's size and
    /// tRNS array length, and the file gamma `g` (RG1); or upstream's
    /// refusal, in its order: the background (BK1), the colour type, the
    /// entries (CS1, GM1, PP1).
    ///
    /// Verified (verus/theorems/CE1.md): `Ok` exactly when BK1 gives a
    /// background, the plan is valid (and a gray depth is not 0) and its
    /// entries are at most `entries_given`; the build's plan, background
    /// and entries are CS1's, BK1's and those sizes.
    #[allow(clippy::too_many_arguments)]  // the file's four values, the format, the application's two, the palette's two, the gamma
    pub fn new(
        color_type: u8,
        bit_depth: u8,
        num_trans: u32,
        trans_gray: u32,
        format: u32,
        entries_given: u32,
        bg: Option<Color>,
        num_palette: u16,
        trans_len: usize,
        g: i32,
    ) -> (r: Result<CmapBuild, CmapRefusal>)
        ensures
            spec_colormap_background(color_type, num_trans, format, bg) is None ==> r == Err::<
                CmapBuild,
                CmapRefusal,
            >(CmapRefusal::NoBackground),
            r matches Ok(b) ==> {
                let back = spec_colormap_background(color_type, num_trans, format, bg)->Some_0;
                let arm = spec_colormap_arm(color_type, bit_depth, num_trans, format, back);
                &&& b.spec_arm() == arm
                &&& b.spec_back() == back
                &&& b.spec_given() == entries_given
                &&& b.spec_entries() == Self::spec_new_entries(
                    arm,
                    bit_depth,
                    num_trans,
                    trans_gray,
                    format,
                    entries_given,
                    num_palette,
                    trans_len,
                )
                &&& b.spec_entries() <= entries_given
            },
            spec_colormap_background(color_type, num_trans, format, bg) is Some ==> {
                let back = spec_colormap_background(color_type, num_trans, format, bg)->Some_0;
                let arm = spec_colormap_arm(color_type, bit_depth, num_trans, format, back);
                (r is Ok <==> (arm != ColormapArm::Invalid && !(arm == ColormapArm::Gray8
                    && bit_depth == 0) && Self::spec_new_entries(
                    arm,
                    bit_depth,
                    num_trans,
                    trans_gray,
                    format,
                    entries_given,
                    num_palette,
                    trans_len,
                ) <= entries_given))
            },
            r == Err::<CmapBuild, CmapRefusal>(CmapRefusal::TooFew) ==> {
                let back = spec_colormap_background(color_type, num_trans, format, bg)->Some_0;
                let arm = spec_colormap_arm(color_type, bit_depth, num_trans, format, back);
                Self::spec_new_entries(
                    arm,
                    bit_depth,
                    num_trans,
                    trans_gray,
                    format,
                    entries_given,
                    num_palette,
                    trans_len,
                ) > entries_given
            },
    {
        let Some(back) = colormap_background(color_type, num_trans, format, bg) else {
            return Err(CmapRefusal::NoBackground);
        };
        proof {
            lemma_background_fits(color_type, num_trans, format, bg);
        }
        let linear = format & FORMAT_LINEAR != 0;
        let input_alpha = color_type & 4 != 0 || num_trans > 0;
        let arm = colormap_arm(color_type, bit_depth, num_trans, format, back);
        let none8 = Gray8Plan { entries: 0, step: 0, trans: 256, back_alpha: 0 };
        let nopal = PalettePlan { entries: 0, num_trans: 0, do_background: false };
        let mut gray8 = none8;
        let mut palette = nopal;
        let mut gray16 = Gray16Trans::Opaque;
        let mut gray: u32 = 0;
        let mut gray_entry = false;
        let mut file_map = false;
        match arm {
            ColormapArm::Invalid => {
                return Err(CmapRefusal::Invalid);
            },
            ColormapArm::Gray8 => {
                if bit_depth == 0 {
                    return Err(CmapRefusal::Invalid);
                }
                let Some(plan) = gray8_plan(bit_depth, num_trans, trans_gray, format, entries_given)
                else {
                    proof {
                        vstd::arithmetic::power2::lemma2_to64();
                        if bit_depth < 8 {
                            vstd::arithmetic::power2::lemma_pow2_strictly_increases(
                                bit_depth as nat,
                                8,
                            );
                        }
                    }
                    return Err(CmapRefusal::TooFew);
                };
                gray8 = plan;
            },
            ColormapArm::Palette => {
                let plan = palette_plan(num_palette, num_trans, trans_len, format);
                if plan.entries > entries_given {
                    return Err(CmapRefusal::TooFew);
                }
                palette = plan;
            },
            _ => {
                let Some(n) = colormap_arm_entries(arm) else {
                    return Err(CmapRefusal::Invalid);
                };
                if n > entries_given {
                    return Err(CmapRefusal::TooFew);
                }
                match arm {
                    ColormapArm::Gray16 => {
                        gray16 = gray16_trans(num_trans, format, back);
                        gray = colormap_gray_background(back.1, linear);
                    },
                    ColormapArm::GaGray => {
                        gray = colormap_gray_background(back.1, linear);
                    },
                    ColormapArm::RgbGray => {
                        file_map = rgb_gray_file_map(input_alpha, g);
                        if input_alpha {
                            let (v, entry) = rgb_gray_background(back.1, file_map, linear, g);
                            gray = v;
                            gray_entry = entry;
                        }
                    },
                    _ => {},
                }
            },
        }
        proof {
            if arm == ColormapArm::Gray8 {
                vstd::arithmetic::power2::lemma2_to64();
            }
        }
        Ok(
            CmapBuild {
                arm,
                back,
                linear,
                given: Ghost(entries_given),
                gray8,
                gray16,
                gray,
                gray_entry,
                file_map,
                input_alpha,
                palette,
                mixed: false,
            },
        )
    }

    /// The plan.
    pub fn arm(&self) -> (r: ColormapArm)
        ensures
            r == self.spec_arm(),
    {
        self.arm
    }

    /// The background.
    pub fn back(&self) -> (r: (u32, u32, u32))
        ensures
            r == self.spec_back(),
    {
        self.back
    }

    /// The gray the plan gives `png_set_background`, if any.
    ///
    /// Verified (verus/theorems/CE1.md): `spec_background_gray`.
    pub fn background_gray(&self) -> (r: Option<u32>)
        ensures
            r == self.spec_background_gray(),
    {
        match self.arm {
            ColormapArm::Gray16 => if matches!(self.gray16, Gray16Trans::Substitute) {
                Some(self.gray)
            } else {
                None
            },
            ColormapArm::GaGray => Some(self.gray),
            ColormapArm::RgbGray => if self.input_alpha {
                Some(self.gray)
            } else {
                None
            },
            _ => None,
        }
    }

    /// The cube entry the RGB algorithm picks for the background, which the
    /// RGB plan onto a background compares with its own entry:
    /// `PNG_RGB_INDEX` of the background, made 8 bit sRGB first for a linear
    /// output.
    ///
    /// Verified (verus/theorems/CE1.md): `spec_rgb_index` of those channels.
    pub fn background_cube_entry(&self) -> (r: u32)
        ensures
            r == spec_rgb_index(
                spec_cube_channel(self.spec_back().0, self.spec_linear()),
                spec_cube_channel(self.spec_back().1, self.spec_linear()),
                spec_cube_channel(self.spec_back().2, self.spec_linear()),
            ),
    {
        proof {
            use_type_invariant(self);
        }
        let (r, g, b) = if self.linear {
            (
                srgb::from_linear_16(self.back.0) as u32,
                srgb::from_linear_16(self.back.1) as u32,
                srgb::from_linear_16(self.back.2) as u32,
            )
        } else {
            self.back
        };
        rgb_index(r, g, b) as u32
    }

    /// Whether the output is linear.
    pub closed spec fn spec_linear(&self) -> bool {
        self.linear
    }

    /// The RGB plan onto a background found its own entry differs from the
    /// cube's: its 27 composed entries follow. No change for any other plan.
    pub fn mix(&mut self)
        ensures
            final(self).spec_arm() == old(self).spec_arm(),
            final(self).spec_entries() == old(self).spec_entries(),
            final(self).spec_requests() == if old(self).spec_arm() == ColormapArm::RgbBackground {
                244
            } else {
                old(self).spec_requests()
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        if matches!(self.arm, ColormapArm::RgbBackground) {
            self.mixed = true;
        }
    }

    /// Request `k`, or `None` past the plan's last.
    ///
    /// Verified (verus/theorems/CE1.md): `Some` exactly for `k` below
    /// `spec_requests`, holding `spec_step(k)`, whose index is below the
    /// plan's entries, at most 256 and at most the application's count;
    /// every value fits (`spec_step_fits`), for every argument.
    #[inline]
    pub fn request(&self, k: u32, palette: &[Color], trans: &[u8]) -> (r: Option<CmapRequest>)
        ensures
            r is Some <==> k < self.spec_requests(),
            r matches Some(q) ==> {
                &&& q@ == self.spec_step(k, palette@, trans@)
                &&& spec_step_fits(q@)
                &&& spec_step_index(q@) < self.spec_entries()
                &&& self.spec_entries() <= 256
                &&& self.spec_entries() <= self.spec_given()
            },
    {
        proof {
            use_type_invariant(self);
        }
        let n = self.requests();
        if k >= n {
            return None;
        }
        let out = if self.linear {
            P_LINEAR
        } else {
            P_SRGB
        };
        let back = self.back;
        let step = match self.arm {
            ColormapArm::Gray8 => if k == self.gray8.trans {
                CmapStep::Entry(back_entry(k, back, self.gray8.back_alpha, out))
            } else {
                proof {
                    assert(k * self.gray8.step <= 255) by (nonlinear_arith)
                        requires
                            k < self.gray8.entries,
                            self.gray8.step * (self.gray8.entries - 1) <= 255,
                    ;
                }
                CmapStep::Entry(gray_entry(k, k * self.gray8.step, 255, P_FILE))
            },
            ColormapArm::Gray16 => if k < 256 {
                CmapStep::Entry(gray_entry(k, k, 255, P_SRGB))
            } else {
                match self.gray16 {
                    Gray16Trans::Entry { back_alpha } => CmapStep::Entry(
                        back_entry(CMAP_TRANS_BACKGROUND, back, back_alpha, out),
                    ),
                    _ => CmapStep::Entry(gray_entry(self.gray, back.1, 65535, P_LINEAR)),
                }
            },
            ColormapArm::GaAlpha | ColormapArm::RgbGa => {
                let (g, a) = ga_colormap_entry(k);
                CmapStep::Entry(gray_entry(k, g, a, P_SRGB))
            },
            ColormapArm::GaGray => if k < 256 {
                CmapStep::Entry(gray_entry(k, k, 255, P_SRGB))
            } else {
                CmapStep::Entry(gray_entry(self.gray, back.1, 65535, P_LINEAR))
            },
            ColormapArm::GaCompose => if k < 231 {
                CmapStep::Entry(gray_entry(k, ga_compose_gray(k), 255, P_SRGB))
            } else if k == 231 {
                CmapStep::Entry(
                    back_entry(
                        k,
                        back,
                        if self.linear {
                            65535
                        } else {
                            255
                        },
                        out,
                    ),
                )
            } else {
                let lback = if self.linear {
                    back
                } else {
                    (
                        srgb::to_linear(back.0) as u32,
                        srgb::to_linear(back.1) as u32,
                        srgb::to_linear(back.2) as u32,
                    )
                };
                let m = ga_compose_mix(k - 232, lback);
                CmapStep::Entry(back_entry(k, m, 255, P_SRGB))
            },
            ColormapArm::RgbGray => if k < 256 {
                CmapStep::Entry(
                    gray_entry(
                        k,
                        k,
                        255,
                        if self.file_map {
                            P_FILE
                        } else {
                            P_SRGB
                        },
                    ),
                )
            } else {
                CmapStep::Entry(gray_entry(self.gray, back.1, 0, out))
            },
            ColormapArm::RgbAlpha => if k < 216 {
                CmapStep::Entry(back_entry(k, rgb_colormap_entry(k), 255, P_SRGB))
            } else if k == 216 {
                CmapStep::Entry(gray_entry(k, 255, 0, P_SRGB))
            } else {
                CmapStep::Entry(back_entry(k, half_alpha_entry(k - 217), 128, P_SRGB))
            },
            ColormapArm::RgbBackground => if k < 216 {
                CmapStep::Entry(back_entry(k, rgb_colormap_entry(k), 255, P_SRGB))
            } else if k == 216 {
                CmapStep::Entry(back_entry(k, back, 0, out))
            } else {
                CmapStep::Compose {
                    entry: back_entry(k, half_alpha_entry(k - 217), 0, out),
                    foreground: P_SRGB,
                    mix: 128,
                    back,
                }
            },
            ColormapArm::Rgb => CmapStep::Entry(back_entry(k, rgb_colormap_entry(k), 255, P_SRGB)),
            ColormapArm::Palette => {
                let c = if (k as usize) < palette.len() {
                    palette[k as usize]
                } else {
                    Color { red: 0, green: 0, blue: 0 }
                };
                let t = if (k as usize) < trans.len() {
                    Some(trans[k as usize])
                } else {
                    None
                };
                let rgb = (c.red as u32, c.green as u32, c.blue as u32);
                match palette_entry(self.palette, k, t, self.linear) {
                    PaletteEntry::Background => CmapStep::Entry(back_entry(k, back, 0, out)),
                    PaletteEntry::Compose { alpha, out_alpha } => CmapStep::Compose {
                        entry: back_entry(k, rgb, out_alpha, out),
                        foreground: P_FILE,
                        mix: alpha,
                        back,
                    },
                    PaletteEntry::Copy { alpha } => CmapStep::Entry(
                        back_entry(k, rgb, alpha, P_FILE),
                    ),
                }
            },
            ColormapArm::Invalid => CmapStep::Entry(gray_entry(0, 0, 0, P_SRGB)),
        };
        proof {
            assert(spec_palette_colour(palette@, k) == (if (k as int) < palette@.len() {
                palette@[k as int]
            } else {
                Color { red: 0, green: 0, blue: 0 }
            }));
        }
        Some(CmapRequest { step })
    }

    /// The number of requests.
    ///
    /// Verified (verus/theorems/CE1.md): `spec_requests`.
    pub fn requests(&self) -> (r: u32)
        ensures
            r == self.spec_requests(),
    {
        match self.arm {
            ColormapArm::Gray8 => self.gray8.entries,
            ColormapArm::Gray16 => match self.gray16 {
                Gray16Trans::Opaque => 256,
                Gray16Trans::Substitute => if self.linear {
                    257
                } else {
                    256
                },
                Gray16Trans::Entry { .. } => 257,
            },
            ColormapArm::GaAlpha | ColormapArm::RgbGa | ColormapArm::GaCompose => 256,
            ColormapArm::GaGray => if self.linear {
                257
            } else {
                256
            },
            ColormapArm::RgbGray => if self.input_alpha && self.gray_entry {
                257
            } else {
                256
            },
            ColormapArm::RgbAlpha => 244,
            ColormapArm::RgbBackground => if self.mixed {
                244
            } else {
                217
            },
            ColormapArm::Rgb => 216,
            ColormapArm::Palette => self.palette.entries,
            ColormapArm::Invalid => 0,
        }
    }

    /// What the plan leaves for `png_image_read_colormap`'s end: the
    /// colour-map's entries, the processing option, the data encoding, the
    /// background index and whether tRNS is expanded (pngread.c). The RGB
    /// plan onto a background differs with `mix`: unmixed, the background
    /// entry is the cube's and is not counted.
    ///
    /// Verified (verus/theorems/CE1.md): `spec_outcome`, with at most the
    /// plan's entries.
    pub fn outcome(&self) -> (r: CmapOutcome)
        ensures
            r == self.spec_outcome(),
            r.entries <= self.spec_entries(),
    {
        proof {
            use_type_invariant(self);
        }
        match self.arm {
            ColormapArm::Gray8 => outcome(self.gray8.entries, CMAP_NONE, P_FILE, CMAP_NONE_BACKGROUND, false),
            ColormapArm::Gray16 => match self.gray16 {
                Gray16Trans::Entry { .. } => outcome(256, CMAP_TRANS, P_SRGB, CMAP_TRANS_BACKGROUND, true),
                _ => outcome(256, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
            },
            ColormapArm::GaAlpha | ColormapArm::GaCompose => outcome(
                GA_COLORMAP_ENTRIES,
                CMAP_GA,
                P_SRGB,
                CMAP_GA_BACKGROUND,
                false,
            ),
            ColormapArm::RgbGa => outcome(GA_COLORMAP_ENTRIES, CMAP_GA, P_SRGB, CMAP_GA_BACKGROUND, true),
            ColormapArm::GaGray => outcome(256, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
            ColormapArm::RgbGray => outcome(
                256,
                CMAP_NONE,
                if self.file_map {
                    P_FILE
                } else {
                    P_SRGB
                },
                CMAP_NONE_BACKGROUND,
                self.input_alpha,
            ),
            ColormapArm::RgbAlpha => outcome(
                RGB_COLORMAP_ENTRIES + 1 + HALF_ALPHA_ENTRIES,
                CMAP_RGB_ALPHA,
                P_SRGB,
                CMAP_RGB_ALPHA_BACKGROUND,
                true,
            ),
            ColormapArm::RgbBackground => if self.mixed {
                outcome(
                    RGB_COLORMAP_ENTRIES + 1 + HALF_ALPHA_ENTRIES,
                    CMAP_RGB_ALPHA,
                    P_SRGB,
                    CMAP_RGB_ALPHA_BACKGROUND,
                    true,
                )
            } else {
                outcome(RGB_COLORMAP_ENTRIES, CMAP_RGB, P_SRGB, CMAP_RGB_BACKGROUND, false)
            },
            ColormapArm::Rgb => outcome(RGB_COLORMAP_ENTRIES, CMAP_RGB, P_SRGB, CMAP_RGB_BACKGROUND, false),
            ColormapArm::Palette => outcome(self.palette.entries, CMAP_NONE, P_FILE, CMAP_NONE_BACKGROUND, false),
            ColormapArm::Invalid => outcome(0, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
        }
    }

    /// Upstream's outcome for each plan (pngread.c).
    pub closed spec fn spec_outcome(&self) -> CmapOutcome {
        match self.arm {
            ColormapArm::Gray8 => spec_outcome_of(self.gray8.entries, CMAP_NONE, P_FILE, CMAP_NONE_BACKGROUND, false),
            ColormapArm::Gray16 => match self.gray16 {
                Gray16Trans::Entry { .. } => spec_outcome_of(256, CMAP_TRANS, P_SRGB, CMAP_TRANS_BACKGROUND, true),
                _ => spec_outcome_of(256, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
            },
            ColormapArm::GaAlpha | ColormapArm::GaCompose => spec_outcome_of(256, CMAP_GA, P_SRGB, CMAP_GA_BACKGROUND, false),
            ColormapArm::RgbGa => spec_outcome_of(256, CMAP_GA, P_SRGB, CMAP_GA_BACKGROUND, true),
            ColormapArm::GaGray => spec_outcome_of(256, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
            ColormapArm::RgbGray => spec_outcome_of(
                256,
                CMAP_NONE,
                if self.file_map {
                    P_FILE
                } else {
                    P_SRGB
                },
                CMAP_NONE_BACKGROUND,
                self.input_alpha,
            ),
            ColormapArm::RgbAlpha => spec_outcome_of(244, CMAP_RGB_ALPHA, P_SRGB, CMAP_RGB_ALPHA_BACKGROUND, true),
            ColormapArm::RgbBackground => if self.mixed {
                spec_outcome_of(244, CMAP_RGB_ALPHA, P_SRGB, CMAP_RGB_ALPHA_BACKGROUND, true)
            } else {
                spec_outcome_of(216, CMAP_RGB, P_SRGB, CMAP_RGB_BACKGROUND, false)
            },
            ColormapArm::Rgb => spec_outcome_of(216, CMAP_RGB, P_SRGB, CMAP_RGB_BACKGROUND, false),
            ColormapArm::Palette => spec_outcome_of(self.palette.entries, CMAP_NONE, P_FILE, CMAP_NONE_BACKGROUND, false),
            ColormapArm::Invalid => spec_outcome_of(0, CMAP_NONE, P_SRGB, CMAP_NONE_BACKGROUND, false),
        }
    }
}

/// The outcome of its fields.
pub open spec fn spec_outcome_of(
    entries: u32,
    processing: u32,
    encoding: i32,
    background_index: u32,
    expand_trns: bool,
) -> CmapOutcome {
    CmapOutcome { entries, processing, encoding, background_index, expand_trns }
}

fn outcome(
    entries: u32,
    processing: u32,
    encoding: i32,
    background_index: u32,
    expand_trns: bool,
) -> (r: CmapOutcome)
    ensures
        r == spec_outcome_of(entries, processing, encoding, background_index, expand_trns),
{
    CmapOutcome { entries, processing, encoding, background_index, expand_trns }
}

fn gray_entry(index: u32, v: u32, alpha: u32, encoding: i32) -> (r: CmapEntry)
    ensures
        r == spec_gray_entry(index, v, alpha, encoding),
{
    CmapEntry { index, red: v, green: v, blue: v, alpha, encoding }
}

fn back_entry(index: u32, back: (u32, u32, u32), alpha: u32, encoding: i32) -> (r: CmapEntry)
    ensures
        r == spec_back_entry(index, back, alpha, encoding),
{
    CmapEntry { index, red: back.0, green: back.1, blue: back.2, alpha, encoding }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    const RGB: u32 = 2;
    const RGBA: u32 = 3;
    const GA: u32 = 1;

    /// Every request from `*k` on, resolved with an sRGB file encoding.
    fn entries(b: &CmapBuild, k: &mut u32, palette: &[Color], trans: &[u8]) -> Vec<CmapEntry> {
        let mut out = Vec::new();
        while let Some(q) = b.request(*k, palette, trans) {
            out.push(q.resolve(P_SRGB, 0).expect("resolves"));
            *k += 1;
        }
        out
    }

    fn e(index: u32, rgb: (u32, u32, u32), alpha: u32, encoding: i32) -> CmapEntry {
        CmapEntry {
            index,
            red: rgb.0,
            green: rgb.1,
            blue: rgb.2,
            alpha,
            encoding,
        }
    }

    fn build(
        color_type: u8,
        bit_depth: u8,
        num_trans: u32,
        format: u32,
        given: u32,
        bg: Option<Color>,
    ) -> Result<CmapBuild, CmapRefusal> {
        CmapBuild::new(
            color_type, bit_depth, num_trans, 1, format, given, bg, 0, 0, 0,
        )
    }

    #[test]
    fn gray8_is_upstreams_ramp_and_trns_entry() {
        let b = build(0, 2, 0, 0, 4, None).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        let want: Vec<_> = (0..4)
            .map(|i| e(i, (i * 85, i * 85, i * 85), 255, P_FILE))
            .collect();
        assert_eq!(got, want);
        assert_eq!(
            b.outcome(),
            CmapOutcome {
                entries: 4,
                processing: CMAP_NONE,
                encoding: P_FILE,
                background_index: CMAP_NONE_BACKGROUND,
                expand_trns: false
            }
        );
        assert_eq!(build(0, 2, 0, 0, 3, None).err(), Some(CmapRefusal::TooFew));
        assert_eq!(
            build(0, 0, 0, 0, 256, None).err(),
            Some(CmapRefusal::Invalid)
        );
        // tRNS gray 1 kept as alpha: the background (white) at alpha 0.
        let b = build(0, 2, 1, GA, 4, None).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        assert_eq!(got[1], e(1, (255, 255, 255), 0, P_SRGB));
        assert_eq!(got[2], e(2, (170, 170, 170), 255, P_FILE));
    }

    #[test]
    fn gray16_adds_the_trns_entry_or_the_linear_substitute() {
        let b = build(0, 16, 0, 0, 256, None).expect("builds");
        assert_eq!(entries(&b, &mut 0, &[], &[]).len(), 256);
        let b = build(0, 16, 1, GA, 256, None).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        assert_eq!(got.len(), 257);
        assert_eq!(got[256], e(254, (255, 255, 255), 0, P_SRGB));
        assert_eq!(b.outcome().processing, CMAP_TRANS);
        assert_eq!(b.background_gray(), None);
        // Linear, alpha removed: black, gray, substituted at entry 0.
        let b = build(0, 16, 1, FORMAT_LINEAR, 256, None).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        assert_eq!(got.len(), 257);
        assert_eq!(got[256], e(0, (0, 0, 0), 65535, P_LINEAR));
        assert_eq!(b.background_gray(), Some(0));
        assert_eq!(
            build(0, 16, 0, 0, 255, None).err(),
            Some(CmapRefusal::TooFew)
        );
    }

    #[test]
    fn rgb_alpha_is_the_cube_white_and_half_alpha_entries() {
        let b = build(6, 8, 0, RGBA, 244, None).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        assert_eq!(got.len(), 244);
        assert_eq!(got[47], e(47, (51, 51, 255), 255, P_SRGB));
        assert_eq!(got[216], e(216, (255, 255, 255), 0, P_SRGB));
        assert_eq!(got[217], e(217, (0, 0, 0), 128, P_SRGB));
        assert_eq!(got[221], e(221, (0, 127, 127), 128, P_SRGB));
        assert_eq!(got[243], e(243, (255, 255, 255), 128, P_SRGB));
        assert_eq!(
            build(6, 8, 0, RGBA, 243, None).err(),
            Some(CmapRefusal::TooFew)
        );
    }

    #[test]
    fn rgb_background_composes_only_when_mixed() {
        let bg = Some(Color {
            red: 10,
            green: 20,
            blue: 30,
        });
        assert_eq!(
            build(6, 8, 0, RGB, 244, None).err(),
            Some(CmapRefusal::NoBackground)
        );
        let mut b = build(6, 8, 0, RGB, 244, bg).expect("builds");
        let mut k = 0;
        let got = entries(&b, &mut k, &[], &[]);
        assert_eq!(got.len(), 217);
        assert_eq!(got[216], e(216, (10, 20, 30), 0, P_SRGB));
        // `PNG_RGB_INDEX(10, 20, 30)`: blue 30 rounds to 1 of 5.
        assert_eq!(b.background_cube_entry(), 1);
        assert_eq!(b.outcome().entries, 216);
        assert_eq!(b.outcome().processing, CMAP_RGB);
        b.mix();
        let got = entries(&b, &mut k, &[], &[]);
        assert_eq!(got.len(), 27);
        let t = |v: usize| u32::from(srgb::TABLE[v]);
        let want = e(
            226,
            (
                compose(t(127), t(10), 128, false),
                compose(t(0), t(20), 128, false),
                compose(t(0), t(30), 128, false),
            ),
            0,
            P_SRGB,
        );
        // Entry 226 is half-alpha entry 9: red 127, green 0, blue 0.
        assert_eq!(got[9], want);
        assert_eq!(b.outcome().entries, 244);
        assert_eq!(b.outcome().background_index, CMAP_RGB_ALPHA_BACKGROUND);
    }

    #[test]
    fn ga_compose_is_grays_background_and_mixes() {
        let bg = Some(Color {
            red: 10,
            green: 20,
            blue: 30,
        });
        let b = build(4, 8, 0, RGB, 256, bg).expect("builds");
        let got = entries(&b, &mut 0, &[], &[]);
        assert_eq!(got.len(), 256);
        assert_eq!(got[230], e(230, (255, 255, 255), 255, P_SRGB));
        assert_eq!(got[231], e(231, (10, 20, 30), 255, P_SRGB));
        let t = |v: usize| u32::from(srgb::TABLE[v]);
        assert_eq!(
            got[232],
            e(232, ga_compose_mix(0, (t(10), t(20), t(30))), 255, P_SRGB)
        );
    }

    #[test]
    fn palette_entries_are_background_composed_or_copied() {
        let palette = [
            Color {
                red: 1,
                green: 2,
                blue: 3,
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
        let trans = [0u8, 128];
        let bg = Some(Color {
            red: 10,
            green: 20,
            blue: 30,
        });
        let b = CmapBuild::new(3, 8, 2, 0, RGB, 3, bg, 3, 2, 0).expect("builds");
        let got = entries(&b, &mut 0, &palette, &trans);
        let t = |v: usize| u32::from(srgb::TABLE[v]);
        assert_eq!(
            got,
            vec![
                e(0, (10, 20, 30), 0, P_SRGB),
                e(
                    1,
                    (
                        compose(t(200), t(10), 128, false),
                        compose(t(100), t(20), 128, false),
                        compose(t(50), t(30), 128, false)
                    ),
                    128,
                    P_SRGB
                ),
                e(2, (7, 8, 9), 255, P_FILE),
            ]
        );
        assert_eq!(
            CmapBuild::new(3, 8, 2, 0, RGB, 2, bg, 3, 2, 0).err(),
            Some(CmapRefusal::TooFew)
        );
    }
}
