//! `png_do_read_transformations` (pngrtran.c): the row chain, each step a
//! verified core function under its verified gate (TG1), in upstream's
//! order. The fence reads the struct's values into `RowSteps`, skips the
//! chain when `rcheck::row_steps_idle` holds, and acts on `StepsDone`
//! afterwards (the nongray warning or error, the encode warning, the user
//! transform and the depth check). After the user transform's callback,
//! `user_row_info` makes the row description (verus/theorems/RU1.md).
//!
//! Verified (verus/theorems/RP1.md): the chain stops right after RGB to
//! gray exactly when a nongray pixel meets the error action; the encode
//! step reports an unexpected call only under its gate; the largest
//! palette index changes only under `palette_index_step`, as
//! `palette::largest_index` says; the row keeps its length; and nothing
//! indexes out of bounds or overflows.

use vstd::prelude::*;

use crate::compose::{self, Compose, Tables};
use crate::info::{Color, Color8, Color16};
use crate::interlace;
use crate::palette;
use crate::quantize;
use crate::rcheck::{
    ExpandStep, NongrayAction, encode_alpha_step, expand_step, gamma_step, gray_to_rgb_step,
    nongray_action, palette_index_step, strip_alpha_step,
};
use crate::rtran::flag;
use crate::transform::{self, RowInfo};

verus! {

/// The read struct's values the row chain consults, read by the fence.
pub struct RowSteps<'a> {
    /// `transformations`.
    pub flags: u32,
    /// Whether the palette index check may run (the sequential reader
    /// always asks; the push reader only with a transformation set).
    pub index_check: bool,
    /// The image's colour type, before any transform.
    pub image_color_type: u8,
    /// `num_trans`.
    pub num_trans: usize,
    /// The palette the expansion reads (256 blank entries when the struct
    /// has none) and each index's alpha (`transform::alpha_table` of the
    /// tRNS alphas and `num_trans`, which the fence keeps, #673).
    pub palette: &'a [Color],
    pub alpha: &'a [u8; 256],
    /// `trans_color`.
    pub trans_color: Color16,
    /// The gamma tables.
    pub tables: Tables<'a>,
    /// `rgb_to_gray_red_coeff` and `rgb_to_gray_green_coeff`.
    pub rgb_red: u32,
    pub rgb_green: u32,
    /// Whether the background is gray, so gray to RGB waits.
    pub background_is_gray: bool,
    /// `background` and `background_1`.
    pub background: Color16,
    pub background_1: Color16,
    /// `PNG_FLAG_OPTIMIZE_ALPHA`.
    pub optimize_alpha: bool,
    /// `palette_lookup` and `quantize_index`, when built.
    pub palette_lookup: Option<&'a [u8]>,
    pub quantize_index: Option<&'a [u8]>,
    /// `shift`.
    pub shift: Color8,
    /// `filler` and whether it goes after the colour.
    pub filler: u16,
    pub filler_after: bool,
    /// `num_palette`.
    pub num_palette: u16,
}

/// What the chain found, for the fence to act on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepsDone {
    /// `png_do_rgb_to_gray` found a pixel that is not gray (the fence sets
    /// `rgb_to_gray_status`).
    pub nongray: bool,
    /// The chain stopped right after RGB to gray, for the error action.
    pub stopped: bool,
    /// `png_do_encode_alpha` was called on a row it cannot encode.
    pub unexpected_encode: bool,
}

/// `png_do_read_transformations`' row chain over `row` (the row buffer past
/// its filter byte) described by `info`, with `num_palette_max` the largest
/// palette index seen so far. The chain runs in stages, each a function of
/// its own, so that each proof holds only its own steps' facts.
///
/// Verified (verus/theorems/RP1.md).
pub fn read_row_steps(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    num_palette_max: &mut i32,
) -> (r: StepsDone)
    ensures
        final(row)@.len() == old(row)@.len(),
        r.stopped == (r.nongray && nongray_action_is_error(s.flags)),
        r.stopped ==> !r.unexpected_encode && *final(num_palette_max) == *old(num_palette_max),
        r.nongray ==> s.flags & 0x60_0000u32 != 0,
        r.unexpected_encode ==> s.flags & 0x80_0000u32 != 0,
        !s.index_check ==> *final(num_palette_max) == *old(num_palette_max),
        *final(num_palette_max) != *old(num_palette_max) ==> *old(num_palette_max) >= 0,
        // #757: on a row the C API has made ready, no step's length check
        // skips it: the row ends described as the simulated chain's shape
        // (or the shape after RGB to gray, where the chain stops).
        spec_chain_ready(*old(info), old(row)@.len() as int, s) ==> final(info).width == old(
            info,
        ).width && spec_info_is(
            *final(info),
            if r.stopped {
                sim_after_rtg(s, sim_of(*old(info)))
            } else {
                sim_chain(s, sim_of(*old(info)))
            },
        ),
{
    let flags = s.flags;
    let ghost img = sim_of(*info);
    let ghost m = crate::rtran::spec_max_pixel_depth(
        flags,
        info.color_type,
        info.bit_depth,
        sim_pd(img) as u8,
        s.num_trans as u16,
        0,
    );
    let ghost d = if sim_pd(img) > m {
        sim_pd(img)
    } else {
        m
    };
    let ghost nt = s.num_trans as int;
    let ghost rtg_ok = s.rgb_red + s.rgb_green <= 32768;
    let ghost s1 = sim_expand(flags, img.ct, nt, img);
    let ghost s2 = sim_strip(flags, false, s1);
    let ghost s3 = sim_rtg(flags, rtg_ok, s2);
    let ghost s4 = sim_g2rgb(flags, s.background_is_gray, false, s3);
    let ghost s5 = sim_strip(flags, true, s4);
    let ghost s6 = sim_depth(flags, sim_cube(s), s5);
    let ghost s7 = sim_g2rgb(flags, s.background_is_gray, true, s6);
    let ghost s8 = sim_pack(flags, s7);
    proof {
        if spec_chain_ready(*info, row@.len() as int, s) {
            lemma_chain_within_max_depth(
                flags,
                img,
                s.num_trans as u16,
                s.background_is_gray,
                sim_cube(s),
                rtg_ok,
            );
            lemma_chain_ok(flags, img, nt, s.background_is_gray, sim_cube(s), rtg_ok);
        }
    }
    steps_expand(info, row, s, Ghost(img), Ghost(d));
    let mut nongray = false;
    if rgb_to_gray_stage(info, row, s, Ghost(s2), Ghost(d)) {
        nongray = true;
        // An error raises at once, before the rest of the row's
        // transforms.
        if let NongrayAction::Error = nongray_action(flags) {
            return StepsDone { nongray: true, stopped: true, unexpected_encode: false };
        }
    }
    let unexpected_encode = steps_compose(info, row, s, Ghost(s3), Ghost(d));
    steps_depth(info, row, s, Ghost(s5), Ghost(d));
    steps_bits(info, row, s, Ghost(s7), Ghost(d));
    if palette_index_step(s.index_check, info.color_type, *num_palette_max) {
        // The row's bytes, which the planner sized the buffer for; the
        // whole buffer otherwise.
        let n = if info.rowbytes <= row.len() {
            info.rowbytes
        } else {
            row.len()
        };
        *num_palette_max = palette::largest_index(
            *num_palette_max,
            s.num_palette,
            info.bit_depth,
            info.pixel_depth as u32,
            info.width,
            &row[..n],
        );
    }
    steps_order(info, row, s, Ghost(s8), Ghost(d));
    StepsDone { nongray, stopped: false, unexpected_encode }
}

/// RGB to gray, under its flag: `true` when a pixel was not gray.
///
/// #757: on a row of the shape `sh` that holds `d`'s row, with the
/// coefficients `sim_rtg`'s `rtg_ok` stands for, the step's length check
/// does not skip it: the description becomes `sim_rtg`'s.
#[inline(always)]
fn rgb_to_gray_stage(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
) -> (r: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        r ==> s.flags & 0x60_0000u32 != 0,
        spec_info_is(*old(info), sh) && sim_ok(sh) && old(info).width >= 1 && sim_pd(sh) <= d
            && interlace::spec_rowbytes(d, old(info).width as int) <= old(row)@.len()
            ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_rtg(s.flags, s.rgb_red + s.rgb_green <= 32768, sh),
        ),
{
    let ghost w = info.width as int;
    let _n = row.len();
    let ghost len = _n as int;
    let ghost ok = spec_info_is(*info, sh) && sim_ok(sh) && info.width >= 1 && sim_pd(sh) <= d
        && interlace::spec_rowbytes(d, w) <= len;
    assert(flag::RGB_TO_GRAY == 0x60_0000u32);
    if s.flags & flag::RGB_TO_GRAY == 0 {
        assert(ok ==> spec_info_is(*info, sim_rtg(s.flags, s.rgb_red + s.rgb_green <= 32768, sh)));
        return false;
    }
    proof {
        // RGB to gray clears the colour bit: RGB becomes gray, RGBA
        // gray-alpha.
        assert(2u8 & 2u8 != 0 && 6u8 & 2u8 != 0) by (bit_vector);
        assert(2u8 & !2u8 == 0u8 && 6u8 & !2u8 == 4u8) by (bit_vector);
        assert(0u8 & 2u8 == 0 && 3u8 & 2u8 != 0 && 4u8 & 2u8 == 0) by (bit_vector);
        // Its pixel size counts an alpha sample by the alpha bit.
        assert(2u8 & 4u8 == 0 && 6u8 & 4u8 != 0) by (bit_vector);
        // The shapes RGB to gray acts on: RGB (three channels, or four after
        // a filler) and RGBA, at 8 or 16 bits.
        if ok {
                if sh.ct == 2 && sh.ch == 3 && sh.bd == 8 {
                    lemma_fits(24, d, w, len);
                    lemma_rb(24, w);
                    lemma_rb(8, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(24, w));
                    assert(interlace::spec_rowbytes(24, w) == w * 3);
                    assert(interlace::spec_rowbytes(8, w) == w * 1);
                } else if sh.ct == 2 && sh.ch == 3 && sh.bd == 16 {
                    lemma_fits(48, d, w, len);
                    lemma_rb(48, w);
                    lemma_rb(16, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(48, w));
                    assert(interlace::spec_rowbytes(48, w) == w * 6);
                    assert(interlace::spec_rowbytes(16, w) == w * 2);
                } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 8 {
                    lemma_fits(32, d, w, len);
                    lemma_rb(32, w);
                    lemma_rb(16, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(32, w));
                    assert(interlace::spec_rowbytes(32, w) == w * 4);
                    assert(interlace::spec_rowbytes(16, w) == w * 2);
                } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 16 {
                    lemma_fits(64, d, w, len);
                    lemma_rb(64, w);
                    lemma_rb(32, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(64, w));
                    assert(interlace::spec_rowbytes(64, w) == w * 8);
                    assert(interlace::spec_rowbytes(32, w) == w * 4);
                } else if sh.ct == 6 && sh.ch == 4 && sh.bd == 8 {
                    lemma_fits(32, d, w, len);
                    lemma_rb(32, w);
                    lemma_rb(16, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(32, w));
                    assert(interlace::spec_rowbytes(32, w) == w * 4);
                    assert(interlace::spec_rowbytes(16, w) == w * 2);
                } else if sh.ct == 6 && sh.ch == 4 && sh.bd == 16 {
                    lemma_fits(64, d, w, len);
                    lemma_rb(64, w);
                    lemma_rb(32, w);
                    assert(info.rowbytes as int == interlace::spec_rowbytes(64, w));
                    assert(interlace::spec_rowbytes(64, w) == w * 8);
                    assert(interlace::spec_rowbytes(32, w) == w * 4);
                }
            }
        }
    let r = compose::do_rgb_to_gray(info, row, s.rgb_red, s.rgb_green, &s.tables);
    assert(ok ==> info.width == w);
    assert(ok ==> spec_info_is(*info, sim_rtg(s.flags, s.rgb_red + s.rgb_green <= 32768, sh)));
    r
}

/// The expansion (palette, tRNS or plain) and the early strip alpha.
///
/// #757: on a row of the image's shape `img` that holds `d`'s row, where
/// both stages' depths are within `d`, neither step's length check skips
/// it: the description becomes the simulated shape.
#[inline(always)]
fn steps_expand(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(img): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let s1 = sim_expand(s.flags, img.ct, s.num_trans as int, img);
            let s2 = sim_strip(s.flags, false, s1);
            spec_info_is(*old(info), img) && sim_valid_image(img, s.num_trans as int)
                && s.image_color_type as int == img.ct && old(info).width >= 1 && sim_pd(s1)
                <= d && sim_pd(s2) <= d && interlace::spec_rowbytes(d, old(info).width as int)
                <= old(row)@.len() ==> final(info).width == old(info).width && spec_info_is(
                *final(info),
                s2,
            )
        }),
{
    let ghost pre = spec_info_is(*info, img) && sim_valid_image(img, s.num_trans as int)
        && s.image_color_type as int == img.ct && info.width >= 1;
    let ghost w = info.width as int;
    // The row's length fits a `usize`, so a saturated size below it is exact.
    let _n = row.len();
    let ghost len = _n as int;
    let ghost s1 = sim_expand(s.flags, img.ct, s.num_trans as int, img);
    let ghost ok = pre && sim_pd(s1) <= d && interlace::spec_rowbytes(d, w) <= len;
    assert(flag::EXPAND == 0x1000u32 && flag::EXPAND_TRNS == 0x200_0000u32);
    match expand_step(s.flags, s.image_color_type, s.num_trans) {
        ExpandStep::None => {
            assert(ok ==> s1 == img);
        },
        ExpandStep::Palette => {
            proof {
                // A palette becomes RGBA with tRNS, RGB without.
                if ok {
                    if s.num_trans > 0 {
                        lemma_fits(32, d, w, len);
                    } else {
                        lemma_fits(24, d, w, len);
                    }
                }
            }
            transform::expand_palette(info, row, s.palette, s.alpha, s.num_trans);
            assert(ok ==> spec_info_is(*info, s1) && info.width == w);
        },
        ExpandStep::Trns => {
            transform::expand(info, row, Some(&s.trans_color));
            proof {
                // Each shape's expanded depth, so its row size is a constant
                // multiple of the width.
                if ok {
                    if img.ct == 0 {
                        if img.bd == 16 {
                            assert(s1 == SimShape { ct: 4, bd: 16, ch: 2 });
                            assert(sim_pd(s1) == 32);
                            assert(sim_pd(img) == 16);
                            lemma_rb(16, w);
                            assert(old(info).rowbytes as int == interlace::spec_rowbytes(16, w));
                            assert(interlace::spec_rowbytes(16, w) == w * 2);
                            assert(old(info).rowbytes == 2 * w);
                            lemma_fits(32, d, w, len);
                            assert(spec_info_is(*info, s1));
                        } else {
                            assert(s1 == SimShape { ct: 4, bd: 8, ch: 2 });
                            assert(sim_pd(s1) == 16);
                            lemma_fits(16, d, w, len);
                            assert(info.pixel_depth == 16);
                            assert(transform::spec_row_bytes(16, w) == 2 * w);
                            assert(spec_info_is(*info, s1));
                        }
                    } else if img.ct == 2 {
                        if img.bd == 8 {
                            assert(s1 == SimShape { ct: 6, bd: 8, ch: 4 });
                            assert(sim_pd(s1) == 32);
                            assert(sim_pd(img) == 24);
                            lemma_rb(24, w);
                            assert(spec_info_is(*old(info), img));
                            assert(old(info).rowbytes as int == interlace::spec_rowbytes(24, w));
                            assert(interlace::spec_rowbytes(24, w) == w * 3);
                            assert(old(info).rowbytes == 3 * w);
                            lemma_fits(32, d, w, len);
                            assert(spec_info_is(*info, s1));
                        } else {
                            assert(s1 == SimShape { ct: 6, bd: 16, ch: 4 });
                            assert(sim_pd(s1) == 64);
                            assert(sim_pd(img) == 48);
                            lemma_rb(48, w);
                            assert(spec_info_is(*old(info), img));
                            assert(old(info).rowbytes as int == interlace::spec_rowbytes(48, w));
                            assert(interlace::spec_rowbytes(48, w) == w * 6);
                            assert(old(info).rowbytes == 6 * w);
                            lemma_fits(64, d, w, len);
                            assert(spec_info_is(*info, s1));
                        }
                    }
                }
            }
            assert(ok ==> spec_info_is(*info, s1) && info.width == w);
        },
        ExpandStep::Plain => {
            transform::expand(info, row, None);
            proof {
                // Gray below 8 bits becomes 8 bits a pixel.
                if ok && img.ct == 0 && img.bd < 8 {
                    lemma_fits(8, d, w, len);
                }
            }
            assert(ok ==> spec_info_is(*info, s1) && info.width == w);
        },
    }
    let ghost mid = *info;
    assert(pre && sim_pd(s1) <= d && interlace::spec_rowbytes(d, w) <= len ==> mid.width
        == w && spec_info_is(mid, s1));
    if strip_alpha_step(s.flags, info.color_type, false) {
        proof {
            if pre && sim_pd(s1) <= d && interlace::spec_rowbytes(d, w) <= len && spec_info_is(
                mid,
                s1,
            ) {
                lemma_strip_leaf(mid, s1, d, len);
            }
        }
        transform::strip_channel(info, row, false);
    }
}

/// `PNG_ROWBYTES` of a whole-byte pixel depth is that many bytes per pixel
/// (#757): the division by 8 spelled out, which the solver does not do
/// inside a product.
proof fn lemma_rb(pd: int, w: int)
    requires
        pd == 8 || pd == 16 || pd == 24 || pd == 32 || pd == 48 || pd == 64,
    ensures
        interlace::spec_rowbytes(pd, w) == w * (pd / 8),
        pd / 8 == if pd == 8 {
            1int
        } else if pd == 16 {
            2
        } else if pd == 24 {
            3
        } else if pd == 32 {
            4
        } else if pd == 48 {
            6
        } else {
            8
        },
{
    if pd == 8 {
        assert(8int / 8 == 1) by (compute);
        assert(interlace::spec_rowbytes(8, w) == w * (8int / 8));
    } else if pd == 16 {
        assert(16int / 8 == 2) by (compute);
        assert(interlace::spec_rowbytes(16, w) == w * (16int / 8));
    } else if pd == 24 {
        assert(24int / 8 == 3) by (compute);
        assert(interlace::spec_rowbytes(24, w) == w * (24int / 8));
    } else if pd == 32 {
        assert(32int / 8 == 4) by (compute);
        assert(interlace::spec_rowbytes(32, w) == w * (32int / 8));
    } else if pd == 48 {
        assert(48int / 8 == 6) by (compute);
        assert(interlace::spec_rowbytes(48, w) == w * (48int / 8));
    } else if pd == 64 {
        assert(64int / 8 == 8) by (compute);
        assert(interlace::spec_rowbytes(64, w) == w * (64int / 8));
    }
}

/// `strip_channel` on a gray-alpha or RGBA row of the shape `sh` whose row
/// fits a row holding `d`'s passes its check, and keeps the width's count
/// of pixels (#757).
proof fn lemma_strip_leaf(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        info.width >= 1,
        (sh.ct == 4 && sh.ch == 2 || sh.ct == 6 && sh.ch == 4) && (sh.bd == 8 || sh.bd == 16),
        sim_pd(sh) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
    ensures
        transform::spec_strips(info, len),
        transform::spec_strip_count(
            info.rowbytes as int,
            transform::spec_strip_pixel(info.channels, info.bit_depth),
            transform::spec_strip_kept(info.channels, info.bit_depth),
            false,
        ) == info.width,
{
    let w = info.width as int;
    // The shapes the gate strips: gray-alpha or RGBA at 8 or 16 bits.
    if sh.bd == 8 {
        if sh.ct == 4 {
            lemma_fits(16, d, w, len);
        } else {
            lemma_fits(32, d, w, len);
        }
    } else {
        if sh.ct == 4 {
            lemma_fits(32, d, w, len);
        } else {
            lemma_fits(64, d, w, len);
        }
    }
    lemma_strip_fits(info, len);
}

/// The shape `gray_to_rgb` makes of a gray or gray-alpha shape (#757).
pub open spec fn sim_g2rgb_out(sh: SimShape) -> SimShape {
    SimShape {
        ct: if sh.ct == 4 {
            6
        } else {
            2
        },
        bd: sh.bd,
        ch: sh.ch + 2,
    }
}

/// `gray_to_rgb` on a gray or gray-alpha row at 8 or 16 bits whose RGB row
/// fits a row holding `d`'s acts, and describes the RGB shape (#757).
proof fn lemma_g2rgb(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        info.width >= 1,
        (sh.bd == 8 || sh.bd == 16) && (sh.ct == 0 && sh.ch == 1 || sh.ct == 4 && sh.ch == 2),
        sim_pd(sim_g2rgb_out(sh)) <= d,
        sim_pd(sh) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
        len <= usize::MAX,
    ensures
        transform::spec_gray_to_rgb_applies(info, len),
        spec_info_is(
            RowInfo {
                rowbytes: (info.width * transform::spec_rgb_pixel(info)) as usize,
                color_type: if info.color_type == 4 {
                    6u8
                } else {
                    2u8
                },
                channels: (info.channels + 2) as u8,
                pixel_depth: (transform::spec_rgb_pixel(info) * 8) as u8,
                ..info
            },
            sim_g2rgb_out(sh),
        ),
{
    let w = info.width as int;
    if sh.ct == 0 {
        if sh.bd == 8 {
            lemma_fits(24, d, w, len);
            lemma_fits(8, d, w, len);
            lemma_rb(24, w);
            lemma_rb(8, w);
        } else {
            lemma_fits(48, d, w, len);
            lemma_fits(16, d, w, len);
            lemma_rb(48, w);
            lemma_rb(16, w);
        }
    } else {
        if sh.bd == 8 {
            lemma_fits(32, d, w, len);
            lemma_fits(16, d, w, len);
            lemma_rb(32, w);
            lemma_rb(16, w);
        } else {
            lemma_fits(64, d, w, len);
            lemma_fits(32, d, w, len);
            lemma_rb(64, w);
            lemma_rb(32, w);
        }
    }
}

/// `scale_16_to_8` or `chop` on a 16 bit row of the shape `sh` that fits a
/// row holding `d`'s acts, and describes the 8 bit shape (#757).
proof fn lemma_scale(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        sim_ok(sh),
        sh.bd == 16,
        info.width >= 1,
        sim_pd(sh) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
        len <= usize::MAX,
    ensures
        len >= info.rowbytes,
        spec_info_is(transform::spec_info_8(info), SimShape { bd: 8, ..sh }),
        transform::spec_info_8(info).width == info.width,
{
    let w = info.width as int;
    if sh.ct == 0 && sh.ch == 1 && sh.bd == 16 {
        lemma_fits(16, d, w, len);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
        lemma_rb(8, w);
        assert(interlace::spec_rowbytes(8, w) == w * 1);
    } else if sh.ct == 0 && sh.ch == 2 && sh.bd == 16 {
        lemma_fits(32, d, w, len);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 2 && sh.ch == 3 && sh.bd == 16 {
        lemma_fits(48, d, w, len);
        lemma_rb(48, w);
        assert(interlace::spec_rowbytes(48, w) == w * 6);
        lemma_rb(24, w);
        assert(interlace::spec_rowbytes(24, w) == w * 3);
    } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 16 {
        lemma_fits(64, d, w, len);
        lemma_rb(64, w);
        assert(interlace::spec_rowbytes(64, w) == w * 8);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 4 && sh.ch == 2 && sh.bd == 16 {
        lemma_fits(32, d, w, len);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 6 && sh.ch == 4 && sh.bd == 16 {
        lemma_fits(64, d, w, len);
        lemma_rb(64, w);
        assert(interlace::spec_rowbytes(64, w) == w * 8);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
    }
}

/// `expand_16` on an 8 bit row of the shape `sh`, not palette, whose 16 bit
/// row fits a row holding `d`'s acts, and describes the 16 bit shape (#757).
proof fn lemma_e16(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        sim_ok(sh),
        sh.bd == 8,
        sh.ct != 3,
        info.width >= 1,
        sim_pd(SimShape { bd: 16, ..sh }) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
        len <= usize::MAX,
    ensures
        len >= 2 * info.rowbytes,
        spec_info_is(
            RowInfo {
                rowbytes: (2 * info.rowbytes) as usize,
                bit_depth: 16,
                pixel_depth: ((info.channels * 16) % 256) as u8,
                ..info
            },
            SimShape { bd: 16, ..sh },
        ),
{
    let w = info.width as int;
    if sh.ct == 0 && sh.ch == 1 && sh.bd == 8 {
        lemma_fits(16, d, w, len);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
        lemma_rb(8, w);
        assert(interlace::spec_rowbytes(8, w) == w * 1);
    } else if sh.ct == 0 && sh.ch == 2 && sh.bd == 8 {
        lemma_fits(32, d, w, len);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 2 && sh.ch == 3 && sh.bd == 8 {
        lemma_fits(48, d, w, len);
        lemma_rb(48, w);
        assert(interlace::spec_rowbytes(48, w) == w * 6);
        lemma_rb(24, w);
        assert(interlace::spec_rowbytes(24, w) == w * 3);
    } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 8 {
        lemma_fits(64, d, w, len);
        lemma_rb(64, w);
        assert(interlace::spec_rowbytes(64, w) == w * 8);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 4 && sh.ch == 2 && sh.bd == 8 {
        lemma_fits(32, d, w, len);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 6 && sh.ch == 4 && sh.bd == 8 {
        lemma_fits(64, d, w, len);
        lemma_rb(64, w);
        assert(interlace::spec_rowbytes(64, w) == w * 8);
        lemma_rb(32, w);
        assert(interlace::spec_rowbytes(32, w) == w * 4);
    }
}

/// `do_quantize` on an 8 bit RGB or RGBA row of the shape `sh` describes a
/// palette row (#757).
proof fn lemma_quant(info: RowInfo, sh: SimShape)
    requires
        spec_info_is(info, sh),
        sim_ok(sh),
        sh.bd == 8,
        sh.ct == 2 || sh.ct == 6,
    ensures
        spec_info_is(
            RowInfo {
                color_type: 3,
                channels: 1,
                pixel_depth: 8,
                rowbytes: info.width as usize,
                ..info
            },
            SimShape { ct: 3, bd: 8, ch: 1 },
        ),
{
    lemma_rb(8, info.width as int);
}

/// `unpack` on a row below 8 bits of the shape `sh` whose 8 bit row fits a
/// row holding `d`'s acts, and describes the 8 bit shape (#757).
proof fn lemma_pack(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        sim_ok(sh),
        sh.bd < 8,
        info.width >= 1,
        sim_pd(SimShape { bd: 8, ..sh }) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
        len <= usize::MAX,
    ensures
        len >= info.width,
        spec_info_is(
            RowInfo {
                bit_depth: 8,
                pixel_depth: ((info.channels * 8) % 256) as u8,
                rowbytes: transform::spec_sat(info.width * info.channels) as usize,
                ..info
            },
            SimShape { bd: 8, ..sh },
        ),
{
    let w = info.width as int;
    if sh.ch == 1 {
        lemma_fits(8, d, w, len);
        lemma_rb(8, w);
        assert(interlace::spec_rowbytes(8, w) == w * 1);
    } else {
        lemma_fits(16, d, w, len);
        lemma_rb(16, w);
        assert(interlace::spec_rowbytes(16, w) == w * 2);
    }
}

/// The shape `read_filler` makes of a gray or RGB shape (#757).
pub open spec fn sim_filler_out(sh: SimShape) -> SimShape {
    SimShape {
        ch: if sh.ct == 2 {
            4
        } else {
            2
        },
        ..sh
    }
}

/// `read_filler` on an 8 or 16 bit gray or RGB row of the shape `sh` whose
/// filled row fits a row holding `d`'s acts, and describes the filled
/// shape (#757).
proof fn lemma_filler(info: RowInfo, sh: SimShape, d: int, len: int)
    requires
        spec_info_is(info, sh),
        sim_ok(sh),
        sh.ct == 0 || sh.ct == 2,
        sh.bd == 8 || sh.bd == 16,
        info.width >= 1,
        sim_pd(sh) <= d,
        sim_pd(sim_filler_out(sh)) <= d,
        interlace::spec_rowbytes(d, info.width as int) <= len,
        len <= usize::MAX,
    ensures
        transform::spec_filler_applies(info, len),
        spec_info_is(
            RowInfo {
                rowbytes: (info.width * transform::spec_filler_pixel(info)) as usize,
                channels: (transform::spec_filler_samples(info) + 1) as u8,
                pixel_depth: ((transform::spec_filler_samples(info) + 1) * info.bit_depth) as u8,
                ..info
            },
            sim_filler_out(sh),
        ),
{
    let w = info.width as int;
    if sh.ct == 0 && sh.ch == 1 && sh.bd == 8 {
            lemma_fits(8, d, w, len);
            lemma_fits(16, d, w, len);
            lemma_rb(8, w);
            assert(interlace::spec_rowbytes(8, w) == w * 1);
            lemma_rb(16, w);
            assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 0 && sh.ch == 1 && sh.bd == 16 {
            lemma_fits(16, d, w, len);
            lemma_fits(32, d, w, len);
            lemma_rb(16, w);
            assert(interlace::spec_rowbytes(16, w) == w * 2);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 0 && sh.ch == 2 && sh.bd == 8 {
            lemma_fits(16, d, w, len);
            lemma_fits(16, d, w, len);
            lemma_rb(16, w);
            assert(interlace::spec_rowbytes(16, w) == w * 2);
            lemma_rb(16, w);
            assert(interlace::spec_rowbytes(16, w) == w * 2);
    } else if sh.ct == 0 && sh.ch == 2 && sh.bd == 16 {
            lemma_fits(32, d, w, len);
            lemma_fits(32, d, w, len);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 2 && sh.ch == 3 && sh.bd == 8 {
            lemma_fits(24, d, w, len);
            lemma_fits(32, d, w, len);
            lemma_rb(24, w);
            assert(interlace::spec_rowbytes(24, w) == w * 3);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 2 && sh.ch == 3 && sh.bd == 16 {
            lemma_fits(48, d, w, len);
            lemma_fits(64, d, w, len);
            lemma_rb(48, w);
            assert(interlace::spec_rowbytes(48, w) == w * 6);
            lemma_rb(64, w);
            assert(interlace::spec_rowbytes(64, w) == w * 8);
    } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 8 {
            lemma_fits(32, d, w, len);
            lemma_fits(32, d, w, len);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
            lemma_rb(32, w);
            assert(interlace::spec_rowbytes(32, w) == w * 4);
    } else if sh.ct == 2 && sh.ch == 4 && sh.bd == 16 {
            lemma_fits(64, d, w, len);
            lemma_fits(64, d, w, len);
            lemma_rb(64, w);
            assert(interlace::spec_rowbytes(64, w) == w * 8);
            lemma_rb(64, w);
            assert(interlace::spec_rowbytes(64, w) == w * 8);
    }
}

/// A row of a depth up to `d` fits a row that holds `d`'s (#757).
proof fn lemma_fits(p: int, d: int, w: int, len: int)
    requires
        0 <= p <= d,
        0 <= w,
        interlace::spec_rowbytes(d, w) <= len,
    ensures
        interlace::spec_rowbytes(p, w) <= len,
{
    crate::read::lemma_rowbytes_monotone(p, w, d, w);
}

/// A gray-alpha or RGBA row of `w >= 1` pixels at 8 or 16 bits whose row
/// fits `len` passes `strip_channel`'s check, and its count of pixels is
/// `w` (#757).
proof fn lemma_strip_fits(info: RowInfo, len: int)
    requires
        info.width >= 1,
        (info.channels == 2 || info.channels == 4) && (info.bit_depth == 8 || info.bit_depth
            == 16),
        info.pixel_depth as int == info.bit_depth as int * info.channels as int,
        info.rowbytes as int == interlace::spec_rowbytes(
            info.pixel_depth as int,
            info.width as int,
        ),
        info.rowbytes <= len,
    ensures
        transform::spec_strips(info, len),
        transform::spec_strip_count(
            info.rowbytes as int,
            transform::spec_strip_pixel(info.channels, info.bit_depth),
            transform::spec_strip_kept(info.channels, info.bit_depth),
            false,
        ) == info.width,
{
    let px = transform::spec_strip_pixel(info.channels, info.bit_depth);
    let w = info.width as int;
    assert(info.rowbytes as int == w * px);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(w * px + px - 1, px, w, px - 1);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(w * px, len, px);
    vstd::arithmetic::div_mod::lemma_div_multiples_vanish(w, px);
}

/// The row's description is the shape `sh` (#757): its colour type, bit
/// depth, channels and pixel depth, and that depth's row size.
pub open spec fn spec_info_is(info: RowInfo, sh: SimShape) -> bool {
    &&& info.color_type as int == sh.ct
    &&& info.bit_depth as int == sh.bd
    &&& info.channels as int == sh.ch
    &&& info.pixel_depth as int == sim_pd(sh)
    &&& info.rowbytes as int == interlace::spec_rowbytes(sim_pd(sh), info.width as int)
}

/// The early gray to RGB, the compose, the gamma, the late strip alpha and
/// the alpha encoding: `true` when the encoding was asked for on a row it
/// cannot encode.
///
/// #757: on a row of the shape `sh` that holds `d`'s row, where both
/// stages' depths are within `d`, neither step's length check skips it.
#[inline(always)]
fn steps_compose(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
) -> (r: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        r ==> s.flags & 0x80_0000u32 != 0,
        ({
            let s4 = sim_g2rgb(s.flags, s.background_is_gray, false, sh);
            let s5 = sim_strip(s.flags, true, s4);
            spec_info_is(*old(info), sh) && sim_ok(sh) && old(info).width >= 1 && sim_pd(sh) <= d
                && sim_pd(s4) <= d && sim_pd(s5) <= d && interlace::spec_rowbytes(d, old(info).width as int)
                <= old(row)@.len() ==> final(info).width == old(info).width && spec_info_is(
                *final(info),
                s5,
            )
        }),
{
    let flags = s.flags;
    let ghost w = info.width as int;
    let _n = row.len();
    let ghost len = _n as int;
    let ghost s4 = sim_g2rgb(flags, s.background_is_gray, false, sh);
    let ghost ok = spec_info_is(*info, sh) && sim_ok(sh) && info.width >= 1 && sim_pd(sh) <= d
        && sim_pd(s4) <= d && sim_pd(sim_strip(flags, true, s4)) <= d && interlace::spec_rowbytes(d, w) <= len;
    // A gray background lets the gray to RGB step wait until after the
    // arithmetic.
    if gray_to_rgb_step(flags, s.background_is_gray, false) {
        proof {
            if ok && (sh.bd == 8 || sh.bd == 16) && (sh.ct == 0 && sh.ch == 1 || sh.ct == 4
                && sh.ch == 2) {
                lemma_g2rgb(*info, sh, d, len);
            }
        }
        transform::gray_to_rgb(info, row);
    }
    assert(ok ==> info.width == w && spec_info_is(*info, s4));
    if flags & flag::COMPOSE != 0 {
        let c = Compose {
            trans: s.trans_color,
            background: s.background,
            background_1: s.background_1,
            optimize: s.optimize_alpha,
            tables: s.tables,
        };
        compose::do_compose(info, row, &c);
    }
    // Composing does the gamma correction itself when there is alpha or
    // transparency, and a palette's was done on the palette.
    if gamma_step(flags, s.image_color_type, s.num_trans) {
        compose::do_gamma(info, row, &s.tables);
    }
    let ghost mid = *info;
    if strip_alpha_step(flags, info.color_type, true) {
        proof {
            if ok {
                lemma_strip_leaf(mid, s4, d, len);
            }
        }
        transform::strip_channel(info, row, false);
    }
    encode_alpha_step(flags, info.color_type) && !compose::do_encode_alpha(info, row, &s.tables)
}

/// The depth steps: 16 to 8 bits (scaled or chopped), the quantize, 8 to
/// 16 bits and the late gray to RGB.
///
/// #757: on a row of the shape `sh` that holds `d`'s row, where the
/// stages' depths are within `d`, no step's length check skips it.
#[inline(always)]
fn steps_depth(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let s6 = sim_depth(s.flags, sim_cube(s), sh);
            let s7 = sim_g2rgb(s.flags, s.background_is_gray, true, s6);
            spec_info_is(*old(info), sh) && sim_ok(sh) && old(info).width >= 1 && sim_pd(sh) <= d
                && sim_pd(s6) <= d && sim_pd(s7) <= d && interlace::spec_rowbytes(
                d,
                old(info).width as int,
            ) <= old(row)@.len() ==> final(info).width == old(info).width && spec_info_is(
                *final(info),
                s7,
            )
        }),
{
    let flags = s.flags;
    let ghost a = sim_scale(flags, sh);
    let ghost b = sim_chop(flags, a);
    let ghost c = sim_quant(flags, sim_cube(s), b);
    let ghost s6 = sim_e16(flags, c);
    assert(s6 == sim_depth(flags, sim_cube(s), sh));
    stage_scale(info, row, s, Ghost(sh), Ghost(d));
    stage_chop(info, row, s, Ghost(a), Ghost(d));
    stage_quant(info, row, s, Ghost(b), Ghost(d));
    stage_e16(info, row, s, Ghost(c), Ghost(d));
    let ghost w = info.width as int;
    let _n = row.len();
    let ghost len = _n as int;
    if gray_to_rgb_step(flags, s.background_is_gray, true) {
        proof {
            if spec_info_is(*info, s6) && sim_ok(s6) && info.width >= 1 && sim_pd(s6) <= d
                && sim_pd(sim_g2rgb(flags, s.background_is_gray, true, s6)) <= d
                && interlace::spec_rowbytes(d, w) <= len && (s6.bd == 8 || s6.bd == 16) && (
            s6.ct == 0 && s6.ch == 1 || s6.ct == 4 && s6.ch == 2) {
                lemma_g2rgb(*info, s6, d, len);
            }
        }
        transform::gray_to_rgb(info, row);
    }
}

/// `scale_16_to_8`'s shape change (#757).
pub open spec fn sim_scale(flags: u32, s: SimShape) -> SimShape {
    if flags & flag::SCALE_16 != 0 && s.bd == 16 {
        SimShape { bd: 8, ..s }
    } else {
        s
    }
}

/// `chop`'s shape change (#757).
pub open spec fn sim_chop(flags: u32, s: SimShape) -> SimShape {
    if flags & flag::STRIP_16 != 0 && s.bd == 16 {
        SimShape { bd: 8, ..s }
    } else {
        s
    }
}

/// `do_quantize`'s shape change with a cube (#757).
pub open spec fn sim_quant(flags: u32, cube: bool, s: SimShape) -> SimShape {
    if flags & flag::QUANTIZE != 0 && cube && s.bd == 8 && (s.ct == 2 || s.ct == 6) {
        SimShape { ct: 3, bd: 8, ch: 1 }
    } else {
        s
    }
}

/// `expand_16`'s shape change (#757).
pub open spec fn sim_e16(flags: u32, s: SimShape) -> SimShape {
    if flags & flag::EXPAND_16 != 0 && s.bd == 8 && s.ct != 3 {
        SimShape { bd: 16, ..s }
    } else {
        s
    }
}

/// The ready condition each depth stage shares (#757).
pub open spec fn spec_stage_ready(info: RowInfo, len: int, sh: SimShape, out: SimShape, d: int) -> bool {
    spec_info_is(info, sh) && sim_ok(sh) && info.width >= 1 && sim_pd(sh) <= d && sim_pd(out)
        <= d && interlace::spec_rowbytes(d, info.width as int) <= len
}

/// 16 to 8 bits, scaled (#757).
#[inline(always)]
fn stage_scale(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_stage_ready(*old(info), old(row)@.len() as int, sh, sim_scale(s.flags, sh), d)
            ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_scale(s.flags, sh),
        ),
{
    let _n = row.len();
    if s.flags & flag::SCALE_16 != 0 {
        proof {
            if spec_stage_ready(*info, _n as int, sh, sim_scale(s.flags, sh), d) && sh.bd == 16 {
                lemma_scale(*info, sh, d, _n as int);
            }
        }
        transform::scale_16_to_8(info, row);
    }
}

/// 16 to 8 bits, chopped (#757).
#[inline(always)]
fn stage_chop(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_stage_ready(*old(info), old(row)@.len() as int, sh, sim_chop(s.flags, sh), d)
            ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_chop(s.flags, sh),
        ),
{
    let _n = row.len();
    if s.flags & flag::STRIP_16 != 0 {
        proof {
            if spec_stage_ready(*info, _n as int, sh, sim_chop(s.flags, sh), d) && sh.bd == 16 {
                lemma_scale(*info, sh, d, _n as int);
            }
        }
        transform::chop(info, row);
    }
}

/// The quantize (#757).
#[inline(always)]
fn stage_quant(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_stage_ready(*old(info), old(row)@.len() as int, sh, sim_quant(s.flags, sim_cube(s), sh), d)
            ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_quant(s.flags, sim_cube(s), sh),
        ),
{
    if s.flags & flag::QUANTIZE != 0 {
        proof {
            if spec_info_is(*info, sh) && sim_ok(sh) && sh.bd == 8 && (sh.ct == 2 || sh.ct == 6) {
                lemma_quant(*info, sh);
            }
        }
        quantize::do_quantize(info, row, s.palette_lookup, s.quantize_index);
    }
}

/// 8 to 16 bits (#757).
#[inline(always)]
fn stage_e16(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_stage_ready(*old(info), old(row)@.len() as int, sh, sim_e16(s.flags, sh), d)
            ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_e16(s.flags, sh),
        ),
{
    let _n = row.len();
    if s.flags & flag::EXPAND_16 != 0 {
        proof {
            if spec_stage_ready(*info, _n as int, sh, sim_e16(s.flags, sh), d) && sh.bd == 8
                && sh.ct != 3 {
                lemma_e16(*info, sh, d, _n as int);
            }
        }
        transform::expand_16(info, row);
    }
}

/// The bit steps: the inversions, the shift back to the significant bits
/// and the unpacking to a byte a pixel.
///
/// #757: on a row of the shape `sh` that holds `d`'s row, where the
/// unpacked depth is within `d`, the unpacking's length check does not
/// skip it.
#[inline(always)]
fn steps_bits(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_info_is(*old(info), sh) && sim_ok(sh) && old(info).width >= 1 && sim_pd(sh) <= d
            && sim_pd(sim_pack(s.flags, sh)) <= d && interlace::spec_rowbytes(
            d,
            old(info).width as int,
        ) <= old(row)@.len() ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_pack(s.flags, sh),
        ),
{
    let flags = s.flags;
    let ghost w = info.width as int;
    let _n = row.len();
    let ghost len = _n as int;
    let ghost ok = spec_info_is(*info, sh) && sim_ok(sh) && info.width >= 1 && sim_pd(sh) <= d
        && sim_pd(sim_pack(flags, sh)) <= d && interlace::spec_rowbytes(d, w) <= len;
    if flags & flag::INVERT_MONO != 0 {
        transform::invert(info, row);
    }
    if flags & flag::INVERT_ALPHA != 0 {
        transform::read_invert_alpha(info, row);
    }
    if flags & flag::SHIFT != 0 {
        transform::unshift(info, row, &s.shift);
    }
    if flags & flag::PACK != 0 {
        proof {
            if ok && sh.bd < 8 {
                lemma_pack(*info, sh, d, len);
            }
        }
        transform::unpack(info, row);
    }
}

/// The order steps, after the palette index check: BGR, the pixel order
/// within a byte, the filler, the alpha first and the byte order.
///
/// #757: on a row of the shape `sh` that holds `d`'s row, where the filled
/// depth is within `d`, the filler's length check does not skip it.
#[inline(always)]
fn steps_order(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &RowSteps,
    Ghost(sh): Ghost<SimShape>,
    Ghost(d): Ghost<int>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_info_is(*old(info), sh) && sim_ok(sh) && old(info).width >= 1 && sim_pd(sh) <= d
            && sim_pd(sim_filler(s.flags, sh)) <= d && interlace::spec_rowbytes(
            d,
            old(info).width as int,
        ) <= old(row)@.len() ==> final(info).width == old(info).width && spec_info_is(
            *final(info),
            sim_filler(s.flags, sh),
        ),
{
    let flags = s.flags;
    let ghost w = info.width as int;
    let _n = row.len();
    let ghost len = _n as int;
    let ghost ok = spec_info_is(*info, sh) && sim_ok(sh) && info.width >= 1 && sim_pd(sh) <= d
        && sim_pd(sim_filler(flags, sh)) <= d && interlace::spec_rowbytes(d, w) <= len;
    if flags & flag::BGR != 0 {
        transform::bgr(info, row);
    }
    if flags & flag::PACKSWAP != 0 {
        transform::packswap(info, row);
    }
    if flags & flag::FILLER != 0 {
        proof {
            if ok && (sh.ct == 0 || sh.ct == 2) && (sh.bd == 8 || sh.bd == 16) {
                lemma_filler(*info, sh, d, len);
            }
        }
        transform::read_filler(info, row, s.filler, s.filler_after);
    }
    if flags & flag::SWAP_ALPHA != 0 {
        transform::read_swap_alpha(info, row);
    }
    if flags & flag::SWAP_BYTES != 0 {
        transform::swap(info, row);
    }
}

/// The image's shape as a row description gives it (#757).
pub open spec fn sim_of(info: RowInfo) -> SimShape {
    SimShape { ct: info.color_type as int, bd: info.bit_depth as int, ch: info.channels as int }
}

/// Whether the quantize has its cube (#757).
pub open spec fn sim_cube(s: &RowSteps) -> bool {
    s.palette_lookup matches Some(c) && c@.len() >= quantize::CUBE_LEN
}

/// The shape after RGB to gray, where the chain stops on a nongray pixel
/// under the error action (#757).
pub open spec fn sim_after_rtg(s: &RowSteps, img: SimShape) -> SimShape {
    let s1 = sim_expand(s.flags, img.ct, s.num_trans as int, img);
    let s2 = sim_strip(s.flags, false, s1);
    sim_rtg(s.flags, s.rgb_red + s.rgb_green <= 32768, s2)
}

/// The shape the whole chain gives a row of the image's shape `img`
/// (#757).
pub open spec fn sim_chain(s: &RowSteps, img: SimShape) -> SimShape {
    let s3 = sim_after_rtg(s, img);
    let s4 = sim_g2rgb(s.flags, s.background_is_gray, false, s3);
    let s5 = sim_strip(s.flags, true, s4);
    let s6 = sim_depth(s.flags, sim_cube(s), s5);
    let s7 = sim_g2rgb(s.flags, s.background_is_gray, true, s6);
    let s8 = sim_pack(s.flags, s7);
    sim_filler(s.flags, s8)
}

/// What the C API establishes before the chain runs (#757): the row is
/// described as a valid image's shape, at least one pixel wide, with the
/// flags `png_read_start_row` handed on, and holds the row of the deeper
/// of the image's depth and `max_pixel_depth` (with no user transform).
pub open spec fn spec_chain_ready(info: RowInfo, len: int, s: &RowSteps) -> bool {
    let img = sim_of(info);
    let m = crate::rtran::spec_max_pixel_depth(
        s.flags,
        info.color_type,
        info.bit_depth,
        sim_pd(img) as u8,
        s.num_trans as u16,
        0,
    );
    let d = if sim_pd(img) > m {
        sim_pd(img)
    } else {
        m
    };
    &&& sim_valid_image(img, s.num_trans as int)
    &&& spec_info_is(info, img)
    &&& info.width >= 1
    &&& s.image_color_type == info.color_type
    &&& s.num_trans <= u16::MAX
    &&& crate::rtran::spec_flags_ok(s.flags)
    &&& interlace::spec_rowbytes(d, info.width as int) <= len
}

/// `nongray_action(flags) == NongrayAction::Error`, as a bit test.
pub open spec fn nongray_action_is_error(flags: u32) -> bool {
    flags & 0x60_0000u32 == 0x20_0000u32
}

/// `PNG_ROWBYTES` of a pixel depth and a width, or `usize::MAX` where that
/// does not fit (`interlace::rowbytes`).
pub open spec fn spec_sat_rowbytes(depth: int, width: int) -> int {
    if interlace::spec_rowbytes(depth, width) > usize::MAX {
        usize::MAX as int
    } else {
        interlace::spec_rowbytes(depth, width)
    }
}

/// The row description after the read user transform (pngrtran.c,
/// `png_do_read_transformations`' end): the callback's width and colour
/// type, its bit depth and channels unless `png_set_user_transform_info`
/// named its own (`user`, 0 for unchanged), the pixel depth their
/// product as a `png_byte`, and the rowbytes of that depth.
pub open spec fn spec_user_row_info(info: RowInfo, user: (u8, u8)) -> RowInfo {
    let bit_depth = if user.0 != 0 {
        user.0
    } else {
        info.bit_depth
    };
    let channels = if user.1 != 0 {
        user.1
    } else {
        info.channels
    };
    let pixel_depth = ((bit_depth as int * channels as int) % 256) as u8;
    RowInfo {
        width: info.width,
        rowbytes: spec_sat_rowbytes(pixel_depth as int, info.width as int) as usize,
        color_type: info.color_type,
        bit_depth,
        channels,
        pixel_depth,
    }
}

/// The read user transform's row description: `info` is what the
/// application's callback left in its `png_row_info`, `user` the depth and
/// channels of `png_set_user_transform_info` (0 for unchanged). With both
/// named and a product below 256, the pixel depth is that product: no
/// truncation, so `png_read_row`'s depth check sees the depth the
/// application declared.
pub fn user_row_info(info: RowInfo, user: (u8, u8)) -> (r: RowInfo)
    ensures
        r == spec_user_row_info(info, user),
        user.0 != 0 && user.1 != 0 && user.0 as int * user.1 as int <= 255 ==> r.pixel_depth
            as int == user.0 as int * user.1 as int,
{
    let bit_depth = if user.0 != 0 {
        user.0
    } else {
        info.bit_depth
    };
    let channels = if user.1 != 0 {
        user.1
    } else {
        info.channels
    };
    proof {
        assert(bit_depth as u32 * channels as u32 <= 255 * 255) by (nonlinear_arith)
            requires
                bit_depth <= 255,
                channels <= 255,
        ;
    }
    #[allow(clippy::cast_possible_truncation)]  // below 256
    let pixel_depth = ((bit_depth as u32 * channels as u32) % 256) as u8;
    RowInfo {
        width: info.width,
        rowbytes: interlace::rowbytes(pixel_depth as u32, info.width),
        color_type: info.color_type,
        bit_depth,
        channels,
        pixel_depth,
    }
}

/// With the user transform on, RT5's user values (`spec_user_fits`, both
/// named here) and the depth `png_read_start_row` planned for them at most
/// 64, the description after the callback has that planned depth.
pub proof fn lemma_user_row_info_fits(
    flags: u32,
    info: RowInfo,
    user: (u8, u8),
    user_pixel_depth: u32,
)
    requires
        flags & flag::USER_TRANSFORM != 0,
        crate::rtran::spec_user_fits(flags, user, user_pixel_depth),
        user.0 != 0 && user.1 != 0,
        user_pixel_depth <= 64,
    ensures
        spec_user_row_info(info, user).pixel_depth as int == user_pixel_depth as int,
{
    assert(user.0 as int * user.1 as int == user_pixel_depth as int);
}


/// A row's shape as the chain changes it: colour type, bit depth and
/// channels (#757). Its pixel depth is `bd * ch`.
pub struct SimShape {
    pub ct: int,
    pub bd: int,
    pub ch: int,
}

pub open spec fn sim_pd(s: SimShape) -> int {
    // By cases on the bit depth, so each depth is linear in the channels.
    if s.bd == 1 {
        s.ch
    } else if s.bd == 2 {
        2 * s.ch
    } else if s.bd == 4 {
        4 * s.ch
    } else if s.bd == 8 {
        8 * s.ch
    } else if s.bd == 16 {
        16 * s.ch
    } else {
        s.bd * s.ch
    }
}

/// The expansion (`steps_expand`'s first call): what `expand_palette` or
/// `expand` makes of the shape when it acts.
pub open spec fn sim_expand(flags: u32, img_ct: int, nt: int, s: SimShape) -> SimShape {
    if flags & flag::EXPAND == 0 {
        s
    } else if img_ct == 3 {
        if s.ct == 3 && s.bd <= 8 {
            if nt > 0 {
                SimShape { ct: 6, bd: 8, ch: 4 }
            } else {
                SimShape { ct: 2, bd: 8, ch: 3 }
            }
        } else {
            s
        }
    } else if nt != 0 && flags & flag::EXPAND_TRNS != 0 {
        if s.ct == 0 {
            SimShape {
                ct: 4,
                bd: if s.bd < 8 {
                    8
                } else {
                    s.bd
                },
                ch: 2,
            }
        } else if s.ct == 2 && (s.bd == 8 || s.bd == 16) {
            SimShape { ct: 6, bd: s.bd, ch: 4 }
        } else {
            s
        }
    } else if s.ct == 0 && s.bd < 8 {
        SimShape { ct: 0, bd: 8, ch: s.ch }
    } else {
        s
    }
}

/// `strip_channel` under `strip_alpha_step(flags, ct, late)`.
pub open spec fn sim_strip(flags: u32, late: bool, s: SimShape) -> SimShape {
    if flags & flag::STRIP_ALPHA != 0 && (flags & flag::COMPOSE != 0) == late && (s.ct == 4
        || s.ct == 6) {
        SimShape {
            ct: if s.ct == 4 {
                0
            } else {
                2
            },
            bd: s.bd,
            ch: s.ch - 1,
        }
    } else {
        s
    }
}

/// `do_rgb_to_gray` when its coefficients pass (`rtg_ok`).
pub open spec fn sim_rtg(flags: u32, rtg_ok: bool, s: SimShape) -> SimShape {
    if flags & flag::RGB_TO_GRAY != 0 && rtg_ok && (s.ct == 2 || s.ct == 6) {
        SimShape {
            ct: if s.ct == 2 {
                0
            } else {
                4
            },
            bd: s.bd,
            ch: s.ch - 2,
        }
    } else {
        s
    }
}

/// `gray_to_rgb` under `gray_to_rgb_step(flags, bg_gray, late)`.
pub open spec fn sim_g2rgb(flags: u32, bg_gray: bool, late: bool, s: SimShape) -> SimShape {
    if flags & flag::GRAY_TO_RGB != 0 && bg_gray == late && (s.bd == 8 || s.bd == 16) && ((
    s.ct == 0 && s.ch == 1) || (s.ct == 4 && s.ch == 2)) {
        SimShape {
            ct: if s.ct == 4 {
                6
            } else {
                2
            },
            bd: s.bd,
            ch: s.ch + 2,
        }
    } else {
        s
    }
}

/// `scale_16_to_8` and `chop`, then `do_quantize` with a cube (`have_cube`),
/// then `expand_16`.
pub open spec fn sim_depth(flags: u32, have_cube: bool, s: SimShape) -> SimShape {
    let s1 = if flags & flag::SCALE_16 != 0 && s.bd == 16 {
        SimShape { bd: 8, ..s }
    } else {
        s
    };
    let s2 = if flags & flag::STRIP_16 != 0 && s1.bd == 16 {
        SimShape { bd: 8, ..s1 }
    } else {
        s1
    };
    let s3 = if flags & flag::QUANTIZE != 0 && have_cube && s2.bd == 8 && (s2.ct == 2 || s2.ct
        == 6) {
        SimShape { ct: 3, bd: 8, ch: 1 }
    } else {
        s2
    };
    if flags & flag::EXPAND_16 != 0 && s3.bd == 8 && s3.ct != 3 {
        SimShape { bd: 16, ..s3 }
    } else {
        s3
    }
}

/// `unpack` (`PACK`).
pub open spec fn sim_pack(flags: u32, s: SimShape) -> SimShape {
    if flags & flag::PACK != 0 && s.bd < 8 {
        SimShape { bd: 8, ..s }
    } else {
        s
    }
}

/// `read_filler`.
pub open spec fn sim_filler(flags: u32, s: SimShape) -> SimShape {
    if flags & flag::FILLER != 0 && (s.ct == 0 || s.ct == 2) && (s.bd == 8 || s.bd == 16) {
        SimShape {
            ch: if s.ct == 2 {
                4
            } else {
                2
            },
            ..s
        }
    } else {
        s
    }
}

/// A shape `png_read_info` accepts for an image, with its channels, and a
/// tRNS count only where tRNS is allowed.
pub open spec fn sim_valid_image(s: SimShape, nt: int) -> bool {
    &&& nt >= 0
    &&& (s.ct == 0 && (s.bd == 1 || s.bd == 2 || s.bd == 4 || s.bd == 8 || s.bd == 16) && s.ch
        == 1) || (s.ct == 2 && (s.bd == 8 || s.bd == 16) && s.ch == 3) || (s.ct == 3 && (s.bd
        == 1 || s.bd == 2 || s.bd == 4 || s.bd == 8) && s.ch == 1) || (s.ct == 4 && (s.bd == 8
        || s.bd == 16) && s.ch == 2 && nt == 0) || (s.ct == 6 && (s.bd == 8 || s.bd == 16)
        && s.ch == 4 && nt == 0)
}

/// #757: every shape the chain gives a row, step after step, has a pixel
/// depth of at most `max_pixel_depth` (`png_read_start_row`'s sizing,
/// `rtran::spec_max_pixel_depth`, with no user transform), for every valid
/// image, tRNS count and flag set `png_read_start_row` hands on, whichever
/// way the background, the quantize cube and the gray coefficients fall.
pub proof fn lemma_chain_within_max_depth(
    flags: u32,
    img: SimShape,
    nt: u16,
    bg_gray: bool,
    have_cube: bool,
    rtg_ok: bool,
)
    requires
        sim_valid_image(img, nt as int),
        crate::rtran::spec_flags_ok(flags),
    ensures
        ({
            let m = crate::rtran::spec_max_pixel_depth(
                flags,
                img.ct as u8,
                img.bd as u8,
                sim_pd(img) as u8,
                nt,
                0,
            );
            let d = if sim_pd(img) > m {
                sim_pd(img)
            } else {
                m
            };
            let s1 = sim_expand(flags, img.ct, nt as int, img);
            let s2 = sim_strip(flags, false, s1);
            let s3 = sim_rtg(flags, rtg_ok, s2);
            let s4 = sim_g2rgb(flags, bg_gray, false, s3);
            let s5 = sim_strip(flags, true, s4);
            let s6 = sim_depth(flags, have_cube, s5);
            let s7 = sim_g2rgb(flags, bg_gray, true, s6);
            let s8 = sim_pack(flags, s7);
            let s9 = sim_filler(flags, s8);
            &&& sim_pd(s1) <= d
            &&& sim_pd(s2) <= d
            &&& sim_pd(s3) <= d
            &&& sim_pd(s4) <= d
            &&& sim_pd(s5) <= d
            &&& sim_pd(s6) <= d
            &&& sim_pd(s7) <= d
            &&& sim_pd(s8) <= d
            &&& sim_pd(s9) <= d
        }),
{
}


/// A shape the chain can give a row (#757): gray of one channel (two after
/// the filler), RGB of three (four after the filler), palette, gray-alpha
/// and RGBA, each at the depths its colour type allows.
pub open spec fn sim_ok(s: SimShape) -> bool {
    ||| s.ct == 0 && (s.ch == 1 || s.ch == 2) && (s.bd == 1 || s.bd == 2 || s.bd == 4 || s.bd
        == 8 || s.bd == 16)
    ||| s.ct == 2 && (s.ch == 3 || s.ch == 4) && (s.bd == 8 || s.bd == 16)
    ||| s.ct == 3 && s.ch == 1 && (s.bd == 1 || s.bd == 2 || s.bd == 4 || s.bd == 8)
    ||| s.ct == 4 && s.ch == 2 && (s.bd == 8 || s.bd == 16)
    ||| s.ct == 6 && s.ch == 4 && (s.bd == 8 || s.bd == 16)
}

/// Every shape of the simulated chain is one `sim_ok` admits (#757).
pub proof fn lemma_chain_ok(
    flags: u32,
    img: SimShape,
    nt: int,
    bg_gray: bool,
    have_cube: bool,
    rtg_ok: bool,
)
    requires
        sim_valid_image(img, nt),
    ensures
        ({
            let s1 = sim_expand(flags, img.ct, nt, img);
            let s2 = sim_strip(flags, false, s1);
            let s3 = sim_rtg(flags, rtg_ok, s2);
            let s4 = sim_g2rgb(flags, bg_gray, false, s3);
            let s5 = sim_strip(flags, true, s4);
            let s6 = sim_depth(flags, have_cube, s5);
            let s7 = sim_g2rgb(flags, bg_gray, true, s6);
            let s8 = sim_pack(flags, s7);
            let s9 = sim_filler(flags, s8);
            &&& sim_ok(img)
            &&& sim_ok(s1)
            &&& sim_ok(s2)
            &&& sim_ok(s3)
            &&& sim_ok(s4)
            &&& sim_ok(s5)
            &&& sim_ok(s6)
            &&& sim_ok(s7)
            &&& sim_ok(s8)
            &&& sim_ok(s9)
        }),
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const BLANK: [Color; 256] = [Color {
        red: 0,
        green: 0,
        blue: 0,
    }; 256];

    fn steps(flags: u32) -> RowSteps<'static> {
        RowSteps {
            flags,
            index_check: true,
            image_color_type: 2,
            num_trans: 0,
            palette: &BLANK,
            alpha: &[0xff; 256],
            trans_color: Color16::default(),
            tables: Tables::none(),
            rgb_red: 6968,
            rgb_green: 23434,
            background_is_gray: false,
            background: Color16::default(),
            background_1: Color16::default(),
            optimize_alpha: false,
            palette_lookup: None,
            quantize_index: None,
            shift: Color8::default(),
            filler: 0,
            filler_after: false,
            num_palette: 0,
        }
    }

    fn rgb8(width: u32) -> RowInfo {
        RowInfo {
            width,
            rowbytes: 3 * width as usize,
            color_type: 2,
            bit_depth: 8,
            channels: 3,
            pixel_depth: 24,
        }
    }

    /// A nongray pixel under the error action stops the chain right after
    /// RGB to gray: the later filler does not run. Without the nongray
    /// pixel it does.
    #[test]
    fn a_nongray_pixel_stops_the_chain_under_the_error_action() {
        let s = steps(flag::RGB_TO_GRAY_ERR | flag::FILLER);
        let mut info = rgb8(2);
        let mut row = [10u8, 20, 30, 40, 40, 40];
        let mut max = 0;
        let done = read_row_steps(&mut info, &mut row, &s, &mut max);
        assert_eq!(
            done,
            StepsDone {
                nongray: true,
                stopped: true,
                unexpected_encode: false,
            }
        );
        assert_eq!((info.color_type, info.channels), (0, 1));
        assert_eq!(row[1], 40);
        let mut info = rgb8(2);
        let mut row = [40u8, 40, 40, 40, 40, 40];
        let done = read_row_steps(&mut info, &mut row, &s, &mut max);
        assert!(!done.nongray && !done.stopped);
        assert_eq!((info.color_type, info.channels), (0, 2));
    }

    /// Under the warn action the chain goes on, and BGR swaps an RGB row
    /// left in colour.
    #[test]
    fn a_nongray_pixel_under_the_warn_action_runs_the_rest() {
        let s = steps(flag::RGB_TO_GRAY_WARN | flag::BGR | flag::GRAY_TO_RGB);
        let mut info = rgb8(1);
        let mut row = [10u8, 20, 30];
        let mut max = 0;
        let done = read_row_steps(&mut info, &mut row, &s, &mut max);
        assert!(done.nongray && !done.stopped && !done.unexpected_encode);
        // Gray, then back to RGB (early, the background is not gray), then
        // BGR, which leaves a gray triple as it is.
        assert_eq!(info.color_type, 2);
        assert_eq!(row[0], row[2]);
    }

    /// The alpha encoding asked for with no gamma tables cannot encode the
    /// row: the chain reports it, and leaves the row alone.
    #[test]
    fn an_encode_without_tables_is_reported() {
        let mut s = steps(flag::ENCODE_ALPHA);
        s.image_color_type = 6;
        let rgba8 = RowInfo {
            width: 1,
            rowbytes: 4,
            color_type: 6,
            bit_depth: 8,
            channels: 4,
            pixel_depth: 32,
        };
        let mut info = rgba8;
        let mut row = [1u8, 2, 3, 4];
        let mut max = 0;
        let done = read_row_steps(&mut info, &mut row, &s, &mut max);
        assert_eq!(
            done,
            StepsDone {
                nongray: false,
                stopped: false,
                unexpected_encode: true,
            }
        );
        assert_eq!(info, rgba8);
        assert_eq!(row, [1, 2, 3, 4]);
        // Without the flag nothing is reported.
        let done = read_row_steps(&mut info, &mut row, &steps(0), &mut max);
        assert!(!done.unexpected_encode);
    }

    /// No flags: the row and its RowInfo are kept, and the index check
    /// leaves a non-palette row's maximum alone.
    /// #757: every step of the chain runs on a row buffer of exactly the
    /// row size of `max_pixel_depth` (the width at the deeper of the image's
    /// depth and `max_pixel_depth`, as `read::start` sizes it) as it runs on
    /// a larger one, so no step's length check skips it: same description,
    /// same bytes, for random flag sets over every image shape.
    #[test]
    #[allow(clippy::disallowed_types, clippy::disallowed_macros)] // the test keeps the rows it compares and the cases that differ
    fn the_max_pixel_depth_buffer_holds_every_step() {
        let shapes: [(u8, u8); 15] = [
            (0, 1),
            (0, 2),
            (0, 4),
            (0, 8),
            (0, 16),
            (2, 8),
            (2, 16),
            (3, 1),
            (3, 2),
            (3, 4),
            (3, 8),
            (4, 8),
            (4, 16),
            (6, 8),
            (6, 16),
        ];
        let used = [
            flag::BGR,
            flag::PACK,
            flag::SHIFT,
            flag::SWAP_BYTES,
            flag::INVERT_MONO,
            flag::COMPOSE,
            flag::BACKGROUND_EXPAND,
            flag::EXPAND_16,
            flag::STRIP_16,
            flag::EXPAND,
            flag::GAMMA,
            flag::GRAY_TO_RGB,
            flag::FILLER,
            flag::PACKSWAP,
            flag::SWAP_ALPHA,
            flag::STRIP_ALPHA,
            flag::INVERT_ALPHA,
            flag::RGB_TO_GRAY_ERR,
            flag::RGB_TO_GRAY_WARN,
            flag::ENCODE_ALPHA,
            flag::ADD_ALPHA,
            flag::EXPAND_TRNS,
            flag::SCALE_16,
        ];
        let mut seed = 0x243f_6a88_u32;
        let mut next = move || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed
        };
        let mut skipped = Vec::new();
        for _ in 0..200_000 {
            let (ct, bd) = shapes[(next() % 15) as usize];
            let mut flags = 0u32;
            for f in used {
                if next() % 4 == 0 {
                    flags |= f;
                }
            }
            if flags & flag::EXPAND_16 != 0 {
                flags |= flag::EXPAND;
            }
            let num_trans: u16 = [0, 1, 3][(next() % 3) as usize];
            let num_trans = if ct == 4 || ct == 6 { 0 } else { num_trans };
            let width = 1 + next() % 17;
            let channels: u8 = match ct {
                0 | 3 => 1,
                2 => 3,
                4 => 2,
                _ => 4,
            };
            let pd = channels * bd;
            let max = crate::rtran::max_pixel_depth(flags, ct, bd, pd, num_trans, 0);
            let depth = u32::from(pd).max(max);
            let exact = interlace::rowbytes(depth, width);
            let info0 = RowInfo {
                width,
                rowbytes: interlace::rowbytes(u32::from(pd), width),
                color_type: ct,
                bit_depth: bd,
                channels,
                pixel_depth: pd,
            };
            let mut s = steps(flags);
            s.image_color_type = ct;
            s.num_trans = usize::from(num_trans);
            s.num_palette = 256;
            s.filler = 0x5a;
            s.shift = Color8 {
                red: 3,
                green: 3,
                blue: 3,
                gray: 3,
                alpha: 3,
            };
            let data: Vec<u8> = (0..exact * 4 + 64)
                .map(|_| next().to_le_bytes()[0])
                .collect();
            let mut big = data.clone();
            let mut small = data[..exact].to_vec();
            let (mut a, mut b) = (info0, info0);
            let (mut ma, mut mb) = (-1i32, -1i32);
            let ra = read_row_steps(&mut a, &mut small, &s, &mut ma);
            let rb = read_row_steps(&mut b, &mut big, &s, &mut mb);
            let same = a == b && ra == rb && ma == mb && {
                let n = a.rowbytes.min(exact);
                small[..n] == big[..n]
            };
            if !same {
                skipped.push((ct, bd, flags, num_trans, width, max, a, b));
            }
        }
        assert!(
            skipped.is_empty(),
            "{} cases, first {:?}",
            skipped.len(),
            skipped.first()
        );
    }

    #[test]
    fn no_flags_change_nothing() {
        let s = steps(0);
        let mut info = rgb8(2);
        let mut row = [1u8, 2, 3, 4, 5, 6];
        let mut max = 7;
        let done = read_row_steps(&mut info, &mut row, &s, &mut max);
        assert_eq!(
            done,
            StepsDone {
                nongray: false,
                stopped: false,
                unexpected_encode: false,
            }
        );
        assert_eq!(info, rgb8(2));
        assert_eq!(row, [1, 2, 3, 4, 5, 6]);
        assert_eq!(max, 7);
    }

    /// The palette index check raises the maximum of a palette row with a
    /// short palette, and a row whose RowInfo claims more bytes than the
    /// buffer holds is checked over the buffer.
    #[test]
    fn the_index_check_reads_a_palette_row() {
        let mut s = steps(0);
        s.image_color_type = 3;
        s.num_palette = 2;
        let mut info = RowInfo {
            width: 8,
            rowbytes: 2,
            color_type: 3,
            bit_depth: 2,
            channels: 1,
            pixel_depth: 2,
        };
        let mut row = [0b0000_0011u8, 0];
        let mut max = 0;
        read_row_steps(&mut info, &mut row, &s, &mut max);
        assert_eq!(max, 3);
        let mut long = info;
        long.rowbytes = 9;
        let mut max = 0;
        read_row_steps(&mut long, &mut row, &s, &mut max);
        assert_eq!(max, 3);
        s.index_check = false;
        let mut max = 0;
        read_row_steps(&mut info, &mut row, &s, &mut max);
        assert_eq!(max, 0);
    }

    /// The description after the read user transform: the callback's
    /// width and colour type, the user depth and channels when named, the
    /// pixel depth their product as a byte, and `PNG_ROWBYTES` of it.
    #[test]
    fn user_row_info_is_upstreams_description() {
        let left = RowInfo {
            width: 5,
            rowbytes: 999,
            color_type: 2,
            bit_depth: 8,
            channels: 4,
            pixel_depth: 7,
        };
        // The user depth and channels, then the bit depth, channels, pixel
        // depth and rowbytes of the result.
        let cases: [(u8, u8, u8, u8, u8, usize); 7] = [
            (0, 0, 8, 4, 32, 20),
            (16, 4, 16, 4, 64, 40),
            (0, 2, 8, 2, 16, 10),
            (2, 0, 2, 4, 8, 5),
            (1, 1, 1, 1, 1, 1),
            (3, 1, 3, 1, 3, 2),
            // 128 * 2 = 256 is 0 as a `png_byte`.
            (128, 2, 128, 2, 0, 0),
        ];
        for (depth, chans, bit_depth, channels, pixel_depth, rowbytes) in cases {
            let r = user_row_info(left, (depth, chans));
            assert_eq!(
                r,
                RowInfo {
                    width: 5,
                    rowbytes,
                    color_type: 2,
                    bit_depth,
                    channels,
                    pixel_depth,
                },
                "{depth} {chans}"
            );
        }
        // The widest row: `PNG_ROWBYTES` through `interlace::rowbytes`,
        // with no overflow.
        let wide = RowInfo {
            width: u32::MAX,
            ..left
        };
        assert_eq!(
            user_row_info(wide, (16, 4)).rowbytes,
            interlace::rowbytes(64, u32::MAX)
        );
    }
}
