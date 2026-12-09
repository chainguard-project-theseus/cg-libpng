//! Planning the read transforms: which of them are on, the widest pixel
//! they will make, and what they do to the image's description.
//!
//! Upstream: the `PNG_*` transformation bits in pngpriv.h, the size
//! calculation in `png_read_start_row` (pngrutil.c) and
//! `png_read_transform_info` (pngrtran.c).
//!
//! `max_pixel_depth` and `transform_info` are verified
//! (verus/theorems/RT5.md): for a valid IHDR the description
//! `transform_info` gives is self-consistent (its channels match its colour
//! type, its pixel depth is channels times bit depth and at most 64, its
//! rowbytes is `PNG_ROWBYTES` of those), and its pixel depth is at most the
//! `max_pixel_depth` the row buffers are sized from, itself at most 64.

use std::ffi::CStr;

use vstd::prelude::*;

/// The message `png_read_transform_info` fails with for a palette image
/// expanded without a palette.
pub const PALETTE_MISSING: &CStr = c"Palette is NULL in indexed image";

verus! {

/// The `png_struct::transformations` bits.
pub mod flag {
    pub const BGR: u32 = 0x0001;
    pub const INTERLACE: u32 = 0x0002;
    pub const PACK: u32 = 0x0004;
    pub const SHIFT: u32 = 0x0008;
    pub const SWAP_BYTES: u32 = 0x0010;
    pub const INVERT_MONO: u32 = 0x0020;
    pub const QUANTIZE: u32 = 0x0040;
    pub const COMPOSE: u32 = 0x0080;
    pub const BACKGROUND_EXPAND: u32 = 0x0100;
    pub const EXPAND_16: u32 = 0x0200;
    pub const STRIP_16: u32 = 0x0400;
    pub const EXPAND: u32 = 0x1000;
    pub const GAMMA: u32 = 0x2000;
    pub const GRAY_TO_RGB: u32 = 0x4000;
    pub const FILLER: u32 = 0x8000;
    pub const PACKSWAP: u32 = 0x1_0000;
    pub const SWAP_ALPHA: u32 = 0x2_0000;
    pub const STRIP_ALPHA: u32 = 0x4_0000;
    pub const INVERT_ALPHA: u32 = 0x8_0000;
    pub const USER_TRANSFORM: u32 = 0x10_0000;
    pub const RGB_TO_GRAY_ERR: u32 = 0x20_0000;
    pub const RGB_TO_GRAY_WARN: u32 = 0x40_0000;
    /// Both bits: `png_set_rgb_to_gray` with no error action sets them both.
    pub const RGB_TO_GRAY: u32 = 0x60_0000;
    pub const ENCODE_ALPHA: u32 = 0x80_0000;
    pub const ADD_ALPHA: u32 = 0x100_0000;
    pub const EXPAND_TRNS: u32 = 0x200_0000;
    pub const SCALE_16: u32 = 0x400_0000;
}

/// `PNG_COLOR_TYPE_GRAY`, named for the specifications below.
pub const GRAY: u8 = 0;
/// `PNG_COLOR_TYPE_RGB`.
pub const RGB: u8 = 2;
/// `PNG_COLOR_TYPE_PALETTE`.
pub const PALETTE: u8 = 3;
/// `PNG_COLOR_TYPE_GRAY_ALPHA`.
pub const GRAY_ALPHA: u8 = 4;
/// `PNG_COLOR_TYPE_RGB_ALPHA`.
pub const RGB_ALPHA: u8 = 6;
/// `PNG_COLOR_MASK_COLOR`.
pub const MASK_COLOR: u8 = 2;
/// `PNG_COLOR_MASK_ALPHA`.
pub const MASK_ALPHA: u8 = 4;

/// A colour type and bit depth a valid IHDR may carry.
pub open spec fn spec_valid_image(color_type: u8, bit_depth: u8) -> bool {
    ||| color_type == GRAY && (bit_depth == 1 || bit_depth == 2 || bit_depth == 4
        || bit_depth == 8 || bit_depth == 16)
    ||| color_type == PALETTE && (bit_depth == 1 || bit_depth == 2 || bit_depth == 4
        || bit_depth == 8)
    ||| (color_type == RGB || color_type == GRAY_ALPHA || color_type == RGB_ALPHA) && (
    bit_depth == 8 || bit_depth == 16)
}

/// The samples per pixel of a colour type, as `png_info::channels`.
pub open spec fn spec_channels(color_type: u8) -> int {
    if color_type == RGB {
        3
    } else if color_type == GRAY_ALPHA {
        2
    } else if color_type == RGB_ALPHA {
        4
    } else {
        1
    }
}

/// The flag combinations `png_read_start_row` hands on: the 16-bit
/// expansion only with the expansion (it clears `EXPAND_16` otherwise).
pub open spec fn spec_flags_ok(flags: u32) -> bool {
    flags & flag::EXPAND_16 != 0 ==> flags & flag::EXPAND != 0
}

/// `max_pixel_depth`, step by step as upstream sizes it.
pub open spec fn spec_max_pixel_depth(
    flags: u32,
    color_type: u8,
    bit_depth: u8,
    pixel_depth: u8,
    num_trans: u16,
    user_pixel_depth: u32,
) -> int {
    let m0: int = if flags & flag::PACK != 0 && bit_depth < 8 {
        8
    } else {
        pixel_depth as int
    };
    let m1: int = if flags & flag::EXPAND != 0 {
        if color_type == PALETTE {
            if num_trans != 0 {
                32
            } else {
                24
            }
        } else if color_type == GRAY {
            let g = if m0 < 8 {
                8
            } else {
                m0
            };
            if num_trans != 0 {
                g * 2
            } else {
                g
            }
        } else if color_type == RGB && num_trans != 0 {
            m0 * 4 / 3
        } else {
            m0
        }
    } else {
        m0
    };
    let m2: int = if flags & flag::EXPAND_16 != 0 && flags & flag::EXPAND != 0 && bit_depth < 16 {
        m1 * 2
    } else {
        m1
    };
    let m2: int = if flags & flag::FILLER != 0 {
        if color_type == GRAY {
            if m2 <= 8 {
                16
            } else {
                32
            }
        } else if color_type == RGB || color_type == PALETTE {
            if m2 <= 32 {
                32
            } else {
                64
            }
        } else {
            m2
        }
    } else {
        m2
    };
    let m3: int = if flags & flag::GRAY_TO_RGB != 0 {
        let with_alpha = (num_trans != 0 && flags & flag::EXPAND != 0) || flags & flag::FILLER
            != 0 || color_type == GRAY_ALPHA;
        if with_alpha {
            if m2 <= 16 {
                32
            } else {
                64
            }
        } else if m2 <= 8 {
            if color_type == RGB_ALPHA {
                32
            } else {
                24
            }
        } else if color_type == RGB_ALPHA {
            64
        } else {
            48
        }
    } else {
        m2
    };
    if flags & flag::USER_TRANSFORM != 0 && user_pixel_depth > m3 {
        user_pixel_depth as int
    } else {
        m3
    }
}

/// The widest pixel, in bits, the transforms in `flags` will make of an
/// image of `pixel_depth` bits per pixel. `num_trans` is the decoder's
/// count of transparent entries. The result sizes the row buffers.
pub fn max_pixel_depth(
    flags: u32,
    color_type: u8,
    bit_depth: u8,
    pixel_depth: u8,
    num_trans: u16,
    user_pixel_depth: u32,
) -> (r: u32)
    ensures
        r == spec_max_pixel_depth(
            flags,
            color_type,
            bit_depth,
            pixel_depth,
            num_trans,
            user_pixel_depth,
        ),
        spec_valid_image(color_type, bit_depth) && pixel_depth == spec_channels(color_type)
            * bit_depth && spec_flags_ok(flags) && user_pixel_depth <= 64 ==> pixel_depth <= r
            <= 64,
{
    let mut max = pixel_depth as u32;
    if flags & flag::PACK != 0 && bit_depth < 8 {
        max = 8;
    }
    if flags & flag::EXPAND != 0 {
        if color_type == PALETTE {
            max = if num_trans != 0 {
                32
            } else {
                24
            };
        } else if color_type == GRAY {
            if max < 8 {
                max = 8;
            }
            if num_trans != 0 {
                max *= 2;
            }
        } else if color_type == RGB && num_trans != 0 {
            max *= 4;
            max /= 3;
        }
    }
    if flags & flag::EXPAND_16 != 0 && flags & flag::EXPAND != 0 && bit_depth < 16 {
        max *= 2;
    }
    // The filler is a write transform here (png_set_filler is not
    // exported), but a read struct that carries the flag still gets
    // upstream's room for the added channel.
    if flags & flag::FILLER != 0 {
        if color_type == GRAY {
            max = if max <= 8 {
                16
            } else {
                32
            };
        } else if color_type == RGB || color_type == PALETTE {
            max = if max <= 32 {
                32
            } else {
                64
            };
        }
    }
    if flags & flag::GRAY_TO_RGB != 0 {
        let with_alpha = (num_trans != 0 && flags & flag::EXPAND != 0) || flags & flag::FILLER
            != 0 || color_type == GRAY_ALPHA;
        max = if with_alpha {
            if max <= 16 {
                32
            } else {
                64
            }
        } else if max <= 8 {
            if color_type == RGB_ALPHA {
                32
            } else {
                24
            }
        } else if color_type == RGB_ALPHA {
            64
        } else {
            48
        };
    }
    if flags & flag::USER_TRANSFORM != 0 && user_pixel_depth > max {
        max = user_pixel_depth;
    }
    max
}

/// What `png_info` says about the image's pixels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub width: u32,
    pub color_type: u8,
    pub bit_depth: u8,
    pub channels: u8,
    pub pixel_depth: u8,
    pub rowbytes: usize,
    /// The info's count of transparent entries.
    pub num_trans: u16,
}

/// `transform_info` refuses to expand a palette image without a palette.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PaletteMissing;

/// `PNG_ROWBYTES` of `depth` bits by `width` pixels, saturating at
/// `usize::MAX` as `interlace::rowbytes` does.
pub open spec fn spec_sat_rowbytes(depth: int, width: int) -> int {
    let r = crate::interlace::spec_rowbytes(depth, width);
    if r > usize::MAX {
        usize::MAX as int
    } else {
        r
    }
}

/// The colour type, bit depth and count of transparent entries after the
/// expansion.
pub open spec fn spec_expanded(flags: u32, num_trans: u16, s: Shape) -> (u8, u8, u16) {
    if flags & flag::EXPAND != 0 {
        if s.color_type == PALETTE {
            (
                if num_trans > 0 {
                    RGB_ALPHA
                } else {
                    RGB
                },
                8u8,
                0u16,
            )
        } else {
            (
                if num_trans != 0 && flags & flag::EXPAND_TRNS != 0 {
                    s.color_type | MASK_ALPHA
                } else {
                    s.color_type
                },
                if s.bit_depth < 8 {
                    8u8
                } else {
                    s.bit_depth
                },
                0u16,
            )
        }
    } else {
        (s.color_type, s.bit_depth, s.num_trans)
    }
}

/// The colour type after the gray-to-RGB, RGB-to-gray and quantize steps,
/// from the colour type `ct` and bit depth `bd` before them.
pub open spec fn spec_recoloured(flags: u32, have_cube: bool, ct: u8, bd: u8) -> u8 {
    let a = if flags & flag::GRAY_TO_RGB != 0 {
        ct | MASK_COLOR
    } else {
        ct
    };
    let b = if flags & flag::RGB_TO_GRAY != 0 {
        a & !MASK_COLOR
    } else {
        a
    };
    if flags & flag::QUANTIZE != 0 && (b == RGB || b == RGB_ALPHA) && have_cube && bd == 8 {
        PALETTE
    } else {
        b
    }
}

/// Whether the filler step adds a channel to a description of colour type
/// `ct` (after the alpha is stripped).
pub open spec fn spec_filled(flags: u32, ct: u8) -> bool {
    flags & flag::FILLER != 0 && (ct == RGB || ct == GRAY)
}

/// The colour type, bit depth and channels after the filler and user
/// transform steps, from those before them.
pub open spec fn spec_finished(flags: u32, user: (u8, u8), ct: u8, bd: u8, ch: u8) -> (u8, u8, u8) {
    let filled = spec_filled(flags, ct);
    let ch2 = if filled {
        (ch + 1) as u8
    } else {
        ch
    };
    let ct2 = if filled && flags & flag::ADD_ALPHA != 0 {
        ct | MASK_ALPHA
    } else {
        ct
    };
    let user_on = flags & flag::USER_TRANSFORM != 0;
    (
        ct2,
        if user_on && user.0 != 0 {
            user.0
        } else {
            bd
        },
        if user_on && user.1 != 0 {
            user.1
        } else {
            ch2
        },
    )
}

/// `spec_recoloured`.
fn recoloured(flags: u32, have_cube: bool, ct: u8, bd: u8) -> (r: u8)
    ensures
        r == spec_recoloured(flags, have_cube, ct, bd),
{
    let mut ct = ct;
    if flags & flag::GRAY_TO_RGB != 0 {
        ct |= MASK_COLOR;
    }
    if flags & flag::RGB_TO_GRAY != 0 {
        ct &= !MASK_COLOR;
    }
    if flags & flag::QUANTIZE != 0 && (ct == RGB || ct == RGB_ALPHA) && have_cube && bd == 8 {
        ct = PALETTE;
    }
    ct
}

/// `spec_finished`: the filler step (a filler channel, which is an alpha
/// channel for `png_set_add_alpha`), then the user transform's depth and
/// channels.
fn finished(flags: u32, user: (u8, u8), ct: u8, bd: u8, ch: u8) -> (r: (u8, u8, u8))
    requires
        ch < 255,
    ensures
        r == spec_finished(flags, user, ct, bd, ch),
{
    let (mut ct, mut bd, mut ch) = (ct, bd, ch);
    if flags & flag::FILLER != 0 && (ct == RGB || ct == GRAY) {
        ch += 1;
        if flags & flag::ADD_ALPHA != 0 {
            ct |= MASK_ALPHA;
        }
    }
    if flags & flag::USER_TRANSFORM != 0 {
        if user.0 != 0 {
            bd = user.0;
        }
        if user.1 != 0 {
            ch = user.1;
        }
    }
    (ct, bd, ch)
}

/// What `transform_info` makes of `s` when it succeeds. `user` is the
/// user transform's bit depth and channels, 0 for unchanged, and
/// `have_cube` whether quantizing has a palette lookup.
pub open spec fn spec_transform_info(
    flags: u32,
    num_trans: u16,
    user: (u8, u8),
    have_cube: bool,
    s: Shape,
) -> Shape {
    let (ct1, bd1, nt1) = spec_expanded(flags, num_trans, s);
    let bd2 = if bd1 == 16 && flags & (flag::SCALE_16 | flag::STRIP_16) != 0 {
        8u8
    } else {
        bd1
    };
    let ct2 = spec_recoloured(flags, have_cube, ct1, bd2);
    let bd3 = if flags & flag::EXPAND_16 != 0 && bd2 == 8 && ct2 != PALETTE {
        16u8
    } else {
        bd2
    };
    let bd4 = if flags & flag::PACK != 0 && bd3 < 8 {
        8u8
    } else {
        bd3
    };
    let ch0: int = if ct2 == PALETTE {
        1
    } else if ct2 & MASK_COLOR != 0 {
        3
    } else {
        1
    };
    let (ct3, nt2) = if flags & flag::STRIP_ALPHA != 0 {
        (ct2 & !MASK_ALPHA, 0u16)
    } else {
        (ct2, nt1)
    };
    let ch1: int = if ct3 & MASK_ALPHA != 0 {
        ch0 + 1
    } else {
        ch0
    };
    let (ct4, bd5, ch5) = spec_finished(flags, user, ct3, bd4, ch1 as u8);
    let ch = ch5 as int;
    let depth: int = (ch * bd5) % 256;
    Shape {
        width: s.width,
        color_type: ct4,
        bit_depth: bd5,
        channels: ch as u8,
        pixel_depth: depth as u8,
        rowbytes: spec_sat_rowbytes(depth, s.width as int) as usize,
        num_trans: nt2,
    }
}

/// `png_read_transform_info`: what the transforms in `flags` make of the
/// description of the image. `num_trans` is the decoder's count of
/// transparent entries and `have_palette` whether it has a palette; `user`
/// is the user transform's bit depth and channels (`png_set_user_transform_info`,
/// 0 for unchanged) and `have_cube` whether quantizing has a palette lookup.
pub fn transform_info(
    flags: u32,
    num_trans: u16,
    have_palette: bool,
    user: (u8, u8),
    have_cube: bool,
    shape: &mut Shape,
) -> (r: Result<(), PaletteMissing>)
    ensures
        r.is_err() <==> (flags & flag::EXPAND != 0 && old(shape).color_type == PALETTE
            && !have_palette),
        r.is_ok() ==> *final(shape) == spec_transform_info(
            flags,
            num_trans,
            user,
            have_cube,
            *old(shape),
        ),
{
    if flags & flag::EXPAND != 0 {
        if shape.color_type == PALETTE {
            shape.color_type = if num_trans > 0 {
                RGB_ALPHA
            } else {
                RGB
            };
            shape.bit_depth = 8;
            shape.num_trans = 0;
            if !have_palette {
                return Err(PaletteMissing);
            }
        } else {
            if num_trans != 0 && flags & flag::EXPAND_TRNS != 0 {
                shape.color_type |= MASK_ALPHA;
            }
            if shape.bit_depth < 8 {
                shape.bit_depth = 8;
            }
            shape.num_trans = 0;
        }
    }
    if shape.bit_depth == 16 && flags & (flag::SCALE_16 | flag::STRIP_16) != 0 {
        shape.bit_depth = 8;
    }
    shape.color_type = recoloured(flags, have_cube, shape.color_type, shape.bit_depth);
    if flags & flag::EXPAND_16 != 0 && shape.bit_depth == 8 && shape.color_type != PALETTE {
        shape.bit_depth = 16;
    }
    if flags & flag::PACK != 0 && shape.bit_depth < 8 {
        shape.bit_depth = 8;
    }
    shape.channels = if shape.color_type == PALETTE {
        1
    } else if shape.color_type & MASK_COLOR != 0 {
        3
    } else {
        1
    };
    if flags & flag::STRIP_ALPHA != 0 {
        shape.color_type &= !MASK_ALPHA;
        shape.num_trans = 0;
    }
    if shape.color_type & MASK_ALPHA != 0 {
        shape.channels += 1;
    }
    let (ct, bd, ch) = finished(flags, user, shape.color_type, shape.bit_depth, shape.channels);
    shape.color_type = ct;
    shape.bit_depth = bd;
    shape.channels = ch;
    proof {
        assert(shape.channels as u32 * shape.bit_depth as u32 <= 255 * 255) by (nonlinear_arith)
            requires
                shape.channels <= 255,
                shape.bit_depth <= 255,
        ;
    }
    let depth = shape.channels as u32 * shape.bit_depth as u32;
    #[allow(clippy::cast_possible_truncation)]  // the remainder is below 256
    let depth8 = (depth % 256) as u8;
    shape.pixel_depth = depth8;
    shape.rowbytes = crate::interlace::rowbytes(depth8 as u32, shape.width);
    Ok(())
}

/// The bit operations on the valid colour types.
proof fn lemma_color_bits()
    ensures
        (0u8 | 4u8) == 4u8 && (0u8 | 2u8) == 2u8 && (0u8 & 2u8) == 0u8 && (0u8 & 4u8) == 0u8 && (0u8
            & !4u8) == 0u8,
        (2u8 | 4u8) == 6u8 && (2u8 | 2u8) == 2u8 && (2u8 & 2u8) == 2u8 && (2u8 & 4u8) == 0u8 && (2u8
            & !4u8) == 2u8,
        (3u8 | 2u8) == 3u8 && (3u8 & 2u8) == 2u8 && (3u8 & 4u8) == 0u8 && (3u8 & !4u8) == 3u8,
        (4u8 | 4u8) == 4u8 && (4u8 | 2u8) == 6u8 && (4u8 & 2u8) == 0u8 && (4u8 & 4u8) == 4u8 && (4u8
            & !4u8) == 0u8,
        (6u8 | 4u8) == 6u8 && (6u8 | 2u8) == 6u8 && (6u8 & 2u8) == 2u8 && (6u8 & 4u8) == 4u8 && (6u8
            & !4u8) == 2u8,
        (0u8 & !2u8) == 0u8 && (2u8 & !2u8) == 0u8 && (3u8 & !2u8) == 1u8 && (4u8 & !2u8) == 4u8 && (
        6u8 & !2u8) == 4u8,
{
    assert((0u8 | 4u8) == 4u8 && (0u8 | 2u8) == 2u8 && (0u8 & 2u8) == 0u8 && (0u8 & 4u8) == 0u8
        && (0u8 & !4u8) == 0u8) by (bit_vector);
    assert((2u8 | 4u8) == 6u8 && (2u8 | 2u8) == 2u8 && (2u8 & 2u8) == 2u8 && (2u8 & 4u8) == 0u8
        && (2u8 & !4u8) == 2u8) by (bit_vector);
    assert((3u8 | 2u8) == 3u8 && (3u8 & 2u8) == 2u8 && (3u8 & 4u8) == 0u8 && (3u8 & !4u8) == 3u8)
        by (bit_vector);
    assert((4u8 | 4u8) == 4u8 && (4u8 | 2u8) == 6u8 && (4u8 & 2u8) == 0u8 && (4u8 & 4u8) == 4u8
        && (4u8 & !4u8) == 0u8) by (bit_vector);
    assert((6u8 | 4u8) == 6u8 && (6u8 | 2u8) == 6u8 && (6u8 & 2u8) == 2u8 && (6u8 & 4u8) == 4u8
        && (6u8 & !4u8) == 2u8) by (bit_vector);
    assert((0u8 & !2u8) == 0u8 && (2u8 & !2u8) == 0u8 && (3u8 & !2u8) == 1u8 && (4u8 & !2u8) == 4u8
        && (6u8 & !2u8) == 4u8) by (bit_vector);
}

/// The flag combinations `png_set_rgb_to_gray` hands on: on a palette
/// image it sets the expansion too (it runs after the IHDR is read).
pub open spec fn spec_rtg_ok(flags: u32, color_type: u8) -> bool {
    flags & flag::RGB_TO_GRAY != 0 && color_type == PALETTE ==> flags & flag::EXPAND != 0
}

/// No user transform changes the description.
pub open spec fn spec_user_none(flags: u32, user: (u8, u8)) -> bool {
    flags & flag::USER_TRANSFORM == 0 || (user.0 == 0 && user.1 == 0)
}

/// The user transform's pixel depth `png_read_start_row` sizes for,
/// `user_transform_depth * user_transform_channels`, is the one the
/// description gives: none, or both named.
pub open spec fn spec_user_fits(flags: u32, user: (u8, u8), user_pixel_depth: u32) -> bool {
    ||| spec_user_none(flags, user)
    ||| user.0 != 0 && user.1 != 0 && user_pixel_depth as int == user.0 as int * user.1 as int
}

/// For a valid image and no user transform, the description
/// `transform_info` gives is self-consistent: a valid colour type, a bit
/// depth of 1, 2, 4, 8 or 16, channels matching the colour type (one more
/// for a filler that is not alpha), a pixel depth of channels times bit
/// depth (never truncated) of at most 64, and the rowbytes of that depth.
pub proof fn lemma_transform_info_consistent(
    flags: u32,
    num_trans: u16,
    user: (u8, u8),
    have_cube: bool,
    s: Shape,
)
    requires
        spec_valid_image(s.color_type, s.bit_depth),
        spec_rtg_ok(flags, s.color_type),
        spec_user_none(flags, user),
    ensures
        ({
            let t = spec_transform_info(flags, num_trans, user, have_cube, s);
            &&& t.color_type == GRAY || t.color_type == RGB || t.color_type == PALETTE
                || t.color_type == GRAY_ALPHA || t.color_type == RGB_ALPHA
            &&& t.bit_depth == 1 || t.bit_depth == 2 || t.bit_depth == 4 || t.bit_depth == 8
                || t.bit_depth == 16
            &&& (t.color_type == PALETTE ==> t.bit_depth <= 8)
            &&& (t.channels as int == spec_channels(t.color_type) || (flags & flag::FILLER != 0
                && flags & flag::ADD_ALPHA == 0 && (t.color_type == GRAY || t.color_type == RGB)
                && t.channels as int == spec_channels(t.color_type) + 1))
            &&& t.pixel_depth as int == t.channels as int * t.bit_depth as int
            &&& t.pixel_depth <= 64
            &&& t.rowbytes as int == spec_sat_rowbytes(t.pixel_depth as int, s.width as int)
            &&& t.width == s.width
        }),
{
    lemma_color_bits();
    let (ct1, bd1, nt1) = spec_expanded(flags, num_trans, s);
    assert(ct1 == GRAY || ct1 == RGB || ct1 == PALETTE || ct1 == GRAY_ALPHA || ct1 == RGB_ALPHA);
    assert(bd1 == 1 || bd1 == 2 || bd1 == 4 || bd1 == 8 || bd1 == 16);
    assert(ct1 == PALETTE ==> bd1 <= 8 && flags & flag::RGB_TO_GRAY == 0);
    let bd2 = if bd1 == 16 && flags & (flag::SCALE_16 | flag::STRIP_16) != 0 {
        8u8
    } else {
        bd1
    };
    let ct2 = spec_recoloured(flags, have_cube, ct1, bd2);
    assert(ct2 == GRAY || ct2 == RGB || ct2 == PALETTE || ct2 == GRAY_ALPHA || ct2 == RGB_ALPHA);
    assert(ct2 == PALETTE ==> bd2 <= 8);
    let bd3 = if flags & flag::EXPAND_16 != 0 && bd2 == 8 && ct2 != PALETTE {
        16u8
    } else {
        bd2
    };
    let bd4 = if flags & flag::PACK != 0 && bd3 < 8 {
        8u8
    } else {
        bd3
    };
    assert(bd4 == 1 || bd4 == 2 || bd4 == 4 || bd4 == 8 || bd4 == 16);
    assert(ct2 == PALETTE ==> bd4 <= 8);
    let ch0: int = if ct2 == PALETTE {
        1
    } else if ct2 & MASK_COLOR != 0 {
        3
    } else {
        1
    };
    let ct3 = if flags & flag::STRIP_ALPHA != 0 {
        ct2 & !MASK_ALPHA
    } else {
        ct2
    };
    assert(ct3 == GRAY || ct3 == RGB || ct3 == PALETTE || ct3 == GRAY_ALPHA || ct3 == RGB_ALPHA);
    let ch1: int = if ct3 & MASK_ALPHA != 0 {
        ch0 + 1
    } else {
        ch0
    };
    assert(ch1 == spec_channels(ct3));
    let t = spec_transform_info(flags, num_trans, user, have_cube, s);
    assert(t.bit_depth == bd4);
    assert(t.color_type == GRAY || t.color_type == RGB || t.color_type == PALETTE
        || t.color_type == GRAY_ALPHA || t.color_type == RGB_ALPHA);
    assert(t.color_type == PALETTE ==> t.bit_depth <= 8);
    assert(t.channels as int == spec_channels(t.color_type) || (flags & flag::FILLER != 0
        && flags & flag::ADD_ALPHA == 0 && (t.color_type == GRAY || t.color_type == RGB)
        && t.channels as int == spec_channels(t.color_type) + 1));
    assert(t.channels <= 4);
    assert(t.pixel_depth as int == t.channels as int * t.bit_depth as int) by (nonlinear_arith)
        requires
            t.pixel_depth as int == (t.channels as int * t.bit_depth as int) % 256,
            t.channels <= 4,
            t.bit_depth <= 16,
    ;
    assert(t.pixel_depth <= 64) by (nonlinear_arith)
        requires
            t.pixel_depth as int == t.channels as int * t.bit_depth as int,
            t.channels <= 4,
            t.bit_depth <= 16,
    ;
    assert(t.rowbytes as int == spec_sat_rowbytes(t.pixel_depth as int, s.width as int));
}

/// `lemma_max_pixel_depth_covers` for gray of 1, 2 or 4 bits, one case
/// per expansion, packing and gray-to-RGB.
proof fn lemma_low_gray_covers(
    flags: u32,
    num_trans: u16,
    have_cube: bool,
    s: Shape,
    user_pixel_depth: u32,
)
    requires
        s.color_type == GRAY,
        s.bit_depth == 1 || s.bit_depth == 2 || s.bit_depth == 4,
        s.pixel_depth == s.bit_depth,
        spec_flags_ok(flags),
    ensures
        spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s).pixel_depth as int
            <= spec_max_pixel_depth(
            flags,
            s.color_type,
            s.bit_depth,
            s.pixel_depth,
            num_trans,
            user_pixel_depth,
        ),
{
    lemma_color_bits();
    lemma_transform_info_consistent(flags, num_trans, (0u8, 0u8), have_cube, s);
    let t = spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s);
    let m = spec_max_pixel_depth(
        flags,
        s.color_type,
        s.bit_depth,
        s.pixel_depth,
        num_trans,
        user_pixel_depth,
    );
    if flags & flag::EXPAND != 0 {
        assert(t.bit_depth == 8 || t.bit_depth == 16);
        if flags & flag::GRAY_TO_RGB != 0 {
            assert(t.pixel_depth <= m);
        } else {
            assert(t.pixel_depth <= m);
        }
    } else if flags & flag::PACK != 0 {
        assert(t.bit_depth == 8);
        if flags & flag::GRAY_TO_RGB != 0 {
            assert(t.pixel_depth <= m);
        } else {
            assert(t.pixel_depth <= m);
        }
    } else {
        assert(t.bit_depth == s.bit_depth);
        assert(t.channels <= 4);
        if flags & flag::GRAY_TO_RGB != 0 {
            assert(t.pixel_depth <= m);
        } else {
            assert(t.pixel_depth <= m);
        }
    }
}

/// The row buffers are wide enough: for a valid image and the flags
/// `png_read_start_row` hands on, the pixel depth `transform_info`
/// describes is at most `max_pixel_depth`, which is at most 64.
pub proof fn lemma_max_pixel_depth_covers(
    flags: u32,
    num_trans: u16,
    user: (u8, u8),
    have_cube: bool,
    s: Shape,
    user_pixel_depth: u32,
)
    requires
        spec_valid_image(s.color_type, s.bit_depth),
        s.pixel_depth as int == spec_channels(s.color_type) * s.bit_depth as int,
        spec_flags_ok(flags),
        spec_rtg_ok(flags, s.color_type),
        spec_user_fits(flags, user, user_pixel_depth),
        user_pixel_depth <= 64,
    ensures
        spec_transform_info(flags, num_trans, user, have_cube, s).pixel_depth as int
            <= spec_max_pixel_depth(
            flags,
            s.color_type,
            s.bit_depth,
            s.pixel_depth,
            num_trans,
            user_pixel_depth,
        ) <= 64,
{
    lemma_color_bits();
    lemma_transform_info_consistent(flags, num_trans, (0u8, 0u8), have_cube, s);
    let t = spec_transform_info(flags, num_trans, user, have_cube, s);
    let t0 = spec_transform_info(flags, num_trans, (0u8, 0u8), have_cube, s);
    if spec_user_none(flags, user) {
        assert(t == t0);
    }
    let m = spec_max_pixel_depth(
        flags,
        s.color_type,
        s.bit_depth,
        s.pixel_depth,
        num_trans,
        user_pixel_depth,
    );
    // One case per valid image, so each product has a constant factor.
    if s.color_type == GRAY {
        if s.bit_depth < 8 {
            lemma_low_gray_covers(flags, num_trans, have_cube, s, user_pixel_depth);
        } else if s.bit_depth == 8 {
            assert(t0.pixel_depth <= m);
        } else {
            assert(t0.pixel_depth <= m);
        }
    } else if s.color_type == PALETTE {
        if s.bit_depth == 1 {
            assert(t0.pixel_depth <= m);
        } else if s.bit_depth == 2 {
            assert(t0.pixel_depth <= m);
        } else if s.bit_depth == 4 {
            assert(t0.pixel_depth <= m);
        } else {
            assert(t0.pixel_depth <= m);
        }
    } else if s.bit_depth == 8 {
        assert(t0.pixel_depth <= m);
    } else {
        assert(t0.pixel_depth <= m);
    }
    if !spec_user_none(flags, user) {
        assert(t.pixel_depth as int == user_pixel_depth) by (nonlinear_arith)
            requires
                t.pixel_depth as int == (user.1 as int * user.0 as int) % 256,
                user_pixel_depth as int == user.0 as int * user.1 as int,
                user_pixel_depth <= 64,
        ;
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;
    use flag::*;

    fn shape(color_type: u8, bit_depth: u8) -> Shape {
        let channels = match color_type {
            2 => 3,
            4 => 2,
            6 => 4,
            _ => 1,
        };
        let pd = u32::from(channels) * u32::from(bit_depth);
        Shape {
            width: 5,
            color_type,
            bit_depth,
            channels,
            pixel_depth: u8::try_from(pd).unwrap(),
            rowbytes: crate::interlace::rowbytes(pd, 5),
            num_trans: 0,
        }
    }

    fn info(flags: u32, num_trans: u16, mut s: Shape) -> Shape {
        transform_info(flags, num_trans, true, (0, 0), false, &mut s).unwrap();
        s
    }

    #[test]
    fn no_transform_changes_nothing_but_recomputes_the_sizes() {
        let s = shape(2, 16);
        assert_eq!(info(0, 0, s), s);
    }

    #[test]
    fn expand_turns_a_palette_into_rgb_or_rgba() {
        let p = shape(3, 4);
        let rgb = info(EXPAND | EXPAND_TRNS, 0, p);
        assert_eq!((rgb.color_type, rgb.bit_depth, rgb.channels), (2, 8, 3));
        assert_eq!((rgb.pixel_depth, rgb.rowbytes), (24, 15));
        let rgba = info(EXPAND | EXPAND_TRNS, 2, Shape { num_trans: 2, ..p });
        assert_eq!(
            (rgba.color_type, rgba.channels, rgba.pixel_depth),
            (6, 4, 32)
        );
        assert_eq!(rgba.num_trans, 0);
        // The class of CVE-2013-6954 (`png_do_expand_palette` run without a palette): refused.
        assert_eq!(
            transform_info(EXPAND, 0, false, (0, 0), false, &mut shape(3, 8)),
            Err(PaletteMissing)
        );
    }

    #[test]
    fn expand_widens_gray_and_adds_alpha_for_transparency() {
        let g = info(EXPAND, 0, shape(0, 2));
        assert_eq!(
            (g.color_type, g.bit_depth, g.pixel_depth, g.rowbytes),
            (0, 8, 8, 5)
        );
        let ga = info(EXPAND | EXPAND_TRNS, 1, shape(0, 8));
        assert_eq!((ga.color_type, ga.channels, ga.pixel_depth), (4, 2, 16));
        // Without EXPAND_tRNS the transparency is dropped, not added.
        let g = info(EXPAND, 1, shape(0, 8));
        assert_eq!(g.color_type, 0);
        let rgba = info(EXPAND | EXPAND_TRNS, 1, shape(2, 16));
        assert_eq!((rgba.color_type, rgba.pixel_depth), (6, 64));
    }

    #[test]
    fn sixteen_bit_transforms() {
        for f in [SCALE_16, STRIP_16, SCALE_16 | STRIP_16] {
            let s = info(f, 0, shape(6, 16));
            assert_eq!(
                (s.bit_depth, s.pixel_depth, s.rowbytes),
                (8, 32, 20),
                "{f:#x}"
            );
        }
        assert_eq!(info(SCALE_16, 0, shape(2, 8)).bit_depth, 8);
        let e = info(EXPAND_16 | EXPAND | EXPAND_TRNS, 0, shape(2, 8));
        assert_eq!((e.bit_depth, e.pixel_depth), (16, 48));
        let e = info(EXPAND_16 | EXPAND | EXPAND_TRNS, 0, shape(3, 8));
        assert_eq!(
            (e.color_type, e.bit_depth),
            (2, 16),
            "a palette becomes RGB first"
        );
    }

    #[test]
    fn gray_to_rgb_pack_and_strip_alpha() {
        let c = info(GRAY_TO_RGB, 0, shape(4, 8));
        assert_eq!((c.color_type, c.channels, c.pixel_depth), (6, 4, 32));
        let p = info(PACK, 0, shape(0, 2));
        assert_eq!((p.bit_depth, p.pixel_depth, p.rowbytes), (8, 8, 5));
        let s = info(
            STRIP_ALPHA,
            0,
            Shape {
                num_trans: 3,
                ..shape(6, 8)
            },
        );
        assert_eq!((s.color_type, s.channels, s.num_trans), (2, 3, 0));
        let s = info(STRIP_ALPHA, 0, shape(4, 16));
        assert_eq!((s.color_type, s.pixel_depth), (0, 16));
    }

    #[test]
    fn the_flags_that_only_move_samples_leave_the_description_alone() {
        for f in [
            BGR,
            SWAP_BYTES,
            INVERT_MONO,
            SHIFT,
            PACKSWAP,
            SWAP_ALPHA,
            INVERT_ALPHA,
        ] {
            let s = shape(6, 16);
            assert_eq!(info(f, 0, s), s, "{f:#x}");
        }
    }

    #[test]
    fn the_widest_pixel() {
        assert_eq!(max_pixel_depth(0, 2, 8, 24, 0, 0), 24);
        assert_eq!(max_pixel_depth(PACK, 0, 2, 2, 0, 0), 8);
        assert_eq!(max_pixel_depth(EXPAND, 3, 4, 4, 0, 0), 24);
        assert_eq!(max_pixel_depth(EXPAND, 3, 4, 4, 2, 0), 32);
        assert_eq!(max_pixel_depth(EXPAND, 0, 2, 2, 0, 0), 8);
        assert_eq!(max_pixel_depth(EXPAND, 0, 8, 8, 1, 0), 16);
        assert_eq!(max_pixel_depth(EXPAND, 0, 16, 16, 1, 0), 32);
        assert_eq!(max_pixel_depth(EXPAND, 2, 8, 24, 1, 0), 32);
        assert_eq!(max_pixel_depth(EXPAND, 2, 16, 48, 1, 0), 64);
        assert_eq!(max_pixel_depth(EXPAND | EXPAND_16, 2, 8, 24, 0, 0), 48);
        assert_eq!(max_pixel_depth(EXPAND | EXPAND_16, 3, 8, 8, 0, 0), 24 * 2);
        assert_eq!(max_pixel_depth(EXPAND | EXPAND_16, 2, 16, 48, 0, 0), 48);
        assert_eq!(max_pixel_depth(GRAY_TO_RGB, 0, 8, 8, 0, 0), 24);
        assert_eq!(max_pixel_depth(GRAY_TO_RGB, 0, 16, 16, 0, 0), 48);
        assert_eq!(max_pixel_depth(GRAY_TO_RGB, 4, 8, 16, 0, 0), 32);
        assert_eq!(max_pixel_depth(GRAY_TO_RGB, 4, 16, 32, 0, 0), 64);
        assert_eq!(max_pixel_depth(GRAY_TO_RGB | EXPAND, 0, 8, 8, 1, 0), 32);
        assert_eq!(max_pixel_depth(USER_TRANSFORM, 2, 8, 24, 0, 64), 64);
        assert_eq!(max_pixel_depth(USER_TRANSFORM, 2, 8, 24, 0, 8), 24);
    }

    #[test]
    fn a_user_transform_sets_the_depth_and_channels_it_names() {
        let mut s = shape(2, 8);
        transform_info(USER_TRANSFORM, 0, true, (16, 4), false, &mut s).unwrap();
        assert_eq!((s.bit_depth, s.channels, s.pixel_depth), (16, 4, 64));
        assert_eq!(s.rowbytes, 5 * 8);
        // Zero leaves each as it was; without the flag nothing is read.
        let mut s = shape(2, 8);
        transform_info(USER_TRANSFORM, 0, true, (0, 4), false, &mut s).unwrap();
        assert_eq!((s.bit_depth, s.channels), (8, 4));
        let mut s = shape(2, 8);
        transform_info(0, 0, true, (16, 4), false, &mut s).unwrap();
        assert_eq!((s.bit_depth, s.channels), (8, 3));
    }

    #[test]
    fn rgb_to_gray_quantize_and_the_filler() {
        let g = info(RGB_TO_GRAY, 0, shape(6, 16));
        assert_eq!((g.color_type, g.channels, g.pixel_depth), (4, 2, 32));
        let mut q = shape(2, 8);
        transform_info(QUANTIZE, 0, true, (0, 0), true, &mut q).unwrap();
        assert_eq!((q.color_type, q.channels, q.pixel_depth), (3, 1, 8));
        // Without the lookup, or at 16 bits, quantizing leaves RGB.
        assert_eq!(info(QUANTIZE, 0, shape(2, 8)).color_type, 2);
        let mut q = shape(2, 16);
        transform_info(QUANTIZE, 0, true, (0, 0), true, &mut q).unwrap();
        assert_eq!(q.color_type, 2);
        let f = info(FILLER, 0, shape(2, 16));
        assert_eq!((f.color_type, f.channels, f.pixel_depth), (2, 4, 64));
        let a = info(FILLER | ADD_ALPHA, 0, shape(0, 8));
        assert_eq!((a.color_type, a.channels, a.pixel_depth), (4, 2, 16));
        // A filler on a row that already has alpha adds nothing.
        assert_eq!(info(FILLER, 0, shape(6, 8)).channels, 4);
    }

    /// RT5's buffer theorem, run over every valid image and every
    /// combination of the flags that change the description or the width.
    /// The subsets include `RGB_TO_GRAY`, so it covers the class of
    /// CVE-2011-2690 (a `png_set_rgb_to_gray` row wider than the buffer
    /// sized for it).
    #[test]
    fn the_described_pixel_fits_the_widest_pixel() {
        let images = [
            (0, [1, 2, 4, 8, 16].as_slice()),
            (3, [1, 2, 4, 8].as_slice()),
            (2, [8, 16].as_slice()),
            (4, [8, 16].as_slice()),
            (6, [8, 16].as_slice()),
        ];
        let bits = [
            PACK,
            EXPAND,
            EXPAND_16,
            GRAY_TO_RGB,
            FILLER,
            SCALE_16,
            STRIP_16,
            STRIP_ALPHA,
            EXPAND_TRNS,
            RGB_TO_GRAY,
            QUANTIZE,
            ADD_ALPHA,
        ];
        for (ct, depths) in images {
            for &bd in depths {
                let s = shape(ct, bd);
                for subset in 0..1u32 << bits.len() {
                    let flags = bits
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| subset & (1 << i) != 0)
                        .fold(0, |f, (_, b)| f | b);
                    if flags & EXPAND_16 != 0 && flags & EXPAND == 0 {
                        continue;
                    }
                    if flags & RGB_TO_GRAY != 0 && ct == 3 && flags & EXPAND == 0 {
                        continue;
                    }
                    for (num_trans, cube) in [(0, false), (1, false), (0, true), (1, true)] {
                        let max = max_pixel_depth(flags, ct, bd, s.pixel_depth, num_trans, 0);
                        let mut t = s;
                        transform_info(flags, num_trans, true, (0, 0), cube, &mut t).unwrap();
                        assert!(
                            u32::from(t.pixel_depth) <= max && max <= 64,
                            "ct {ct} bd {bd} flags {flags:#x} trns {num_trans}: {} > {max}",
                            t.pixel_depth
                        );
                        assert_eq!(
                            u32::from(t.pixel_depth),
                            u32::from(t.channels) * u32::from(t.bit_depth)
                        );
                    }
                }
            }
        }
    }
}
