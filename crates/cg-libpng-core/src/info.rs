//! The `png_info` model: what the application reads and writes through the
//! getters and setters, owned in boxed arrays (design.md 4.4).
//!
//! Upstream: pngset.c, pngget.c and `png_free_data` in png.c. The C
//! structures keep their layout because the getters hand the application
//! pointers into them.

use std::ffi::{CStr, c_char};

use vstd::prelude::*;

use crate::fixed::Fixed;
use crate::fp::check_string;
use crate::ihdr::Ihdr;
use crate::stored::{Raw, Splt, Table, Text, UnknownChunk};

pub const MAX_PALETTE_LENGTH: usize = 256;

verus! {

pub const INFO_PLTE: u32 = 0x0008;
pub const INFO_TRNS: u32 = 0x0010;
pub const INFO_BKGD: u32 = 0x0020;
pub const INFO_HIST: u32 = 0x0040;
pub const INFO_PHYS: u32 = 0x0080;
pub const INFO_OFFS: u32 = 0x0100;
pub const INFO_TIME: u32 = 0x0200;
pub const INFO_SBIT: u32 = 0x0002;
pub const INFO_GAMA: u32 = 0x0001;
pub const INFO_CHRM: u32 = 0x0004;
pub const INFO_SRGB: u32 = 0x0800;
pub const INFO_ICCP: u32 = 0x1000;
pub const INFO_CICP: u32 = 0x20000;
pub const INFO_CLLI: u32 = 0x40000;
pub const INFO_MDCV: u32 = 0x80000;
pub const INFO_SPLT: u32 = 0x2000;
pub const INFO_EXIF: u32 = 0x10000;
pub const INFO_IDAT: u32 = 0x8000;
pub const INFO_PCAL: u32 = 0x0400;
pub const INFO_SCAL: u32 = 0x4000;

pub const FREE_HIST: u32 = 0x0008;
pub const FREE_ICCP: u32 = 0x0010;
pub const FREE_ROWS: u32 = 0x0040;
pub const FREE_PCAL: u32 = 0x0080;
pub const FREE_SCAL: u32 = 0x0100;
pub const FREE_SPLT: u32 = 0x0020;
pub const FREE_UNKN: u32 = 0x0200;
pub const FREE_TEXT: u32 = 0x4000;
pub const FREE_EXIF: u32 = 0x8000;
pub const FREE_PLTE: u32 = 0x1000;
pub const FREE_TRNS: u32 = 0x2000;
/// `PNG_FREE_MUL`: the flags whose items `png_free_data` frees one at a time
/// when given an index.
pub const FREE_MUL: u32 = 0x4220;


/// `png_color`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Color {
    pub red: u8,
    pub green: u8,
    pub blue: u8,
}

/// `png_color_16`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Color16 {
    pub index: u8,
    /// The padding byte after `index`: always 0, so the bytes a C caller reads through `png_get_tRNS` and `png_get_bKGD` are defined.
    pub pad: u8,
    pub red: u16,
    pub green: u16,
    pub blue: u16,
    pub gray: u16,
}

/// `png_color_8`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Color8 {
    pub red: u8,
    pub green: u8,
    pub blue: u8,
    pub gray: u8,
    pub alpha: u8,
}

/// `png_time`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Time {
    pub year: u16,
    pub month: u8,
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    /// The padding byte after `second`: always 0, so the bytes a C caller reads through `png_get_tIME` are defined.
    pub pad: u8,
}

/// The colour black, which fills a palette past its entries.
pub open spec fn spec_black() -> Color {
    Color { red: 0, green: 0, blue: 0 }
}

/// Why `png_set_PLTE` refuses a palette (`refused` gives the message and
/// whether it is an error or a warning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlteRefusal {
    /// More entries than the image allows, for a palette image: an error.
    LengthError,
    /// More than 256 entries, for any other image: a warning.
    LengthWarning,
    /// A count with no array, or an empty palette MNG does not permit.
    Invalid,
}

/// The most entries `png_set_PLTE` accepts: `1 << bit_depth` for a palette
/// image (none when the shift would overflow), 256 for any other.
pub open spec fn spec_plte_max(color_type: u8, bit_depth: u8) -> u32 {
    if color_type == 3 {
        if bit_depth < 32 {
            1u32 << (bit_depth as u32)
        } else {
            0
        }
    } else {
        256
    }
}

/// `png_set_PLTE`'s checks, before it reads the application's array.
pub open spec fn spec_plte_check(
    color_type: u8,
    bit_depth: u8,
    num_palette: i32,
    has_palette: bool,
    empty_plte_permitted: bool,
) -> Result<(), PlteRefusal> {
    if num_palette < 0 || num_palette as u32 > spec_plte_max(color_type, bit_depth) {
        if color_type == 3 {
            Err(PlteRefusal::LengthError)
        } else {
            Err(PlteRefusal::LengthWarning)
        }
    } else if (num_palette > 0 && !has_palette) || (num_palette == 0 && !empty_plte_permitted) {
        Err(PlteRefusal::Invalid)
    } else {
        Ok(())
    }
}

/// `png_build_grayscale_palette`'s size and step for `bit_depth`: the
/// levels of a 1, 2, 4 or 8 bit gray image, none for any other depth.
pub open spec fn spec_grayscale_palette(bit_depth: i32) -> (usize, u32) {
    if bit_depth == 1 {
        (2, 0xff)
    } else if bit_depth == 2 {
        (4, 0x55)
    } else if bit_depth == 4 {
        (16, 0x11)
    } else if bit_depth == 8 {
        (256, 1)
    } else {
        (0, 0)
    }
}

/// Verified (verus/theorems/GB1.md): `spec_grayscale_palette`, with
/// `(count - 1) * inc == 255` for a valid depth, so entry `i` is the byte
/// `i * inc` and the levels run from black to white without wrapping.
pub fn grayscale_palette(bit_depth: i32) -> (r: (usize, u32))
    ensures
        r == spec_grayscale_palette(bit_depth),
        r.0 > 0 ==> (r.0 - 1) * r.1 == 255,
        r.0 == 0 <==> !(bit_depth == 1 || bit_depth == 2 || bit_depth == 4 || bit_depth == 8),
{
    match bit_depth {
        1 => (2, 0xff),
        2 => (4, 0x55),
        4 => (16, 0x11),
        8 => (256, 1),
        _ => (0, 0),
    }
}

/// The checks `png_set_PLTE` makes before it reads the application's
/// array, for an image of `color_type` and `bit_depth`. `has_palette` is
/// whether the pointer is non-NULL.
#[allow(clippy::cast_sign_loss)]  // `num_palette` is cast only when it is not negative
pub fn plte_check(
    color_type: u8,
    bit_depth: u8,
    num_palette: i32,
    has_palette: bool,
    empty_plte_permitted: bool,
) -> (r: Result<(), PlteRefusal>)
    ensures
        r == spec_plte_check(color_type, bit_depth, num_palette, has_palette, empty_plte_permitted),
        r is Ok ==> 0 <= num_palette && num_palette as u32 <= spec_plte_max(color_type, bit_depth),
{
    let indexed = color_type == 3;
    let max: u32 = if indexed {
        if bit_depth < 32 {
            1u32 << (bit_depth as u32)
        } else {
            0
        }
    } else {
        256
    };
    if num_palette < 0 || num_palette as u32 > max {
        return Err(
            if indexed {
                PlteRefusal::LengthError
            } else {
                PlteRefusal::LengthWarning
            },
        );
    }
    if (num_palette > 0 && !has_palette) || (num_palette == 0 && !empty_plte_permitted) {
        return Err(PlteRefusal::Invalid);
    }
    Ok(())
}

/// The entries `png_handle_PLTE` keeps from a chunk of `length` bytes:
/// `length / 3`, cut to `1 << bit_depth` for a palette image. The cut is
/// at 256 from bit depth 9 up, where it changes nothing for the lengths
/// the handler reads (at most 768).
pub open spec fn spec_plte_count(palette_image: bool, bit_depth: u8, length: u32) -> u32 {
    let max: u32 = if palette_image && bit_depth < 9 {
        1u32 << (bit_depth as u32)
    } else {
        256
    };
    if length > 3 * max {
        max
    } else {
        length / 3
    }
}

/// `png_handle_PLTE`: how many entries of a chunk of `length` bytes make
/// the palette. A palette with more entries than the bit depth allows is
/// truncated, silently.
pub fn plte_count(palette_image: bool, bit_depth: u8, length: u32) -> (r: u32)
    ensures
        r == spec_plte_count(palette_image, bit_depth, length),
        r <= 256,
        3 * r <= length,
{
    let max: u32 = if palette_image && bit_depth < 9 {
        1u32 << (bit_depth as u32)
    } else {
        256
    };
    proof {
        let d = bit_depth as u32;
        assert(d < 9 ==> (1u32 << d) <= 256) by (bit_vector);
    }
    if length > 3 * max {
        max
    } else {
        length / 3
    }
}

/// The palette made of the first `num` RGB triples of `rgb` (at most 256),
/// black past them.
pub fn palette_from_rgb(rgb: &[u8; 768], num: u32) -> (r: [Color; 256])
    ensures
        forall|k: int|
            0 <= k < 256 ==> #[trigger] r@[k] == if k < num {
                Color { red: rgb@[3 * k], green: rgb@[3 * k + 1], blue: rgb@[3 * k + 2] }
            } else {
                spec_black()
            },
{
    let mut out = [Color { red: 0, green: 0, blue: 0 }; 256];
    let mut i: usize = 0;
    while i < 256
        invariant
            i <= 256,
            out@.len() == 256,
            forall|k: int|
                0 <= k < i ==> #[trigger] out@[k] == if k < num {
                    Color { red: rgb@[3 * k], green: rgb@[3 * k + 1], blue: rgb@[3 * k + 2] }
                } else {
                    spec_black()
                },
        decreases 256 - i,
    {
        out[i] = if i < num as usize {
            Color { red: rgb[3 * i], green: rgb[3 * i + 1], blue: rgb[3 * i + 2] }
        } else {
            Color { red: 0, green: 0, blue: 0 }
        };
        i += 1;
    }
    out
}

/// `palette` in a 256-entry array, black past its entries, and how many
/// it holds: at most 256, the rest dropped.
#[allow(clippy::cast_possible_truncation)]  // the count is at most 256
pub fn palette_copy(palette: &[Color]) -> (r: ([Color; 256], u16))
    ensures
        r.1 as int == if palette@.len() < 256 {
            palette@.len() as int
        } else {
            256
        },
        forall|k: int|
            0 <= k < 256 ==> #[trigger] r.0@[k] == if k < r.1 {
                palette@[k]
            } else {
                spec_black()
            },
{
    let n: usize = if palette.len() < 256 {
        palette.len()
    } else {
        256
    };
    let mut out = [Color { red: 0, green: 0, blue: 0 }; 256];
    let mut i: usize = 0;
    while i < 256
        invariant
            i <= 256,
            n <= 256,
            n <= palette@.len(),
            n as int == if palette@.len() < 256 {
                palette@.len() as int
            } else {
                256
            },
            out@.len() == 256,
            forall|k: int|
                0 <= k < i ==> #[trigger] out@[k] == if k < n {
                    palette@[k]
                } else {
                    spec_black()
                },
        decreases 256 - i,
    {
        out[i] = if i < n {
            palette[i]
        } else {
            Color { red: 0, green: 0, blue: 0 }
        };
        i += 1;
    }
    (out, n as u16)
}

/// `png_set_hIST`: the entries it reads, the palette's size, when the
/// palette has from 1 to 256 entries; `None` otherwise (the allocation is
/// skipped with a warning).
pub fn hist_entries(num_palette: u16) -> (r: Option<usize>)
    ensures
        r == if 1 <= num_palette <= 256 {
            Some(num_palette as usize)
        } else {
            None::<usize>
        },
{
    if num_palette == 0 || num_palette > 256 {
        None
    } else {
        Some(num_palette as usize)
    }
}

/// Byte `i` of `p`, 0 past its end.
pub open spec fn spec_byte_or_0(p: Seq<u8>, i: int) -> int {
    if i < p.len() {
        p[i] as int
    } else {
        0
    }
}

/// The profile length `png_get_iCCP` reports for `profile`: its first four
/// bytes, big-endian, as upstream reads them (not the length the caller
/// gave `png_set_iCCP`). A profile shorter than four bytes reads as if
/// padded with zeros.
///
/// Verified (verus/theorems/SG2.md): exactly that value, for every profile.
pub fn iccp_reported_len(profile: &[u8]) -> (r: u32)
    ensures
        r == spec_byte_or_0(profile@, 0) * 16777216 + spec_byte_or_0(profile@, 1) * 65536
            + spec_byte_or_0(profile@, 2) * 256 + spec_byte_or_0(profile@, 3),
{
    let n = profile.len();
    let b0 = if n > 0 {
        profile[0] as u32
    } else {
        0
    };
    let b1 = if n > 1 {
        profile[1] as u32
    } else {
        0
    };
    let b2 = if n > 2 {
        profile[2] as u32
    } else {
        0
    };
    let b3 = if n > 3 {
        profile[3] as u32
    } else {
        0
    };
    b0 * 16777216 + b1 * 65536 + b2 * 256 + b3
}

/// One byte of `png_user_version_check`'s walk over the application's
/// version string against ours.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VersionStep {
    /// The bytes differ: the versions do not match.
    Mismatch,
    /// The strings agree through a NUL or their second '.': they match.
    Match,
    /// The bytes agree; go on to the next with this count of '.'s.
    Next(u32),
}

/// `png_user_version_check`'s decision at a byte: a byte `theirs` of the
/// application's string against our byte `ours`, after `dots` '.'s.
pub open spec fn spec_version_step(theirs: u8, ours: u8, dots: u32) -> VersionStep {
    if theirs != ours {
        VersionStep::Mismatch
    } else if theirs == 0 || (theirs == 46 && dots + 1 >= 2) {
        VersionStep::Match
    } else if theirs == 46 {
        VersionStep::Next((dots + 1) as u32)
    } else {
        VersionStep::Next(dots)
    }
}

/// Verified (verus/theorems/VC1.md): `spec_version_step`, so a NUL of
/// either string ends the walk (the caller's index into our string never
/// passes its NUL), and the count of '.'s on `Next` stays at most 1.
pub fn version_step(theirs: u8, ours: u8, dots: u32) -> (r: VersionStep)
    requires
        dots <= 1,
    ensures
        r == spec_version_step(theirs, ours, dots),
        (theirs == 0 || ours == 0) ==> !(r is Next),
        r matches VersionStep::Next(d) ==> d <= 1,
{
    if theirs != ours {
        VersionStep::Mismatch
    } else if theirs == 0 || (theirs == b'.' && dots + 1 >= 2) {
        VersionStep::Match
    } else if theirs == b'.' {
        VersionStep::Next(dots + 1)
    } else {
        VersionStep::Next(dots)
    }
}

/// The first `n` bytes of `s`, or all of them when it is shorter.
pub open spec fn spec_cut(s: Seq<u8>, n: int) -> Seq<u8> {
    s.subrange(0, if s.len() <= n { s.len() as int } else { n })
}

/// `Application built with libpng-`.
pub open spec fn spec_mismatch_prefix() -> Seq<u8> {
    seq![
        65u8, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 32, 98, 117, 105, 108, 116, 32, 119,
        105, 116, 104, 32, 108, 105, 98, 112, 110, 103, 45,
    ]
}

/// ` but running with `.
pub open spec fn spec_mismatch_middle() -> Seq<u8> {
    seq![32u8, 98, 117, 116, 32, 114, 117, 110, 110, 105, 110, 103, 32, 119, 105, 116, 104, 32]
}

/// `png_user_version_check`'s warning, before upstream's 128-byte buffer
/// cuts it: the prefix, the application's version, the middle and ours.
pub open spec fn spec_mismatch_text(user: Seq<u8>, ver: Seq<u8>) -> Seq<u8> {
    spec_mismatch_prefix() + user + spec_mismatch_middle() + ver
}

/// The most bytes of the application's version the warning has room for
/// after the prefix: the fence reads no further (as `png_safecat` does).
pub const USER_VERSION_ROOM: usize = 97;

/// The prefix and the room fill the 127 bytes before the NUL.
pub proof fn lemma_user_version_room()
    ensures
        spec_mismatch_prefix().len() + USER_VERSION_ROOM == 127,
{
}

/// Appending to a cut is cutting the whole, which is what successive
/// `Fixed::extend_from_slice` calls do.
proof fn lemma_cut_then(a: Seq<u8>, b: Seq<u8>, n: int)
    requires
        0 <= n,
    ensures
        spec_cut(a, n) + spec_cut(b, n - spec_cut(a, n).len()) == spec_cut(a + b, n),
{
    if a.len() <= n {
        assert(spec_cut(a, n) =~= a);
        assert(a + spec_cut(b, n - a.len()) =~= spec_cut(a + b, n));
    } else {
        assert(spec_cut(b, 0) =~= Seq::<u8>::empty());
        assert(spec_cut(a, n) + spec_cut(b, 0) =~= spec_cut(a + b, n));
    }
}

/// `png_user_version_check`'s warning for a version mismatch, as the C
/// string upstream builds in its 128-byte buffer: `user` is what the fence
/// read of the application's version, `ver` is ours.
///
/// Verified (verus/theorems/MM1.md): for every length of either, the bytes
/// are exactly `spec_mismatch_text` cut to 127, then one NUL, so at most the
/// 128 bytes of the buffer; with no NUL in `user` or `ver`, that NUL is the
/// only one.
pub fn mismatch_message(user: &[u8], ver: &[u8]) -> (r: Fixed<128>)
    ensures
        r@ == spec_cut(spec_mismatch_text(user@, ver@), 127).push(0u8),
        r@.len() <= 128,
        (forall|k: int| 0 <= k < user@.len() ==> user@[k] != 0) && (forall|k: int|
            0 <= k < ver@.len() ==> ver@[k] != 0) ==> forall|k: int|
            0 <= k < r@.len() - 1 ==> r@[k] != 0,
{
    let prefix: [u8; 30] = [
        65, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 32, 98, 117, 105, 108, 116, 32, 119,
        105, 116, 104, 32, 108, 105, 98, 112, 110, 103, 45,
    ];
    let middle: [u8; 18] = [
        32, 98, 117, 116, 32, 114, 117, 110, 110, 105, 110, 103, 32, 119, 105, 116, 104, 32,
    ];
    proof {
        assert(prefix@ =~= spec_mismatch_prefix());
        assert(middle@ =~= spec_mismatch_middle());
    }
    let mut m = Fixed::<128>::new();
    m.extend_from_slice(prefix.as_slice());
    proof {
        lemma_cut_then(Seq::empty(), prefix@, 128);
        assert(Seq::<u8>::empty() + prefix@ =~= prefix@);
        assert(spec_cut(Seq::empty(), 128) =~= Seq::<u8>::empty());
        assert(Seq::<u8>::empty() + spec_cut(prefix@, 128) =~= spec_cut(prefix@, 128));
    }
    m.extend_from_slice(user);
    proof {
        lemma_cut_then(prefix@, user@, 128);
    }
    m.extend_from_slice(middle.as_slice());
    proof {
        lemma_cut_then(prefix@ + user@, middle@, 128);
    }
    m.extend_from_slice(ver);
    proof {
        lemma_cut_then(prefix@ + user@ + middle@, ver@, 128);
    }
    let ghost text = spec_mismatch_text(user@, ver@);
    m.truncate(127);
    proof {
        assert(m@ =~= spec_cut(text, 127));
    }
    m.push(0);
    proof {
        let t = spec_cut(text, 127);
        if (forall|k: int| 0 <= k < user@.len() ==> user@[k] != 0) && (forall|k: int|
            0 <= k < ver@.len() ==> ver@[k] != 0) {
            assert forall|k: int| 0 <= k < m@.len() - 1 implies m@[k] != 0 by {
                assert(m@[k] == t[k]);
                assert(t[k] == text[k]);
                if k < 30 {
                    assert(text[k] == prefix@[k]);
                } else if k < 30 + user@.len() {
                    assert(text[k] == user@[k - 30]);
                } else if k < 48 + user@.len() {
                    assert(text[k] == middle@[k - 30 - user@.len()]);
                } else {
                    assert(text[k] == ver@[k - 48 - user@.len()]);
                }
            }
        }
    }
    m
}

} // verus!

impl PlteRefusal {
    /// The warning or error `png_set_PLTE` raises for it.
    pub fn refused(self) -> Refused {
        match self {
            PlteRefusal::LengthError => Refused::Error(c"Invalid palette length"),
            PlteRefusal::LengthWarning => Refused::Warning(c"Invalid palette length"),
            PlteRefusal::Invalid => Refused::Error(c"Invalid palette"),
        }
    }
}

verus! {

/// `png_xy`: the cHRM chromaticities, scaled by 100,000.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Chromaticities {
    pub white_x: i32,
    pub white_y: i32,
    pub red_x: i32,
    pub red_y: i32,
    pub green_x: i32,
    pub green_y: i32,
    pub blue_x: i32,
    pub blue_y: i32,
}

} // verus!

verus! {

/// Whether `value` is within 1000 of `ideal`: not `PNG_OUT_OF_RANGE(value,
/// ideal, 1000)`.
pub open spec fn spec_near(value: i32, ideal: int) -> bool {
    ideal - 1000 <= value <= ideal + 1000
}

/// Every cHRM value of `xy` within 1000 of sRGB's.
pub open spec fn spec_matches_srgb(xy: Chromaticities) -> bool {
    spec_near(xy.white_x, 31270) && spec_near(xy.white_y, 32900) && spec_near(xy.red_x, 64000)
        && spec_near(xy.red_y, 33000) && spec_near(xy.green_x, 30000) && spec_near(
        xy.green_y,
        60000,
    ) && spec_near(xy.blue_x, 15000) && spec_near(xy.blue_y, 6000)
}

/// `chromaticities_match_sRGB` (png.c): every cHRM value within 1000 of
/// sRGB's (white point 0.3127, 0.3290; red 0.64, 0.33; green 0.30, 0.60;
/// blue 0.15, 0.06, each scaled by 100,000).
///
/// Verified (verus/theorems/FV3.md): exactly that, for every input, with
/// no overflow.
pub fn matches_srgb(xy: &Chromaticities) -> (r: bool)
    ensures
        r == spec_matches_srgb(*xy),
{
    near(xy.white_x, 31270) && near(xy.white_y, 32900) && near(xy.red_x, 64000) && near(
        xy.red_y,
        33000,
    ) && near(xy.green_x, 30000) && near(xy.green_y, 60000) && near(xy.blue_x, 15000) && near(
        xy.blue_y,
        6000,
    )
}

/// `value` within 1000 of `ideal`, for an `ideal` from 0 to 100,000.
fn near(value: i32, ideal: i32) -> (r: bool)
    requires
        0 <= ideal <= 100_000,
    ensures
        r == spec_near(value, ideal as int),
{
    value >= ideal - 1000 && value <= ideal + 1000
}

} // verus!

verus! {

/// The iCCP chunk: a name (NUL-terminated) and the profile, each a block the
/// fence allocated.
#[derive(Clone, Copy, Debug)]
pub struct Iccp {
    pub name: Raw<u8>,
    pub profile: Raw<u8>,
}

} // verus!

verus! {

/// The cICP chunk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cicp {
    pub colour_primaries: u8,
    pub transfer_function: u8,
    pub matrix_coefficients: u8,
    pub video_full_range_flag: u8,
}

/// `png_set_cICP`'s one check: the chunk is valid only for RGB, matrix
/// coefficients 0. The other three values are not checked.
///
/// Verified (verus/theorems/SA1.md): exactly when the matrix
/// coefficients are 0.
pub fn cicp_valid(cicp: &Cicp) -> (r: bool)
    ensures
        r == (cicp.matrix_coefficients == 0),
{
    cicp.matrix_coefficients == 0
}

/// The mDCV chunk: chromaticities in 16-bit ITU H273 units (half the fixed
/// point value) and light levels scaled by 10,000.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Mastering {
    pub red_x: u16,
    pub red_y: u16,
    pub green_x: u16,
    pub green_y: u16,
    pub blue_x: u16,
    pub blue_y: u16,
    pub white_x: u16,
    pub white_y: u16,
    pub max_dl: u32,
    pub min_dl: u32,
}

} // verus!

verus! {

/// The pCAL chunk. Every pointer is a block the fence allocated: the
/// purpose and units (NUL-terminated), and `table`, the NULL-terminated
/// `char *[]` that `png_get_pCAL` hands out, whose `nparams` entries each
/// point at a parameter string of its own.
#[derive(Clone, Copy, Debug)]
pub struct Pcal {
    pub purpose: Raw<u8>,
    pub units: Raw<u8>,
    pub x0: i32,
    pub x1: i32,
    pub kind: u8,
    pub nparams: usize,
    pub table: Raw<*mut c_char>,
}

} // verus!

verus! {

/// How one of the setters below refused its arguments: `text` is upstream's
/// message, which the fence raises as a warning or as the error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetRefusal {
    /// `png_set_cICP`: matrix coefficients other than 0.
    CicpMatrix,
    /// `png_set_cLLI_fixed`: a light level above `PNG_UINT_31_MAX`.
    ClliLevel,
    /// `png_set_mDCV_fixed`: a chromaticity `png_ITU_fixed_16` refuses.
    MdcvChromaticity,
    /// `png_set_mDCV_fixed`: a light level above `PNG_UINT_31_MAX`.
    MdcvLevel,
    /// `png_set_hIST`: a palette of no entries, or more than 256.
    HistPalette,
    /// `png_set_tRNS`: a transparent colour beyond the bit depth.
    TrnsSamples,
    /// `png_set_tIME`: a time the standard does not allow.
    TimeValue,
    /// `png_set_pCAL`: an equation type other than 0 to 3.
    PcalType,
    /// `png_set_pCAL`: a parameter count other than 0 to 255.
    PcalCount,
    /// `png_set_pCAL`: a parameter that is NULL or not a number.
    PcalParameter,
    /// `png_set_sCAL_s`: a unit other than 1 or 2.
    ScalUnit,
    /// `png_set_sCAL_s`: an empty, negative or malformed width.
    ScalWidth,
    /// `png_set_sCAL_s`: an empty, negative or malformed height.
    ScalHeight,
}

/// `png_check_fp_string` (`check_string`): the whole of `t`, up to a NUL,
/// is a number.
pub open spec fn spec_fp_string(t: Seq<u8>) -> bool {
    let (s, at) = crate::fp::spec_scan(t, t.len() as int, 0, 0);
    s & crate::fp::SAW_DIGIT != 0 && (at == t.len() || t[at] == 0)
}

/// `png_set_pCAL`'s test of one parameter: present, and a number.
pub open spec fn spec_pcal_param(p: Option<&[u8]>) -> bool {
    match p {
        Some(text) => spec_fp_string(text@),
        None => false,
    }
}

/// How `png_set_pCAL` judges a call, in upstream's order: the equation
/// type, the parameter count, then each parameter's text.
///
/// Verified (verus/theorems/IS1.md): the first refusal in that order, and
/// `Ok` when every parameter passes.
pub fn check_pcal(kind: i32, nparams: i32, params: &[Option<&[u8]>]) -> (r: Result<
    (),
    SetRefusal,
>)
    ensures
        !(0 <= kind <= 3) ==> r == Err::<(), SetRefusal>(SetRefusal::PcalType),
        0 <= kind <= 3 && !(0 <= nparams <= 255) ==> r == Err::<(), SetRefusal>(
            SetRefusal::PcalCount,
        ),
        0 <= kind <= 3 && 0 <= nparams <= 255 ==> r == if forall|i: int|
            0 <= i < params.len() ==> spec_pcal_param(#[trigger] params@[i]) {
            Ok::<(), SetRefusal>(())
        } else {
            Err::<(), SetRefusal>(SetRefusal::PcalParameter)
        },
{
    if !(0..=3).contains(&kind) {
        return Err(SetRefusal::PcalType);
    }
    if !(0..=255).contains(&nparams) {
        return Err(SetRefusal::PcalCount);
    }
    let mut i: usize = 0;
    while i < params.len()
        invariant
            0 <= kind <= 3,
            0 <= nparams <= 255,
            i <= params.len(),
            forall|j: int| 0 <= j < i ==> spec_pcal_param(#[trigger] params@[j]),
        decreases params.len() - i,
    {
        let ok = match params[i] {
            Some(text) => check_string(text).is_some(),
            None => false,
        };
        if !ok {
            return Err(SetRefusal::PcalParameter);
        }
        i += 1;
    }
    Ok(())
}

} // verus!

/// `SetRefusal`'s messages, in the order of its variants.
const SET_REFUSAL_TEXT: [&CStr; 13] = [
    c"Invalid cICP matrix coefficients",
    c"cLLI light level exceeds PNG limit",
    c"mDCV chromaticities outside representable range",
    c"mDCV display light level exceeds PNG limit",
    c"Invalid palette size, hIST allocation skipped",
    c"tRNS chunk has out-of-range samples for bit_depth",
    c"Ignoring invalid time value",
    c"Invalid pCAL equation type",
    c"Invalid pCAL parameter count",
    c"Invalid format for pCAL parameter",
    c"Invalid sCAL unit",
    c"Invalid sCAL width",
    c"Invalid sCAL height",
];

impl SetRefusal {
    /// Upstream's message for the refusal: one load from a table, which
    /// the variants index in their order.
    pub fn text(self) -> &'static CStr {
        SET_REFUSAL_TEXT[self as usize]
    }
}

verus! {

/// The sCAL chunk: the unit (1 metre, 2 radian) and the width and height as
/// text, NUL-terminated, each a block the fence allocated.
#[derive(Clone, Copy, Debug)]
pub struct Scal {
    pub unit: u8,
    pub width: Raw<u8>,
    pub height: Raw<u8>,
}

/// `png_set_sCAL_s`'s test of the width or the height: not empty, not
/// negative, and a number.
pub open spec fn spec_scal_text(t: Seq<u8>) -> bool {
    t.len() > 0 && t[0] != 45u8 && spec_fp_string(t)
}

impl Scal {
    /// `png_set_sCAL_s`'s checks, in its order. All are errors.
    ///
    /// Verified (verus/theorems/IS1.md): the unit, the width, then the
    /// height, each refusal its own.
    pub fn check(unit: i32, width: &[u8], height: &[u8]) -> (r: Result<(), SetRefusal>)
        ensures
            r == if unit != 1 && unit != 2 {
                Err::<(), SetRefusal>(SetRefusal::ScalUnit)
            } else if !spec_scal_text(width@) {
                Err::<(), SetRefusal>(SetRefusal::ScalWidth)
            } else if !spec_scal_text(height@) {
                Err::<(), SetRefusal>(SetRefusal::ScalHeight)
            } else {
                Ok::<(), SetRefusal>(())
            },
    {
        if unit != 1 && unit != 2 {
            return Err(SetRefusal::ScalUnit);
        }
        if !scal_text(width) {
            return Err(SetRefusal::ScalWidth);
        }
        if !scal_text(height) {
            return Err(SetRefusal::ScalHeight);
        }
        Ok(())
    }
}

/// `png_set_sCAL_s`'s test of the width or the height.
fn scal_text(t: &[u8]) -> (r: bool)
    ensures
        r == spec_scal_text(t@),
{
    !t.is_empty() && t[0] != b'-' && check_string(t).is_some()
}

} // verus!

verus! {

/// `png_info`'s `row_pointers`: the application's rows, or rows the read
/// path allocated. A raw pointer the core never dereferences; the fence
/// owns it (design.md 4.4).
#[derive(Clone, Copy, Debug)]
pub struct RowPointers(pub *mut *mut u8);

impl Default for RowPointers {
    /// None: NULL.
    fn default() -> (r: Self)
        ensures
            r.0 == core::ptr::null_mut::<*mut u8>(),
    {
        RowPointers(core::ptr::null_mut())
    }
}

/// What the fence did with the alpha array of `png_set_tRNS`.
#[derive(Clone, Copy, Debug)]
pub enum TransAlpha {
    /// The application passed a NULL pointer: the alpha is as it was.
    Untouched,
    /// Copied into a block for the info and one for the decoder.
    Copied { info: Raw<u8>, working: Raw<u8> },
    /// The count was of no use: the alpha is dropped.
    Unusable,
}

/// The decoder's own copies of the palette and transparency. They are not
/// aliases of the info's: freeing the info's cannot leave the decoder's
/// dangling (upstream's CVE-2026-33416 fix, design.md 4.4).
#[derive(Debug, Default)]
pub struct Working {
    pub palette: Raw<Color>,
    pub num_palette: u16,
    pub trans_alpha: Raw<u8>,
    pub num_trans: u16,
}

} // verus!

/// How a setter refused its arguments. The fence raises the message as a
/// warning or as the error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Warning(&'static CStr),
    Error(&'static CStr),
}

verus! {

#[derive(Debug, Default)]
pub struct Info {
    pub ihdr: Ihdr,
    /// `png_info::channels`: what the IHDR gave, and after `png_read_update_info`
    /// what the transforms and a user transform made of it; 0 before an IHDR.
    pub channels: u8,
    /// `png_info::signature`: the signature bytes the reader read; the ones
    /// the application read before `png_set_sig_bytes` are 0.
    pub signature: [u8; 8],
    /// Bytes in a row. Set with the header; the read path changes it when
    /// transforms change the pixel format.
    pub rowbytes: usize,
    /// `PNG_INFO_*` bits.
    pub valid: u32,
    /// `PNG_FREE_*` bits: the items this info owns. `free_data` frees only
    /// those, as upstream does.
    pub free_me: u32,
    pub background: Color16,
    pub sig_bit: Color8,
    pub x_pixels_per_unit: u32,
    pub y_pixels_per_unit: u32,
    pub phys_unit_type: u8,
    pub x_offset: i32,
    pub y_offset: i32,
    pub offset_unit_type: u8,
    pub mod_time: Time,
    pub hist: Raw<u16>,
    pub palette: Raw<Color>,
    pub num_palette: u16,
    pub trans_alpha: Raw<u8>,
    pub trans_color: Color16,
    pub num_trans: u16,
    /// gAMA, scaled by 100,000.
    pub gamma: i32,
    pub chrm: Chromaticities,
    pub rendering_intent: i32,
    pub iccp: Option<Iccp>,
    pub cicp: Cicp,
    pub max_cll: u32,
    pub max_fall: u32,
    pub mastering: Mastering,
    pub text: Table<Text>,
    pub splt: Table<Splt>,
    pub unknown: Table<UnknownChunk>,
    pub exif: Raw<u8>,
    pub pcal: Option<Pcal>,
    pub scal: Option<Scal>,
    pub row_pointers: RowPointers,
    /// How many rows `row_pointers` points at when this info's rows were
    /// allocated by the fence for it (`FREE_ROWS`); 0 otherwise. The fence
    /// frees that many, never `ihdr.height`, which the application can change.
    pub owned_rows: usize,
    /// A chunk of each of these kinds that is not the info's: the one a
    /// setter is building, or the one it replaced and is freeing. The fence
    /// frees its blocks one at a time from here, so a free hook that raises
    /// leaves the rest where `png_free_data` and destroy find them (design
    /// 5.5, R2 and R5). Always the library's.
    pub spare_exif: Raw<u8>,
    pub spare_iccp: Option<Iccp>,
    pub spare_pcal: Option<Pcal>,
    pub spare_scal: Option<Scal>,
}

/// `png_ITU_fixed_16`, as `itu_fixed_16` computes it.
pub open spec fn spec_itu_fixed_16(v: i32) -> Option<u16> {
    if v < -1 {
        None
    } else if v < 0 {
        Some(0u16)
    } else if v / 2 <= 65535 {
        Some((v / 2) as u16)
    } else {
        None
    }
}

/// `png_ITU_fixed_16`: a fixed-point chromaticity as 16-bit H273 units, the
/// value halved toward zero as C's division does; None when that is not a
/// `u16`.
fn itu_fixed_16(v: i32) -> (r: Option<u16>)
    ensures
        r == spec_itu_fixed_16(v),
        v < -1 ==> r is None,
        -1 <= v < 0 ==> r == Some(0u16),
        0 <= v ==> r == if v / 2 <= 65535 {
            Some((v / 2) as u16)
        } else {
            None
        },
{
    if v < -1 {
        None
    } else if v < 0 {
        Some(0)
    } else if v / 2 <= 65535 {
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 65535, checked
        let h = (v / 2) as u16;
        Some(h)
    } else {
        None
    }
}

/// Or-ing in `b` sets `b`'s bits.
proof fn lemma_or_keeps(x: u32, b: u32)
    ensures
        (x | b) & b == b,
{
    assert((x | b) & b == b) by (bit_vector);
}

/// Whether `png_free_data` with `mask` frees the item of `flag` of an info
/// that owns `free_me`.
pub open spec fn spec_owned(mask: u32, flag: u32, free_me: u32) -> bool {
    mask & flag & free_me != 0
}

/// The `PNG_INFO_*` bits `png_free_data` with `mask` and `num` clears.
pub open spec fn spec_freed_valid(mask: u32, num: i32, free_me: u32) -> u32 {
    (if spec_owned(mask, FREE_TRNS, free_me) { INFO_TRNS } else { 0 }) | (if spec_owned(
        mask,
        FREE_SPLT,
        free_me,
    ) && num == -1 {
        INFO_SPLT
    } else {
        0
    }) | (if spec_owned(mask, FREE_EXIF, free_me) { INFO_EXIF } else { 0 }) | (if spec_owned(
        mask,
        FREE_ROWS,
        free_me,
    ) {
        INFO_IDAT
    } else {
        0
    }) | (if spec_owned(mask, FREE_SCAL, free_me) { INFO_SCAL } else { 0 }) | (if spec_owned(
        mask,
        FREE_PCAL,
        free_me,
    ) {
        INFO_PCAL
    } else {
        0
    }) | (if spec_owned(mask, FREE_ICCP, free_me) { INFO_ICCP } else { 0 }) | (if spec_owned(
        mask,
        FREE_HIST,
        free_me,
    ) {
        INFO_HIST
    } else {
        0
    }) | (if spec_owned(mask, FREE_PLTE, free_me) { INFO_PLTE } else { 0 })
}

/// What `free_data` makes of `i`: the valid bits of the items it frees
/// cleared, the transparency and palette counts and the owned rows zeroed
/// with them, and the freed flags out of `free_me` (`FREE_MUL`'s kept
/// when an index is given). It frees no memory: the fence has taken the
/// blocks before it runs (design 5.5).
pub open spec fn spec_free_data(i: Info, mask: u32, num: i32) -> Info {
    let rows = spec_owned(mask, FREE_ROWS, i.free_me);
    let cleared = if num != -1 {
        mask & !FREE_MUL
    } else {
        mask
    };
    Info {
        valid: i.valid & !spec_freed_valid(mask, num, i.free_me),
        num_trans: if spec_owned(mask, FREE_TRNS, i.free_me) {
            0
        } else {
            i.num_trans
        },
        num_palette: if spec_owned(mask, FREE_PLTE, i.free_me) {
            0
        } else {
            i.num_palette
        },
        row_pointers: if rows {
            RowPointers(core::ptr::null_mut())
        } else {
            i.row_pointers
        },
        owned_rows: if rows {
            0
        } else {
            i.owned_rows
        },
        free_me: i.free_me & !cleared,
        ..i
    }
}

impl Info {
    pub fn set_gamma(&mut self, gamma: i32)
        ensures
            *final(self) == (Info { gamma, valid: old(self).valid | INFO_GAMA, ..*old(self) }),
    {
        self.gamma = gamma;
        self.valid |= INFO_GAMA;
    }

    pub fn set_chrm(&mut self, chrm: Chromaticities)
        ensures
            *final(self) == (Info { chrm, valid: old(self).valid | INFO_CHRM, ..*old(self) }),
    {
        self.chrm = chrm;
        self.valid |= INFO_CHRM;
    }

    pub fn set_srgb(&mut self, intent: i32)
        ensures
            *final(self) == (Info {
                rendering_intent: intent,
                valid: old(self).valid | INFO_SRGB,
                ..*old(self)
            }),
    {
        self.rendering_intent = intent;
        self.valid |= INFO_SRGB;
    }

    /// The mDCV chromaticities as fixed-point values: white, red, green and
    /// blue, each x then y.
    pub fn mdcv_fixed(&self) -> (r: [i32; 8])
        ensures
            r@ == seq![
                self.mastering.white_x * 2,
                self.mastering.white_y * 2,
                self.mastering.red_x * 2,
                self.mastering.red_y * 2,
                self.mastering.green_x * 2,
                self.mastering.green_y * 2,
                self.mastering.blue_x * 2,
                self.mastering.blue_y * 2,
            ].map_values(|v: int| v as i32),
    {
        let m = &self.mastering;
        let r = [
            m.white_x as i32 * 2,
            m.white_y as i32 * 2,
            m.red_x as i32 * 2,
            m.red_y as i32 * 2,
            m.green_x as i32 * 2,
            m.green_y as i32 * 2,
            m.blue_x as i32 * 2,
            m.blue_y as i32 * 2,
        ];
        assert(r@ =~= seq![
            m.white_x * 2,
            m.white_y * 2,
            m.red_x * 2,
            m.red_y * 2,
            m.green_x * 2,
            m.green_y * 2,
            m.blue_x * 2,
            m.blue_y * 2,
        ].map_values(|v: int| v as i32));
        r
    }

    /// Keep a table of `count` row pointers the fence allocated as this
    /// info's `row_pointers`. The entries may still be NULL: the fence fills
    /// them one at a time and can raise between two.
    pub fn store_owned_rows(&mut self, table: *mut *mut u8, count: usize)
        ensures
            *final(self) == (Info {
                row_pointers: RowPointers(table),
                owned_rows: count,
                free_me: old(self).free_me | FREE_ROWS,
                ..*old(self)
            }),
    {
        self.row_pointers = RowPointers(table);
        self.owned_rows = count;
        self.free_me |= FREE_ROWS;
    }

    /// The table and row count the fence must free for `mask`, when the mask
    /// names the rows and this info allocated them. The info forgets them;
    /// the fence frees each row and the table through the hooks, outside
    /// `guard`, then calls `free_data`. Memory the application attached is
    /// not returned (`free_me`).
    pub fn take_owned_rows(&mut self, mask: u32) -> (r: Option<(*mut *mut u8, usize)>)
        ensures
            r == old(self).spec_rows_to_free(mask),
            r is None ==> *final(self) == *old(self),
            r is Some ==> *final(self) == (Info {
                row_pointers: RowPointers(core::ptr::null_mut()),
                owned_rows: 0,
                ..*old(self)
            }),
    {
        let taken = self.rows_to_free(mask);
        if taken.is_some() {
            self.row_pointers = RowPointers::default();
            self.owned_rows = 0;
        }
        taken
    }

    /// `rows_to_free`'s result.
    pub open spec fn spec_rows_to_free(self, mask: u32) -> Option<(*mut *mut u8, usize)> {
        if mask & FREE_ROWS & self.free_me == 0 || self.row_pointers.0@.addr == 0 {
            None
        } else {
            Some(
                (
                    self.row_pointers.0,
                    if self.owned_rows > 0 {
                        self.owned_rows
                    } else {
                        self.ihdr.height as usize
                    },
                ),
            )
        }
    }

    /// The table and row count `take_owned_rows` would take, left in place,
    /// so the fence can free the rows one at a time with the table still
    /// attached.
    #[allow(clippy::cmp_null)]  // vstd specifies `null_mut`, not `is_null`
    pub fn rows_to_free(&self, mask: u32) -> (r: Option<(*mut *mut u8, usize)>)
        ensures
            r == self.spec_rows_to_free(mask),
    {
        if mask & FREE_ROWS & self.free_me == 0 || self.row_pointers.0 == core::ptr::null_mut() {
            return None;
        }
        // Rows the application attached and asked the library to free
        // (`png_data_freer`) are as many as the image has.
        let count = if self.owned_rows > 0 {
            self.owned_rows
        } else {
            self.ihdr.height as usize
        };
        Some((self.row_pointers.0, count))
    }

    /// `png_free_data` for the items the model holds. An item is freed only
    /// when `mask` names it and this info owns it (`free_me`). The fence
    /// frees the blocks through the hooks before this runs (design 5.5);
    /// nothing here frees memory.
    pub fn free_data(&mut self, mask: u32, num: i32)
        ensures
            *final(self) == spec_free_data(*old(self), mask, num),
    {
        let free_me = self.free_me;
        let owned = |flag: u32| -> (r: bool)
            ensures
                r == spec_owned(mask, flag, free_me),
            { mask & flag & free_me != 0 };
        // The valid bits of the items freed, as `spec_freed_valid` gives them.
        let drop = (if owned(FREE_TRNS) { INFO_TRNS } else { 0 }) | (if owned(FREE_SPLT) && num
            == -1 {
            INFO_SPLT
        } else {
            0
        }) | (if owned(FREE_EXIF) { INFO_EXIF } else { 0 }) | (if owned(FREE_ROWS) {
            INFO_IDAT
        } else {
            0
        }) | (if owned(FREE_SCAL) { INFO_SCAL } else { 0 }) | (if owned(FREE_PCAL) {
            INFO_PCAL
        } else {
            0
        }) | (if owned(FREE_ICCP) { INFO_ICCP } else { 0 }) | (if owned(FREE_HIST) {
            INFO_HIST
        } else {
            0
        }) | (if owned(FREE_PLTE) { INFO_PLTE } else { 0 });
        if owned(FREE_TRNS) {
            self.num_trans = 0;
        }
        if owned(FREE_ROWS) {
            self.row_pointers = RowPointers::default();
            self.owned_rows = 0;
        }
        if owned(FREE_PLTE) {
            self.num_palette = 0;
        }
        self.valid &= !drop;
        let cleared = if num != -1 {
            mask & !FREE_MUL
        } else {
            mask
        };
        self.free_me = free_me & !cleared;
    }

    /// Record an eXIf block the fence copied. The old one is already freed.
    pub fn store_exif(&mut self, block: Raw<u8>)
        ensures
            ({
                let f = spec_free_data(*old(self), FREE_EXIF, 0);
                *final(self) == (Info {
                    exif: block,
                    free_me: f.free_me | FREE_EXIF,
                    valid: f.valid | INFO_EXIF,
                    ..f
                })
            }),
    {
        self.free_data(FREE_EXIF, 0);
        self.exif = block;
        self.free_me |= FREE_EXIF;
        self.valid |= INFO_EXIF;
    }

    /// Record an iCCP chunk whose blocks the fence copied. The old one is
    /// already freed.
    pub fn store_iccp(&mut self, iccp: Iccp)
        ensures
            ({
                let f = spec_free_data(*old(self), FREE_ICCP, 0);
                *final(self) == (Info {
                    iccp: Some(iccp),
                    free_me: f.free_me | FREE_ICCP,
                    valid: f.valid | INFO_ICCP,
                    ..f
                })
            }),
    {
        self.free_data(FREE_ICCP, 0);
        self.iccp = Some(iccp);
        self.free_me |= FREE_ICCP;
        self.valid |= INFO_ICCP;
    }

    /// Record a pCAL chunk whose blocks the fence copied. The old one is
    /// already freed.
    pub fn store_pcal(&mut self, pcal: Pcal)
        ensures
            ({
                let f = spec_free_data(*old(self), FREE_PCAL, 0);
                *final(self) == (Info {
                    pcal: Some(pcal),
                    free_me: f.free_me | FREE_PCAL,
                    valid: f.valid | INFO_PCAL,
                    ..f
                })
            }),
    {
        self.free_data(FREE_PCAL, 0);
        self.pcal = Some(pcal);
        self.free_me |= FREE_PCAL;
        self.valid |= INFO_PCAL;
    }

    /// Record an sCAL chunk whose blocks the fence copied. The old one is
    /// already freed.
    pub fn store_scal(&mut self, scal: Scal)
        ensures
            ({
                let f = spec_free_data(*old(self), FREE_SCAL, 0);
                *final(self) == (Info {
                    scal: Some(scal),
                    free_me: f.free_me | FREE_SCAL,
                    valid: f.valid | INFO_SCAL,
                    ..f
                })
            }),
    {
        self.free_data(FREE_SCAL, 0);
        self.scal = Some(scal);
        self.free_me |= FREE_SCAL;
        self.valid |= INFO_SCAL;
    }

    /// Make the spare eXIf block, which the fence built, the info's, at
    /// `len` bytes. The old one becomes the spare for the fence to free, if
    /// the library owns it.
    pub fn swap_in_exif(&mut self, len: usize)
        ensures
            final(self).exif == (Raw { len, ..old(self).spare_exif }),
            final(self).spare_exif == if old(self).free_me & FREE_EXIF != 0 {
                old(self).exif
            } else {
                Raw::<u8> { ptr: core::ptr::null_mut(), len: 0 }
            },
            final(self).free_me & FREE_EXIF != 0,
            final(self).valid & INFO_EXIF != 0,
    {
        let new = self.spare_exif;
        let old = self.exif;
        self.spare_exif = Raw::default();
        self.exif = Raw::default();
        if self.free_me & FREE_EXIF != 0 {
            self.spare_exif = old;
        }
        let ghost before = *self;
        self.store_exif(Raw { len, ..new });
        proof {
            let f = spec_free_data(before, FREE_EXIF, 0);
            lemma_or_keeps(f.free_me, FREE_EXIF);
            lemma_or_keeps(f.valid, INFO_EXIF);
        }
    }

    /// As `swap_in_exif`, for iCCP: nothing without a spare.
    pub fn swap_in_iccp(&mut self)
        ensures
            old(self).spare_iccp is None ==> *final(self) == *old(self),
            old(self).spare_iccp is Some ==> final(self).iccp == old(self).spare_iccp
                && final(self).spare_iccp == if old(self).free_me & FREE_ICCP != 0 {
                old(self).iccp
            } else {
                None
            },
    {
        let new = match self.spare_iccp {
            Some(n) => n,
            None => return ,
        };
        let old = self.iccp;
        self.spare_iccp = None;
        self.iccp = None;
        if self.free_me & FREE_ICCP != 0 {
            self.spare_iccp = old;
        }
        self.store_iccp(new);
    }

    /// As `swap_in_exif`, for pCAL: nothing without a spare.
    pub fn swap_in_pcal(&mut self)
        ensures
            old(self).spare_pcal is None ==> *final(self) == *old(self),
            old(self).spare_pcal is Some ==> final(self).pcal == old(self).spare_pcal
                && final(self).spare_pcal == if old(self).free_me & FREE_PCAL != 0 {
                old(self).pcal
            } else {
                None
            },
    {
        let new = match self.spare_pcal {
            Some(n) => n,
            None => return ,
        };
        let old = self.pcal;
        self.spare_pcal = None;
        self.pcal = None;
        if self.free_me & FREE_PCAL != 0 {
            self.spare_pcal = old;
        }
        self.store_pcal(new);
    }

    /// As `swap_in_exif`, for sCAL: nothing without a spare.
    pub fn swap_in_scal(&mut self)
        ensures
            old(self).spare_scal is None ==> *final(self) == *old(self),
            old(self).spare_scal is Some ==> final(self).scal == old(self).spare_scal
                && final(self).spare_scal == if old(self).free_me & FREE_SCAL != 0 {
                old(self).scal
            } else {
                None
            },
    {
        let new = match self.spare_scal {
            Some(n) => n,
            None => return ,
        };
        let old = self.scal;
        self.spare_scal = None;
        self.scal = None;
        if self.free_me & FREE_SCAL != 0 {
            self.spare_scal = old;
        }
        self.store_scal(new);
    }

    /// Record a palette the fence copied into two blocks of 256 entries, one
    /// for the info and one for the decoder's working copy; both are
    /// zero-filled past the count, because callers (and the Neon palette code
    /// upstream) read past it. The info's old palette is already freed. The
    /// decoder's old block is returned, for the fence to free.
    pub fn install_plte(
        &mut self,
        working: &mut Working,
        info_block: Raw<Color>,
        working_block: Raw<Color>,
        count: u16,
    ) -> (r: Raw<Color>)
        ensures
            r == old(working).palette,
            *final(working) == (Working {
                palette: working_block,
                num_palette: count,
                ..*old(working)
            }),
            ({
                let f = spec_free_data(*old(self), FREE_PLTE, 0);
                *final(self) == (Info {
                    palette: info_block,
                    num_palette: count,
                    free_me: f.free_me | FREE_PLTE,
                    valid: f.valid | INFO_PLTE,
                    ..f
                })
            }),
    {
        self.free_data(FREE_PLTE, 0);
        let old = working.palette;
        working.palette = working_block;
        working.num_palette = count;
        self.palette = info_block;
        self.num_palette = count;
        self.free_me |= FREE_PLTE;
        self.valid |= INFO_PLTE;
        old
    }

    /// Record a histogram the fence copied into a block of 256 entries. The
    /// old one is already freed.
    pub fn install_hist(&mut self, block: Raw<u16>)
        ensures
            ({
                let f = spec_free_data(*old(self), FREE_HIST, 0);
                *final(self) == (Info {
                    hist: block,
                    free_me: f.free_me | FREE_HIST,
                    valid: f.valid | INFO_HIST,
                    ..f
                })
            }),
    {
        self.free_data(FREE_HIST, 0);
        self.hist = block;
        self.free_me |= FREE_HIST;
        self.valid |= INFO_HIST;
    }
}

} // verus!

verus! {

/// `png_set_tRNS`'s range test: a transparent grey or RGB colour with a
/// sample above `(1 << bit_depth) - 1`, below 16 bits.
pub open spec fn spec_trns_out_of_range(ihdr: Ihdr, c: Color16) -> bool {
    let max = (1u32 << ihdr.bit_depth) - 1;
    ihdr.bit_depth < 16 && ((ihdr.color_type == 0 && c.gray > max) || (ihdr.color_type == 2 && (
    c.red > max || c.green > max || c.blue > max)))
}

/// `png_set_tRNS`'s alpha step: the info after it takes `alpha`.
pub open spec fn spec_trans_alpha(i: Info, alpha: TransAlpha) -> Info {
    match alpha {
        TransAlpha::Untouched => i,
        TransAlpha::Copied { info, .. } => {
            let f = spec_free_data(i, FREE_TRNS, 0);
            Info { trans_alpha: info, free_me: f.free_me | FREE_TRNS, valid: f.valid | INFO_TRNS, ..f }
        },
        TransAlpha::Unusable => spec_free_data(i, FREE_TRNS, 0),
    }
}

/// `png_set_tIME`'s test: a month, day, hour, minute and second the
/// standard allows (a leap second included).
pub open spec fn spec_time_valid(t: Time) -> bool {
    1 <= t.month <= 12 && 1 <= t.day <= 31 && t.hour <= 23 && t.minute <= 59 && t.second <= 60
}

impl Info {
    /// `png_set_cICP`: the values are stored, but the chunk is valid only
    /// with matrix coefficients 0. Returns the warning otherwise.
    ///
    /// Verified (verus/theorems/IS1.md): stores `cicp`, and sets
    /// `INFO_CICP` exactly when no warning is returned.
    pub fn set_cicp(&mut self, cicp: Cicp) -> (r: Option<SetRefusal>)
        ensures
            r == if cicp.matrix_coefficients == 0 {
                None::<SetRefusal>
            } else {
                Some(SetRefusal::CicpMatrix)
            },
            *final(self) == (Info {
                cicp,
                valid: if cicp.matrix_coefficients == 0 {
                    old(self).valid | INFO_CICP
                } else {
                    old(self).valid
                },
                ..*old(self)
            }),
    {
        self.cicp = cicp;
        if !cicp_valid(&cicp) {
            return Some(SetRefusal::CicpMatrix);
        }
        self.valid |= INFO_CICP;
        None
    }

    /// `png_set_cLLI_fixed`: both light levels at most `PNG_UINT_31_MAX`, or
    /// nothing is stored.
    ///
    /// Verified (verus/theorems/IS1.md): the refusal leaves the info as it
    /// was; otherwise both levels are stored and `INFO_CLLI` set.
    pub fn set_clli(&mut self, max_cll: u32, max_fall: u32) -> (r: Result<(), SetRefusal>)
        ensures
            max_cll > 0x7fff_ffff || max_fall > 0x7fff_ffff ==> r == Err::<(), SetRefusal>(
                SetRefusal::ClliLevel,
            ) && *final(self) == *old(self),
            max_cll <= 0x7fff_ffff && max_fall <= 0x7fff_ffff ==> r == Ok::<(), SetRefusal>(())
                && *final(self) == (Info {
                max_cll,
                max_fall,
                valid: old(self).valid | INFO_CLLI,
                ..*old(self)
            }),
    {
        if max_cll > 0x7fff_ffff || max_fall > 0x7fff_ffff {
            return Err(SetRefusal::ClliLevel);
        }
        self.max_cll = max_cll;
        self.max_fall = max_fall;
        self.valid |= INFO_CLLI;
        Ok(())
    }

    /// `png_set_mDCV_fixed`. `xy` is white, red, green, blue, each x then y,
    /// as fixed-point values. Nothing is stored unless every value is in
    /// range.
    ///
    /// Verified (verus/theorems/IS1.md): the chromaticities are checked
    /// before the light levels; a refusal leaves the info as it was;
    /// otherwise each value is stored as `png_ITU_fixed_16` gives it and
    /// `INFO_MDCV` set.
    pub fn set_mdcv(&mut self, xy: [i32; 8], max_dl: u32, min_dl: u32) -> (r: Result<
        (),
        SetRefusal,
    >)
        ensures
            ({
                let all = forall|k: int| 0 <= k < 8 ==> (#[trigger] spec_itu_fixed_16(xy@[k])) is Some;
                &&& !all ==> r == Err::<(), SetRefusal>(SetRefusal::MdcvChromaticity) && *final(self)
                    == *old(self)
                &&& all && (max_dl > 0x7fff_ffff || min_dl > 0x7fff_ffff) ==> r == Err::<
                    (),
                    SetRefusal,
                >(SetRefusal::MdcvLevel) && *final(self) == *old(self)
                &&& all && max_dl <= 0x7fff_ffff && min_dl <= 0x7fff_ffff ==> r == Ok::<
                    (),
                    SetRefusal,
                >(()) && *final(self) == (Info {
                    mastering: Mastering {
                        white_x: spec_itu_fixed_16(xy@[0])->0,
                        white_y: spec_itu_fixed_16(xy@[1])->0,
                        red_x: spec_itu_fixed_16(xy@[2])->0,
                        red_y: spec_itu_fixed_16(xy@[3])->0,
                        green_x: spec_itu_fixed_16(xy@[4])->0,
                        green_y: spec_itu_fixed_16(xy@[5])->0,
                        blue_x: spec_itu_fixed_16(xy@[6])->0,
                        blue_y: spec_itu_fixed_16(xy@[7])->0,
                        max_dl,
                        min_dl,
                    },
                    valid: old(self).valid | INFO_MDCV,
                    ..*old(self)
                })
            }),
    {
        let wx = itu_fixed_16(xy[0]);
        let wy = itu_fixed_16(xy[1]);
        let rx = itu_fixed_16(xy[2]);
        let ry = itu_fixed_16(xy[3]);
        let gx = itu_fixed_16(xy[4]);
        let gy = itu_fixed_16(xy[5]);
        let bx = itu_fixed_16(xy[6]);
        let by = itu_fixed_16(xy[7]);
        // All eight at once (`&`, not `&&`): one branch, not eight.
        let all = wx.is_some() & wy.is_some() & rx.is_some() & ry.is_some() & gx.is_some()
            & gy.is_some() & bx.is_some() & by.is_some();
        if all {
            if max_dl > 0x7fff_ffff || min_dl > 0x7fff_ffff {
                return Err(SetRefusal::MdcvLevel);
            }
            self.mastering = Mastering {
                red_x: rx.unwrap_or(0),
                red_y: ry.unwrap_or(0),
                green_x: gx.unwrap_or(0),
                green_y: gy.unwrap_or(0),
                blue_x: bx.unwrap_or(0),
                blue_y: by.unwrap_or(0),
                white_x: wx.unwrap_or(0),
                white_y: wy.unwrap_or(0),
                max_dl,
                min_dl,
            };
            self.valid |= INFO_MDCV;
            Ok(())
        } else {
            proof {
                // One of the eight is None: the quantifier fails at it.
                if forall|k: int| 0 <= k < 8 ==> (#[trigger] spec_itu_fixed_16(xy@[k])) is Some {
                    assert(spec_itu_fixed_16(xy@[0]) is Some);
                    assert(spec_itu_fixed_16(xy@[1]) is Some);
                    assert(spec_itu_fixed_16(xy@[2]) is Some);
                    assert(spec_itu_fixed_16(xy@[3]) is Some);
                    assert(spec_itu_fixed_16(xy@[4]) is Some);
                    assert(spec_itu_fixed_16(xy@[5]) is Some);
                    assert(spec_itu_fixed_16(xy@[6]) is Some);
                    assert(spec_itu_fixed_16(xy@[7]) is Some);
                }
            }
            Err(SetRefusal::MdcvChromaticity)
        }
    }

    /// The number of entries `png_set_hIST` reads, or the warning when the
    /// palette's size does not allow a histogram.
    ///
    /// Verified (verus/theorems/IS1.md): the palette's size, from 1 to 256.
    pub fn hist_len(&self) -> (r: Result<usize, SetRefusal>)
        ensures
            r == if 1 <= self.num_palette <= 256 {
                Ok::<usize, SetRefusal>(self.num_palette as usize)
            } else {
                Err::<usize, SetRefusal>(SetRefusal::HistPalette)
            },
    {
        match hist_entries(self.num_palette) {
            Some(n) => Ok(n),
            None => Err(SetRefusal::HistPalette),
        }
    }

    /// `png_set_tRNS`. `alpha` says what the fence did with the alpha array:
    /// nothing (the application's pointer was NULL), copied it into two
    /// blocks, or found the count of no use. Returns the warning for samples
    /// out of range, if any, and the decoder's old alpha block, for the
    /// fence to free. The info's old one is already freed.
    pub fn set_trans(
        &mut self,
        working: &mut Working,
        alpha: TransAlpha,
        num_trans: i32,
        color: Option<Color16>,
    ) -> (r: (Option<SetRefusal>, Raw<u8>))
        ensures
            ({
                let a = spec_trans_alpha(*old(self), alpha);
                let num = if color is Some && num_trans == 0 {
                    1i32
                } else {
                    num_trans
                };
                &&& r.0 == match color {
                    Some(c) => if spec_trns_out_of_range(old(self).ihdr, c) {
                        Some(SetRefusal::TrnsSamples)
                    } else {
                        None::<SetRefusal>
                    },
                    None => None::<SetRefusal>,
                }
                &&& *final(self) == (Info {
                    trans_color: match color {
                        Some(c) => c,
                        None => a.trans_color,
                    },
                    num_trans: num as u16,
                    free_me: if num != 0 {
                        a.free_me | FREE_TRNS
                    } else {
                        a.free_me
                    },
                    valid: if num != 0 {
                        a.valid | INFO_TRNS
                    } else {
                        a.valid
                    },
                    ..a
                })
                &&& match alpha {
                    TransAlpha::Untouched => r.1.ptr == core::ptr::null_mut::<u8>() && r.1.len == 0
                        && *final(working) == *old(working),
                    TransAlpha::Copied { working: w, .. } => r.1 == old(working).trans_alpha
                        && *final(working) == (Working { trans_alpha: w, ..*old(working) }),
                    TransAlpha::Unusable => r.1 == old(working).trans_alpha && *final(working) == (
                    Working {
                        trans_alpha: Raw { ptr: core::ptr::null_mut::<u8>(), len: 0 },
                        ..*old(working)
                    }),
                }
            }),
    {
        let mut num = num_trans;
        let mut warning = None;
        let mut old: Raw<u8> = Raw::default();
        match alpha {
            TransAlpha::Untouched => {},
            TransAlpha::Copied { info, working: w } => {
                self.free_data(FREE_TRNS, 0);
                self.trans_alpha = info;
                self.free_me |= FREE_TRNS;
                self.valid |= INFO_TRNS;
                old = w;
                core::mem::swap(&mut working.trans_alpha, &mut old);
            },
            TransAlpha::Unusable => {
                self.free_data(FREE_TRNS, 0);
                core::mem::swap(&mut working.trans_alpha, &mut old);
            },
        }
        if let Some(color) = color {
            if self.ihdr.bit_depth < 16 {
                let bd = self.ihdr.bit_depth;
                proof {
                    assert(1u32 << bd >= 1) by (bit_vector)
                        requires
                            bd < 16,
                    ;
                }
                let max = (1u32 << bd) - 1;
                let bad = (self.ihdr.color_type == 0 && color.gray as u32 > max) || (
                self.ihdr.color_type == 2 && (color.red as u32 > max || color.green as u32 > max
                    || color.blue as u32 > max));
                if bad {
                    warning = Some(SetRefusal::TrnsSamples);
                }
            }
            self.trans_color = color;
            if num == 0 {
                num = 1;
            }
        }
        // `(png_uint_16)num_trans`: the low 16 bits, as C's conversion.
        #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
        let n = num as u16;
        self.num_trans = n;
        if num != 0 {
            self.free_me |= FREE_TRNS;
            self.valid |= INFO_TRNS;
        }
        (warning, old)
    }

    /// `png_set_tIME`: a time the standard does not allow is ignored.
    ///
    /// Verified (verus/theorems/IS1.md): the refusal leaves the info as it
    /// was; otherwise the time is stored and `INFO_TIME` set.
    pub fn set_time(&mut self, t: Time) -> (r: Result<(), SetRefusal>)
        ensures
            !spec_time_valid(t) ==> r == Err::<(), SetRefusal>(SetRefusal::TimeValue)
                && *final(self) == *old(self),
            spec_time_valid(t) ==> r == Ok::<(), SetRefusal>(()) && *final(self) == (Info {
                mod_time: t,
                valid: old(self).valid | INFO_TIME,
                ..*old(self)
            }),
    {
        if t.month == 0 || t.month > 12 || t.day == 0 || t.day > 31 || t.hour > 23 || t.minute > 59
            || t.second > 60 {
            return Err(SetRefusal::TimeValue);
        }
        self.mod_time = t;
        self.valid |= INFO_TIME;
        Ok(())
    }
}

} // verus!

impl Info {
    /// The checks `png_set_PLTE` makes before it reads the application's
    /// array (`plte_check`, verified), as the refusal the C API raises.
    /// `has_palette` is whether the pointer is non-NULL.
    pub fn check_plte(
        &self,
        num_palette: i32,
        has_palette: bool,
        empty_plte_permitted: bool,
    ) -> Result<(), Refused> {
        plte_check(
            self.ihdr.color_type,
            self.ihdr.bit_depth,
            num_palette,
            has_palette,
            empty_plte_permitted,
        )
        .map_err(PlteRefusal::refused)
    }
}

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn matches_srgb_is_png_out_of_range_on_every_value() {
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
        assert!(matches_srgb(&srgb));
        assert!(!matches_srgb(&Chromaticities::default()));
        // Each field at the edges of its range: ideal - 1000 and ideal +
        // 1000 match, one past either does not (png.c's PNG_OUT_OF_RANGE).
        let fields: [fn(&mut Chromaticities) -> &mut i32; 8] = [
            |c| &mut c.white_x,
            |c| &mut c.white_y,
            |c| &mut c.red_x,
            |c| &mut c.red_y,
            |c| &mut c.green_x,
            |c| &mut c.green_y,
            |c| &mut c.blue_x,
            |c| &mut c.blue_y,
        ];
        for field in fields {
            for (delta, want) in [(-1001, false), (-1000, true), (1000, true), (1001, false)] {
                let mut c = srgb;
                *field(&mut c) += delta;
                assert_eq!(matches_srgb(&c), want, "{c:?}");
            }
            for extreme in [i32::MIN, i32::MAX] {
                let mut c = srgb;
                *field(&mut c) = extreme;
                assert!(!matches_srgb(&c));
            }
        }
    }

    // The setters with their refusals as upstream's text, so the tests
    // below check the messages themselves.
    fn clli(i: &mut Info, cll: u32, fall: u32) -> Result<(), &'static CStr> {
        i.set_clli(cll, fall).map_err(SetRefusal::text)
    }

    fn mdcv(i: &mut Info, xy: [i32; 8], max: u32, min: u32) -> Result<(), &'static CStr> {
        i.set_mdcv(xy, max, min).map_err(SetRefusal::text)
    }

    fn pcal(kind: i32, n: i32, params: &[Option<&[u8]>]) -> Result<(), &'static CStr> {
        check_pcal(kind, n, params).map_err(SetRefusal::text)
    }

    fn scal(unit: i32, width: &[u8], height: &[u8]) -> Result<(), &'static CStr> {
        Scal::check(unit, width, height).map_err(SetRefusal::text)
    }

    fn indexed(bit_depth: u8) -> Info {
        Info {
            ihdr: Ihdr {
                color_type: 3,
                bit_depth,
                width: 1,
                height: 1,
                ..Ihdr::default()
            },
            ..Info::default()
        }
    }

    fn rgb8() -> Info {
        Info {
            ihdr: Ihdr {
                color_type: 2,
                bit_depth: 8,
                width: 1,
                height: 1,
                ..Ihdr::default()
            },
            ..Info::default()
        }
    }

    /// `plte_check` for the info's header, with the refusal `png_set_PLTE`
    /// raises.
    fn check(i: &Info, n: i32, has: bool, empty: bool) -> Result<(), Refused> {
        plte_check(i.ihdr.color_type, i.ihdr.bit_depth, n, has, empty).map_err(PlteRefusal::refused)
    }

    #[test]
    fn plte_length_checks() {
        let i = indexed(2);
        assert_eq!(check(&i, 4, true, false), Ok(()));
        assert_eq!(
            check(&i, 5, true, false),
            Err(Refused::Error(c"Invalid palette length"))
        );
        assert_eq!(
            check(&i, -1, true, false),
            Err(Refused::Error(c"Invalid palette length"))
        );
        // Outside an indexed image a bad length only warns.
        let g = rgb8();
        assert_eq!(check(&g, 256, true, false), Ok(()));
        assert_eq!(
            check(&g, 257, true, false),
            Err(Refused::Warning(c"Invalid palette length"))
        );
        // A count without an array, and an empty palette unless permitted.
        assert_eq!(
            check(&i, 2, false, false),
            Err(Refused::Error(c"Invalid palette"))
        );
        assert_eq!(
            check(&i, 0, false, false),
            Err(Refused::Error(c"Invalid palette"))
        );
        assert_eq!(check(&i, 0, false, true), Ok(()));
        // CVE-2015-8126: a 4-bit image takes at most 16 entries.
        assert!(check(&indexed(4), 16, true, false).is_ok());
        assert_eq!(
            check(&indexed(4), 256, true, false),
            Err(Refused::Error(c"Invalid palette length"))
        );
        // A bit depth the shift cannot take allows no entries.
        assert_eq!(
            check(&indexed(32), 1, true, false),
            Err(Refused::Error(c"Invalid palette length"))
        );
    }

    #[test]
    fn plte_counts_follow_the_bit_depth() {
        // CVE-2015-8126: a 256-entry PLTE in a 4-bit image keeps 16.
        assert_eq!(plte_count(true, 4, 768), 16);
        assert_eq!(plte_count(true, 1, 6), 2);
        assert_eq!(plte_count(true, 1, 9), 2);
        assert_eq!(plte_count(true, 8, 768), 256);
        assert_eq!(plte_count(false, 2, 768), 256);
        assert_eq!(plte_count(false, 8, 30), 10);
        // Past what the handler reads, the count still stops at 256.
        assert_eq!(plte_count(false, 8, u32::MAX), 256);
        assert_eq!(plte_count(true, 16, 3000), 256);
    }

    #[test]
    fn a_palette_from_rgb_is_black_past_its_entries() {
        let mut rgb = [0u8; 768];
        for (k, b) in rgb.iter_mut().enumerate() {
            *b = u8::try_from(k % 251).unwrap() + 1;
        }
        let p = palette_from_rgb(&rgb, 2);
        assert_eq!(
            (p[0], p[1]),
            (
                Color {
                    red: 1,
                    green: 2,
                    blue: 3
                },
                Color {
                    red: 4,
                    green: 5,
                    blue: 6
                }
            )
        );
        assert!(p[2..].iter().all(|c| *c == Color::default()));
        assert_eq!(palette_from_rgb(&rgb, 1000)[255].red, rgb[765]);
    }

    #[test]
    fn a_palette_copy_keeps_at_most_256() {
        let long = [Color {
            red: 9,
            green: 9,
            blue: 9,
        }; 300];
        let (copy, n) = palette_copy(&long);
        assert_eq!(n, 256);
        assert!(copy.iter().all(|c| c.red == 9));
        let (copy, n) = palette_copy(&long[..3]);
        assert_eq!(n, 3);
        assert_eq!(copy[3], Color::default());
    }

    #[test]
    fn hist_entries_need_a_palette_of_1_to_256() {
        assert_eq!(hist_entries(0), None);
        assert_eq!(hist_entries(1), Some(1));
        assert_eq!(hist_entries(256), Some(256));
        assert_eq!(hist_entries(257), None);
    }

    /// A block standing in for what the fence allocates.
    fn fake<T>(backing: &mut Vec<T>) -> Raw<T> {
        Raw {
            ptr: backing.as_mut_ptr(),
            len: backing.len(),
        }
    }

    #[test]
    fn install_plte_records_both_blocks_and_returns_the_old_working_one() {
        let mut i = indexed(8);
        let mut w = Working::default();
        let (mut a, mut b) = (vec![Color::default(); 256], vec![Color::default(); 256]);
        let old = i.install_plte(&mut w, fake(&mut a), fake(&mut b), 2);
        assert!(old.is_null());
        assert_eq!((i.num_palette, w.num_palette), (2, 2));
        assert_eq!(i.valid & INFO_PLTE, INFO_PLTE);
        assert_eq!(i.free_me & FREE_PLTE, FREE_PLTE);
        assert_eq!(i.palette.ptr, a.as_mut_ptr());
        assert_eq!(w.palette.ptr, b.as_mut_ptr());
        // The second palette hands back the decoder's first block.
        let (mut c, mut d) = (vec![Color::default(); 256], vec![Color::default(); 256]);
        // The fence frees the info's palette and the core forgets it.
        i.palette = Raw::NONE;
        let old = i.install_plte(&mut w, fake(&mut c), fake(&mut d), 3);
        assert_eq!(old.ptr, b.as_mut_ptr());
        assert_eq!(w.palette.ptr, d.as_mut_ptr());
    }

    #[test]
    fn free_data_clears_the_palette_once_the_fence_took_it() {
        let mut i = indexed(8);
        let mut a = vec![Color::default(); 256];
        i.palette = fake(&mut a);
        i.valid |= INFO_PLTE;
        // Not in free_me: the application owns it, so nothing is freed.
        i.free_data(FREE_PLTE, 0);
        assert!(!i.palette.is_null());
        assert_eq!(i.valid & INFO_PLTE, INFO_PLTE);
        // The fence takes what the info owns, then the core forgets it.
        i.free_me |= FREE_PLTE;
        i.palette = Raw::NONE;
        i.free_data(FREE_PLTE, 0);
        assert_eq!(i.valid & INFO_PLTE, 0);
        assert_eq!(i.free_me & FREE_PLTE, 0);
        assert_eq!(i.num_palette, 0);
    }

    #[test]
    fn free_data_keeps_the_multiple_item_flags_for_one_item() {
        let mut i = indexed(8);
        i.free_me = FREE_MUL | FREE_PLTE;
        i.free_data(FREE_MUL | FREE_PLTE, 3);
        // With an index the multiple-item flags stay set.
        assert_eq!(i.free_me, FREE_MUL);
        i.free_data(FREE_MUL, -1);
        assert_eq!(i.free_me, 0);
    }

    #[test]
    fn hist_needs_a_palette() {
        let mut i = indexed(8);
        assert_eq!(
            i.hist_len().map_err(SetRefusal::text),
            Err(c"Invalid palette size, hIST allocation skipped")
        );
        i.num_palette = 3;
        assert_eq!(i.hist_len(), Ok(3));
        let mut h = vec![0u16; 256];
        i.install_hist(fake(&mut h));
        assert_eq!(i.hist.ptr, h.as_mut_ptr());
        assert_eq!(i.valid & INFO_HIST, INFO_HIST);
        assert_eq!(i.free_me & FREE_HIST, FREE_HIST);
    }

    #[test]
    fn set_trans_records_the_blocks_and_returns_the_old_working_one() {
        let mut i = indexed(8);
        let mut w = Working::default();
        let (mut a, mut b) = (vec![0xffu8; 256], vec![0xffu8; 256]);
        let alpha = TransAlpha::Copied {
            info: fake(&mut a),
            working: fake(&mut b),
        };
        let (warn, old) = i.set_trans(&mut w, alpha, 2, None);
        assert_eq!(warn, None);
        assert!(old.is_null());
        assert_eq!(i.trans_alpha.ptr, a.as_mut_ptr());
        assert_eq!(w.trans_alpha.ptr, b.as_mut_ptr());
        assert_eq!(i.num_trans, 2);
        assert_eq!(i.valid & INFO_TRNS, INFO_TRNS);
        // A count that is no use drops the decoder's copy (returned) and
        // the info's (already taken by the fence).
        i.trans_alpha = Raw::NONE;
        let (_, old) = i.set_trans(&mut w, TransAlpha::Unusable, 0, None);
        assert_eq!(old.ptr, b.as_mut_ptr());
        assert!(w.trans_alpha.is_null());
        assert_eq!(i.num_trans, 0);
        assert_eq!(i.valid & INFO_TRNS, 0);
    }

    #[test]
    fn trans_gray_at_the_bit_depth_maximum_is_in_range() {
        let mut i = Info {
            ihdr: Ihdr {
                color_type: 0,
                bit_depth: 4,
                width: 1,
                height: 1,
                ..Ihdr::default()
            },
            ..Info::default()
        };
        let mut w = Working::default();
        let at = Color16 {
            gray: 15,
            ..Color16::default()
        };
        let over = Color16 {
            gray: 16,
            ..Color16::default()
        };
        assert_eq!(
            i.set_trans(&mut w, TransAlpha::Untouched, 0, Some(at)).0,
            None
        );
        assert_eq!(
            i.set_trans(&mut w, TransAlpha::Untouched, 0, Some(over)).0,
            Some(SetRefusal::TrnsSamples)
        );
    }

    #[test]
    fn trans_color_counts_as_one_entry_and_warns_out_of_range() {
        let mut i = rgb8();
        let mut w = Working::default();
        let ok = Color16 {
            red: 255,
            green: 0,
            blue: 0,
            ..Color16::default()
        };
        assert_eq!(
            i.set_trans(&mut w, TransAlpha::Untouched, 0, Some(ok)).0,
            None
        );
        assert_eq!(i.num_trans, 1);
        assert_eq!(i.trans_color, ok);
        let bad = Color16 { red: 256, ..ok };
        assert_eq!(
            i.set_trans(&mut w, TransAlpha::Untouched, 0, Some(bad))
                .0
                .map(SetRefusal::text),
            Some(c"tRNS chunk has out-of-range samples for bit_depth")
        );
        // The value is stored anyway.
        assert_eq!(i.trans_color, bad);
        // Without an alpha array or a colour the count is the caller's.
        i.set_trans(&mut w, TransAlpha::Untouched, 0, None);
        assert_eq!(i.num_trans, 0);
    }

    #[test]
    fn time_validation() {
        let mut i = rgb8();
        let t = Time {
            pad: 0,
            year: 2026,
            month: 11,
            day: 4,
            hour: 23,
            minute: 59,
            second: 60,
        };
        assert_eq!(i.set_time(t), Ok(()));
        assert_eq!(i.mod_time, t);
        for bad in [
            Time { month: 0, ..t },
            Time { month: 13, ..t },
            Time { day: 0, ..t },
            Time { day: 32, ..t },
            Time { hour: 24, ..t },
            Time { minute: 60, ..t },
            Time { second: 61, ..t },
        ] {
            assert_eq!(
                i.set_time(bad).map_err(SetRefusal::text),
                Err(c"Ignoring invalid time value")
            );
        }
        assert_eq!(i.mod_time, t);
    }

    #[test]
    fn simple_colour_chunks_set_their_valid_bits() {
        let mut i = rgb8();
        i.set_gamma(45455);
        i.set_srgb(1);
        i.set_chrm(Chromaticities {
            white_x: 31270,
            white_y: 32900,
            ..Chromaticities::default()
        });
        assert_eq!(i.valid, INFO_GAMA | INFO_SRGB | INFO_CHRM);
        assert_eq!(
            (i.gamma, i.rendering_intent, i.chrm.white_x),
            (45455, 1, 31270)
        );
    }

    #[test]
    fn cicp_with_matrix_coefficients_is_stored_but_not_valid() {
        let mut i = rgb8();
        let ok = Cicp {
            colour_primaries: 1,
            transfer_function: 13,
            matrix_coefficients: 0,
            video_full_range_flag: 1,
        };
        assert_eq!(i.set_cicp(ok), None);
        assert_eq!(i.valid & INFO_CICP, INFO_CICP);
        i.valid = 0;
        let bad = Cicp {
            matrix_coefficients: 9,
            ..ok
        };
        assert_eq!(
            i.set_cicp(bad).map(SetRefusal::text),
            Some(c"Invalid cICP matrix coefficients")
        );
        assert_eq!(i.valid & INFO_CICP, 0);
        assert_eq!(i.cicp, bad);
    }

    #[test]
    fn clli_limits() {
        let mut i = rgb8();
        assert_eq!(clli(&mut i, 0x7fff_ffff, 0), Ok(()));
        assert_eq!(
            clli(&mut i, 0x8000_0000, 1),
            Err(c"cLLI light level exceeds PNG limit")
        );
        assert_eq!(
            clli(&mut i, 1, 0x8000_0000),
            Err(c"cLLI light level exceeds PNG limit")
        );
        assert_eq!((i.max_cll, i.max_fall), (0x7fff_ffff, 0));
    }

    #[test]
    fn mdcv_halves_on_store_and_doubles_on_read() {
        let mut i = rgb8();
        let xy = [31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000];
        assert_eq!(mdcv(&mut i, xy, 10_000_000, 1), Ok(()));
        assert_eq!(i.mastering.white_x, 15635);
        assert_eq!(i.mdcv_fixed(), xy);
        // An odd value loses its last unit, as in upstream.
        assert_eq!(mdcv(&mut i, [31271, 0, 0, 0, 0, 0, 0, 0], 0, 0), Ok(()));
        assert_eq!(i.mdcv_fixed()[0], 31270);
    }

    #[test]
    fn mdcv_stores_nothing_unless_every_value_is_in_range() {
        let mut i = rgb8();
        let good = [31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000];
        mdcv(&mut i, good, 5, 6).unwrap();
        let before = i.mastering;
        let mut bad = good;
        bad[3] = -2;
        assert_eq!(
            mdcv(&mut i, bad, 1, 1),
            Err(c"mDCV chromaticities outside representable range")
        );
        bad[3] = 131_072; // 65536 after halving
        assert_eq!(
            mdcv(&mut i, bad, 1, 1),
            Err(c"mDCV chromaticities outside representable range")
        );
        assert_eq!(
            mdcv(&mut i, good, 0x8000_0000, 1),
            Err(c"mDCV display light level exceeds PNG limit")
        );
        assert_eq!(i.mastering, before);
        // Each of the eight positions is checked: an invalid value at any
        // one of them refuses the call and stores nothing.
        for k in 0..8 {
            for v in [-2, 131_072] {
                let mut one = good;
                one[k] = v;
                assert_eq!(
                    mdcv(&mut i, one, 1, 1),
                    Err(c"mDCV chromaticities outside representable range"),
                    "position {k}, value {v}"
                );
                assert_eq!(i.mastering, before, "position {k}, value {v}");
            }
        }
        // -1 halves to 0 in C, so it is accepted.
        let mut edge = good;
        edge[0] = -1;
        assert_eq!(mdcv(&mut i, edge, 1, 1), Ok(()));
    }

    #[test]
    fn the_reported_iccp_length_is_the_profiles_first_four_bytes() {
        assert_eq!(iccp_reported_len(&[]), 0);
        assert_eq!(iccp_reported_len(&[0, 0, 1, 0, 7, 7]), 256);
        assert_eq!(iccp_reported_len(&[1, 2]), 0x0102_0000);
        assert_eq!(iccp_reported_len(&[0xff; 4]), u32::MAX);
    }

    #[test]
    fn iccp_reports_the_length_in_the_profile_header() {
        assert_eq!(iccp_reported_len(&[]), 0);
        let mut profile = vec![0, 0, 1, 0];
        profile.extend_from_slice(&[7; 10]);
        assert_eq!(iccp_reported_len(&profile), 256);
        // A short profile reads as if padded with zeros.
        assert_eq!(iccp_reported_len(&[1, 2]), 0x0102_0000);
    }

    #[test]
    fn iccp_is_recorded_and_cleared_with_its_valid_bit() {
        let mut i = rgb8();
        let (mut name, mut profile) = (b"x\0".to_vec(), vec![1u8, 2]);
        i.store_iccp(Iccp {
            name: fake(&mut name),
            profile: fake(&mut profile),
        });
        assert_eq!(i.valid & INFO_ICCP, INFO_ICCP);
        assert_eq!(i.free_me & FREE_ICCP, FREE_ICCP);
        // The fence takes the chunk, then the core forgets it.
        i.iccp = None;
        i.free_data(FREE_ICCP, 0);
        assert_eq!(i.valid & INFO_ICCP, 0);
        assert_eq!(i.free_me & FREE_ICCP, 0);
    }

    #[test]
    fn exif_is_recorded_and_cleared_with_its_valid_bit() {
        let mut i = rgb8();
        let mut data = vec![1u8, 2, 3];
        i.store_exif(fake(&mut data));
        assert_eq!(i.valid & INFO_EXIF, INFO_EXIF);
        assert_eq!(i.exif.ptr, data.as_mut_ptr());
        i.exif = Raw::NONE;
        i.free_data(FREE_EXIF, 0);
        assert_eq!(i.valid & INFO_EXIF, 0);
    }

    #[test]
    fn free_data_clears_the_flags_of_the_tables_the_fence_freed() {
        let mut i = rgb8();
        i.free_me |= FREE_TEXT | FREE_SPLT | FREE_UNKN;
        i.valid |= INFO_SPLT;
        i.free_data(FREE_TEXT | FREE_SPLT | FREE_UNKN, -1);
        assert_eq!(i.valid & INFO_SPLT, 0);
        assert_eq!(i.free_me, 0);
    }

    /// Freeing one sPLT palette (an index) keeps the sPLT valid bit and the
    /// table's ownership, as upstream's `png_free_data` does; only -1 clears
    /// them.
    #[test]
    fn freeing_one_splt_entry_keeps_the_valid_bit() {
        let mut i = rgb8();
        i.free_me |= FREE_SPLT;
        i.valid |= INFO_SPLT;
        i.free_data(FREE_SPLT, 0);
        assert_eq!(i.valid & INFO_SPLT, INFO_SPLT);
        assert_eq!(i.free_me & FREE_SPLT, FREE_SPLT);
        i.free_data(FREE_SPLT, -1);
        assert_eq!(i.valid & INFO_SPLT, 0);
        assert_eq!(i.free_me & FREE_SPLT, 0);
    }

    #[test]
    fn pcal_checks_run_in_upstreams_order() {
        let ok: &[Option<&[u8]>] = &[Some(b"1.5"), Some(b"-2e3")];
        assert_eq!(pcal(0, 2, ok), Ok(()));
        assert_eq!(pcal(3, 0, &[]), Ok(()));
        assert_eq!(pcal(4, 0, &[]), Err(c"Invalid pCAL equation type"));
        assert_eq!(pcal(-1, 0, &[]), Err(c"Invalid pCAL equation type"));
        assert_eq!(pcal(0, 256, &[]), Err(c"Invalid pCAL parameter count"));
        assert_eq!(pcal(0, -1, &[]), Err(c"Invalid pCAL parameter count"));
        // The type is judged before the count.
        assert_eq!(pcal(9, 999, &[]), Err(c"Invalid pCAL equation type"));
        let bad: &[Option<&[u8]>] = &[Some(b"1"), Some(b"x")];
        assert_eq!(pcal(0, 2, bad), Err(c"Invalid format for pCAL parameter"));
        let null: &[Option<&[u8]>] = &[None];
        assert_eq!(pcal(0, 1, null), Err(c"Invalid format for pCAL parameter"));
    }

    fn a_pcal() -> Pcal {
        Pcal {
            purpose: Raw::NONE,
            units: Raw::NONE,
            x0: 0,
            x1: 1,
            kind: 0,
            nparams: 0,
            table: Raw::NONE,
        }
    }

    #[test]
    fn storing_pcal_sets_the_flags_and_free_data_clears_them() {
        let mut i = rgb8();
        i.store_pcal(a_pcal());
        assert_eq!(i.valid & INFO_PCAL, INFO_PCAL);
        assert_eq!(i.free_me & FREE_PCAL, FREE_PCAL);
        i.pcal = None;
        i.free_data(FREE_PCAL, -1);
        assert_eq!(i.valid & INFO_PCAL, 0);
        assert_eq!(i.free_me & FREE_PCAL, 0);
    }

    #[test]
    fn free_data_leaves_pcal_alone_without_ownership() {
        let mut i = rgb8();
        i.pcal = Some(a_pcal());
        i.valid |= INFO_PCAL;
        i.free_data(FREE_PCAL, -1);
        assert!(i.pcal.is_some());
        assert_eq!(i.valid & INFO_PCAL, INFO_PCAL);
    }

    #[test]
    fn scal_checks_run_in_upstreams_order() {
        assert!(scal(1, b"1.5", b"2").is_ok());
        assert!(scal(2, b"1e3", b"+.5").is_ok());
        assert_eq!(scal(0, b"1", b"1"), Err(c"Invalid sCAL unit"));
        assert_eq!(scal(3, b"x", b"x"), Err(c"Invalid sCAL unit"));
        assert_eq!(scal(1, b"", b"1"), Err(c"Invalid sCAL width"));
        assert_eq!(scal(1, b"-1", b"1"), Err(c"Invalid sCAL width"));
        assert_eq!(scal(1, b"1x", b"1"), Err(c"Invalid sCAL width"));
        assert_eq!(scal(1, b"1", b""), Err(c"Invalid sCAL height"));
        assert_eq!(scal(1, b"1", b"-1"), Err(c"Invalid sCAL height"));
        // The width is judged before the height.
        assert_eq!(scal(1, b"", b""), Err(c"Invalid sCAL width"));
    }

    #[test]
    fn storing_scal_sets_the_flags_and_free_data_clears_them() {
        let mut i = rgb8();
        let scal = Scal {
            unit: 2,
            width: Raw::NONE,
            height: Raw::NONE,
        };
        i.store_scal(scal);
        assert_eq!(i.scal.unwrap().unit, 2);
        assert_eq!(i.valid & INFO_SCAL, INFO_SCAL);
        i.scal = None;
        i.free_data(FREE_SCAL, -1);
        assert_eq!(i.valid & INFO_SCAL, 0);
        assert_eq!(i.free_me & FREE_SCAL, 0);
    }

    #[test]
    fn owned_rows_are_taken_then_forgotten_by_free_data() {
        let mut i = rgb8();
        let mut row = [0u8; 7];
        let mut table = [row.as_mut_ptr(), std::ptr::null_mut()];
        i.store_owned_rows(table.as_mut_ptr(), 2);
        assert_eq!(i.free_me & FREE_ROWS, FREE_ROWS);
        i.valid |= INFO_IDAT;
        // Not named, not taken.
        assert!(i.take_owned_rows(FREE_TEXT).is_none());
        assert_eq!(i.take_owned_rows(FREE_ROWS), Some((table.as_mut_ptr(), 2)));
        assert!(i.row_pointers.0.is_null() && i.take_owned_rows(FREE_ROWS).is_none());
        i.free_data(FREE_ROWS, 0);
        assert_eq!(i.valid & INFO_IDAT, 0);
        assert_eq!(i.free_me & FREE_ROWS, 0);
    }

    #[test]
    fn free_data_leaves_rows_the_application_gave() {
        let mut i = rgb8();
        let mut row = [0u8; 4];
        let mut table = [row.as_mut_ptr()];
        i.row_pointers = RowPointers(table.as_mut_ptr());
        i.valid |= INFO_IDAT;
        i.free_data(FREE_ROWS, 0);
        assert!(!i.row_pointers.0.is_null());
        assert_eq!(i.valid & INFO_IDAT, INFO_IDAT);
    }

    #[test]
    fn the_c_structs_have_libpngs_sizes() {
        assert_eq!(size_of::<Color>(), 3);
        assert_eq!(size_of::<Color16>(), 10);
        assert_eq!(size_of::<Color8>(), 5);
        assert_eq!(size_of::<Time>(), 8);
    }

    #[test]
    fn grayscale_palette_is_the_fences() {
        // The fence's earlier match in png_build_grayscale_palette, and its
        // levels.
        let c_shape = |bit_depth: i32| match bit_depth {
            1 => (2usize, 0xffu32),
            2 => (4, 0x55),
            4 => (16, 0x11),
            8 => (256, 1),
            _ => (0, 0),
        };
        for bit_depth in (-20..=40).chain([i32::MIN, i32::MAX]) {
            let (count, inc) = grayscale_palette(bit_depth);
            assert_eq!((count, inc), c_shape(bit_depth), "{bit_depth}");
            let n = u32::try_from(count).unwrap();
            let levels: Vec<u32> = (0..n).map(|i| i * inc).collect();
            if count > 0 {
                assert_eq!((levels[0], levels[count - 1]), (0, 255));
                assert!(levels.windows(2).all(|w| w[0] < w[1]));
            }
        }
    }

    #[test]
    fn version_step_is_the_fences() {
        // The fence's earlier body of lifecycle::version_matches' loop, for
        // one byte: Some(matched) to return, None to go on.
        fn fence(theirs: u8, ours: u8, dots: &mut u32) -> Option<bool> {
            if theirs != ours {
                return Some(false);
            }
            if theirs == b'.' {
                *dots += 1;
            }
            if *dots >= 2 || theirs == 0 || ours == 0 {
                return Some(true);
            }
            None
        }
        for dots in 0..2u32 {
            for theirs in 0..=255u8 {
                for ours in 0..=255u8 {
                    let mut d = dots;
                    let want = match fence(theirs, ours, &mut d) {
                        Some(false) => VersionStep::Mismatch,
                        Some(true) => VersionStep::Match,
                        None => VersionStep::Next(d),
                    };
                    assert_eq!(version_step(theirs, ours, dots), want);
                }
            }
        }
        // Whole strings against "1.6.59".
        let walk = |theirs: &[u8]| {
            let ours = b"1.6.59\0";
            let mut dots = 0;
            let mut i = 0;
            loop {
                match version_step(theirs[i], ours[i], dots) {
                    VersionStep::Mismatch => return false,
                    VersionStep::Match => return true,
                    VersionStep::Next(d) => dots = d,
                }
                i += 1;
            }
        };
        for (s, m) in [
            (&b"1.6.59\0"[..], true),
            (b"1.6.0\0", true),
            (b"1.6.\0", true),
            (b"1.6\0", false),
            (b"1.5.59\0", false),
            (b"1.60.0\0", false),
            (b"\0", false),
            (b"1.6.59.1\0", true),
        ] {
            assert_eq!(walk(s), m, "{s:?}");
        }
    }

    #[test]
    fn mismatch_message_is_upstreams_text_cut_to_127() {
        // The fence's earlier build: every byte past 127 dropped.
        fn fence(user: &[u8], ver: &[u8]) -> Vec<u8> {
            let mut m = Vec::new();
            for part in [
                &b"Application built with libpng-"[..],
                user,
                b" but running with ",
                ver,
            ] {
                for &b in part {
                    if m.len() < 127 {
                        m.push(b);
                    }
                }
            }
            m.push(0);
            m
        }
        assert_eq!(
            &*mismatch_message(b"2.0.0", b"1.6.59"),
            b"Application built with libpng-2.0.0 but running with 1.6.59\0"
        );
        let long = [b'x'; 300];
        for n in 0..=long.len() {
            for ver in [&b""[..], b"1.6.59", &long[..n]] {
                let m = mismatch_message(&long[..n], ver);
                assert_eq!(&*m, &fence(&long[..n], ver)[..], "{n}");
                assert!(m.len() <= 128);
            }
        }
        // The fence reads at most USER_VERSION_ROOM bytes: the prefix and
        // they fill the message, and nothing of ours is left.
        let m = mismatch_message(&long[..USER_VERSION_ROOM], b"1.6.59");
        assert_eq!(m.len(), 128);
        assert!(m[30..127].iter().all(|&b| b == b'x'));
        assert_eq!(m[127], 0);
    }
}
