//! Reading the data of the simple chunks: what a chunk's bytes mean, and
//! when a handler refuses them.
//!
//! The fence reads the bytes (and the CRC); these functions judge them.
//! A refusal (`Invalid`) is what upstream raises as a benign error: the
//! chunk is dropped and, unless the application made benign errors fatal,
//! the stream carries on.
//!
//! Upstream: the `png_handle_*` functions in pngrutil.c.

use std::ffi::CStr;

use vstd::prelude::*;

use crate::chunk::be32 as be32_at;
#[cfg(verus_keep_ghost)]
use crate::chunk::spec_be32;
use crate::chunk::uint_31;
use crate::fp::{self, Scan};
use crate::ihdr::Ihdr;
use crate::info::{Color, Color8, Color16, Time};
use crate::stored::SpltEntry;

/// A chunk refused; the text is the benign error's message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Invalid(pub &'static CStr);

impl BadValue {
    /// The benign error upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(c"invalid")
    }
}

impl Refusal {
    /// The benign error upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(match self {
            Refusal::Invalid => c"invalid",
            Refusal::OutOfPlace => c"out of place",
            Refusal::WithAlpha => c"invalid with alpha channel",
            Refusal::BadIndex => c"invalid index",
            Refusal::BadGray => c"invalid gray level",
            Refusal::BadColor => c"invalid color",
        })
    }
}

verus! {

/// What the handlers need to know about the image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    pub color_type: u8,
    pub bit_depth: u8,
    pub channels: u8,
    /// A PLTE chunk has been read.
    pub have_plte: bool,
    /// The palette's size in the png_struct.
    pub num_palette: u16,
}

/// `PNG_COLOR_TYPE_PALETTE`.
pub const PALETTE: u8 = 3;

/// `PNG_COLOR_MASK_COLOR`.
pub const COLOR_MASK: u8 = 2;

const MAX_PALETTE_U32: u32 = 256;

impl Image {
    /// The image is palette-coloured.
    pub open spec fn spec_is_palette(self) -> bool {
        self.color_type == PALETTE
    }

    /// The image's colour type has the colour bit.
    pub open spec fn spec_has_color(self) -> bool {
        self.color_type & COLOR_MASK != 0
    }

    fn is_palette(&self) -> (r: bool)
        ensures
            r == self.spec_is_palette(),
    {
        self.color_type == PALETTE
    }

    fn has_color(&self) -> (r: bool)
        ensures
            r == self.spec_has_color(),
    {
        self.color_type & COLOR_MASK != 0
    }
}

/// Why a colour-dependent decoder refused a chunk (`invalid` gives the
/// message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Invalid,
    OutOfPlace,
    WithAlpha,
    BadIndex,
    BadGray,
    BadColor,
}

} // verus!

verus! {

/// A value a fixed-layout decoder refused (`invalid` gives the message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadValue;

/// The big-endian `u16` in the two bytes of `s` from `i`, as
/// `u16::from_be_bytes` reads them.
pub open spec fn spec_be16(s: Seq<u8>, i: int) -> u16 {
    ((s[i] as u16) << 8u16) | (s[i + 1] as u16)
}

/// The big-endian `u16` in the first two bytes of `b`.
// Inline, as the `from_be_bytes` form was: the C API's handlers read
// most of their fields through these.
#[inline]
pub fn be16(b: &[u8]) -> (r: u16)
    requires
        2 <= b.len(),
    ensures
        r == spec_be16(b@, 0),
        r as int == b@[0] as int * 256 + b@[1] as int,
{
    let r = ((b[0] as u16) << 8) | (b[1] as u16);
    proof {
        let (h, l) = (b@[0], b@[1]);
        assert((((h as u16) << 8u16) | (l as u16)) as int == h as int * 256 + l as int)
            by (bit_vector);
    }
    r
}

/// The big-endian `u32` in the first four bytes of `b`.
#[inline]
pub fn be32(b: &[u8]) -> (r: u32)
    requires
        4 <= b.len(),
    ensures
        r == spec_be32(b@, 0),
{
    be32_at(b, 0)
}

/// The two's-complement reading of the 32 bits of `u`.
pub open spec fn spec_i32_of(u: u32) -> int {
    if u < 0x8000_0000 {
        u as int
    } else {
        u as int - 0x1_0000_0000
    }
}

/// `u` as an `i32`, bit for bit.
#[allow(clippy::cast_possible_wrap)]  // each cast is of a value below 2^31
const fn to_i32(u: u32) -> (r: i32)
    ensures
        r as int == spec_i32_of(u),
{
    if u < 0x8000_0000 {
        u as i32
    } else {
        // -(!u) - 1 is u - 2^32, and !u fits an i32.
        assert(!u == 0xffff_ffff - u) by (bit_vector);
        -((!u) as i32) - 1
    }
}

/// `png_get_int_32`'s reading of the 32 bits of `u`: two's complement,
/// except that `0x8000_0000`, which has no positive counterpart, reads as
/// 0 (pngrutil.c).
pub open spec fn spec_get_int_32(u: u32) -> int {
    if u == 0x8000_0000 {
        0
    } else {
        spec_i32_of(u)
    }
}

/// `u` as `png_get_int_32` reads it.
pub const fn get_int_32(u: u32) -> (r: i32)
    ensures
        r as int == spec_get_int_32(u),
{
    if u == 0x8000_0000 {
        0
    } else {
        to_i32(u)
    }
}

/// `png_get_int_32`: the same four bytes as a signed value, the
/// two's-complement reading of `be32`, with -2^31 read as 0.
#[inline]
pub fn be_i32(b: &[u8]) -> (r: i32)
    requires
        4 <= b.len(),
    ensures
        r as int == spec_get_int_32(spec_be32(b@, 0)),
{
    get_int_32(be32(b))
}

/// `png_handle_gAMA`: the gamma, which is at most 2^31 - 1
/// (`PNG_UINT_31_MAX`).
pub fn gama(bytes: &[u8; 4]) -> (r: Result<i32, BadValue>)
    ensures
        match r {
            Ok(g) => spec_be32(bytes@, 0) <= 0x7fff_ffff && g as int == spec_be32(bytes@, 0) as int,
            Err(_) => spec_be32(bytes@, 0) > 0x7fff_ffff,
        },
{
    let v = be32(bytes.as_slice());
    if v > 0x7fff_ffff {
        Err(BadValue)
    } else {
        Ok(to_i32(v))
    }
}

/// The chunk gamma after a gAMA chunk of `gamma`: gAMA is last in the
/// PNGv3 precedence (cICP, iCCP, sRGB, gAMA), so it only fills an empty
/// chunk gamma (`png_handle_gAMA`).
///
/// Verified (verus/theorems/GQ1.md): exactly that.
pub fn gama_precedence(chunk_gamma: i32, gamma: i32) -> (r: i32)
    ensures
        r == if chunk_gamma == 0 {
            gamma
        } else {
            chunk_gamma
        },
{
    if chunk_gamma == 0 {
        gamma
    } else {
        chunk_gamma
    }
}

/// The chunk gamma after an sRGB chunk: the sRGB inverse, 45455, unless a
/// cICP chunk was seen and set one (`png_handle_sRGB`).
///
/// Verified (verus/theorems/GQ1.md): exactly that.
pub fn srgb_precedence(seen_cicp: bool, chunk_gamma: i32) -> (r: i32)
    ensures
        r == if !seen_cicp || chunk_gamma == 0 {
            45455i32
        } else {
            chunk_gamma
        },
{
    if !seen_cicp || chunk_gamma == 0 {
        crate::gamma::GAMMA_SRGB_INVERSE
    } else {
        chunk_gamma
    }
}

/// mDCV chromaticity `i` (0 to 7): the big-endian `u16` at byte `2 * i`, in
/// units of 1/50000, doubled to the fixed point 1/100000.
pub open spec fn spec_mdcv_xy(s: Seq<u8>, i: int) -> int {
    spec_be16(s, 2 * i) as int * 2
}

/// mDCV chromaticity `i` (0 to 7) as `png_handle_mDCV` passes it on.
fn mdcv_value(buf: &[u8; 24], i: usize) -> (r: i32)
    requires
        i < 8,
    ensures
        r as int == spec_mdcv_xy(buf@, i as int),
{
    be16_at(buf.as_slice(), 2 * i) as i32 * 2
}

/// `png_handle_mDCV`'s chromaticities as `png_set_mDCV_fixed` takes them:
/// white x and y (values 6 and 7), then red, green and blue x and y
/// (values 0 to 5), each doubled from units of 1/50000.
///
/// Verified (verus/theorems/GQ1.md): each is `spec_mdcv_xy` of its value.
pub fn mdcv_xy(buf: &[u8; 24]) -> (r: [i32; 8])
    ensures
        r[0] as int == spec_mdcv_xy(buf@, 6),
        r[1] as int == spec_mdcv_xy(buf@, 7),
        r[2] as int == spec_mdcv_xy(buf@, 0),
        r[3] as int == spec_mdcv_xy(buf@, 1),
        r[4] as int == spec_mdcv_xy(buf@, 2),
        r[5] as int == spec_mdcv_xy(buf@, 3),
        r[6] as int == spec_mdcv_xy(buf@, 4),
        r[7] as int == spec_mdcv_xy(buf@, 5),
{
    [
        mdcv_value(buf, 6),
        mdcv_value(buf, 7),
        mdcv_value(buf, 0),
        mdcv_value(buf, 1),
        mdcv_value(buf, 2),
        mdcv_value(buf, 3),
        mdcv_value(buf, 4),
        mdcv_value(buf, 5),
    ]
}

/// `png_handle_IHDR`'s decode of the 13 IHDR bytes: width and height are
/// the big-endian `u32`s at bytes 0 and 4, read as `png_get_uint_31` does,
/// so either above `PNG_UINT_31_MAX` gives `None` ("PNG unsigned integer
/// out of range"); then bit depth, colour type, compression, filter and
/// interlace method, one byte each from byte 8.
///
/// Verified (verus/theorems/IR1.md): exactly that.
pub fn ihdr_fields(buf: &[u8; 13]) -> (r: Option<Ihdr>)
    ensures
        r.is_none() == (spec_be32(buf@, 0) > crate::ihdr::UINT_31_MAX || spec_be32(buf@, 4)
            > crate::ihdr::UINT_31_MAX),
        r matches Some(h) ==> h.width == spec_be32(buf@, 0) && h.height == spec_be32(buf@, 4)
            && h.bit_depth == buf@[8] && h.color_type == buf@[9] && h.compression_type
            == buf@[10] && h.filter_type == buf@[11] && h.interlace_type == buf@[12],
{
    // Upstream reads each through png_get_uint_31; so does this (TM1).
    let w4 = [buf[0], buf[1], buf[2], buf[3]];
    let h4 = [buf[4], buf[5], buf[6], buf[7]];
    assert(spec_be32(w4@, 0) == spec_be32(buf@, 0));
    assert(spec_be32(h4@, 0) == spec_be32(buf@, 4));
    let width = uint_31(&w4)?;
    let height = uint_31(&h4)?;
    Some(
        Ihdr {
            width,
            height,
            bit_depth: buf[8],
            color_type: buf[9],
            compression_type: buf[10],
            filter_type: buf[11],
            interlace_type: buf[12],
        },
    )
}

/// Value `k` of a cHRM chunk: the big-endian `u32` at byte `4 * k`.
pub open spec fn spec_chrm_raw(s: Seq<u8>, k: int) -> u32 {
    spec_be32(s, 4 * k)
}

/// `png_handle_cHRM`: the eight values, white point first. A value of
/// -2^31 is refused, as `png_get_int_32_checked` does.
pub fn chrm(bytes: &[u8; 32]) -> (r: Result<[i32; 8], BadValue>)
    ensures
        match r {
            Ok(out) => forall|k: int|
                0 <= k < 8 ==> #[trigger] spec_chrm_raw(bytes@, k) != 0x8000_0000 && out@[k] as int
                    == spec_i32_of(spec_chrm_raw(bytes@, k)),
            Err(_) => exists|k: int| 0 <= k < 8 && #[trigger] spec_chrm_raw(bytes@, k) == 0x8000_0000,
        },
{
    let mut out = [0i32; 8];
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
            forall|k: int|
                0 <= k < i ==> #[trigger] spec_chrm_raw(bytes@, k) != 0x8000_0000 && out@[k] as int
                    == spec_i32_of(spec_chrm_raw(bytes@, k)),
        decreases 8 - i,
    {
        proof {
            assert(spec_chrm_raw(bytes@, i as int) == spec_be32(bytes@, (i * 4) as int));
        }
        let raw = be32_at(bytes.as_slice(), i * 4);
        // The checked read treats the one value that has no positive
        // counterpart as an error.
        if raw == 0x8000_0000 {
            return Err(BadValue);
        }
        out[i] = to_i32(raw);
        i += 1;
    }
    Ok(out)
}

/// `png_handle_sRGB`: the rendering intent, 0 to 3.
pub fn srgb(intent: u8) -> (r: Result<i32, BadValue>)
    ensures
        r == if intent <= 3 {
            Ok::<i32, BadValue>(intent as i32)
        } else {
            Err(BadValue)
        },
{
    if intent > 3 {
        Err(BadValue)
    } else {
        Ok(intent as i32)
    }
}

/// `png_handle_sBIT`'s length: 3 for a palette image, else one byte per
/// channel.
pub open spec fn spec_sbit_len(img: Image) -> usize {
    if img.spec_is_palette() {
        3
    } else {
        img.channels as usize
    }
}

/// `png_handle_sBIT`: how many bytes the chunk must have.
pub fn sbit_len(img: &Image) -> (r: usize)
    ensures
        r == spec_sbit_len(*img),
{
    if img.is_palette() {
        3
    } else {
        img.channels as usize
    }
}

/// The sample depth sBIT values are bounded by: 8 for a palette image,
/// else the bit depth.
pub open spec fn spec_sbit_depth(img: Image) -> u8 {
    if img.spec_is_palette() {
        8
    } else {
        img.bit_depth
    }
}

/// Significant-bits value `k`: the chunk's byte, or the sample depth for a
/// byte the chunk lacks.
pub open spec fn spec_sbit_at(img: Image, s: Seq<u8>, k: int) -> u8 {
    if k < s.len() {
        s[k]
    } else {
        spec_sbit_depth(img)
    }
}

/// libpng accepts an sBIT chunk of at most 4 values, each from 1 to the
/// sample depth.
pub open spec fn spec_sbit_ok(img: Image, s: Seq<u8>) -> bool {
    s.len() <= 4 && forall|k: int| 0 <= k < s.len() ==> 1 <= #[trigger] s[k] <= spec_sbit_depth(img)
}

/// The `png_color_8` libpng stores for an sBIT chunk it accepts.
pub open spec fn spec_sbit_color(img: Image, s: Seq<u8>) -> Color8 {
    if img.spec_has_color() {
        Color8 {
            red: spec_sbit_at(img, s, 0),
            green: spec_sbit_at(img, s, 1),
            blue: spec_sbit_at(img, s, 2),
            gray: 0,
            alpha: spec_sbit_at(img, s, 3),
        }
    } else {
        Color8 {
            red: spec_sbit_at(img, s, 0),
            green: spec_sbit_at(img, s, 0),
            blue: spec_sbit_at(img, s, 0),
            gray: spec_sbit_at(img, s, 0),
            alpha: spec_sbit_at(img, s, 1),
        }
    }
}

/// Byte `k` of `bytes`, or `depth` past its end.
#[inline]
fn sbit_at(bytes: &[u8], k: usize, depth: u8) -> (r: u8)
    ensures
        r == if k < bytes@.len() {
            bytes@[k as int]
        } else {
            depth
        },
{
    if k < bytes.len() {
        bytes[k]
    } else {
        depth
    }
}

/// `png_handle_sBIT`: the significant bits, from the chunk's `bytes`
/// (`sbit_len` of them). Bytes the chunk lacks stand for the full sample
/// depth.
pub fn sbit(img: &Image, bytes: &[u8]) -> (r: Result<Color8, BadValue>)
    ensures
        match r {
            Ok(c) => spec_sbit_ok(*img, bytes@) && c == spec_sbit_color(*img, bytes@),
            Err(_) => !spec_sbit_ok(*img, bytes@),
        },
{
    let depth = if img.is_palette() {
        8
    } else {
        img.bit_depth
    };
    // At most 4 channels; `sbit_len` never asks for more.
    if bytes.len() > 4 {
        return Err(BadValue);
    }
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            i <= bytes@.len() <= 4,
            depth == spec_sbit_depth(*img),
            forall|k: int| 0 <= k < i ==> 1 <= #[trigger] bytes@[k] <= depth,
        decreases bytes@.len() - i,
    {
        let b = bytes[i];
        if b == 0 || b > depth {
            assert(!(1 <= bytes@[i as int] <= spec_sbit_depth(*img)));
            return Err(BadValue);
        }
        i += 1;
    }
    if img.has_color() {
        Ok(Color8 {
            red: sbit_at(bytes, 0, depth),
            green: sbit_at(bytes, 1, depth),
            blue: sbit_at(bytes, 2, depth),
            gray: 0,
            alpha: sbit_at(bytes, 3, depth),
        })
    } else {
        let v = sbit_at(bytes, 0, depth);
        Ok(Color8 { red: v, green: v, blue: v, gray: v, alpha: sbit_at(bytes, 1, depth) })
    }
}

/// What a tRNS chunk holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trns {
    /// The one transparent gray level.
    Gray(u16),
    /// The one transparent colour.
    Rgb { red: u16, green: u16, blue: u16 },
    /// How many leading palette entries have an alpha value (the chunk's
    /// bytes).
    Alpha(u16),
}

/// `png_handle_tRNS`'s checks before it reads: gray takes 2 bytes, RGB 6,
/// and a palette image, once PLTE has been read, from 1 to `num_palette`
/// bytes, at most 256. An image with an alpha channel takes none.
pub open spec fn spec_trns_check(img: Image, length: u32) -> Result<(), Refusal> {
    if img.color_type == 0 {
        if length == 2 {
            Ok(())
        } else {
            Err(Refusal::Invalid)
        }
    } else if img.color_type == 2 {
        if length == 6 {
            Ok(())
        } else {
            Err(Refusal::Invalid)
        }
    } else if img.color_type == PALETTE {
        if !img.have_plte {
            Err(Refusal::OutOfPlace)
        } else if length > img.num_palette as u32 || length > 256 || length == 0 {
            Err(Refusal::Invalid)
        } else {
            Ok(())
        }
    } else {
        Err(Refusal::WithAlpha)
    }
}

/// `png_handle_tRNS`: whether a chunk of `length` bytes is acceptable for
/// the image, before any of it is read.
pub fn trns_check(img: &Image, length: u32) -> (r: Result<(), Refusal>)
    ensures
        r == spec_trns_check(*img, length),
{
    if img.color_type == 0 {
        if length != 2 {
            return Err(Refusal::Invalid);
        }
        Ok(())
    } else if img.color_type == 2 {
        if length != 6 {
            return Err(Refusal::Invalid);
        }
        Ok(())
    } else if img.color_type == PALETTE {
        if !img.have_plte {
            return Err(Refusal::OutOfPlace);
        }
        if length > img.num_palette as u32 || length > MAX_PALETTE_U32 || length == 0 {
            return Err(Refusal::Invalid);
        }
        Ok(())
    } else {
        Err(Refusal::WithAlpha)
    }
}

/// The tRNS value of the chunk at the start of `s`, `length` bytes long.
pub open spec fn spec_trns(img: Image, s: Seq<u8>, length: u32) -> Trns {
    if img.color_type == 0 {
        Trns::Gray(spec_be16(s, 0))
    } else if img.color_type == 2 {
        Trns::Rgb { red: spec_be16(s, 0), green: spec_be16(s, 2), blue: spec_be16(s, 4) }
    } else if length <= 0xffff {
        Trns::Alpha(length as u16)
    } else {
        Trns::Alpha(0)
    }
}

/// `png_handle_tRNS`: the value of a chunk `trns_check` accepted, whose
/// `length` bytes start `buf`.
#[allow(clippy::cast_possible_truncation)]  // the count is cast only when it fits
pub fn trns(img: &Image, buf: &[u8; 256], length: u32) -> (r: Trns)
    ensures
        r == spec_trns(*img, buf@, length),
{
    if img.color_type == 0 {
        Trns::Gray(be16(buf.as_slice()))
    } else if img.color_type == 2 {
        Trns::Rgb {
            red: be16(buf.as_slice()),
            green: be16_at(buf.as_slice(), 2),
            blue: be16_at(buf.as_slice(), 4),
        }
    } else if length <= 0xffff {
        Trns::Alpha(length as u16)
    } else {
        Trns::Alpha(0)
    }
}

/// The big-endian `u16` at `b[i..i + 2]`.
#[inline]
fn be16_at(b: &[u8], i: usize) -> (r: u16)
    requires
        i + 2 <= b.len(),
    ensures
        r == spec_be16(b@, i as int),
{
    ((b[i] as u16) << 8) | (b[i + 1] as u16)
}

/// `png_handle_bKGD`'s length: 1 for a palette image (refused before PLTE),
/// 6 for colour, 2 for gray.
pub open spec fn spec_bkgd_len(img: Image, length: u32) -> Result<usize, Refusal> {
    if img.spec_is_palette() && !img.have_plte {
        Err(Refusal::OutOfPlace)
    } else {
        let truelen: usize = if img.spec_is_palette() {
            1
        } else if img.spec_has_color() {
            6
        } else {
            2
        };
        if length as int == truelen as int {
            Ok(truelen)
        } else {
            Err(Refusal::Invalid)
        }
    }
}

/// `png_handle_bKGD`: how many bytes the chunk must have, or why it is
/// refused before any is read.
pub fn bkgd_len(img: &Image, length: u32) -> (r: Result<usize, Refusal>)
    ensures
        r == spec_bkgd_len(*img, length),
{
    let truelen: u32 = if img.is_palette() {
        if !img.have_plte {
            return Err(Refusal::OutOfPlace);
        }
        1
    } else if img.has_color() {
        6
    } else {
        2
    };
    if length != truelen {
        return Err(Refusal::Invalid);
    }
    Ok(truelen as usize)
}

/// Palette entry `i`, or black past the palette's end.
pub open spec fn spec_palette_entry(p: Seq<Color>, i: int) -> Color {
    if 0 <= i < p.len() {
        p[i]
    } else {
        Color { red: 0, green: 0, blue: 0 }
    }
}

/// The background libpng stores for the bKGD chunk at the start of `s`
/// (`png_handle_bKGD`), or why it refuses it.
pub open spec fn spec_bkgd(img: Image, s: Seq<u8>, info_num_palette: u16, p: Seq<Color>) -> Result<
    Color16,
    Refusal,
> {
    if img.spec_is_palette() {
        let index = s[0];
        if info_num_palette == 0 {
            Ok(Color16 { pad: 0, index, red: 0, green: 0, blue: 0, gray: 0 })
        } else if index as u16 >= info_num_palette {
            Err(Refusal::BadIndex)
        } else {
            let c = spec_palette_entry(p, index as int);
            Ok(
                Color16 {
                    pad: 0,
                    index,
                    red: c.red as u16,
                    green: c.green as u16,
                    blue: c.blue as u16,
                    gray: 0,
                },
            )
        }
    } else if !img.spec_has_color() {
        if img.bit_depth <= 8 && (s[0] != 0 || s[1] as u32 >= (1u32 << (img.bit_depth as u32))) {
            Err(Refusal::BadGray)
        } else {
            let g = spec_be16(s, 0);
            Ok(Color16 { pad: 0, index: 0, red: g, green: g, blue: g, gray: g })
        }
    } else {
        if img.bit_depth <= 8 && (s[0] != 0 || s[2] != 0 || s[4] != 0) {
            Err(Refusal::BadColor)
        } else {
            Ok(
                Color16 {
                    pad: 0,
                    index: 0,
                    red: spec_be16(s, 0),
                    green: spec_be16(s, 2),
                    blue: spec_be16(s, 4),
                    gray: 0,
                },
            )
        }
    }
}

/// `png_handle_bKGD`: the background from a chunk `bkgd_len` accepted,
/// whose bytes start `buf`.
///
/// `info_num_palette` is the palette size in the png_info, and `palette`
/// the decoder's own copy of the palette: a palette index is looked up in
/// it when the info has a palette.
pub fn bkgd(img: &Image, buf: &[u8; 6], info_num_palette: u16, palette: &[Color]) -> (r: Result<
    Color16,
    Refusal,
>)
    ensures
        r == spec_bkgd(*img, buf@, info_num_palette, palette@),
{
    let bytes = buf.as_slice();
    if img.is_palette() {
        let index = bytes[0];
        if info_num_palette == 0 {
            return Ok(Color16 { pad: 0, index, red: 0, green: 0, blue: 0, gray: 0 });
        }
        if index as u16 >= info_num_palette {
            return Err(Refusal::BadIndex);
        }
        let c = if (index as usize) < palette.len() {
            palette[index as usize]
        } else {
            Color { red: 0, green: 0, blue: 0 }
        };
        Ok(
            Color16 {
                pad: 0,
                index,
                red: c.red as u16,
                green: c.green as u16,
                blue: c.blue as u16,
                gray: 0,
            },
        )
    } else if !img.has_color() {
        if img.bit_depth <= 8 && (bytes[0] != 0 || bytes[1] as u32 >= (1u32 << (
        img.bit_depth as u32))) {
            return Err(Refusal::BadGray);
        }
        let g = be16(bytes);
        Ok(Color16 { pad: 0, index: 0, red: g, green: g, blue: g, gray: g })
    } else {
        if img.bit_depth <= 8 && (bytes[0] != 0 || bytes[2] != 0 || bytes[4] != 0) {
            return Err(Refusal::BadColor);
        }
        Ok(
            Color16 {
                pad: 0,
                index: 0,
                red: be16(bytes),
                green: be16_at(bytes, 2),
                blue: be16_at(bytes, 4),
                gray: 0,
            },
        )
    }
}

} // verus!

verus! {

/// `png_handle_hIST`: how many entries a chunk of `length` bytes holds, if
/// that is the palette's size: two bytes an entry, one entry for each of
/// the palette's colours, and at most `PNG_MAX_PALETTE_LENGTH` (256).
pub fn hist_len(length: u32, num_palette: u16) -> (r: Result<usize, BadValue>)
    ensures
        r == if length % 2 == 0 && length / 2 == num_palette as u32 && num_palette <= 256 {
            Ok::<usize, BadValue>(num_palette as usize)
        } else {
            Err(BadValue)
        },
{
    let num = length / 2;
    assert((length & 1 != 0) == (length % 2 != 0)) by (bit_vector);
    if length & 1 != 0 || num != num_palette as u32 || num > MAX_PALETTE_U32 {
        return Err(BadValue);
    }
    Ok(num as usize)
}

/// `png_handle_eXIf`: the data starts with one of the two byte orders and
/// the magic number ("II*\0" or "MM\0*").
pub fn exif(bytes: &[u8]) -> (r: Result<(), BadValue>)
    ensures
        r is Ok <==> bytes@.len() >= 4 && (spec_be32(bytes@, 0) == 0x4949_2A00 || spec_be32(
            bytes@,
            0,
        ) == 0x4D4D_002A),
{
    // The dispatcher's minimum length for eXIf is 4.
    if bytes.len() < 4 {
        return Err(BadValue);
    }
    let magic = be32(bytes);
    if magic == 0x4949_2A00 || magic == 0x4D4D_002A {
        Ok(())
    } else {
        Err(BadValue)
    }
}

/// `png_handle_tIME`: the year, big-endian, then the month, day, hour,
/// minute and second, a byte each, as the chunk holds them.
pub fn time(bytes: &[u8; 7]) -> (r: Time)
    ensures
        r.year == spec_be16(bytes@, 0),
        r.month == bytes@[2],
        r.day == bytes@[3],
        r.hour == bytes@[4],
        r.minute == bytes@[5],
        r.second == bytes@[6],
{
    Time {
        pad: 0,
        year: be16(bytes.as_slice()),
        month: bytes[2],
        day: bytes[3],
        hour: bytes[4],
        minute: bytes[5],
        second: bytes[6],
    }
}

} // verus!

// ------------------------------------------------- the chunk cache limit

verus! {

/// What the chunk cache limit allows for a text or sPLT chunk
/// (`png_set_chunk_cache_max`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cache {
    /// Read the chunk.
    Proceed,
    /// Skip it without a message: the limit was reached earlier.
    SkipQuietly,
    /// Skip it and say there is no room: this chunk used the last room.
    SkipWithMessage,
}

/// The limit check the text and sPLT handlers make. `max` is the
/// remaining count, 0 for no limit.
pub fn cache_gate(max: &mut u32) -> (r: Cache)
    ensures
        *old(max) == 0 ==> r == Cache::Proceed && *final(max) == 0,
        *old(max) == 1 ==> r == Cache::SkipQuietly && *final(max) == 1,
        *old(max) == 2 ==> r == Cache::SkipWithMessage && *final(max) == 1,
        *old(max) > 2 ==> r == Cache::Proceed && *final(max) == *old(max) - 1,
{
    if *max != 0 {
        if *max == 1 {
            return Cache::SkipQuietly;
        }
        *max -= 1;
        if *max == 1 {
            return Cache::SkipWithMessage;
        }
    }
    Cache::Proceed
}

/// `png_set_chunk_malloc_max`'s rule: 0 asks for no limit, which is kept
/// as the largest size.
pub fn malloc_limit(user: usize) -> (r: usize)
    ensures
        r == if user == 0 {
            usize::MAX
        } else {
            user
        },
{
    if user == 0 {
        usize::MAX
    } else {
        user
    }
}

/// Whether the application's `png_set_chunk_malloc_max(user)` allows a
/// block of `n` bytes: 0 is no limit.
pub open spec fn spec_user_allows(n: int, user: int) -> bool {
    user == 0 || n <= user
}

/// `png_read_buffer`'s and `png_cache_unknown_chunk`'s test: a chunk
/// block of `n` bytes is allowed under the stored limit `max`. With `max`
/// as `malloc_limit` stores it, that is the application's limit.
pub fn within_limit(n: usize, max: usize) -> (r: bool)
    ensures
        r == (n <= max),
        forall|user: usize|
            #![trigger spec_user_allows(n as int, user as int)]
            max == (if user == 0 {
                usize::MAX
            } else {
                user
            }) ==> (r == spec_user_allows(n as int, user as int)),
{
    n <= max
}

/// `png_read_IDAT_data`'s read size: `IDAT_read_size`, cut to the stored
/// memory limit `max` and to the bytes left in the chunk.
pub fn idat_read_size(read_size: u32, max: usize, left: u32) -> (r: usize)
    ensures
        r <= max,
        r as int <= read_size as int,
        r as int <= left as int,
        r as int == read_size as int || r == max || r as int == left as int,
        forall|user: usize|
            #![trigger spec_user_allows(r as int, user as int)]
            max == (if user == 0 {
                usize::MAX
            } else {
                user
            }) ==> spec_user_allows(r as int, user as int),
{
    let mut n = read_size as usize;
    if n > max {
        n = max;
    }
    if n > left as usize {
        n = left as usize;
    }
    n
}

} // verus!

// -------------------------------------------------------------- tEXt, zTXt, iTXt

impl TextError {
    /// The benign error upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(match self {
            TextError::BadKeyword => c"bad keyword",
            TextError::Truncated => c"truncated",
            TextError::UnknownCompression => c"unknown compression type",
            TextError::BadCompressionInfo => c"bad compression info",
        })
    }
}

verus! {

/// Why `ztxt_head` or `itxt_head` refused a chunk (`invalid` gives the
/// message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextError {
    BadKeyword,
    Truncated,
    UnknownCompression,
    BadCompressionInfo,
}

/// The first `i` in `lo..hi` with `s[i] == 0`, or `hi` if there is none;
/// `lo` itself when `lo >= hi`. This is `strlen`'s stopping point, bounded.
pub open spec fn spec_first_nul(s: Seq<u8>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo >= hi {
        lo
    } else if s[lo] == 0 {
        lo
    } else {
        spec_first_nul(s, lo + 1, hi)
    }
}

/// What `spec_first_nul` finds: no NUL before it, and a NUL at it unless it
/// is the bound.
pub(crate) proof fn lemma_first_nul(s: Seq<u8>, lo: int, hi: int)
    requires
        0 <= lo,
        hi <= s.len(),
    ensures
        lo <= spec_first_nul(s, lo, hi),
        lo <= hi ==> spec_first_nul(s, lo, hi) <= hi,
        lo > hi ==> spec_first_nul(s, lo, hi) == lo,
        forall|k: int| lo <= k < spec_first_nul(s, lo, hi) ==> s[k] != 0,
        spec_first_nul(s, lo, hi) < hi ==> s[spec_first_nul(s, lo, hi)] == 0,
    decreases hi - lo,
{
    if lo < hi && s[lo] != 0 {
        lemma_first_nul(s, lo + 1, hi);
    }
}

/// The first NUL in `buf[lo..hi]`, or `hi` (`lo` when `lo >= hi`).
pub(crate) fn first_nul(buf: &[u8], lo: usize, hi: usize) -> (r: usize)
    requires
        hi <= buf.len(),
    ensures
        r == spec_first_nul(buf@, lo as int, hi as int),
{
    let mut i = lo;
    while i < hi && buf[i] != 0
        invariant
            hi <= buf.len(),
            lo <= i,
            lo <= hi ==> i <= hi,
            lo > hi ==> i == lo,
            spec_first_nul(buf@, lo as int, hi as int) == spec_first_nul(
                buf@,
                i as int,
                hi as int,
            ),
        decreases hi - i,
    {
        i += 1;
    }
    i
}

/// A tEXt chunk: the keyword and the text after its NUL.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlainText {
    pub key_len: usize,
    pub text_start: usize,
    /// The text ends at its first NUL, as `strlen` finds it.
    pub text_len: usize,
}

/// `png_handle_tEXt`: split the `length` bytes of `buf`, which must hold a
/// NUL after them.
pub fn text(buf: &[u8], length: usize) -> (r: PlainText)
    requires
        length < buf.len(),
    ensures
        ({
            let k = spec_first_nul(buf@, 0, length + 1);
            r.key_len == if k <= length {
                k
            } else {
                length as int
            }
        }),
        r.text_start == if r.key_len == length {
            length
        } else {
            (r.key_len + 1) as usize
        },
        ({
            let e = spec_first_nul(buf@, r.text_start as int, length + 1);
            r.text_len == if e <= length {
                e - r.text_start
            } else {
                0
            }
        }),
        r.key_len <= length,
        r.text_start <= length,
        r.text_start + r.text_len <= length,
{
    proof {
        lemma_first_nul(buf@, 0, length + 1);
    }
    let found = first_nul(buf, 0, length + 1);
    let key_len = if found <= length {
        found
    } else {
        length
    };
    let text_start = if key_len == length {
        length
    } else {
        key_len + 1
    };
    proof {
        lemma_first_nul(buf@, text_start as int, length + 1);
    }
    let end = first_nul(buf, text_start, length + 1);
    let text_len = if end <= length {
        end - text_start
    } else {
        0
    };
    PlainText { key_len, text_start, text_len }
}

/// The keyword's length: the first NUL in `buf[..length]`, or `length`.
fn keyword_len(buf: &[u8], length: usize) -> (r: usize)
    requires
        length <= buf.len(),
    ensures
        r == spec_first_nul(buf@, 0, length as int),
        r <= length,
        forall|k: int| 0 <= k < r ==> buf@[k] != 0,
        r < length ==> buf@[r as int] == 0,
{
    proof {
        lemma_first_nul(buf@, 0, length as int);
    }
    first_nul(buf, 0, length)
}

/// `png_handle_zTXt`: the keyword's length, if the chunk is well formed up
/// to the compressed text.
pub fn ztxt_head(buf: &[u8], length: usize) -> (r: Result<usize, TextError>)
    requires
        length < buf.len(),
    ensures
        ({
            let kl = spec_first_nul(buf@, 0, length as int);
            r == if !(1 <= kl <= 79) {
                Err::<usize, TextError>(TextError::BadKeyword)
            } else if kl + 3 > length {
                Err(TextError::Truncated)
            } else if buf@[kl + 1] != 0 {
                Err(TextError::UnknownCompression)
            } else {
                Ok(kl as usize)
            }
        }),
        r matches Ok(kl) ==> 1 <= kl <= 79 && kl + 3 <= length && buf@[kl as int] == 0
            && forall|k: int| 0 <= k < kl ==> buf@[k] != 0,
{
    let kl = keyword_len(buf, length);
    if kl == 0 || kl > 79 {
        Err(TextError::BadKeyword)
    } else if kl + 3 > length {
        Err(TextError::Truncated)
    } else if buf[kl + 1] != 0 {
        Err(TextError::UnknownCompression)
    } else {
        Ok(kl)
    }
}

/// The text of an iTXt chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItxtBody {
    /// The text is as it is, this many bytes.
    Plain(usize),
    /// The text is deflated, from `prefix_length` on.
    Compressed,
}

/// `png_handle_iTXt`'s reading of the chunk up to the text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Itxt {
    pub language_offset: usize,
    pub translated_keyword_offset: usize,
    pub prefix_length: usize,
    pub body: ItxtBody,
}

/// `png_handle_iTXt`'s layout, as a function of the bytes: the keyword, the
/// compression flag and method, then the language tag and the translated
/// keyword, each up to its NUL or the chunk's end.
pub open spec fn spec_itxt(s: Seq<u8>, length: int) -> Result<Itxt, TextError> {
    let key = spec_first_nul(s, 0, length);
    let flag = s[key + 1];
    let lang_end = spec_first_nul(s, key + 3, length);
    let tkey_end = spec_first_nul(s, lang_end + 1, length);
    let prefix = tkey_end + 1;
    if !(1 <= key <= 79) {
        Err(TextError::BadKeyword)
    } else if key + 5 > length {
        Err(TextError::Truncated)
    } else if !(flag == 0 || (flag == 1 && s[key + 2] == 0)) {
        Err(TextError::BadCompressionInfo)
    } else if flag == 0 && prefix <= length {
        Ok(
            Itxt {
                language_offset: (key + 3) as usize,
                translated_keyword_offset: (lang_end + 1) as usize,
                prefix_length: prefix as usize,
                body: ItxtBody::Plain((length - prefix) as usize),
            },
        )
    } else if flag != 0 && prefix < length {
        Ok(
            Itxt {
                language_offset: (key + 3) as usize,
                translated_keyword_offset: (lang_end + 1) as usize,
                prefix_length: prefix as usize,
                body: ItxtBody::Compressed,
            },
        )
    } else {
        Err(TextError::Truncated)
    }
}

/// `png_handle_iTXt`: the layout of an iTXt chunk of `length` bytes, in a
/// buffer with a NUL after them.
pub fn itxt_head(buf: &[u8], length: usize) -> (r: Result<Itxt, TextError>)
    requires
        length < buf.len(),
    ensures
        r == spec_itxt(buf@, length as int),
        // The keyword, language tag and translated keyword are each
        // NUL-terminated inside the chunk, and the text starts after them.
        r matches Ok(h) ==> {
            &&& buf@[h.language_offset - 3] == 0
            &&& h.language_offset < h.translated_keyword_offset
            &&& h.translated_keyword_offset < h.prefix_length
            &&& h.prefix_length <= length
            &&& buf@[h.translated_keyword_offset - 1] == 0
            &&& buf@[h.prefix_length - 1] == 0
        },
{
    let key = keyword_len(buf, length);
    if key == 0 || key > 79 {
        return Err(TextError::BadKeyword);
    }
    if key + 5 > length {
        return Err(TextError::Truncated);
    }
    let flag = buf[key + 1];
    if !(flag == 0 || (flag == 1 && buf[key + 2] == 0)) {
        return Err(TextError::BadCompressionInfo);
    }
    let compressed = flag != 0;
    let language_offset = key + 3;
    proof {
        lemma_first_nul(buf@, language_offset as int, length as int);
    }
    let lang_end = first_nul(buf, language_offset, length);
    // A language tag that runs to the end leaves no room for the rest.
    if lang_end >= length {
        return Err(TextError::Truncated);
    }
    let translated_keyword_offset = lang_end + 1;
    proof {
        lemma_first_nul(buf@, translated_keyword_offset as int, length as int);
    }
    let tkey_end = first_nul(buf, translated_keyword_offset, length);
    let prefix = tkey_end + 1;
    let body = if !compressed && prefix <= length {
        ItxtBody::Plain(length - prefix)
    } else if compressed && prefix < length {
        ItxtBody::Compressed
    } else {
        return Err(TextError::Truncated);
    };
    Ok(Itxt {
        language_offset,
        translated_keyword_offset,
        prefix_length: prefix,
        body,
    })
}

} // verus!

// ------------------------------------------------------------------ sPLT

impl SpltError {
    /// The warning upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(match self {
            SpltError::Malformed => c"malformed sPLT chunk",
            SpltError::BadLength => c"sPLT chunk has bad length",
        })
    }
}

impl PcalError {
    /// The benign error upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(match self {
            PcalError::Invalid => c"invalid",
            PcalError::BadCount => c"invalid parameter count",
            PcalError::BadData => c"invalid data",
        })
    }
}

verus! {

/// Why `splt_head` refused an sPLT chunk (`invalid` gives the warning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpltError {
    Malformed,
    BadLength,
}

/// The layout of an sPLT chunk: the name, the sample depth, and where the
/// entries are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpltLayout {
    pub name_len: usize,
    pub depth: u8,
    /// The first entry's offset.
    pub entries_at: usize,
    /// 6 bytes at depth 8, 10 otherwise.
    pub entry_size: usize,
    pub count: usize,
}

/// The layout `splt_head` found in a chunk of `length` bytes. Only
/// `splt_head` makes one, so its entries fill the chunk exactly (the
/// type's invariant) and `splt_fill` reads them with no premise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpltHead {
    layout: SpltLayout,
    length: usize,
}

impl SpltHead {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.layout.entries_at == self.layout.name_len + 2
        &&& self.layout.entry_size == spec_entry_size(self.layout.depth)
        &&& self.layout.entries_at + self.layout.count * self.layout.entry_size == self.length
    }

    /// The layout.
    pub closed spec fn spec_layout(&self) -> SpltLayout {
        self.layout
    }

    /// The chunk's length.
    pub closed spec fn spec_length(&self) -> usize {
        self.length
    }

    /// The layout.
    pub fn layout(&self) -> (r: SpltLayout)
        ensures
            r == self.spec_layout(),
    {
        self.layout
    }
}

/// The name (or purpose) of an sPLT or pCAL chunk: the bytes before the
/// first NUL in `s[..=length]`, or all `length` of them.
pub open spec fn spec_name_len(s: Seq<u8>, length: int) -> int {
    let k = spec_first_nul(s, 0, length + 1);
    if k <= length {
        k
    } else {
        length
    }
}

/// The size of an sPLT entry for a sample depth.
pub open spec fn spec_entry_size(depth: u8) -> int {
    if depth == 8 {
        6
    } else {
        10
    }
}

/// `png_handle_sPLT`'s layout, as a function of the bytes: the name, its
/// NUL, the depth byte, then whole entries to the end.
pub open spec fn spec_splt(s: Seq<u8>, length: int) -> Result<SpltLayout, SpltError> {
    let name = spec_name_len(s, length);
    let depth = s[name + 1];
    let at = name + 2;
    let size = spec_entry_size(depth);
    if length < 2 || name + 1 > length - 2 {
        Err(SpltError::Malformed)
    } else if (length - at) % size != 0 {
        Err(SpltError::BadLength)
    } else {
        Ok(
            SpltLayout {
                name_len: name as usize,
                depth,
                entries_at: at as usize,
                entry_size: size as usize,
                count: ((length - at) / size) as usize,
            },
        )
    }
}

/// The first byte from 0 to `length` that is NUL, or `length`, and what
/// that means.
fn name_len(buf: &[u8], length: usize) -> (r: usize)
    requires
        length < buf.len(),
    ensures
        r == spec_name_len(buf@, length as int),
        r <= length,
        forall|k: int| 0 <= k < r ==> buf@[k] != 0,
        r < length ==> buf@[r as int] == 0,
{
    proof {
        lemma_first_nul(buf@, 0, length + 1);
    }
    let found = first_nul(buf, 0, length + 1);
    if found <= length {
        found
    } else {
        length
    }
}

/// `png_handle_sPLT`, up to the entries: `buf` holds `length` bytes and a
/// NUL.
pub fn splt_head(buf: &[u8], length: usize) -> (r: Result<SpltHead, SpltError>)
    requires
        length < buf.len(),
    ensures
        r matches Err(e) ==> spec_splt(buf@, length as int) == Err::<SpltLayout, SpltError>(e),
        // The layout is `spec_splt`'s, the name is NUL-terminated, and the
        // entries fill the rest of the chunk exactly.
        r matches Ok(h) ==> {
            let l = h.spec_layout();
            &&& spec_splt(buf@, length as int) == Ok::<SpltLayout, SpltError>(l)
            &&& h.spec_length() == length
            &&& buf@[l.name_len as int] == 0
            &&& l.entries_at == l.name_len + 2
            &&& l.entry_size == spec_entry_size(l.depth)
            &&& l.entries_at + l.count * l.entry_size == length
        },
{
    let name_len = name_len(buf, length);
    if length < 2 || name_len + 1 > length - 2 {
        return Err(SpltError::Malformed);
    }
    let depth = buf[name_len + 1];
    let entries_at = name_len + 2;
    let entry_size: usize = if depth == 8 {
        6
    } else {
        10
    };
    let data_length = length - entries_at;
    if !data_length.is_multiple_of(entry_size) {
        return Err(SpltError::BadLength);
    }
    let count = data_length / entry_size;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(data_length as int, entry_size as int);
        assert(count * entry_size == entry_size * count) by (nonlinear_arith);
    }
    Ok(SpltHead { layout: SpltLayout { name_len, depth, entries_at, entry_size, count }, length })
}

/// The sPLT entry at `at`: red, green, blue, alpha and frequency. At depth
/// 8 the first four are a byte each and the frequency two; otherwise all
/// five are two bytes, big-endian.
pub open spec fn spec_entry(s: Seq<u8>, at: int, depth: u8) -> SpltEntry {
    if depth == 8 {
        SpltEntry {
            red: s[at] as u16,
            green: s[at + 1] as u16,
            blue: s[at + 2] as u16,
            alpha: s[at + 3] as u16,
            frequency: spec_be16(s, at + 4),
        }
    } else {
        SpltEntry {
            red: spec_be16(s, at),
            green: spec_be16(s, at + 2),
            blue: spec_be16(s, at + 4),
            alpha: spec_be16(s, at + 6),
            frequency: spec_be16(s, at + 8),
        }
    }
}

/// `spec_entry`.
fn splt_entry(buf: &[u8], at: usize, depth: u8) -> (r: SpltEntry)
    requires
        at + spec_entry_size(depth) <= buf.len(),
    ensures
        r == spec_entry(buf@, at as int, depth),
{
    if depth == 8 {
        SpltEntry {
            red: buf[at] as u16,
            green: buf[at + 1] as u16,
            blue: buf[at + 2] as u16,
            alpha: buf[at + 3] as u16,
            frequency: be16_at(buf, at + 4),
        }
    } else {
        SpltEntry {
            red: be16_at(buf, at),
            green: be16_at(buf, at + 2),
            blue: be16_at(buf, at + 4),
            alpha: be16_at(buf, at + 6),
            frequency: be16_at(buf, at + 8),
        }
    }
}

/// `png_handle_sPLT`'s entries: entry `k` of the chunk `head` describes,
/// read at `entries_at + k * entry_size`, goes to `out[k]`. It fills
/// `out` exactly when `buf` holds the chunk (`length < buf.len()`, as
/// `splt_head` had it) and `out` has a slot for every entry, and
/// otherwise leaves it alone.
pub fn splt_fill(buf: &[u8], head: &SpltHead, out: &mut [SpltEntry]) -> (r: bool)
    ensures
        r == (head.spec_length() < buf.len() && old(out)@.len() == head.spec_layout().count),
        final(out)@.len() == old(out)@.len(),
        !r ==> final(out)@ == old(out)@,
        r ==> forall|k: int|
            0 <= k < head.spec_layout().count ==> #[trigger] final(out)@[k] == spec_entry(
                buf@,
                head.spec_layout().entries_at + k * head.spec_layout().entry_size,
                head.spec_layout().depth,
            ),
{
    proof {
        use_type_invariant(head);
    }
    let length = head.length;
    let depth = head.layout.depth;
    let entries_at = head.layout.entries_at;
    let entry_size = head.layout.entry_size;
    let count = head.layout.count;
    if length >= buf.len() || out.len() != count {
        return false;
    }
    let mut at = entries_at;
    let mut k: usize = 0;
    while k < count
        invariant
            out@.len() == count,
            length < buf.len(),
            entry_size == spec_entry_size(depth),
            k <= count,
            at == entries_at + k * entry_size,
            at + (count - k) * entry_size == length,
            forall|j: int|
                0 <= j < k ==> #[trigger] out@[j] == spec_entry(
                    buf@,
                    entries_at + j * entry_size,
                    depth,
                ),
        decreases count - k,
    {
        proof {
            assert((count - k) * entry_size == entry_size + (count - k - 1) * entry_size)
                by (nonlinear_arith);
            assert((k + 1) * entry_size == k * entry_size + entry_size) by (nonlinear_arith);
            assert(0 <= (count - k - 1) * entry_size) by (nonlinear_arith)
                requires
                    k < count,
            ;
        }
        out[k] = splt_entry(buf, at, depth);
        at += entry_size;
        k += 1;
    }
    true
}

// ------------------------------------------------------------------ pCAL

/// Why `pcal_head` or `pcal_param_starts` refused a pCAL chunk (`invalid`
/// gives the message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PcalError {
    Invalid,
    BadCount,
    BadData,
}

/// The fixed part of a pCAL chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcalHead {
    pub purpose_len: usize,
    pub x0: i32,
    pub x1: i32,
    pub kind: u8,
    pub nparams: u8,
    pub units_offset: usize,
    /// The equation type is one the standard does not define: the handler
    /// reports it and goes on.
    pub unrecognized: bool,
}

/// The equation types the standard defines take 2, 3, 3 and 4 parameters.
pub open spec fn spec_wrong_count(kind: u8, nparams: u8) -> bool {
    (kind == 0 && nparams != 2) || ((kind == 1 || kind == 2) && nparams != 3) || (kind == 3
        && nparams != 4)
}

/// `png_handle_pCAL`'s fixed part, as a function of the bytes: the purpose
/// and its NUL, two signed values, the type, the count, and at least one
/// byte of units.
pub open spec fn spec_pcal_head(s: Seq<u8>, length: int) -> Result<PcalHead, PcalError> {
    let p = spec_name_len(s, length);
    let kind = s[p + 9];
    let nparams = s[p + 10];
    if length - p <= 12 {
        Err(PcalError::Invalid)
    } else if spec_wrong_count(kind, nparams) {
        Err(PcalError::BadCount)
    } else {
        Ok(
            PcalHead {
                purpose_len: p as usize,
                x0: spec_get_int_32(spec_be32(s, p + 1)) as i32,
                x1: spec_get_int_32(spec_be32(s, p + 5)) as i32,
                kind,
                nparams,
                units_offset: (p + 11) as usize,
                unrecognized: kind >= 4,
            },
        )
    }
}

/// `png_handle_pCAL`, up to the units: `buf` holds `length` bytes and a NUL.
pub fn pcal_head(buf: &[u8], length: usize) -> (r: Result<PcalHead, PcalError>)
    requires
        length < buf.len(),
    ensures
        r == spec_pcal_head(buf@, length as int),
        r matches Ok(h) ==> buf@[h.purpose_len as int] == 0 && h.units_offset < length,
{
    let purpose_len = name_len(buf, length);
    // 12 bytes must follow the purpose: the NUL, two values, the type, the
    // count and the units' first byte.
    if length - purpose_len <= 12 {
        return Err(PcalError::Invalid);
    }
    let at = purpose_len;
    let kind = buf[at + 9];
    let nparams = buf[at + 10];
    if (kind == 0 && nparams != 2) || ((kind == 1 || kind == 2) && nparams != 3) || (kind == 3
        && nparams != 4) {
        return Err(PcalError::BadCount);
    }
    Ok(
        PcalHead {
            purpose_len,
            x0: get_int_32(be32_at(buf, at + 1)),
            x1: get_int_32(be32_at(buf, at + 5)),
            kind,
            nparams,
            units_offset: at + 11,
            unrecognized: kind >= 4,
        },
    )
}

/// Where parameter `k` of a pCAL chunk starts: one past the NUL that ends
/// the units (for 0) or parameter `k - 1`, as `png_handle_pCAL` walks them.
pub open spec fn spec_param_start(s: Seq<u8>, length: int, units: int, k: int) -> int
    decreases k,
{
    if k <= 0 {
        spec_first_nul(s, units, length + 1) + 1
    } else {
        spec_first_nul(s, spec_param_start(s, length, units, k - 1), length + 1) + 1
    }
}

/// Every one of the first `n` parameters ends with a NUL inside the chunk.
pub open spec fn spec_params_fit(s: Seq<u8>, length: int, units: int, n: int) -> bool {
    forall|k: int|
        0 <= k < n ==> #[trigger] spec_first_nul(s, spec_param_start(s, length, units, k), length + 1)
            <= length
}

/// `png_handle_pCAL`'s walk over the units and the `nparams` parameters:
/// the offset of each parameter string goes in `starts`, in order. A `u8`
/// count always fits the 255 slots.
pub fn pcal_param_starts(
    buf: &[u8],
    length: usize,
    units_offset: usize,
    nparams: u8,
    starts: &mut [usize; 255],
) -> (r: Result<(), PcalError>)
    requires
        length < buf.len(),
    ensures
        (r == Ok::<(), PcalError>(())) == spec_params_fit(buf@, length as int, units_offset as int, nparams as int),
        r matches Err(e) ==> e == PcalError::BadData,
        // Each parameter starts after a NUL, and is NUL-terminated inside
        // the chunk.
        r matches Ok(_) ==> forall|k: int|
            0 <= k < nparams ==> {
                &&& #[trigger] final(starts)@[k] == spec_param_start(buf@, length as int, units_offset as int, k)
                &&& 0 < final(starts)@[k] <= length
                &&& buf@[final(starts)@[k] - 1] == 0
                &&& spec_first_nul(buf@, final(starts)@[k] as int, length + 1) <= length
            },
{
    proof {
        lemma_first_nul(buf@, units_offset as int, length + 1);
    }
    let mut at = first_nul(buf, units_offset, length + 1);
    let mut i: u8 = 0;
    while i < nparams
        invariant
            length < buf.len(),
            starts@.len() == 255,
            i <= nparams,
            at as int == spec_param_start(buf@, length as int, units_offset as int, i as int) - 1,
            i > 0 ==> at <= length,
            spec_params_fit(buf@, length as int, units_offset as int, i as int),
            forall|k: int|
                0 <= k < i ==> {
                    &&& #[trigger] starts@[k] == spec_param_start(buf@, length as int, units_offset as int, k)
                    &&& 0 < starts@[k] <= length
                    &&& buf@[starts@[k] - 1] == 0
                    &&& spec_first_nul(buf@, starts@[k] as int, length + 1) <= length
                },
        decreases nparams - i,
    {
        proof {
            // `at` is where the units or the previous parameter ended.
            let lo = if i == 0 {
                units_offset as int
            } else {
                starts@[i - 1] as int
            };
            lemma_first_nul(buf@, lo, length + 1);
        }
        // A string that ran to the chunk's end leaves no room for this one.
        if at >= length {
            proof {
                let s = spec_param_start(buf@, length as int, units_offset as int, i as int);
                lemma_first_nul(buf@, s, length + 1);
                assert(spec_first_nul(buf@, s, length + 1) > length);
            }
            return Err(PcalError::BadData);
        }
        at += 1;
        starts[i as usize] = at;
        proof {
            lemma_first_nul(buf@, at as int, length + 1);
        }
        at = first_nul(buf, at, length + 1);
        if at > length {
            return Err(PcalError::BadData);
        }
        i += 1;
    }
    Ok(())
}

} // verus!

// ------------------------------------------------------------------ sCAL

impl ScalError {
    /// The benign error upstream raises for it.
    pub fn invalid(self) -> Invalid {
        Invalid(match self {
            ScalError::BadUnit => c"invalid unit",
            ScalError::BadWidth => c"bad width format",
            ScalError::NonPositiveWidth => c"non-positive width",
            ScalError::BadHeight => c"bad height format",
            ScalError::NonPositiveHeight => c"non-positive height",
        })
    }
}

verus! {

/// Why `scal` refused an sCAL chunk (`invalid` gives the message).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScalError {
    BadUnit,
    BadWidth,
    NonPositiveWidth,
    BadHeight,
    NonPositiveHeight,
}

/// `png_handle_sCAL`'s reading, as a function of the bytes: the unit (1 or
/// 2), a positive number ending at a NUL, then a positive number running
/// to the end of the chunk.
pub open spec fn spec_scal(s: Seq<u8>, length: int) -> Result<(u8, usize), ScalError> {
    let w = fp::spec_scan(s, length, 0, 1);
    let h = fp::spec_scan(s, length, 0, w.1 + 1);
    if s[0] != 1 && s[0] != 2 {
        Err(ScalError::BadUnit)
    } else if w.0 & fp::SAW_DIGIT == 0 || w.1 >= length || s[w.1] != 0 {
        Err(ScalError::BadWidth)
    } else if !fp::spec_is_positive(w.0) {
        Err(ScalError::NonPositiveWidth)
    } else if h.0 & fp::SAW_DIGIT == 0 || h.1 != length {
        Err(ScalError::BadHeight)
    } else if !fp::spec_is_positive(h.0) {
        Err(ScalError::NonPositiveHeight)
    } else {
        Ok((s[0], (w.1 + 1) as usize))
    }
}

/// `png_handle_sCAL`: the unit and where the height starts, for `length`
/// bytes of `buf`, which has a NUL after them.
fn scal(buf: &[u8], length: usize) -> (r: Result<(u8, usize), ScalError>)
    requires
        length < buf.len(),
    ensures
        r == spec_scal(buf@, length as int),
        // The width runs from byte 1 to the NUL before `height_at`, and the
        // height from there to the end.
        r matches Ok((u, height_at)) ==> (u == 1 || u == 2) && 2 <= height_at <= length
            && buf@[height_at - 1] == 0,
{
    if buf[0] != 1 && buf[0] != 2 {
        return Err(ScalError::BadUnit);
    }
    let width = fp::check_number(buf, length, Scan { state: 0, at: 1 });
    if !width.is_number() || width.at >= length || buf[width.at] != 0 {
        return Err(ScalError::BadWidth);
    }
    if !fp::is_positive(width.state) {
        return Err(ScalError::NonPositiveWidth);
    }
    let height_at = width.at + 1;
    let height = fp::check_number(buf, length, Scan { state: 0, at: height_at });
    if !height.is_number() || height.at != length {
        return Err(ScalError::BadHeight);
    }
    if !fp::is_positive(height.state) {
        return Err(ScalError::NonPositiveHeight);
    }
    Ok((buf[0], height_at))
}

/// `png_handle_sCAL`'s numbers: the unit, the width (byte 1 up to its
/// NUL) and the height (after the NUL to the end), as `png_set_sCAL_s`
/// takes them, for `length` bytes of `buf`, which has a NUL after them.
pub fn scal_parts(buf: &[u8], length: usize) -> (r: Result<(u8, &[u8], &[u8]), ScalError>)
    requires
        length < buf.len(),
    ensures
        r matches Err(e) ==> spec_scal(buf@, length as int) == Err::<(u8, usize), ScalError>(e),
        r matches Ok((u, width, height)) ==> {
            let h = spec_scal(buf@, length as int)->Ok_0.1 as int;
            &&& spec_scal(buf@, length as int) is Ok
            &&& u == spec_scal(buf@, length as int)->Ok_0.0
            &&& width@ == buf@.subrange(1, h - 1)
            &&& height@ == buf@.subrange(h, length as int)
        },
{
    let (unit, height_at) = scal(buf, length)?;
    Ok(
        (
            unit,
            vstd::slice::slice_subrange(buf, 1, height_at - 1),
            vstd::slice::slice_subrange(buf, height_at, length),
        ),
    )
}

} // verus!

// ------------------------------------------------------- unknown chunks

verus! {

pub const KEEP_AS_DEFAULT: i32 = 0;
pub const KEEP_NEVER: i32 = 1;
pub const KEEP_IF_SAFE: i32 = 2;
pub const KEEP_ALWAYS: i32 = 3;

/// Whether an unknown chunk is read into memory: it is kept always, or if
/// safe to copy and the chunk is ancillary.
pub fn is_kept(keep: i32, ancillary: bool) -> (r: bool)
    ensures
        r == (keep == KEEP_ALWAYS || (keep == KEEP_IF_SAFE && ancillary)),
{
    keep == KEEP_ALWAYS || (keep == KEEP_IF_SAFE && ancillary)
}

/// What `png_handle_unknown` does after the application's chunk callback
/// has seen the chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AfterUser {
    /// The callback failed: an error.
    Error,
    /// The callback took the chunk; it is not kept.
    Handled,
    /// The callback left the chunk to libpng, which keeps it as `keep`
    /// says. `forced` is set when that overrides what the application
    /// asked for, and warns.
    Unhandled { keep: i32, forced: bool },
}

/// The outcome for the callback's return value `ret`. `keep` is the policy
/// for the chunk, `unknown_default` the application's default one.
pub fn after_user(ret: i32, keep: i32, unknown_default: i32) -> (r: AfterUser)
    ensures
        r == if ret < 0 {
            AfterUser::Error
        } else if ret > 0 {
            AfterUser::Handled
        } else if keep < KEEP_IF_SAFE {
            AfterUser::Unhandled { keep: KEEP_IF_SAFE, forced: unknown_default < KEEP_IF_SAFE }
        } else {
            AfterUser::Unhandled { keep, forced: false }
        },
        // A chunk left to libpng is kept at least if safe.
        r matches AfterUser::Unhandled { keep: k, .. } ==> k >= KEEP_IF_SAFE,
{
    if ret < 0 {
        AfterUser::Error
    } else if ret > 0 {
        AfterUser::Handled
    } else if keep < KEEP_IF_SAFE {
        AfterUser::Unhandled {
            keep: KEEP_IF_SAFE,
            forced: unknown_default < KEEP_IF_SAFE,
        }
    } else {
        AfterUser::Unhandled {
            keep,
            forced: false,
        }
    }
}

/// What the cache limit allows for storing an unknown chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Store {
    /// Store the chunk.
    Yes,
    /// Do not; no message.
    No,
    /// Do not, and report that there is no room.
    NoWithMessage,
}

/// The limit check of `png_handle_unknown`, which updates `max` (the
/// remaining count, 0 for no limit).
pub fn store_gate(max: &mut u32) -> (r: Store)
    ensures
        *old(max) == 0 ==> r == Store::Yes && *final(max) == 0,
        *old(max) == 1 ==> r == Store::No && *final(max) == 1,
        *old(max) == 2 ==> r == Store::NoWithMessage && *final(max) == 1,
        *old(max) > 2 ==> r == Store::Yes && *final(max) == *old(max) - 1,
{
    match *max {
        2 => {
            *max = 1;
            Store::NoWithMessage
        },
        1 => Store::No,
        0 => Store::Yes,
        _ => {
            *max -= 1;
            Store::Yes
        },
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// The IHDR decode against the fence's earlier code.
    #[test]
    fn ihdr_fields_are_the_fences() {
        let widths = [0u32, 1, 0x7fff_fffe, 0x7fff_ffff, 0x8000_0000, u32::MAX];
        for (n, &w) in widths.iter().enumerate() {
            for &h in &widths {
                let mut buf = [0u8; 13];
                buf[..4].copy_from_slice(&w.to_be_bytes());
                buf[4..8].copy_from_slice(&h.to_be_bytes());
                for (k, b) in buf[8..].iter_mut().enumerate() {
                    *b = u8::try_from((n * 37 + k * 71 + 3) % 256).unwrap();
                }
                let max = crate::ihdr::UINT_31_MAX;
                let fence = if be32(&buf) > max || be32(&buf[4..]) > max {
                    None
                } else {
                    Some(Ihdr {
                        width: w,
                        height: h,
                        bit_depth: buf[8],
                        color_type: buf[9],
                        interlace_type: buf[12],
                        compression_type: buf[10],
                        filter_type: buf[11],
                    })
                };
                assert_eq!(ihdr_fields(&buf), fence);
            }
        }
    }

    /// The gamma precedence and mDCV's values against the fence's earlier
    /// code.
    #[test]
    fn gamma_precedence_and_mdcv_are_the_fences() {
        for current in [0, 1, 45455, 100_000, i32::MAX, -1] {
            for gamma in [1, 45455, 220_000, i32::MAX] {
                let fence = if current == 0 { gamma } else { current };
                assert_eq!(gama_precedence(current, gamma), fence);
            }
            for seen_cicp in [false, true] {
                let fence = if !seen_cicp || current == 0 {
                    45455
                } else {
                    current
                };
                assert_eq!(srgb_precedence(seen_cicp, current), fence);
            }
        }
        assert_eq!(crate::gamma::GAMMA_SRGB_INVERSE, 45455);
        for seed in 0..64usize {
            let mut buf = [0u8; 24];
            for (k, b) in buf.iter_mut().enumerate() {
                *b = u8::try_from((seed * 97 + k * 53) % 256).unwrap();
            }
            if seed == 1 {
                buf = [0xff; 24];
            }
            let xy = |i: usize| i32::from(be16(&buf[i * 2..])) << 1;
            assert_eq!(
                mdcv_xy(&buf),
                [xy(6), xy(7), xy(0), xy(1), xy(2), xy(3), xy(4), xy(5)]
            );
        }
    }

    fn img(color_type: u8, bit_depth: u8) -> Image {
        let channels = match color_type {
            2 => 3,
            4 => 2,
            6 => 4,
            _ => 1,
        };
        Image {
            color_type,
            bit_depth,
            channels,
            have_plte: false,
            num_palette: 0,
        }
    }

    #[test]
    fn gamma_is_a_31_bit_value() {
        assert_eq!(gama(&[0, 1, 0x86, 0xa0]), Ok(100_000));
        assert_eq!(gama(&[0x7f, 0xff, 0xff, 0xff]), Ok(i32::MAX));
        assert_eq!(gama(&[0x80, 0, 0, 0]), Err(BadValue));
        assert_eq!(gama(&[0xff; 4]), Err(BadValue));
    }

    #[test]
    fn a_bad_value_carries_upstreams_message() {
        assert_eq!(BadValue.invalid(), Invalid(c"invalid"));
    }

    #[test]
    fn chrm_reads_signed_values_and_refuses_the_extreme() {
        let mut b = [0u8; 32];
        for (i, v) in [31270i32, 32900, 64000, 33000, 30000, 60000, 15000, 6000]
            .iter()
            .enumerate()
        {
            b[i * 4..i * 4 + 4].copy_from_slice(&v.to_be_bytes());
        }
        assert_eq!(
            chrm(&b),
            Ok([31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000])
        );
        b[8..12].copy_from_slice(&(-5i32).to_be_bytes());
        assert_eq!(chrm(&b).unwrap()[2], -5);
        b[12..16].copy_from_slice(&0x8000_0000u32.to_be_bytes());
        assert_eq!(chrm(&b), Err(BadValue));
        b[12..16].copy_from_slice(&0x8000_0001u32.to_be_bytes());
        assert_eq!(chrm(&b).unwrap()[3], -0x7fff_ffff);
    }

    #[test]
    fn srgb_intents_are_0_to_3() {
        for i in 0..=3 {
            assert_eq!(srgb(i), Ok(i32::from(i)));
        }
        assert_eq!(srgb(4), Err(BadValue));
        assert_eq!(srgb(255), Err(BadValue));
    }

    #[test]
    fn sbit_lengths_follow_the_image() {
        assert_eq!(sbit_len(&img(0, 8)), 1);
        assert_eq!(sbit_len(&img(2, 8)), 3);
        assert_eq!(sbit_len(&img(3, 8)), 3);
        assert_eq!(sbit_len(&img(4, 8)), 2);
        assert_eq!(sbit_len(&img(6, 16)), 4);
    }

    #[test]
    fn sbit_fills_the_colour_the_way_upstream_does() {
        // RGB: alpha stands for the full depth.
        assert_eq!(
            sbit(&img(2, 8), &[5, 6, 7]).unwrap(),
            Color8 {
                red: 5,
                green: 6,
                blue: 7,
                gray: 0,
                alpha: 8
            }
        );
        assert_eq!(
            sbit(&img(6, 16), &[5, 6, 7, 8]).unwrap(),
            Color8 {
                red: 5,
                green: 6,
                blue: 7,
                gray: 0,
                alpha: 8
            }
        );
        // Gray: all three colours follow the gray value.
        assert_eq!(
            sbit(&img(0, 4), &[3]).unwrap(),
            Color8 {
                red: 3,
                green: 3,
                blue: 3,
                gray: 3,
                alpha: 4
            }
        );
        assert_eq!(sbit(&img(4, 8), &[3, 2]).unwrap().alpha, 2);
        // A palette image's samples are 8 bits.
        assert_eq!(sbit(&img(3, 4), &[8, 1, 8]).unwrap().green, 1);
    }

    #[test]
    fn sbit_values_must_be_between_1_and_the_depth() {
        assert_eq!(sbit(&img(0, 8), &[0]), Err(BadValue));
        assert_eq!(sbit(&img(0, 8), &[9]), Err(BadValue));
        assert_eq!(sbit(&img(2, 8), &[1, 8, 0]), Err(BadValue));
        assert_eq!(sbit(&img(3, 2), &[1, 8, 8]).map(|c| c.red), Ok(1));
        assert_eq!(sbit(&img(3, 2), &[9, 8, 8]), Err(BadValue));
        // More than four values is refused, not indexed past.
        assert_eq!(sbit(&img(6, 8), &[1, 1, 1, 1, 1]), Err(BadValue));
    }

    #[test]
    fn refusals_carry_upstreams_messages() {
        for (why, text) in [
            (Refusal::Invalid, c"invalid"),
            (Refusal::OutOfPlace, c"out of place"),
            (Refusal::WithAlpha, c"invalid with alpha channel"),
            (Refusal::BadIndex, c"invalid index"),
            (Refusal::BadGray, c"invalid gray level"),
            (Refusal::BadColor, c"invalid color"),
        ] {
            assert_eq!(why.invalid(), Invalid(text));
        }
    }

    #[test]
    fn trns_lengths_follow_the_colour_type() {
        assert_eq!(trns_check(&img(0, 8), 2), Ok(()));
        assert_eq!(trns_check(&img(0, 8), 3), Err(Refusal::Invalid));
        assert_eq!(trns_check(&img(2, 8), 6), Ok(()));
        assert_eq!(trns_check(&img(2, 8), 2), Err(Refusal::Invalid));
        for ct in [4, 6] {
            assert_eq!(trns_check(&img(ct, 8), 2), Err(Refusal::WithAlpha));
        }
    }

    #[test]
    fn trns_on_a_palette_needs_the_palette_first() {
        let mut p = img(3, 8);
        assert_eq!(trns_check(&p, 4), Err(Refusal::OutOfPlace));
        p.have_plte = true;
        p.num_palette = 4;
        assert_eq!(trns_check(&p, 4), Ok(()));
        assert_eq!(trns_check(&p, 1), Ok(()));
        assert_eq!(trns_check(&p, 5), Err(Refusal::Invalid));
        assert_eq!(trns_check(&p, 0), Err(Refusal::Invalid));
        p.num_palette = 256;
        assert_eq!(trns_check(&p, 256), Ok(()));
        p.num_palette = 300;
        assert_eq!(trns_check(&p, 257), Err(Refusal::Invalid));
    }

    /// `bytes` at the start of a zeroed array of `N`.
    fn padded<const N: usize>(bytes: &[u8]) -> [u8; N] {
        let mut buf = [0u8; N];
        buf[..bytes.len()].copy_from_slice(bytes);
        buf
    }

    #[test]
    fn trns_values() {
        assert_eq!(trns(&img(0, 16), &padded(&[1, 2]), 2), Trns::Gray(0x0102));
        assert_eq!(
            trns(&img(2, 16), &padded(&[0, 1, 0, 2, 0, 3]), 6),
            Trns::Rgb {
                red: 1,
                green: 2,
                blue: 3
            }
        );
        assert_eq!(trns(&img(3, 8), &padded(&[255, 0, 128]), 3), Trns::Alpha(3));
    }

    #[test]
    fn bkgd_lengths() {
        assert_eq!(bkgd_len(&img(0, 8), 2), Ok(2));
        assert_eq!(bkgd_len(&img(4, 8), 2), Ok(2));
        assert_eq!(bkgd_len(&img(2, 8), 6), Ok(6));
        assert_eq!(bkgd_len(&img(6, 8), 6), Ok(6));
        assert_eq!(bkgd_len(&img(2, 8), 2), Err(Refusal::Invalid));
        let mut p = img(3, 8);
        assert_eq!(bkgd_len(&p, 1), Err(Refusal::OutOfPlace));
        p.have_plte = true;
        assert_eq!(bkgd_len(&p, 1), Ok(1));
        assert_eq!(bkgd_len(&p, 2), Err(Refusal::Invalid));
    }

    #[test]
    fn bkgd_of_a_palette_image_takes_the_colour_from_the_palette() {
        let pal = [
            Color {
                red: 1,
                green: 2,
                blue: 3,
            },
            Color {
                red: 4,
                green: 5,
                blue: 6,
            },
        ];
        let mut p = img(3, 8);
        p.have_plte = true;
        let got = bkgd(&p, &padded(&[1]), 2, &pal).unwrap();
        assert_eq!((got.index, got.red, got.green, got.blue), (1, 4, 5, 6));
        assert_eq!(bkgd(&p, &padded(&[2]), 2, &pal), Err(Refusal::BadIndex));
        // An info with no palette keeps the index and zero colours.
        let got = bkgd(&p, &padded(&[9]), 0, &pal).unwrap();
        assert_eq!((got.index, got.red, got.green, got.blue), (9, 0, 0, 0));
        // An index the info allows but the decoder's copy lacks is black.
        let got = bkgd(&p, &padded(&[3]), 5, &pal).unwrap();
        assert_eq!((got.index, got.red, got.green, got.blue), (3, 0, 0, 0));
    }

    #[test]
    fn bkgd_of_gray_and_colour_images() {
        let got = bkgd(&img(0, 4), &padded(&[0, 15]), 0, &[]).unwrap();
        assert_eq!((got.gray, got.red, got.green, got.blue), (15, 15, 15, 15));
        assert_eq!(
            bkgd(&img(0, 4), &padded(&[0, 16]), 0, &[]),
            Err(Refusal::BadGray)
        );
        assert_eq!(
            bkgd(&img(0, 8), &padded(&[1, 0]), 0, &[]),
            Err(Refusal::BadGray)
        );
        assert!(bkgd(&img(0, 8), &padded(&[0, 255]), 0, &[]).is_ok());
        assert!(bkgd(&img(0, 1), &padded(&[0, 1]), 0, &[]).is_ok());
        assert_eq!(
            bkgd(&img(0, 1), &padded(&[0, 2]), 0, &[]),
            Err(Refusal::BadGray)
        );
        // 16-bit samples are not limited.
        assert_eq!(
            bkgd(&img(0, 16), &padded(&[0xff, 0xff]), 0, &[])
                .unwrap()
                .gray,
            0xffff
        );
        let got = bkgd(&img(2, 8), &padded(&[0, 1, 0, 2, 0, 3]), 0, &[]).unwrap();
        assert_eq!((got.red, got.green, got.blue, got.gray), (1, 2, 3, 0));
        assert_eq!(
            bkgd(&img(2, 8), &padded(&[0, 1, 1, 2, 0, 3]), 0, &[]),
            Err(Refusal::BadColor)
        );
        assert!(bkgd(&img(2, 16), &padded(&[1, 1, 1, 2, 1, 3]), 0, &[]).is_ok());
    }

    #[test]
    fn hist_must_match_the_palette() {
        assert_eq!(hist_len(8, 4), Ok(4));
        assert_eq!(hist_len(8, 5), Err(BadValue));
        assert_eq!(hist_len(7, 3), Err(BadValue));
        assert_eq!(hist_len(0, 0), Ok(0));
        assert_eq!(hist_len(512, 256), Ok(256));
        assert_eq!(hist_len(514, 257), Err(BadValue));
        assert_eq!(hist_len(u32::MAX, 0xffff), Err(BadValue));
    }

    #[test]
    fn exif_starts_with_a_byte_order_and_the_magic_number() {
        assert_eq!(exif(&[0x49, 0x49, 0x2a, 0x00, 1]), Ok(()));
        assert_eq!(exif(&[0x4d, 0x4d, 0x00, 0x2a]), Ok(()));
        assert_eq!(exif(&[0x49, 0x49, 0x00, 0x2a]), Err(BadValue));
        assert_eq!(exif(&[0, 0, 0, 0]), Err(BadValue));
        // Shorter than the dispatcher allows: refused, not a panic.
        assert_eq!(exif(&[0x49, 0x49, 0x2a]), Err(BadValue));
    }

    #[test]
    fn time_is_read_in_field_order() {
        assert_eq!(
            time(&[0x07, 0xe9, 12, 31, 23, 59, 60]),
            Time {
                pad: 0,
                year: 2025,
                month: 12,
                day: 31,
                hour: 23,
                minute: 59,
                second: 60
            }
        );
    }

    /// `data` followed by the NUL the handlers' buffers carry.
    fn nul(data: &[u8]) -> Vec<u8> {
        let mut v = data.to_vec();
        v.push(0);
        v
    }

    #[test]
    fn a_memory_limit_of_0_is_no_limit() {
        // As Wolfi's libpng 1.6.59 stores what png_set_chunk_malloc_max is given.
        assert_eq!(malloc_limit(0), usize::MAX);
        assert_eq!(malloc_limit(1), 1);
        assert_eq!(malloc_limit(8_000_000), 8_000_000);
        assert_eq!(malloc_limit(usize::MAX), usize::MAX);
    }

    #[test]
    fn a_chunk_block_is_within_the_limit_as_libpng_tests_it() {
        // png_read_buffer's `new_size > png_chunk_max(png_ptr)` refuses.
        let edges = [0, 1, 2, 7, 8, 9, 8_000_000, usize::MAX - 1, usize::MAX];
        for n in edges {
            for user in edges {
                let max = malloc_limit(user);
                assert_eq!(within_limit(n, max), n <= max, "{n} {max}");
                assert_eq!(within_limit(n, max), user == 0 || n <= user, "{n} {user}");
            }
        }
    }

    #[test]
    fn the_idat_read_size_is_cut_to_the_limit_and_the_chunk() {
        // png_read_IDAT_data: IDAT_read_size, then the limit, then idat_size.
        let sizes = [0u32, 1, 3, 8192, u32::MAX];
        let maxes = [1usize, 2, 3, 8192, 8_000_000, usize::MAX];
        for read_size in sizes {
            for max in maxes {
                for left in sizes {
                    let want = (read_size as usize).min(max).min(left as usize);
                    assert_eq!(idat_read_size(read_size, max, left), want);
                }
            }
        }
        assert_eq!(idat_read_size(8192, 3, 100), 3);
        assert_eq!(idat_read_size(8192, 8_000_000, 100), 100);
        assert_eq!(idat_read_size(5, 8_000_000, 100), 5);
    }

    #[test]
    fn the_cache_limit_counts_down() {
        let mut m = 0;
        for _ in 0..5 {
            assert_eq!(cache_gate(&mut m), Cache::Proceed);
        }
        assert_eq!(m, 0, "no limit");
        let mut m = 4;
        assert_eq!(cache_gate(&mut m), Cache::Proceed);
        assert_eq!(cache_gate(&mut m), Cache::Proceed);
        assert_eq!(cache_gate(&mut m), Cache::SkipWithMessage);
        assert_eq!(m, 1);
        assert_eq!(cache_gate(&mut m), Cache::SkipQuietly);
        assert_eq!(cache_gate(&mut m), Cache::SkipQuietly);
        let mut m = 1;
        assert_eq!(cache_gate(&mut m), Cache::SkipQuietly);
    }

    #[test]
    fn text_splits_at_the_first_nul() {
        let d = b"key\0some text";
        let t = text(&nul(d), d.len());
        assert_eq!((t.key_len, t.text_start, t.text_len), (3, 4, 9));
        // No NUL: all keyword, empty text.
        let d = b"keyonly";
        let t = text(&nul(d), d.len());
        assert_eq!((t.key_len, t.text_start, t.text_len), (7, 7, 0));
        // A NUL inside the text ends it.
        let d = b"k\0ab\0cd";
        let t = text(&nul(d), d.len());
        assert_eq!((t.key_len, t.text_start, t.text_len), (1, 2, 2));
        // An empty keyword and empty text.
        let d = b"\0";
        let t = text(&nul(d), 1);
        assert_eq!((t.key_len, t.text_start, t.text_len), (0, 1, 0));
    }

    #[test]
    fn text_errors_carry_upstreams_messages() {
        assert_eq!(TextError::BadKeyword.invalid(), Invalid(c"bad keyword"));
        assert_eq!(TextError::Truncated.invalid(), Invalid(c"truncated"));
        assert_eq!(
            TextError::UnknownCompression.invalid(),
            Invalid(c"unknown compression type")
        );
        assert_eq!(
            TextError::BadCompressionInfo.invalid(),
            Invalid(c"bad compression info")
        );
    }

    #[test]
    fn ztxt_heads() {
        assert_eq!(ztxt_head(&nul(b"key\0\0xyz"), 8), Ok(3));
        assert_eq!(ztxt_head(&nul(b"\0\0xyz"), 5), Err(TextError::BadKeyword));
        let long = [b'a'; 80];
        let mut d = long.to_vec();
        d.extend_from_slice(&[0, 0, 1]);
        assert_eq!(ztxt_head(&nul(&d), d.len()), Err(TextError::BadKeyword));
        let mut d = long[..79].to_vec();
        d.extend_from_slice(&[0, 0, 1]);
        assert_eq!(ztxt_head(&nul(&d), d.len()), Ok(79));
        assert_eq!(ztxt_head(&nul(b"key\0\0"), 5), Err(TextError::Truncated));
        assert_eq!(
            ztxt_head(&nul(b"key\0\x01xyz"), 8),
            Err(TextError::UnknownCompression)
        );
    }

    #[test]
    fn itxt_plain_and_compressed() {
        // key, flag 0, method 0, "en", "Schl", text
        let d = b"key\0\0\0en\0Schl\0text";
        let h = itxt_head(&nul(d), d.len()).unwrap();
        assert_eq!(h.language_offset, 6);
        assert_eq!(h.translated_keyword_offset, 9);
        assert_eq!(h.prefix_length, 14);
        assert_eq!(h.body, ItxtBody::Plain(4));
        let d = b"key\0\x01\0\0\0xyz";
        let h = itxt_head(&nul(d), d.len()).unwrap();
        assert_eq!((h.language_offset, h.translated_keyword_offset), (6, 7));
        assert_eq!(h.prefix_length, 8);
        assert_eq!(h.body, ItxtBody::Compressed);
        // Plain text may be empty; compressed text may not.
        let d = b"key\0\0\0\0\0";
        assert_eq!(
            itxt_head(&nul(d), d.len()).unwrap().body,
            ItxtBody::Plain(0)
        );
        let d = b"key\0\x01\0\0\0";
        assert_eq!(itxt_head(&nul(d), d.len()), Err(TextError::Truncated));
    }

    #[test]
    fn itxt_errors() {
        assert_eq!(
            itxt_head(&nul(b"\0\0\0\0\0\0"), 6),
            Err(TextError::BadKeyword)
        );
        assert_eq!(itxt_head(&nul(b"key\0\0\0"), 6), Err(TextError::Truncated));
        assert_eq!(
            itxt_head(&nul(b"key\0\x02\0\0\0x"), 9),
            Err(TextError::BadCompressionInfo)
        );
        assert_eq!(
            itxt_head(&nul(b"key\0\x01\x01\0\0x"), 9),
            Err(TextError::BadCompressionInfo)
        );
        // The language and translated keyword run off the end.
        assert_eq!(
            itxt_head(&nul(b"key\0\0\0abcde"), 10),
            Err(TextError::Truncated)
        );
        // Only the translated keyword runs off the end.
        assert_eq!(
            itxt_head(&nul(b"key\0\0\0en\0abc"), 12),
            Err(TextError::Truncated)
        );
    }

    #[test]
    fn splt_8_and_16_bit() {
        let mut d = b"pal\0\x08".to_vec();
        d.extend_from_slice(&[1, 2, 3, 4, 0, 5, 5, 6, 7, 8, 1, 0]);
        let p = splt(&nul(&d), d.len()).unwrap();
        assert_eq!((p.name_len, p.depth), (3, 8));
        assert_eq!(p.entries, vec![[1, 2, 3, 4, 5], [5, 6, 7, 8, 256]]);
        let mut d = b"p\0\x10".to_vec();
        d.extend_from_slice(&[0, 1, 0, 2, 0, 3, 0, 4, 0, 5]);
        let p = splt(&nul(&d), d.len()).unwrap();
        assert_eq!(p.entries, vec![[1, 2, 3, 4, 5]]);
        // A depth with no byte after it is malformed: an sPLT without
        // entries never gets as far as the setter.
        assert_eq!(
            splt(&nul(b"p\0\x08"), 3),
            Err(Invalid(c"malformed sPLT chunk"))
        );
        assert_eq!(
            splt(&nul(b"p\0\x08\x01"), 4),
            Err(Invalid(c"sPLT chunk has bad length"))
        );
    }

    #[test]
    fn splt_errors() {
        assert_eq!(
            splt(&nul(b"name"), 4),
            Err(Invalid(c"malformed sPLT chunk"))
        );
        assert_eq!(
            splt(&nul(b"name\0"), 5),
            Err(Invalid(c"malformed sPLT chunk"))
        );
        assert_eq!(splt(&nul(b"\0"), 1), Err(Invalid(c"malformed sPLT chunk")));
        assert_eq!(
            splt(&nul(b"p\0\x08\x01\x02\x03"), 6),
            Err(Invalid(c"sPLT chunk has bad length"))
        );
        assert_eq!(
            splt(&nul(b"p\0\x10\x01\x02\x03\x04\x05\x06\x07\x08\x09"), 12),
            Err(Invalid(c"sPLT chunk has bad length"))
        );
    }

    /// An sPLT chunk: the palette's name, depth and entries.
    #[derive(Clone, Debug, PartialEq, Eq)]
    struct Splt {
        name_len: usize,
        depth: u8,
        entries: Vec<[u16; 5]>,
    }

    /// The entries `splt_head` and `splt_fill` find, as the handler reads
    /// them.
    fn splt(buf: &[u8], length: usize) -> Result<Splt, Invalid> {
        let head = splt_head(buf, length).map_err(SpltError::invalid)?;
        let l = head.layout();
        let mut out = vec![SpltEntry::default(); l.count];
        assert!(splt_fill(buf, &head, &mut out));
        Ok(Splt {
            name_len: l.name_len,
            depth: l.depth,
            entries: out
                .iter()
                .map(|e| [e.red, e.green, e.blue, e.alpha, e.frequency])
                .collect(),
        })
    }

    #[test]
    fn splt_fill_needs_the_chunk_and_a_slot_per_entry() {
        let mut d = b"p\0\x08".to_vec();
        d.extend_from_slice(&[1, 2, 3, 4, 0, 5, 5, 6, 7, 8, 1, 0]);
        let buf = nul(&d);
        let head = splt_head(&buf, d.len()).unwrap();
        let mark = SpltEntry {
            red: 9,
            ..SpltEntry::default()
        };
        // Too few slots, too many, or a buffer without the chunk's NUL:
        // nothing is written.
        for n in [0, 1, 3] {
            let mut out = vec![mark; n];
            assert!(!splt_fill(&buf, &head, &mut out));
            assert_eq!(out, vec![mark; n]);
        }
        let mut out = vec![mark; 2];
        assert!(!splt_fill(&buf[..d.len()], &head, &mut out));
        assert_eq!(out, vec![mark; 2]);
        assert!(splt_fill(&buf, &head, &mut out));
        assert_eq!(
            out[1],
            SpltEntry {
                red: 5,
                green: 6,
                blue: 7,
                alpha: 8,
                frequency: 256,
            }
        );
    }

    fn pcal_chunk(kind: u8, nparams: u8, params: &[&[u8]]) -> Vec<u8> {
        let mut d = b"purpose\0".to_vec();
        d.extend_from_slice(&(-5i32).to_be_bytes());
        d.extend_from_slice(&7i32.to_be_bytes());
        d.extend_from_slice(&[kind, nparams]);
        d.extend_from_slice(b"mm");
        for p in params {
            d.push(0);
            d.extend_from_slice(p);
        }
        d
    }

    /// The parameter offsets `pcal_param_starts` finds.
    fn pcal_params(buf: &[u8], length: usize, h: &PcalHead) -> Result<Vec<usize>, PcalError> {
        let mut starts = [0usize; 255];
        pcal_param_starts(buf, length, h.units_offset, h.nparams, &mut starts)?;
        Ok(starts[..usize::from(h.nparams)].to_vec())
    }

    #[test]
    fn splt_and_pcal_errors_carry_upstreams_messages() {
        assert_eq!(
            SpltError::Malformed.invalid(),
            Invalid(c"malformed sPLT chunk")
        );
        assert_eq!(
            SpltError::BadLength.invalid(),
            Invalid(c"sPLT chunk has bad length")
        );
        assert_eq!(PcalError::Invalid.invalid(), Invalid(c"invalid"));
        assert_eq!(
            PcalError::BadCount.invalid(),
            Invalid(c"invalid parameter count")
        );
        assert_eq!(PcalError::BadData.invalid(), Invalid(c"invalid data"));
    }

    #[test]
    fn splt_head_counts_the_entries() {
        let mut d = b"pal\0\x10".to_vec();
        d.extend_from_slice(&[0; 30]);
        assert_eq!(
            splt_head(&nul(&d), d.len()).map(|h| h.layout()),
            Ok(SpltLayout {
                name_len: 3,
                depth: 16,
                entries_at: 5,
                entry_size: 10,
                count: 3,
            })
        );
        // No entries at all is a whole number of them.
        let d = b"pal\0\x08";
        assert_eq!(splt_head(&nul(d), d.len()), Err(SpltError::Malformed));
        let d = b"pal\0\x08\x00";
        assert_eq!(splt_head(&nul(d), d.len()), Err(SpltError::BadLength));
    }

    #[test]
    fn pcal_parameters_at_the_chunks_end() {
        // Units that run to the end leave no room for a parameter.
        let d = pcal_chunk(9, 1, &[]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!(pcal_params(&buf, d.len(), &h), Err(PcalError::BadData));
        // An empty last parameter after the chunk's last byte, a NUL, ends
        // at the NUL after the chunk.
        let d = pcal_chunk(9, 1, &[b""]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!(pcal_params(&buf, d.len(), &h), Ok(vec![d.len()]));
        // None asked for: nothing to walk.
        let d = pcal_chunk(9, 0, &[]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!(pcal_params(&buf, d.len(), &h), Ok(vec![]));
    }

    #[test]
    fn pcal_reads_the_head_and_the_parameters() {
        let d = pcal_chunk(0, 2, &[b"1", b"2.5"]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!(
            (h.purpose_len, h.x0, h.x1, h.kind, h.nparams),
            (7, -5, 7, 0, 2)
        );
        assert_eq!(h.units_offset, 18);
        assert!(!h.unrecognized);
        assert_eq!(&buf[h.units_offset..h.units_offset + 2], b"mm");
        let starts = pcal_params(&buf, d.len(), &h).unwrap();
        assert_eq!(starts.len(), 2);
        assert_eq!(&buf[starts[0]..starts[0] + 1], b"1");
        assert_eq!(&buf[starts[1]..starts[1] + 3], b"2.5");
    }

    /// `png_handle_pCAL` reads X0 and X1 with `png_get_int_32`, which
    /// reads 80 00 00 00 as 0.
    #[test]
    fn pcal_reads_minus_2_to_the_31_as_0() {
        let mut d = pcal_chunk(0, 2, &[b"1", b"2"]);
        d[8..12].copy_from_slice(&[0x80, 0, 0, 0]);
        d[12..16].copy_from_slice(&[0x80, 0, 0, 1]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!((h.x0, h.x1), (0, -0x7fff_ffff));
    }

    #[test]
    fn pcal_refuses_the_wrong_parameter_count_for_a_known_type() {
        for (kind, n) in [(0, 3), (1, 2), (2, 4), (3, 3)] {
            let d = pcal_chunk(kind, n, &[]);
            assert_eq!(
                pcal_head(&nul(&d), d.len()),
                Err(PcalError::BadCount),
                "type {kind}"
            );
        }
        for (kind, n) in [(0, 2), (1, 3), (2, 3), (3, 4)] {
            let d = pcal_chunk(kind, n, &[]);
            assert!(pcal_head(&nul(&d), d.len()).is_ok(), "type {kind}");
        }
    }

    #[test]
    fn pcal_goes_on_after_an_unrecognized_type() {
        let d = pcal_chunk(9, 0, &[]);
        let h = pcal_head(&nul(&d), d.len()).unwrap();
        assert!(h.unrecognized);
        assert_eq!(h.kind, 9);
    }

    #[test]
    fn pcal_needs_twelve_bytes_after_the_purpose() {
        // 13 bytes follow the purpose: the NUL, two values, the type and
        // count, and two bytes of units.
        let d = pcal_chunk(9, 0, &[]);
        assert_eq!(d.len() - 7, 13);
        assert!(pcal_head(&nul(&d), d.len()).is_ok());
        // One byte less (a single byte of units) is already too short.
        let d = &d[..d.len() - 1];
        assert_eq!(d.len() - 7, 12);
        assert_eq!(pcal_head(&nul(d), d.len()), Err(PcalError::Invalid));
        let d = &d[..d.len() - 1];
        assert_eq!(pcal_head(&nul(d), d.len()), Err(PcalError::Invalid));
    }

    #[test]
    fn pcal_parameters_must_fit_in_the_chunk() {
        // Two parameters promised, one present: the walk runs off the end.
        let d = pcal_chunk(0, 2, &[b"1"]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert_eq!(pcal_params(&buf, d.len(), &h), Err(PcalError::BadData));
        // The last may be empty.
        let d = pcal_chunk(0, 2, &[b"1", b""]);
        let buf = nul(&d);
        let h = pcal_head(&buf, d.len()).unwrap();
        assert!(pcal_params(&buf, d.len(), &h).is_ok());
    }

    fn scal_chunk(unit: u8, w: &[u8], h: &[u8]) -> Vec<u8> {
        let mut d = vec![unit];
        d.extend_from_slice(w);
        d.push(0);
        d.extend_from_slice(h);
        d
    }

    #[test]
    fn scal_reads_two_positive_numbers() {
        let d = scal_chunk(1, b"1.5", b"2e3");
        assert_eq!(scal(&nul(&d), d.len()), Ok((1, 5)));
        let d = scal_chunk(2, b"0.001", b"1");
        assert_eq!(scal(&nul(&d), d.len()), Ok((2, 7)));
    }

    #[test]
    fn scal_parts_are_the_two_numbers() {
        let d = scal_chunk(1, b"1.5", b"2e3");
        let b = nul(&d);
        assert_eq!(scal_parts(&b, d.len()), Ok((1, &b"1.5"[..], &b"2e3"[..])));
        let d = scal_chunk(2, b"0.001", b"1");
        let b = nul(&d);
        assert_eq!(scal_parts(&b, d.len()), Ok((2, &b"0.001"[..], &b"1"[..])));
        let d = scal_chunk(3, b"1", b"1");
        assert_eq!(scal_parts(&nul(&d), d.len()), Err(ScalError::BadUnit));
        let d = scal_chunk(1, b"1", b"0");
        assert_eq!(
            scal_parts(&nul(&d), d.len()),
            Err(ScalError::NonPositiveHeight)
        );
    }

    #[test]
    fn scal_errors_in_upstreams_order() {
        let e = |d: Vec<u8>| scal(&nul(&d), d.len()).map_err(ScalError::invalid);
        // CVE-2011-2692: an empty sCAL chunk; the unit read is the NUL.
        assert_eq!(e(vec![]), Err(Invalid(c"invalid unit")));
        assert_eq!(e(scal_chunk(0, b"1", b"1")), Err(Invalid(c"invalid unit")));
        assert_eq!(e(scal_chunk(3, b"1", b"1")), Err(Invalid(c"invalid unit")));
        assert_eq!(
            e(scal_chunk(1, b"x", b"1")),
            Err(Invalid(c"bad width format"))
        );
        assert_eq!(
            e(scal_chunk(1, b"", b"1")),
            Err(Invalid(c"bad width format"))
        );
        // No NUL after the width.
        assert_eq!(e(vec![1, b'1']), Err(Invalid(c"bad width format")));
        assert_eq!(
            e(scal_chunk(1, b"0", b"1")),
            Err(Invalid(c"non-positive width"))
        );
        assert_eq!(
            e(scal_chunk(1, b"-1", b"1")),
            Err(Invalid(c"non-positive width"))
        );
        assert_eq!(
            e(scal_chunk(1, b"1", b"x")),
            Err(Invalid(c"bad height format"))
        );
        assert_eq!(
            e(scal_chunk(1, b"1", b"1x")),
            Err(Invalid(c"bad height format"))
        );
        assert_eq!(
            e(scal_chunk(1, b"1", b"0")),
            Err(Invalid(c"non-positive height"))
        );
    }

    #[test]
    fn user_chunk_callbacks_decide_what_is_kept() {
        assert_eq!(after_user(-1, KEEP_ALWAYS, 0), AfterUser::Error);
        assert_eq!(after_user(1, KEEP_ALWAYS, 0), AfterUser::Handled);
        // Not handled: the chunk is kept if safe, and forcing that warns
        // when the application's default would not keep it.
        assert_eq!(
            after_user(0, KEEP_AS_DEFAULT, KEEP_AS_DEFAULT),
            AfterUser::Unhandled {
                keep: KEEP_IF_SAFE,
                forced: true
            }
        );
        assert_eq!(
            after_user(0, KEEP_NEVER, KEEP_ALWAYS),
            AfterUser::Unhandled {
                keep: KEEP_IF_SAFE,
                forced: false
            }
        );
        assert_eq!(
            after_user(0, KEEP_AS_DEFAULT, KEEP_IF_SAFE),
            AfterUser::Unhandled {
                keep: KEEP_IF_SAFE,
                forced: false
            }
        );
        assert_eq!(
            after_user(0, KEEP_ALWAYS, KEEP_NEVER),
            AfterUser::Unhandled {
                keep: KEEP_ALWAYS,
                forced: false
            }
        );
        assert_eq!(
            after_user(0, KEEP_IF_SAFE, KEEP_NEVER),
            AfterUser::Unhandled {
                keep: KEEP_IF_SAFE,
                forced: false
            }
        );
    }

    #[test]
    fn unknown_chunks_are_kept_by_policy() {
        assert!(is_kept(KEEP_ALWAYS, false));
        assert!(is_kept(KEEP_ALWAYS, true));
        assert!(is_kept(KEEP_IF_SAFE, true));
        assert!(!is_kept(KEEP_IF_SAFE, false));
        assert!(!is_kept(KEEP_NEVER, true));
        assert!(!is_kept(KEEP_AS_DEFAULT, true));
    }

    #[test]
    fn the_unknown_chunk_store_limit() {
        let mut m = 0;
        assert_eq!(store_gate(&mut m), Store::Yes);
        assert_eq!(m, 0);
        let mut m = 3;
        assert_eq!(store_gate(&mut m), Store::Yes);
        assert_eq!(m, 2);
        assert_eq!(store_gate(&mut m), Store::NoWithMessage);
        assert_eq!(m, 1);
        assert_eq!(store_gate(&mut m), Store::No);
        assert_eq!(m, 1);
    }

    #[test]
    fn integers_are_big_endian() {
        assert_eq!(be16(&[1, 2]), 0x0102);
        assert_eq!(be32(&[1, 2, 3, 4]), 0x0102_0304);
        assert_eq!(be_i32(&[0xff, 0xff, 0xff, 0xfe]), -2);
        // png_get_int_32 reads the one value without a positive
        // counterpart as 0.
        assert_eq!(be_i32(&[0x80, 0, 0, 0]), 0);
        assert_eq!(be_i32(&[0x80, 0, 0, 1]), -0x7fff_ffff);
    }
}
