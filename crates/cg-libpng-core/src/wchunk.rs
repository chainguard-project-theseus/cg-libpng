//! The data of the chunks the writer emits: what each chunk writer checks,
//! the warnings it raises, what it rewrites, and the bytes it writes.
//!
//! Each builder returns the chunk's name and data, without the length, the
//! name or the CRC that frame it, and the warnings in the order upstream
//! raises them. A builder that refuses returns a `Fatal` with upstream's
//! `png_error` text and the warnings raised before it.
//!
//! The core does not call zlib. For iCCP, zTXt and compressed iTXt the
//! builder returns the uncompressed prefix and the input to deflate; the
//! caller deflates it, checks the length (`wzlib::compressed_over` and
//! `wzlib::compressed_fits`) and appends the result to the prefix.
//!
//! Upstream: the `png_write_<chunk>` functions in pngwutil.c,
//! `png_check_keyword` in pngset.c, and the MNG check and text dispatch of
//! `png_write_info_before_PLTE` and `png_write_info` in pngwrite.c.
//!
//! Strings are passed as the bytes of a C string; a NUL ends one early, as
//! `strlen` would. `None` stands for a NULL pointer.
//!
//! Nothing here allocates, so a `Fatal` carries its warnings inline; the
//! builders' error type is large and stays on the stack.

#![allow(clippy::result_large_err)]

use std::ffi::CStr;

use crate::fixed::{Few, Fixed};
use crate::ihdr::{INTRAPIXEL_DIFFERENCING, Ihdr, MNG_FILTER_64, UINT_31_MAX};
use crate::info::{Chromaticities, Cicp, Color, Color8, Color16, Mastering, Time};
use crate::stored::{ITXT_COMPRESSION_NONE, SpltEntry, TEXT_COMPRESSION_NONE};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use vstd::bits::lemma_u16_shr_is_div;
use vstd::prelude::*;

verus! {

/// `PNG_TEXT_COMPRESSION_zTXt`.
pub const TEXT_COMPRESSION_ZTXT: i32 = 0;
/// `PNG_ITXT_COMPRESSION_zTXt`.
pub const ITXT_COMPRESSION_ZTXT: i32 = 2;
/// The longest keyword, without its NUL.
pub const KEYWORD_MAX: usize = 79;
/// `PNG_FLAG_MNG_EMPTY_PLTE`, a bit of `png_permit_mng_features`' mask.
pub const MNG_EMPTY_PLTE: u32 = 0x01;
/// `PNG_NO_FILTERS`: no filter choice made yet.
pub const NO_FILTERS: u8 = 0x00;
/// `PNG_FILTER_NONE`.
pub const FILTER_NONE: u8 = 0x08;
/// `PNG_ALL_FILTERS`.
pub const ALL_FILTERS: u8 = 0xf8;
/// `PNG_COLOR_TYPE_GRAY`.
pub const COLOR_TYPE_GRAY: u8 = 0;
/// `PNG_COLOR_TYPE_RGB`.
pub const COLOR_TYPE_RGB: u8 = 2;
/// `PNG_COLOR_TYPE_PALETTE`.
pub const COLOR_TYPE_PALETTE: u8 = 3;
/// `PNG_COLOR_TYPE_GRAY_ALPHA`.
pub const COLOR_TYPE_GRAY_ALPHA: u8 = 4;
/// `PNG_COLOR_TYPE_RGB_ALPHA`.
pub const COLOR_TYPE_RGB_ALPHA: u8 = 6;
/// `PNG_COLOR_MASK_COLOR`.
pub const COLOR_MASK_COLOR: u8 = 2;
/// `PNG_COLOR_MASK_ALPHA`.
pub const COLOR_MASK_ALPHA: u8 = 4;
/// `PNG_MAX_PALETTE_LENGTH`.
pub const MAX_PALETTE_LENGTH: u32 = 256;
/// `PNG_sRGB_INTENT_LAST`.
pub const SRGB_INTENT_LAST: i32 = 4;
/// `PNG_OFFSET_LAST`.
pub const OFFSET_LAST: i32 = 2;
/// `PNG_RESOLUTION_LAST`.
pub const RESOLUTION_LAST: i32 = 2;
/// The shortest ICC profile: the 128-byte header and the tag count.
pub const ICC_MIN: u32 = 132;
/// The size of `png_write_sCAL_s`' buffer.
pub const SCAL_BUFFER: usize = 64;

} // verus!

verus! {

/// `PNG_EQUATION_LAST`.
const EQUATION_LAST: i32 = 4;
/// `PNG_WARNING_PARAMETER_SIZE`: a parameter holds at most 31 bytes.
const WARNING_PARAMETER_MAX: usize = 31;

} // verus!

verus! {

/// The warnings and errors the chunk writers raise, one per message
/// (`Msg::text` gives upstream's words, outside `verus!`, which takes no
/// C-string literals).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Msg {
    /// "Can't write sCAL (buffer too small)"
    CannotWriteScalBufferTooSmall,
    /// "No pCAL data": `png_write_info` with the pCAL bit and no chunk.
    NoPcalData,
    /// "No sCAL data": `png_write_info` with the sCAL bit and no chunk.
    NoScalData,
    /// "Can't write tRNS with an alpha channel"
    CannotWriteTrnsWithAnAlphaChannel,
    /// "compressed data too long"
    CompressedDataTooLong,
    /// "ICC profile length invalid (not a multiple of 4)"
    IccProfileLengthInvalidNotAMultipleOf4,
    /// "ICC profile too short"
    IccProfileTooShort,
    /// "iCCP: invalid keyword"
    IccpInvalidKeyword,
    /// "Ignoring attempt to write bKGD chunk out-of-range for bit_depth"
    IgnoringAttemptToWriteBkgdChunkOutOfRangeForBitDepth,
    /// "Ignoring attempt to write 16-bit bKGD chunk when bit_depth is 8"
    IgnoringAttemptToWriteSixteenBitBkgdChunkWhenBitDepthIs8,
    /// "Ignoring attempt to write 16-bit tRNS chunk when bit_depth is 8"
    IgnoringAttemptToWriteSixteenBitTrnsChunkWhenBitDepthIs8,
    /// "Ignoring attempt to write tRNS chunk out-of-range for bit_depth"
    IgnoringAttemptToWriteTrnsChunkOutOfRangeForBitDepth,
    /// "Ignoring request to write a PLTE chunk in grayscale PNG"
    IgnoringRequestToWriteAPlteChunkInGrayscalePng,
    /// "Incorrect data in iCCP"
    IncorrectDataInIccp,
    /// "Invalid background palette index"
    InvalidBackgroundPaletteIndex,
    /// "Invalid bit depth for grayscale+alpha image"
    InvalidBitDepthForGrayscaleAlphaImage,
    /// "Invalid bit depth for grayscale image"
    InvalidBitDepthForGrayscaleImage,
    /// "Invalid bit depth for paletted image"
    InvalidBitDepthForPalettedImage,
    /// "Invalid bit depth for RGB image"
    InvalidBitDepthForRgbImage,
    /// "Invalid bit depth for RGBA image"
    InvalidBitDepthForRgbaImage,
    /// "Invalid compression type specified"
    InvalidCompressionTypeSpecified,
    /// "Invalid filter type specified"
    InvalidFilterTypeSpecified,
    /// "Invalid image color type specified"
    InvalidImageColorTypeSpecified,
    /// "Invalid interlace type specified"
    InvalidInterlaceTypeSpecified,
    /// "Invalid number of colors in palette"
    InvalidNumberOfColorsInPalette,
    /// "Invalid number of histogram entries specified"
    InvalidNumberOfHistogramEntriesSpecified,
    /// "Invalid number of transparent colors specified"
    InvalidNumberOfTransparentColorsSpecified,
    /// "Invalid sBIT depth specified"
    InvalidSbitDepthSpecified,
    /// "Invalid sRGB rendering intent specified"
    InvalidSrgbRenderingIntentSpecified,
    /// "Invalid time specified for tIME chunk"
    InvalidTimeSpecifiedForTimeChunk,
    /// "iTXt: invalid compression"
    ItxtInvalidCompression,
    /// "iTXt: invalid keyword"
    ItxtInvalidKeyword,
    /// "iTXt: uncompressed text too long"
    ItxtUncompressedTextTooLong,
    /// "keyword truncated"
    KeywordTruncated,
    /// "length exceeds PNG maximum"
    LengthExceedsPngMaximum,
    /// "MNG features are not allowed in a PNG datastream"
    MngFeaturesAreNotAllowedInAPngDatastream,
    /// "No profile for iCCP chunk"
    NoProfileForIccpChunk,
    /// "pCAL: invalid keyword"
    PcalInvalidKeyword,
    /// "sPLT: invalid keyword"
    SpltInvalidKeyword,
    /// "tEXt: invalid keyword"
    TextInvalidKeyword,
    /// "tEXt: text too long"
    TextTextTooLong,
    /// "Unrecognized equation type for pCAL chunk"
    UnrecognizedEquationTypeForPcalChunk,
    /// "Unrecognized unit type for oFFs chunk"
    UnrecognizedUnitTypeForOffsChunk,
    /// "Unrecognized unit type for pHYs chunk"
    UnrecognizedUnitTypeForPhysChunk,
    /// "zTXt: invalid compression type"
    ZtxtInvalidCompressionType,
    /// "zTXt: invalid keyword"
    ZtxtInvalidKeyword,
}

} // verus!

impl Msg {
    /// The text upstream raises.
    pub fn text(self) -> &'static CStr {
        match self {
            Msg::CannotWriteScalBufferTooSmall => c"Can't write sCAL (buffer too small)",
            Msg::NoPcalData => c"No pCAL data",
            Msg::NoScalData => c"No sCAL data",
            Msg::CannotWriteTrnsWithAnAlphaChannel => c"Can't write tRNS with an alpha channel",
            Msg::CompressedDataTooLong => c"compressed data too long",
            Msg::IccProfileLengthInvalidNotAMultipleOf4 => {
                c"ICC profile length invalid (not a multiple of 4)"
            }
            Msg::IccProfileTooShort => c"ICC profile too short",
            Msg::IccpInvalidKeyword => c"iCCP: invalid keyword",
            Msg::IgnoringAttemptToWriteBkgdChunkOutOfRangeForBitDepth => {
                c"Ignoring attempt to write bKGD chunk out-of-range for bit_depth"
            }
            Msg::IgnoringAttemptToWriteSixteenBitBkgdChunkWhenBitDepthIs8 => {
                c"Ignoring attempt to write 16-bit bKGD chunk when bit_depth is 8"
            }
            Msg::IgnoringAttemptToWriteSixteenBitTrnsChunkWhenBitDepthIs8 => {
                c"Ignoring attempt to write 16-bit tRNS chunk when bit_depth is 8"
            }
            Msg::IgnoringAttemptToWriteTrnsChunkOutOfRangeForBitDepth => {
                c"Ignoring attempt to write tRNS chunk out-of-range for bit_depth"
            }
            Msg::IgnoringRequestToWriteAPlteChunkInGrayscalePng => {
                c"Ignoring request to write a PLTE chunk in grayscale PNG"
            }
            Msg::IncorrectDataInIccp => c"Incorrect data in iCCP",
            Msg::InvalidBackgroundPaletteIndex => c"Invalid background palette index",
            Msg::InvalidBitDepthForGrayscaleAlphaImage => {
                c"Invalid bit depth for grayscale+alpha image"
            }
            Msg::InvalidBitDepthForGrayscaleImage => c"Invalid bit depth for grayscale image",
            Msg::InvalidBitDepthForPalettedImage => c"Invalid bit depth for paletted image",
            Msg::InvalidBitDepthForRgbImage => c"Invalid bit depth for RGB image",
            Msg::InvalidBitDepthForRgbaImage => c"Invalid bit depth for RGBA image",
            Msg::InvalidCompressionTypeSpecified => c"Invalid compression type specified",
            Msg::InvalidFilterTypeSpecified => c"Invalid filter type specified",
            Msg::InvalidImageColorTypeSpecified => c"Invalid image color type specified",
            Msg::InvalidInterlaceTypeSpecified => c"Invalid interlace type specified",
            Msg::InvalidNumberOfColorsInPalette => c"Invalid number of colors in palette",
            Msg::InvalidNumberOfHistogramEntriesSpecified => {
                c"Invalid number of histogram entries specified"
            }
            Msg::InvalidNumberOfTransparentColorsSpecified => {
                c"Invalid number of transparent colors specified"
            }
            Msg::InvalidSbitDepthSpecified => c"Invalid sBIT depth specified",
            Msg::InvalidSrgbRenderingIntentSpecified => c"Invalid sRGB rendering intent specified",
            Msg::InvalidTimeSpecifiedForTimeChunk => c"Invalid time specified for tIME chunk",
            Msg::ItxtInvalidCompression => c"iTXt: invalid compression",
            Msg::ItxtInvalidKeyword => c"iTXt: invalid keyword",
            Msg::ItxtUncompressedTextTooLong => c"iTXt: uncompressed text too long",
            Msg::KeywordTruncated => c"keyword truncated",
            Msg::LengthExceedsPngMaximum => c"length exceeds PNG maximum",
            Msg::MngFeaturesAreNotAllowedInAPngDatastream => {
                c"MNG features are not allowed in a PNG datastream"
            }
            Msg::NoProfileForIccpChunk => c"No profile for iCCP chunk",
            Msg::PcalInvalidKeyword => c"pCAL: invalid keyword",
            Msg::SpltInvalidKeyword => c"sPLT: invalid keyword",
            Msg::TextInvalidKeyword => c"tEXt: invalid keyword",
            Msg::TextTextTooLong => c"tEXt: text too long",
            Msg::UnrecognizedEquationTypeForPcalChunk => {
                c"Unrecognized equation type for pCAL chunk"
            }
            Msg::UnrecognizedUnitTypeForOffsChunk => c"Unrecognized unit type for oFFs chunk",
            Msg::UnrecognizedUnitTypeForPhysChunk => c"Unrecognized unit type for pHYs chunk",
            Msg::ZtxtInvalidCompressionType => c"zTXt: invalid compression type",
            Msg::ZtxtInvalidKeyword => c"zTXt: invalid keyword",
        }
    }
}

verus! {

/// A warning: a fixed text, or one `png_formatted_warning` built (its NUL
/// included in the bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Warning {
    Text(Msg),
    Formatted(Fixed<96>),
}

/// The warnings of one chunk writer, in order; none raises more than four.
pub type Warnings = Few<Warning, 4>;

/// What a writer emits for its chunk.
#[derive(Clone, Copy, Debug)]
pub enum Body<'a> {
    /// The writer returns without writing the chunk.
    Nothing,
    /// The chunk's data.
    Data(Data<'a>),
    /// The chunk's data is `prefix` followed by `input` deflated.
    Deflate { prefix: Data<'a>, input: &'a [u8] },
}

/// A chunk writer's result: the chunk name, what it writes, and the
/// warnings it raised, in order.
#[derive(Clone, Copy, Debug)]
pub struct Built<'a> {
    pub name: [u8; 4],
    pub body: Body<'a>,
    pub warnings: Warnings,
}

/// `png_error`: the message, and the warnings raised before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fatal {
    pub warnings: Warnings,
    pub message: Msg,
}

} // verus!

impl Warning {
    /// The text upstream passes to the warning callback.
    pub fn as_c_str(&self) -> &CStr {
        match self {
            Warning::Text(t) => t.text(),
            Warning::Formatted(s) => CStr::from_bytes_until_nul(s).unwrap_or_default(),
        }
    }
}

verus! {

/// A chunk of a few bytes built here.
fn data(name: &[u8; 4], bytes: &[u8]) -> Built<'static>
    requires
        bytes@.len() <= 96,
{
    Built {
        name: *name,
        body: Body::Data(Data::Small(Fixed::of(bytes))),
        warnings: Warnings::new(),
    }
}

} // verus!

verus! {

fn nothing(name: &[u8; 4], warning: Msg) -> Built<'static> {
    let mut warnings = Warnings::new();
    warnings.push(Warning::Text(warning));
    Built {
        name: *name,
        body: Body::Nothing,
        warnings,
    }
}

} // verus!

verus! {

fn fatal(message: Msg) -> Fatal {
    Fatal {
        warnings: Warnings::new(),
        message,
    }
}

} // verus!

verus! {

/// The keyword followed by `tail`, as a small chunk's data.
///
/// Verified (verus/theorems/WD1.md): the data is the keyword's bytes then
/// `tail`'s, whenever the two fit the 96 bytes (a keyword holds at most 79).
fn keyed(key: &Fixed<KEYWORD_MAX>, tail: &[u8]) -> (r: Data<'static>)
    ensures
        key@.len() + tail@.len() <= 96 ==> spec_data(r) == key@ + tail@,
{
    let mut f = Fixed::<96>::of(key.as_slice());
    f.extend_from_slice(tail);
    proof {
        assert(key@.subrange(0, key@.len() as int) =~= key@);
        assert(tail@.subrange(0, tail@.len() as int) =~= tail@);
    }
    Data::Small(f)
}

} // verus!

verus! {

/// The low seven bits of each byte of a word.
pub const LOW7: u64 = 0x7f7f_7f7f_7f7f_7f7f;

/// The high bit of each byte of a word.
pub const HIGH: u64 = 0x8080_8080_8080_8080;

/// A word of eight bytes, the first the lowest, passes `c_str`'s word test
/// (every byte's high bit set in `(w & LOW7) + LOW7 | w`) only when none of
/// the bytes is 0.
proof fn lemma_no_nul_in_word(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8, w: u64)
    requires
        w == b0 as u64 | (b1 as u64) << 8u64 | (b2 as u64) << 16u64 | (b3 as u64) << 24u64 | (
        b4 as u64) << 32u64 | (b5 as u64) << 40u64 | (b6 as u64) << 48u64 | (b7 as u64) << 56u64,
        (((w & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64) as u64 | w) & 0x8080_8080_8080_8080u64
            == 0x8080_8080_8080_8080u64,
    ensures
        b0 != 0 && b1 != 0 && b2 != 0 && b3 != 0 && b4 != 0 && b5 != 0 && b6 != 0 && b7 != 0,
{
    assert(b0 != 0 && b1 != 0 && b2 != 0 && b3 != 0 && b4 != 0 && b5 != 0 && b6 != 0 && b7 != 0)
        by (bit_vector)
        requires
            w == b0 as u64 | (b1 as u64) << 8u64 | (b2 as u64) << 16u64 | (b3 as u64) << 24u64 | (
            b4 as u64) << 32u64 | (b5 as u64) << 40u64 | (b6 as u64) << 48u64 | (b7 as u64)
                << 56u64,
            (((w & 0x7f7f_7f7f_7f7f_7f7fu64) + 0x7f7f_7f7f_7f7f_7f7fu64) as u64 | w)
                & 0x8080_8080_8080_8080u64 == 0x8080_8080_8080_8080u64,
    ;
}

/// The bytes `strlen` sees. The write fence calls it for the stored names
/// and strings it hands the builders (FV3).
///
/// Verified (verus/theorems/KW1.md): the result is `s` up to its first
/// NUL, all of `s` when it has none. Eight bytes at a time while none of
/// them is NUL (#163), then a byte at a time.
pub fn c_str(s: &[u8]) -> (r: &[u8])
    ensures
        r@.len() <= s@.len(),
        r@ == s@.subrange(0, r@.len() as int),
        forall|i: int| 0 <= i < r@.len() ==> r@[i] != 0,
        r@.len() < s@.len() ==> s@[r@.len() as int] == 0,
{
    let mut n: usize = 0;
    while s.len() - n >= 8
        invariant
            n <= s@.len(),
            forall|i: int| 0 <= i < n ==> s@[i] != 0,
        decreases s@.len() - n,
    {
        let (b0, b1, b2, b3) = (s[n], s[n + 1], s[n + 2], s[n + 3]);
        let (b4, b5, b6, b7) = (s[n + 4], s[n + 5], s[n + 6], s[n + 7]);
        let w: u64 = b0 as u64 | (b1 as u64) << 8u64 | (b2 as u64) << 16u64 | (b3 as u64) << 24u64
            | (b4 as u64) << 32u64 | (b5 as u64) << 40u64 | (b6 as u64) << 48u64 | (b7 as u64)
            << 56u64;
        // Each byte's high bit is set exactly when the byte is not 0: its
        // low seven bits plus 0x7f carry into bit 7 unless they are all 0,
        // and no byte carries into the next.
        assert(w & 0x7f7f_7f7f_7f7f_7f7fu64 <= 0x7f7f_7f7f_7f7f_7f7fu64) by (bit_vector);
        if (((w & LOW7) + LOW7) | w) & HIGH != HIGH {
            break;
        }
        proof {
            lemma_no_nul_in_word(b0, b1, b2, b3, b4, b5, b6, b7, w);
        }
        n += 8;
    }
    while n < s.len() && s[n] != 0
        invariant
            n <= s@.len(),
            forall|i: int| 0 <= i < n ==> s@[i] != 0,
        decreases s@.len() - n,
    {
        n += 1;
    }
    vstd::slice::slice_subrange(s, 0, n)
}

/// `(png_byte)v`.
///
/// Verified (verus/theorems/KW1.md): the result is `v` modulo 256. The
/// fence calls it for the bytes `png_set_IHDR`, `pHYs` and `oFFs` store
/// (verus/theorems/FV1.md).
pub fn low_byte(v: i32) -> (r: u8)
    ensures
        r as int == v as int % 256,
{
    let m = if v >= 0 {
        v % 256
    } else {
        let u = -(v + 1);
        proof {
            let q = u as int / 256;
            let m = u as int % 256;
            assert(u as int == 256 * q + m && 0 <= m < 256) by {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u as int, 256);
            }
            assert(v as int == 256 * (-q - 1) + (255 - m));
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                v as int,
                256,
                -q - 1,
                255 - m,
            );
        }
        255 - u % 256
    };
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 255
    let r = m as u8;
    r
}

/// Whether `value` is `1 << bit_depth` or more, as upstream compares an int.
///
/// Verified (verus/theorems/KW1.md): exactly when `bit_depth` is below 16
/// and `value` is at least `2^bit_depth`; no `u16` reaches `2^16`.
fn exceeds_depth(value: u16, bit_depth: u8) -> (r: bool)
    ensures
        r == (bit_depth < 16 && value as nat >= pow2(bit_depth as nat)),
{
    if bit_depth >= 16 {
        return false;
    }
    proof {
        lemma_u16_shr_is_div(value, bit_depth as u16);
        vstd::arithmetic::power2::lemma_pow2_pos(bit_depth as nat);
        let p = pow2(bit_depth as nat);
        let x = value as nat;
        if x >= p {
            vstd::arithmetic::div_mod::lemma_div_is_ordered(p as int, x as int, p as int);
            vstd::arithmetic::div_mod::lemma_div_by_self(p as int);
        } else {
            vstd::arithmetic::div_mod::lemma_basic_div(x as int, p as int);
        }
    }
    (value >> (bit_depth as u16)) != 0
}

/// Whether any of red, green and blue needs more than 8 bits.
///
/// Verified (verus/theorems/KW1.md): exactly when one of them is above
/// 255.
fn high_bytes(c: &Color16) -> (r: bool)
    ensures
        r == (c.red > 0xff || c.green > 0xff || c.blue > 0xff),
{
    c.red > 0xff || c.green > 0xff || c.blue > 0xff
}

} // verus!

// ------------------------------------------------------------------ keyword

verus! {

/// What `png_check_keyword` makes of a keyword.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Keyword {
    /// The keyword, without its NUL. Empty when upstream returns 0: no
    /// keyword, or nothing usable in it; the caller raises its error.
    pub key: Fixed<KEYWORD_MAX>,
    /// The one warning upstream raises for a keyword it returns.
    pub warning: Option<Warning>,
}

} // verus!

verus! {

/// A byte `png_check_keyword` keeps as it is: printable Latin-1 other than
/// space.
pub open spec fn spec_keeps(ch: u8) -> bool {
    (32 < ch && ch <= 126) || ch >= 161
}

/// `png_check_keyword`'s loop after it has looked at the first `k` bytes
/// of `orig`: the bytes written, whether the last byte written is a space
/// (true before any is written), the bad byte the warning names (0 for
/// none) and the bytes consumed. Once 79 bytes are written it consumes no
/// more.
pub open spec fn spec_scan(orig: Seq<u8>, k: nat) -> (Seq<u8>, bool, u8, nat)
    decreases k,
{
    if k == 0 {
        (Seq::empty(), true, 0u8, 0nat)
    } else {
        let s = spec_scan(orig, (k - 1) as nat);
        let ch = orig[k - 1];
        if s.0.len() >= KEYWORD_MAX {
            s
        } else if spec_keeps(ch) {
            (s.0.push(ch), false, s.2, s.3 + 1)
        } else if !s.1 {
            (s.0.push(32u8), true, if ch != 32 { ch } else { s.2 }, s.3 + 1)
        } else if s.2 == 0 {
            (s.0, s.1, ch, s.3 + 1)
        } else {
            (s.0, s.1, s.2, s.3 + 1)
        }
    }
}

/// The keyword `png_check_keyword` returns: the loop's bytes without a
/// trailing space.
pub open spec fn spec_keyword(orig: Seq<u8>) -> Seq<u8> {
    let s = spec_scan(orig, orig.len());
    if s.0.len() > 0 && s.1 {
        s.0.drop_last()
    } else {
        s.0
    }
}

/// The bad byte `png_check_keyword` warns about: the loop's, or a space
/// when it dropped a trailing space and saw no other.
pub open spec fn spec_bad(orig: Seq<u8>) -> u8 {
    let s = spec_scan(orig, orig.len());
    if s.0.len() > 0 && s.1 && s.2 == 0 {
        32u8
    } else {
        s.2
    }
}

/// Once the loop has written 79 bytes, later bytes change nothing.
proof fn lemma_scan_stops(orig: Seq<u8>, i: nat, k: nat)
    requires
        i <= k,
        spec_scan(orig, i).0.len() >= KEYWORD_MAX,
    ensures
        spec_scan(orig, k) == spec_scan(orig, i),
    decreases k - i,
{
    if k > i {
        lemma_scan_stops(orig, i, (k - 1) as nat);
    }
}

/// What `png_check_keyword` makes of a keyword's bytes: the keyword's
/// length in the buffer, the bytes of the original it consumed and the bad
/// byte its warning names (0 for none).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scan {
    pub len: usize,
    pub consumed: usize,
    pub bad: u8,
}

/// `png_check_keyword`'s loop and trailing-space step over `orig`, the
/// bytes `strlen` sees, writing the keyword to `out`.
///
/// Verified (verus/theorems/KW1.md), for every `orig`: the keyword is
/// `out[..len]`, exactly `spec_keyword` (upstream's loop), and `bad` and
/// `consumed` are upstream's; the keyword holds at most 79 bytes, each
/// printable Latin-1 or a space, with no leading or trailing space and no
/// two spaces together (so no NUL); fewer bytes consumed than `orig` holds
/// only when 79 were written; every index is in bounds.
pub fn scan_keyword(orig: &[u8], out: &mut [u8; KEYWORD_MAX]) -> (r: Scan)
    ensures
        r.len <= KEYWORD_MAX,
        r.consumed <= orig@.len(),
        final(out)@.subrange(0, r.len as int) == spec_keyword(orig@),
        r.bad == spec_bad(orig@),
        r.consumed == spec_scan(orig@, orig@.len()).3,
        forall|i: int| 0 <= i < r.len ==> spec_keeps(#[trigger] final(out)@[i]) || final(out)@[i] == 32,
        r.len > 0 ==> final(out)@[0] != 32 && final(out)@[r.len - 1] != 32,
        forall|i: int|
            0 <= i < r.len - 1 ==> !(#[trigger] final(out)@[i] == 32 && final(out)@[i + 1] == 32),
        r.consumed < orig@.len() ==> spec_scan(orig@, orig@.len()).0.len() == KEYWORD_MAX,
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    let mut bad: u8 = 0;
    let mut space = true;
    while i < orig.len() && n < KEYWORD_MAX
        invariant
            i <= orig@.len(),
            n <= KEYWORD_MAX,
            out@.len() == KEYWORD_MAX,
            spec_scan(orig@, i as nat).0 == out@.subrange(0, n as int),
            spec_scan(orig@, i as nat).1 == space,
            spec_scan(orig@, i as nat).2 == bad,
            spec_scan(orig@, i as nat).3 == i as nat,
            space == (n == 0 || out@[n - 1] == 32),
            forall|j: int| 0 <= j < n ==> spec_keeps(#[trigger] out@[j]) || out@[j] == 32,
            n > 0 ==> out@[0] != 32,
            forall|j: int| 0 <= j < n - 1 ==> !(#[trigger] out@[j] == 32 && out@[j + 1] == 32),
        decreases orig@.len() - i,
    {
        let ghost before = out@.subrange(0, n as int);
        let ch = orig[i];
        if (ch > 32 && ch <= 126) || ch >= 161 {
            out[n] = ch;
            n += 1;
            space = false;
            assert(out@.subrange(0, n as int) =~= before.push(ch));
        } else if !space {
            out[n] = 32;
            n += 1;
            space = true;
            if ch != 32 {
                bad = ch;
            }
            assert(out@.subrange(0, n as int) =~= before.push(32u8));
        } else if bad == 0 {
            bad = ch;
        }
        i += 1;
    }
    proof {
        if i < orig@.len() {
            lemma_scan_stops(orig@, i as nat, orig@.len());
        }
    }
    let mut len = n;
    if n > 0 && space {
        len = n - 1;
        if bad == 0 {
            bad = 32;
        }
        assert(out@.subrange(0, len as int) =~= out@.subrange(0, n as int).drop_last());
    }
    Scan { len, consumed: i, bad }
}

} // verus!

verus! {

/// `png_check_keyword`: at most 79 printable Latin-1 bytes; leading spaces
/// dropped, each run of spaces and bad bytes made one space, a trailing
/// space dropped. Warns about truncation or else about the bad byte.
pub fn check_keyword(key: Option<&[u8]>) -> Keyword {
    let Some(key) = key else {
        return Keyword {
            key: Fixed::new(),
            warning: None,
        };
    };
    let orig = c_str(key);
    let mut buf = [0u8; KEYWORD_MAX];
    let scan = scan_keyword(orig, &mut buf);
    let out = Fixed::of(&buf[..scan.len]);
    if out.is_empty() {
        return Keyword {
            key: out,
            warning: None,
        };
    }
    let warning = if scan.consumed < orig.len() {
        Some(Warning::Text(Msg::KeywordTruncated))
    } else if scan.bad != 0 {
        Some(bad_character(orig, scan.bad))
    } else {
        None
    };
    Keyword { key: out, warning }
}

} // verus!

verus! {

/// `keyword "@1": bad character '0x@2'`, with the original keyword cut to a
/// warning parameter's 31 bytes and the byte as two upper-case hex digits.
fn bad_character(orig: &[u8], bad: u8) -> Warning {
    let (high, low) = crate::report::hex_pair(bad);
    // At most 9 + 31 + 20 + 3 bytes and the NUL: 64 of the 96.
    let mut msg = Fixed::<96>::of(b"keyword \"");
    msg.extend_from_slice(&orig[..orig.len().min(WARNING_PARAMETER_MAX)]);
    msg.extend_from_slice(b"\": bad character '0x");
    msg.extend_from_slice(&[high, low, b'\'', 0]);
    Warning::Formatted(msg)
}

} // verus!

verus! {

/// The keyword checked, or `Fatal` with `error` when nothing is left of it.
fn keyword(
    key: Option<&[u8]>,
    error: Msg,
) -> Result<(Fixed<KEYWORD_MAX>, Warnings), Fatal> {
    let k = check_keyword(key);
    if k.key.is_empty() {
        return Err(fatal(error));
    }
    let mut warnings = Warnings::new();
    if let Some(w) = k.warning {
        warnings.push(w);
    }
    Ok((k.key, warnings))
}

} // verus!

// ------------------------------------------------------------------ IHDR

verus! {

/// What `png_write_IHDR` leaves in the png_struct, and the chunk.
#[derive(Clone, Copy, Debug)]
pub struct WrittenIhdr {
    pub built: Built<'static>,
    /// The header as written: compression, filter and interlace rewritten.
    pub ihdr: Ihdr,
    pub channels: u8,
    pub pixel_depth: u8,
    pub rowbytes: usize,
    /// The filter choice, defaulted when it was `NO_FILTERS`.
    pub do_filter: u8,
}

} // verus!

verus! {

/// `png_write_info_before_PLTE`'s check after the signature: the mask it
/// keeps, and whether it warns.
pub open spec fn spec_mng_features(have_signature: bool, mng_features_permitted: u32) -> (
    u32,
    bool,
) {
    if have_signature && mng_features_permitted != 0 {
        (0u32, true)
    } else {
        (mng_features_permitted, false)
    }
}

/// The MNG check `check_mng_features` makes.
///
/// Verified (verus/theorems/WV1.md): `spec_mng_features` for every input;
/// a stream with a signature keeps no MNG feature.
fn mng_features(have_signature: bool, mng_features_permitted: u32) -> (r: (u32, bool))
    ensures
        r == spec_mng_features(have_signature, mng_features_permitted),
        have_signature ==> r.0 == 0,
{
    if have_signature && mng_features_permitted != 0 {
        (0, true)
    } else {
        (mng_features_permitted, false)
    }
}

/// The `png_error` `png_write_IHDR` raises for a colour type and bit
/// depth.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IhdrError {
    /// "Invalid bit depth for grayscale image".
    GrayDepth,
    /// "Invalid bit depth for RGB image".
    RgbDepth,
    /// "Invalid bit depth for paletted image".
    PaletteDepth,
    /// "Invalid bit depth for grayscale+alpha image".
    GrayAlphaDepth,
    /// "Invalid bit depth for RGBA image".
    RgbaDepth,
    /// "Invalid image color type specified".
    ColorType,
}

/// `png_write_IHDR`'s switch on the colour type: the channels it sets, or
/// its error.
pub open spec fn spec_ihdr_channels(color_type: u8, bit_depth: u8) -> Result<u8, IhdrError> {
    if color_type == COLOR_TYPE_GRAY {
        if bit_depth == 1 || bit_depth == 2 || bit_depth == 4 || bit_depth == 8 || bit_depth
            == 16 {
            Ok(1u8)
        } else {
            Err(IhdrError::GrayDepth)
        }
    } else if color_type == COLOR_TYPE_RGB {
        if bit_depth == 8 || bit_depth == 16 {
            Ok(3u8)
        } else {
            Err(IhdrError::RgbDepth)
        }
    } else if color_type == COLOR_TYPE_PALETTE {
        if bit_depth == 1 || bit_depth == 2 || bit_depth == 4 || bit_depth == 8 {
            Ok(1u8)
        } else {
            Err(IhdrError::PaletteDepth)
        }
    } else if color_type == COLOR_TYPE_GRAY_ALPHA {
        if bit_depth == 8 || bit_depth == 16 {
            Ok(2u8)
        } else {
            Err(IhdrError::GrayAlphaDepth)
        }
    } else if color_type == COLOR_TYPE_RGB_ALPHA {
        if bit_depth == 8 || bit_depth == 16 {
            Ok(4u8)
        } else {
            Err(IhdrError::RgbaDepth)
        }
    } else {
        Err(IhdrError::ColorType)
    }
}

/// The colour bits of the five colour types.
proof fn lemma_color_bits(ct: u8)
    ensures
        ct == 0 ==> ct & 2 == 0 && ct & 4 == 0,
        ct == 2 ==> ct & 2 != 0 && ct & 4 == 0,
        ct == 3 ==> ct & 2 != 0 && ct & 4 == 0,
        ct == 4 ==> ct & 2 == 0 && ct & 4 != 0,
        ct == 6 ==> ct & 2 != 0 && ct & 4 != 0,
{
    assert(ct == 0 ==> ct & 2 == 0 && ct & 4 == 0) by (bit_vector);
    assert(ct == 2 ==> ct & 2 != 0 && ct & 4 == 0) by (bit_vector);
    assert(ct == 3 ==> ct & 2 != 0 && ct & 4 == 0) by (bit_vector);
    assert(ct == 4 ==> ct & 2 == 0 && ct & 4 != 0) by (bit_vector);
    assert(ct == 6 ==> ct & 2 != 0 && ct & 4 != 0) by (bit_vector);
}

/// `png_write_IHDR`'s check of the colour type and bit depth.
///
/// Verified (verus/theorems/WV1.md), for every header: the result is
/// `spec_ihdr_channels`, upstream's switch (1, 3, 1, 2 or 4 channels for
/// gray, RGB, palette, gray-alpha and RGBA exactly when the bit depth is
/// one that colour type allows, else that colour type's error); the
/// channels it returns are the header's `spec_channels`, and the pixel
/// depth is their product with the bit depth, at most 64, not truncated.
pub fn ihdr_channels(h: &Ihdr) -> (r: Result<u8, IhdrError>)
    ensures
        r == spec_ihdr_channels(h.color_type, h.bit_depth),
        r matches Ok(c) ==> c == h.spec_channels() && c * h.bit_depth <= 64
            && h.spec_pixel_depth() == c * h.bit_depth,
{
    let bd = h.bit_depth;
    let ct = h.color_type;
    proof {
        lemma_color_bits(ct);
    }
    if ct == COLOR_TYPE_GRAY {
        if bd == 1 || bd == 2 || bd == 4 || bd == 8 || bd == 16 {
            Ok(1)
        } else {
            Err(IhdrError::GrayDepth)
        }
    } else if ct == COLOR_TYPE_RGB {
        if bd == 8 || bd == 16 {
            Ok(3)
        } else {
            Err(IhdrError::RgbDepth)
        }
    } else if ct == COLOR_TYPE_PALETTE {
        if bd == 1 || bd == 2 || bd == 4 || bd == 8 {
            Ok(1)
        } else {
            Err(IhdrError::PaletteDepth)
        }
    } else if ct == COLOR_TYPE_GRAY_ALPHA {
        if bd == 8 || bd == 16 {
            Ok(2)
        } else {
            Err(IhdrError::GrayAlphaDepth)
        }
    } else if ct == COLOR_TYPE_RGB_ALPHA {
        if bd == 8 || bd == 16 {
            Ok(4)
        } else {
            Err(IhdrError::RgbaDepth)
        }
    } else {
        Err(IhdrError::ColorType)
    }
}

/// What `png_write_IHDR` makes of the compression, filter and interlace
/// types: the header as written and the warnings it raised.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IhdrRewrite {
    pub ihdr: Ihdr,
    /// "Invalid compression type specified".
    pub compression: bool,
    /// "Invalid filter type specified".
    pub filter: bool,
    /// "Invalid interlace type specified".
    pub interlace: bool,
}

/// Whether `png_write_IHDR` keeps filter type 64: MNG filters permitted,
/// no PNG signature, an RGB or RGBA image and filter type 64.
pub open spec fn spec_mng_filter(h: Ihdr, mng_features_permitted: u32, have_signature: bool) -> bool {
    mng_features_permitted & MNG_FILTER_64 != 0 && !have_signature && (h.color_type
        == COLOR_TYPE_RGB || h.color_type == COLOR_TYPE_RGB_ALPHA) && h.filter_type
        == INTRAPIXEL_DIFFERENCING
}

/// `png_write_IHDR`'s rewrites: an unknown compression or filter type
/// becomes 0 and an unknown interlace type 1, each with its warning, in
/// that order.
pub open spec fn spec_ihdr_rewrite(h: Ihdr, mng_features_permitted: u32, have_signature: bool) -> IhdrRewrite {
    let compression = h.compression_type != 0;
    let filter = !spec_mng_filter(h, mng_features_permitted, have_signature) && h.filter_type
        != 0;
    let interlace = h.interlace_type != 0 && h.interlace_type != 1;
    IhdrRewrite {
        ihdr: Ihdr {
            width: h.width,
            height: h.height,
            bit_depth: h.bit_depth,
            color_type: h.color_type,
            interlace_type: if interlace {
                1u8
            } else {
                h.interlace_type
            },
            compression_type: if compression {
                0u8
            } else {
                h.compression_type
            },
            filter_type: if filter {
                0u8
            } else {
                h.filter_type
            },
        },
        compression,
        filter,
        interlace,
    }
}

/// `png_write_IHDR`'s rewrites of the compression, filter and interlace
/// types.
///
/// Verified (verus/theorems/WV1.md), for every header and flag:
/// `spec_ihdr_rewrite`; the header written has compression type 0,
/// interlace type 0 or 1, and filter type 0, or 64 exactly when
/// `spec_mng_filter` holds; the other fields are the header's.
pub fn ihdr_rewrite(h: &Ihdr, mng_features_permitted: u32, have_signature: bool) -> (r:
    IhdrRewrite)
    ensures
        r == spec_ihdr_rewrite(*h, mng_features_permitted, have_signature),
        r.ihdr.compression_type == 0,
        r.ihdr.interlace_type == 0 || r.ihdr.interlace_type == 1,
        r.ihdr.filter_type == 0 || (r.ihdr.filter_type == INTRAPIXEL_DIFFERENCING
            && spec_mng_filter(*h, mng_features_permitted, have_signature)),
        r.ihdr.width == h.width && r.ihdr.height == h.height && r.ihdr.bit_depth == h.bit_depth
            && r.ihdr.color_type == h.color_type,
{
    let mut out = *h;
    let compression = out.compression_type != 0;
    if compression {
        out.compression_type = 0;
    }
    let mng_filter = mng_features_permitted & MNG_FILTER_64 != 0 && !have_signature && (
    out.color_type == COLOR_TYPE_RGB || out.color_type == COLOR_TYPE_RGB_ALPHA)
        && out.filter_type == INTRAPIXEL_DIFFERENCING;
    let filter = !mng_filter && out.filter_type != 0;
    if filter {
        out.filter_type = 0;
    }
    let interlace = out.interlace_type != 0 && out.interlace_type != 1;
    if interlace {
        out.interlace_type = 1;
    }
    IhdrRewrite { ihdr: out, compression, filter, interlace }
}

/// `png_write_IHDR`'s default filter choice.
pub open spec fn spec_default_filter(do_filter: u8, color_type: u8, bit_depth: u8) -> u8 {
    if do_filter != NO_FILTERS {
        do_filter
    } else if color_type == COLOR_TYPE_PALETTE || bit_depth < 8 {
        FILTER_NONE
    } else {
        ALL_FILTERS
    }
}

/// The filter choice `png_write_IHDR` leaves: the application's, or the
/// default when it made none.
///
/// Verified (verus/theorems/WV1.md): `spec_default_filter` for every
/// input; the choice is never empty.
pub fn default_filter(do_filter: u8, color_type: u8, bit_depth: u8) -> (r: u8)
    ensures
        r == spec_default_filter(do_filter, color_type, bit_depth),
        r != NO_FILTERS,
{
    if do_filter != NO_FILTERS {
        do_filter
    } else if color_type == COLOR_TYPE_PALETTE || bit_depth < 8 {
        FILTER_NONE
    } else {
        ALL_FILTERS
    }
}

} // verus!

verus! {

/// The check `png_write_info_before_PLTE` makes after the signature: MNG
/// features in a stream with a PNG signature are dropped with a warning.
/// Returns the mask to keep and the warning.
pub fn check_mng_features(
    have_signature: bool,
    mng_features_permitted: u32,
) -> (u32, Option<Warning>) {
    let (mask, warns) = mng_features(have_signature, mng_features_permitted);
    let warning = if warns {
        Some(Warning::Text(Msg::MngFeaturesAreNotAllowedInAPngDatastream))
    } else {
        None
    };
    (mask, warning)
}

} // verus!

verus! {

/// `png_write_IHDR`. An unknown compression or filter type is rewritten
/// to 0 and an unknown interlace type to 1 (Adam7), each with a warning.
pub fn write_ihdr(
    ihdr: &Ihdr,
    mng_features_permitted: u32,
    have_signature: bool,
    do_filter: u8,
) -> Result<WrittenIhdr, Fatal> {
    let channels = match ihdr_channels(ihdr) {
        Ok(c) => c,
        Err(e) => return Err(fatal(ihdr_error(e))),
    };
    let rewrite = ihdr_rewrite(ihdr, mng_features_permitted, have_signature);
    let out = rewrite.ihdr;
    let mut warnings = Warnings::new();
    if rewrite.compression {
        warnings.push(Warning::Text(Msg::InvalidCompressionTypeSpecified));
    }
    if rewrite.filter {
        warnings.push(Warning::Text(Msg::InvalidFilterTypeSpecified));
    }
    if rewrite.interlace {
        warnings.push(Warning::Text(Msg::InvalidInterlaceTypeSpecified));
    }
    let mut bytes = Fixed::<13>::new();
    bytes.extend_from_slice(&be32(out.width));
    bytes.extend_from_slice(&be32(out.height));
    bytes.extend_from_slice(&[
        out.bit_depth,
        out.color_type,
        out.compression_type,
        out.filter_type,
        out.interlace_type,
    ]);
    let mut built = data(b"IHDR", &bytes);
    built.warnings = warnings;
    Ok(WrittenIhdr {
        built,
        ihdr: out,
        channels,
        pixel_depth: out.pixel_depth(),
        rowbytes: out.rowbytes(),
        do_filter: default_filter(do_filter, out.color_type, out.bit_depth),
    })
}

} // verus!

verus! {

/// `png_write_IHDR`'s message for each error.
fn ihdr_error(e: IhdrError) -> Msg {
    match e {
        IhdrError::GrayDepth => Msg::InvalidBitDepthForGrayscaleImage,
        IhdrError::RgbDepth => Msg::InvalidBitDepthForRgbImage,
        IhdrError::PaletteDepth => Msg::InvalidBitDepthForPalettedImage,
        IhdrError::GrayAlphaDepth => Msg::InvalidBitDepthForGrayscaleAlphaImage,
        IhdrError::RgbaDepth => Msg::InvalidBitDepthForRgbaImage,
        IhdrError::ColorType => Msg::InvalidImageColorTypeSpecified,
    }
}

} // verus!

// ------------------------------------------------------------------ PLTE

verus! {

/// `png_write_PLTE`'s largest palette: `1 << bit_depth` for a palette
/// image (0 from a depth of 32, where the shift would overflow), 256
/// otherwise.
pub open spec fn spec_plte_max(color_type: u8, bit_depth: u8) -> nat {
    if color_type == COLOR_TYPE_PALETTE {
        if bit_depth < 32 {
            pow2(bit_depth as nat)
        } else {
            0
        }
    } else {
        MAX_PALETTE_LENGTH as nat
    }
}

/// The largest palette `png_write_PLTE` writes.
///
/// Verified (verus/theorems/WV1.md): `spec_plte_max` for every colour type
/// and bit depth, with no shift overflow; at most 256 unless a palette
/// image has a bit depth above 8.
fn plte_max(color_type: u8, bit_depth: u8) -> (r: u32)
    ensures
        r as nat == spec_plte_max(color_type, bit_depth),
        color_type != COLOR_TYPE_PALETTE || bit_depth <= 8 ==> r <= 256,
{
    if color_type == COLOR_TYPE_PALETTE {
        if bit_depth >= 32 {
            0
        } else {
            proof {
                vstd::bits::lemma_u32_pow2_no_overflow(bit_depth as nat);
                vstd::bits::lemma_u32_shl_is_mul(1, bit_depth as u32);
                vstd::arithmetic::power2::lemma2_to64();
                if bit_depth < 8 {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(bit_depth as nat, 8);
                }
            }
            1u32 << (bit_depth as u32)
        }
    } else {
        MAX_PALETTE_LENGTH
    }
}

/// What `png_write_PLTE` does with a palette.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlteVerdict {
    /// The chunk is written.
    Write,
    /// "Invalid number of colors in palette", an error.
    BadCountFatal,
    /// "Invalid number of colors in palette", a warning; nothing written.
    BadCountWarn,
    /// "Ignoring request to write a PLTE chunk in grayscale PNG"; nothing
    /// written.
    Gray,
}

/// `png_write_PLTE`'s checks of `num` colours, in upstream's order: an
/// empty palette (unless MNG empty palettes are permitted) or one above
/// `spec_plte_max` is an error for a palette image and a warning for any
/// other; then a grayscale image warns.
pub open spec fn spec_plte_verdict(
    color_type: u8,
    bit_depth: u8,
    mng_features_permitted: u32,
    num: nat,
) -> PlteVerdict {
    if (mng_features_permitted & MNG_EMPTY_PLTE == 0 && num == 0) || num > spec_plte_max(
        color_type,
        bit_depth,
    ) {
        if color_type == COLOR_TYPE_PALETTE {
            PlteVerdict::BadCountFatal
        } else {
            PlteVerdict::BadCountWarn
        }
    } else if color_type & COLOR_MASK_COLOR == 0 {
        PlteVerdict::Gray
    } else {
        PlteVerdict::Write
    }
}

/// `png_write_PLTE`'s verdict on a palette of `num` colours.
///
/// Verified (verus/theorems/WV1.md): `spec_plte_verdict` for every input;
/// a palette written has at most `spec_plte_max` colours (so at most 256
/// unless a palette image has a bit depth above 8), and none only when MNG
/// empty palettes are permitted, and belongs to a colour image.
pub fn plte_verdict(color_type: u8, bit_depth: u8, mng_features_permitted: u32, num: usize) -> (r:
    PlteVerdict)
    ensures
        r == spec_plte_verdict(color_type, bit_depth, mng_features_permitted, num as nat),
        r == PlteVerdict::Write ==> num <= spec_plte_max(color_type, bit_depth) && (num > 0
            || mng_features_permitted & MNG_EMPTY_PLTE != 0) && color_type & COLOR_MASK_COLOR
            != 0,
        r == PlteVerdict::Write && (color_type != COLOR_TYPE_PALETTE || bit_depth <= 8) ==> num
            <= 256,
{
    let max = plte_max(color_type, bit_depth);
    if (mng_features_permitted & MNG_EMPTY_PLTE == 0 && num == 0) || num > max as usize {
        if color_type == COLOR_TYPE_PALETTE {
            PlteVerdict::BadCountFatal
        } else {
            PlteVerdict::BadCountWarn
        }
    } else if color_type & COLOR_MASK_COLOR == 0 {
        PlteVerdict::Gray
    } else {
        PlteVerdict::Write
    }
}

} // verus!

verus! {

/// `png_write_PLTE`. `color_type` and `bit_depth` are the header's.
///
/// The png_struct's `num_palette`, which tRNS, bKGD and hIST check, is the
/// count the last `png_set_PLTE` stored, and becomes `palette.len()` only
/// when this writes the chunk: after a warning it keeps the setter's
/// count.
pub fn write_plte(
    color_type: u8,
    bit_depth: u8,
    mng_features_permitted: u32,
    palette: &[Color],
) -> Result<Built<'_>, Fatal> {
    match plte_verdict(color_type, bit_depth, mng_features_permitted, palette.len()) {
        PlteVerdict::Write => {}
        PlteVerdict::BadCountFatal => {
            return Err(fatal(Msg::InvalidNumberOfColorsInPalette));
        }
        PlteVerdict::BadCountWarn => {
            return Ok(nothing(b"PLTE", Msg::InvalidNumberOfColorsInPalette));
        }
        PlteVerdict::Gray => {
            return Ok(nothing(
                b"PLTE",
                Msg::IgnoringRequestToWriteAPlteChunkInGrayscalePng,
            ));
        }
    }
    Ok(Built {
        name: *b"PLTE",
        body: Body::Data(Data::Palette(palette)),
        warnings: Warnings::new(),
    })
}

} // verus!

// ------------------------------------------------------------------ colour

verus! {

/// Whether `png_write_sRGB` warns about an intent.
///
/// Verified (verus/theorems/WV1.md): exactly when the intent is
/// `PNG_sRGB_INTENT_LAST` (4) or more.
fn srgb_warns(intent: i32) -> (r: bool)
    ensures
        r == (intent >= SRGB_INTENT_LAST),
{
    intent >= SRGB_INTENT_LAST
}

/// Whether `png_write_oFFs` or `png_write_pHYs` warns about a unit type,
/// given the type's `PNG_*_LAST`.
///
/// Verified (verus/theorems/WV1.md): exactly when the unit is `last` or
/// more.
fn unit_warns(unit_type: i32, last: i32) -> (r: bool)
    ensures
        r == (unit_type >= last),
{
    unit_type >= last
}

/// `png_write_iCCP`'s checks of a profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IccpVerdict {
    /// The profile is written.
    Write,
    /// "ICC profile too short".
    Short,
    /// "Incorrect data in iCCP".
    Length,
    /// "ICC profile length invalid (not a multiple of 4)".
    NotMultiple4,
}

/// The profile's length as `png_write_iCCP` counts it: `u32::MAX` past it.
pub open spec fn spec_saturate32(len: nat) -> u32 {
    if len > u32::MAX {
        u32::MAX
    } else {
        len as u32
    }
}

/// `png_write_iCCP`'s checks in upstream's order, of a profile of `len`
/// bytes whose header gives `head` as its length and `version` as its
/// major version.
pub open spec fn spec_iccp_verdict(len: nat, head: u32, version: u8) -> IccpVerdict {
    let l = spec_saturate32(len);
    if l < ICC_MIN {
        IccpVerdict::Short
    } else if head != l {
        IccpVerdict::Length
    } else if version > 3 && l & 3 != 0 {
        IccpVerdict::NotMultiple4
    } else {
        IccpVerdict::Write
    }
}

/// `png_write_iCCP`'s verdict on a profile.
///
/// Verified (verus/theorems/WV1.md): `spec_iccp_verdict` for every input;
/// a profile written is at least 132 bytes and its header's length is its
/// length (saturated at `u32::MAX`).
fn iccp_verdict(len: usize, head: u32, version: u8) -> (r: IccpVerdict)
    ensures
        r == spec_iccp_verdict(len as nat, head, version),
        r == IccpVerdict::Write ==> len >= ICC_MIN && head == spec_saturate32(len as nat),
{
    let l = if len > u32::MAX as usize {
        u32::MAX
    } else {
        #[allow(clippy::cast_possible_truncation)]  // at most u32::MAX
        let l = len as u32;
        l
    };
    if l < ICC_MIN {
        IccpVerdict::Short
    } else if head != l {
        IccpVerdict::Length
    } else if version > 3 && l & 3 != 0 {
        IccpVerdict::NotMultiple4
    } else {
        IccpVerdict::Write
    }
}

/// An sBIT depth `png_write_sBIT` refuses: 0, or above `max`.
pub open spec fn spec_sbit_invalid(v: u8, max: u8) -> bool {
    v == 0 || v > max
}

/// The bytes `png_write_sBIT` writes, or `None` where it warns "Invalid
/// sBIT depth specified": red, green and blue (each at most 8 for a
/// palette image, else `usr_bit_depth`) for a colour image, else gray; then
/// alpha for an image with alpha; checked in that order.
pub open spec fn spec_sbit(s: Color8, color_type: u8, usr_bit_depth: u8) -> Option<Seq<u8>> {
    let first: Option<Seq<u8>> = if color_type & COLOR_MASK_COLOR != 0 {
        let max = if color_type == COLOR_TYPE_PALETTE {
            8u8
        } else {
            usr_bit_depth
        };
        if spec_sbit_invalid(s.red, max) || spec_sbit_invalid(s.green, max) || spec_sbit_invalid(
            s.blue,
            max,
        ) {
            None
        } else {
            Some(seq![s.red, s.green, s.blue])
        }
    } else if spec_sbit_invalid(s.gray, usr_bit_depth) {
        None
    } else {
        Some(seq![s.gray])
    };
    match first {
        None => None,
        Some(b) => if color_type & COLOR_MASK_ALPHA == 0 {
            Some(b)
        } else if spec_sbit_invalid(s.alpha, usr_bit_depth) {
            None
        } else {
            Some(b.push(s.alpha))
        },
    }
}

/// The sBIT bytes: the first `len` of `bytes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SbitBytes {
    pub bytes: [u8; 4],
    pub len: usize,
}

/// `png_write_sBIT`'s checks and bytes.
///
/// Verified (verus/theorems/WV1.md), for every `sig_bit`, colour type and
/// depth: `spec_sbit`; the bytes are 3 for a colour image and 1 otherwise,
/// plus 1 with alpha, so 1 to 4.
pub fn sbit_bytes(s: &Color8, color_type: u8, usr_bit_depth: u8) -> (r: Option<SbitBytes>)
    ensures
        r is None <==> spec_sbit(*s, color_type, usr_bit_depth) is None,
        r matches Some(b) ==> b.len == (if color_type & COLOR_MASK_COLOR != 0 {
            3int
        } else {
            1int
        }) + (if color_type & COLOR_MASK_ALPHA != 0 {
            1int
        } else {
            0int
        }) && spec_sbit(*s, color_type, usr_bit_depth) == Some(b.bytes@.subrange(0, b.len as int)),
{
    let mut bytes = [0u8; 4];
    let mut len: usize;
    if color_type & COLOR_MASK_COLOR != 0 {
        let max = if color_type == COLOR_TYPE_PALETTE {
            8
        } else {
            usr_bit_depth
        };
        if s.red == 0 || s.red > max || s.green == 0 || s.green > max || s.blue == 0 || s.blue
            > max {
            return None;
        }
        bytes[0] = s.red;
        bytes[1] = s.green;
        bytes[2] = s.blue;
        len = 3;
        assert(bytes@.subrange(0, 3) =~= seq![s.red, s.green, s.blue]);
    } else {
        if s.gray == 0 || s.gray > usr_bit_depth {
            return None;
        }
        bytes[0] = s.gray;
        len = 1;
        assert(bytes@.subrange(0, 1) =~= seq![s.gray]);
    }
    if color_type & COLOR_MASK_ALPHA != 0 {
        if s.alpha == 0 || s.alpha > usr_bit_depth {
            return None;
        }
        let ghost before = bytes@.subrange(0, len as int);
        bytes[len] = s.alpha;
        len += 1;
        assert(bytes@.subrange(0, len as int) =~= before.push(s.alpha));
    }
    Some(SbitBytes { bytes, len })
}

} // verus!

verus! {

/// `png_write_gAMA_fixed`. The bytes are the verified `be32i`'s.
pub fn write_gama(gamma: i32) -> Built<'static> {
    data(b"gAMA", &be32i(gamma))
}

} // verus!

verus! {

/// `png_write_sRGB`: an intent of 4 or more warns but is written; a
/// negative one is written as its low byte without a warning.
pub fn write_srgb(intent: i32) -> Built<'static> {
    let mut b = data(b"sRGB", &[low_byte(intent)]);
    if srgb_warns(intent) {
        b.warnings
            .push(Warning::Text(Msg::InvalidSrgbRenderingIntentSpecified));
    }
    b
}

} // verus!

verus! {

/// `png_write_iCCP`. The profile's length is `profile.len()`, as
/// `iccp_proflen`. The profile errors come before the keyword's warning.
pub fn write_iccp<'a>(name: Option<&[u8]>, profile: Option<&'a [u8]>) -> Result<Built<'a>, Fatal> {
    let Some(profile) = profile else {
        return Err(fatal(Msg::NoProfileForIccpChunk));
    };
    // The first four bytes, big-endian; 0 for a profile shorter than that.
    let head = if profile.len() >= 4 {
        profile[0] as u32 * 16777216 + profile[1] as u32 * 65536 + profile[2] as u32 * 256
            + profile[3] as u32
    } else {
        0
    };
    // The major version; from version 4 the length is a multiple of 4.
    let version = profile.get(8).copied().unwrap_or(0);
    match iccp_verdict(profile.len(), head, version) {
        IccpVerdict::Write => {}
        IccpVerdict::Short => return Err(fatal(Msg::IccProfileTooShort)),
        IccpVerdict::Length => return Err(fatal(Msg::IncorrectDataInIccp)),
        IccpVerdict::NotMultiple4 => {
            return Err(fatal(Msg::IccProfileLengthInvalidNotAMultipleOf4));
        }
    }
    // Upstream then compares the length with the header again ("Profile
    // length does not match profile"); the check above already did.
    let (key, warnings) = keyword(name, Msg::IccpInvalidKeyword)?;
    Ok(Built {
        name: *b"iCCP",
        body: Body::Deflate {
            prefix: keyed(&key, &[0, 0]),
            input: profile,
        },
        warnings,
    })
}

} // verus!

// ------------------------------------------------------------------ bytes

verus! {

/// `png_save_uint_16`'s bytes: big-endian.
pub open spec fn spec_be16(v: u16) -> Seq<u8> {
    seq![(v / 256) as u8, (v % 256) as u8]
}

/// `png_save_uint_32`'s bytes: big-endian.
pub open spec fn spec_be32(v: u32) -> Seq<u8> {
    seq![
        (v / 0x100_0000) as u8,
        (v / 0x1_0000 % 256) as u8,
        (v / 256 % 256) as u8,
        (v % 256) as u8,
    ]
}

/// The high byte of `v`.
///
/// Verified (verus/theorems/SL1.md): `v / 256`.
#[allow(clippy::cast_possible_truncation)]  // at most 255
fn hi8(v: u16) -> (r: u8)
    ensures
        r == v / 256,
{
    (v / 256) as u8
}

/// The low byte of `v`.
///
/// Verified (verus/theorems/SL1.md): `v mod 256`.
#[allow(clippy::cast_possible_truncation)]  // at most 255
fn lo8(v: u16) -> (r: u8)
    ensures
        r == v % 256,
{
    (v % 256) as u8
}

/// `png_save_uint_32`.
///
/// Verified (verus/theorems/SL1.md): `spec_be32(v)`.
#[allow(clippy::cast_possible_truncation)]  // each at most 255
fn be32(v: u32) -> (r: [u8; 4])
    ensures
        r@ == spec_be32(v),
{
    let r = [
        (v / 0x100_0000) as u8,
        (v / 0x1_0000 % 256) as u8,
        (v / 256 % 256) as u8,
        (v % 256) as u8,
    ];
    assert(r@ =~= spec_be32(v));
    r
}

/// `png_save_int_32`: the two's complement bits, big-endian.
///
/// Verified (verus/theorems/SL1.md): `spec_be32(v as u32)`.
#[allow(clippy::cast_sign_loss)]  // the bits, as upstream stores them
fn be32i(v: i32) -> (r: [u8; 4])
    ensures
        r@ == spec_be32(v as u32),
{
    be32(v as u32)
}

/// `png_save_uint_16`.
///
/// Verified (verus/theorems/SL1.md): `spec_be16(v)`.
fn be16(v: u16) -> (r: [u8; 2])
    ensures
        r@ == spec_be16(v),
{
    let r = [hi8(v), lo8(v)];
    assert(r@ =~= spec_be16(v));
    r
}

/// The cHRM data: white, red, green and blue, each x then y.
pub open spec fn spec_chrm(xy: Chromaticities) -> Seq<u8> {
    spec_be32(xy.white_x as u32) + spec_be32(xy.white_y as u32) + spec_be32(xy.red_x as u32)
        + spec_be32(xy.red_y as u32) + spec_be32(xy.green_x as u32) + spec_be32(
        xy.green_y as u32,
    ) + spec_be32(xy.blue_x as u32) + spec_be32(xy.blue_y as u32)
}

/// `png_write_cHRM_fixed`'s data.
///
/// Verified (verus/theorems/SL1.md): `spec_chrm(*xy)`, 32 bytes.
fn chrm_bytes(xy: &Chromaticities) -> (r: [u8; 32])
    ensures
        r@ == spec_chrm(*xy),
{
    let (a, b, c, d) = (be32i(xy.white_x), be32i(xy.white_y), be32i(xy.red_x), be32i(xy.red_y));
    let (e, f, g, h) = (
        be32i(xy.green_x),
        be32i(xy.green_y),
        be32i(xy.blue_x),
        be32i(xy.blue_y),
    );
    let r = [
        a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], c[0], c[1], c[2], c[3], d[0], d[1], d[2],
        d[3], e[0], e[1], e[2], e[3], f[0], f[1], f[2], f[3], g[0], g[1], g[2], g[3], h[0], h[1],
        h[2], h[3],
    ];
    assert(r@ =~= spec_chrm(*xy));
    r
}

/// The mDCV data: red, green, blue and white, each x then y, then the
/// maximum and minimum light levels.
pub open spec fn spec_mdcv(m: Mastering) -> Seq<u8> {
    spec_be16(m.red_x) + spec_be16(m.red_y) + spec_be16(m.green_x) + spec_be16(m.green_y)
        + spec_be16(m.blue_x) + spec_be16(m.blue_y) + spec_be16(m.white_x) + spec_be16(m.white_y)
        + spec_be32(m.max_dl) + spec_be32(m.min_dl)
}

/// `png_write_mDCV_fixed`'s data.
///
/// Verified (verus/theorems/SL1.md): `spec_mdcv(*m)`, 24 bytes.
fn mdcv_bytes(m: &Mastering) -> (r: [u8; 24])
    ensures
        r@ == spec_mdcv(*m),
{
    let (a, b, c, d) = (be16(m.red_x), be16(m.red_y), be16(m.green_x), be16(m.green_y));
    let (e, f, g, h) = (be16(m.blue_x), be16(m.blue_y), be16(m.white_x), be16(m.white_y));
    let (x, y) = (be32(m.max_dl), be32(m.min_dl));
    let r = [
        a[0], a[1], b[0], b[1], c[0], c[1], d[0], d[1], e[0], e[1], f[0], f[1], g[0], g[1], h[0],
        h[1], x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3],
    ];
    assert(r@ =~= spec_mdcv(*m));
    r
}

/// `png_write_cLLI_fixed`'s data.
///
/// Verified (verus/theorems/SL1.md): `max_cll` then `max_fall`,
/// big-endian, 8 bytes.
fn clli_bytes(max_cll: u32, max_fall: u32) -> (r: [u8; 8])
    ensures
        r@ == spec_be32(max_cll) + spec_be32(max_fall),
{
    let (a, b) = (be32(max_cll), be32(max_fall));
    let r = [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]];
    assert(r@ =~= spec_be32(max_cll) + spec_be32(max_fall));
    r
}

/// `png_write_tIME`'s data.
///
/// Verified (verus/theorems/SL1.md): the year big-endian, then the month,
/// day, hour, minute and second, 7 bytes.
fn time_bytes(t: &Time) -> (r: [u8; 7])
    ensures
        r@ == spec_be16(t.year) + seq![t.month, t.day, t.hour, t.minute, t.second],
{
    let y = be16(t.year);
    let r = [y[0], y[1], t.month, t.day, t.hour, t.minute, t.second];
    assert(r@ =~= spec_be16(t.year) + seq![t.month, t.day, t.hour, t.minute, t.second]);
    r
}

/// `png_write_oFFs`' data.
///
/// Verified (verus/theorems/SL1.md): the offsets big-endian (two's
/// complement), then the unit modulo 256, 9 bytes.
fn offs_bytes(x_offset: i32, y_offset: i32, unit_type: i32) -> (r: [u8; 9])
    ensures
        r@ == spec_be32(x_offset as u32) + spec_be32(y_offset as u32) + seq![
            (unit_type as int % 256) as u8,
        ],
{
    let (a, b, u) = (be32i(x_offset), be32i(y_offset), low_byte(unit_type));
    let r = [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], u];
    assert(r@ =~= spec_be32(x_offset as u32) + spec_be32(y_offset as u32) + seq![
        (unit_type as int % 256) as u8,
    ]);
    r
}

/// `png_write_pHYs`' data.
///
/// Verified (verus/theorems/SL1.md): the resolutions big-endian, then
/// the unit modulo 256, 9 bytes.
fn phys_bytes(x_pixels_per_unit: u32, y_pixels_per_unit: u32, unit_type: i32) -> (r: [u8; 9])
    ensures
        r@ == spec_be32(x_pixels_per_unit) + spec_be32(y_pixels_per_unit) + seq![
            (unit_type as int % 256) as u8,
        ],
{
    let (a, b, u) = (be32(x_pixels_per_unit), be32(y_pixels_per_unit), low_byte(unit_type));
    let r = [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], u];
    assert(r@ =~= spec_be32(x_pixels_per_unit) + spec_be32(y_pixels_per_unit) + seq![
        (unit_type as int % 256) as u8,
    ]);
    r
}

/// `png_write_cICP`'s data.
///
/// Verified (verus/theorems/SA1.md): the colour primaries, transfer
/// function, matrix coefficients and full-range flag, in that order, 4
/// bytes.
fn cicp_bytes(c: &Cicp) -> (r: [u8; 4])
    ensures
        r@ == seq![
            c.colour_primaries,
            c.transfer_function,
            c.matrix_coefficients,
            c.video_full_range_flag,
        ],
{
    let r = [
        c.colour_primaries,
        c.transfer_function,
        c.matrix_coefficients,
        c.video_full_range_flag,
    ];
    assert(r@ =~= seq![
        c.colour_primaries,
        c.transfer_function,
        c.matrix_coefficients,
        c.video_full_range_flag,
    ]);
    r
}

// ------------------------------------------------------------------ sPLT

/// The bytes of an sPLT entry: at depth 8 the low bytes of red, green,
/// blue and alpha; at any other depth the four big-endian; then the
/// frequency big-endian.
pub open spec fn spec_splt_entry(e: SpltEntry, depth: u8) -> Seq<u8> {
    if depth == 8 {
        seq![
            (e.red % 256) as u8,
            (e.green % 256) as u8,
            (e.blue % 256) as u8,
            (e.alpha % 256) as u8,
        ] + spec_be16(e.frequency)
    } else {
        spec_be16(e.red) + spec_be16(e.green) + spec_be16(e.blue) + spec_be16(e.alpha) + spec_be16(
            e.frequency,
        )
    }
}

/// The bytes of an sPLT entry at `depth`: 6 at depth 8, else 10.
pub open spec fn spec_splt_size(depth: u8) -> nat {
    if depth == 8 {
        6
    } else {
        10
    }
}

/// The entries' bytes, one entry after another.
pub open spec fn spec_splt_entries(es: Seq<SpltEntry>, depth: u8) -> Seq<u8>
    decreases es.len(),
{
    if es.len() == 0 {
        Seq::empty()
    } else {
        spec_splt_entries(es.drop_last(), depth) + spec_splt_entry(es.last(), depth)
    }
}

/// The entries' bytes are `es.len()` entries of `spec_splt_size(depth)`
/// bytes, entry `i` at `i * spec_splt_size(depth)`.
proof fn lemma_splt_entries(es: Seq<SpltEntry>, depth: u8)
    ensures
        spec_splt_entries(es, depth).len() == es.len() * spec_splt_size(depth),
        forall|i: int, k: int|
            0 <= i < es.len() && 0 <= k < spec_splt_size(depth) ==> #[trigger] spec_splt_entry(
                es[i],
                depth,
            )[k] == spec_splt_entries(es, depth)[i * spec_splt_size(depth) + k],
    decreases es.len(),
{
    if es.len() > 0 {
        let p = es.drop_last();
        let s = spec_splt_size(depth) as int;
        lemma_splt_entries(p, depth);
        assert(p.len() * s + s == es.len() * s) by (nonlinear_arith)
            requires
                es.len() == p.len() + 1,
        ;
        assert forall|i: int, k: int| 0 <= i < es.len() && 0 <= k < s implies #[trigger] spec_splt_entry(
            es[i],
            depth,
        )[k] == spec_splt_entries(es, depth)[i * s + k] by {
            if i < p.len() {
                assert(i * s + k < p.len() * s) by (nonlinear_arith)
                    requires
                        i < p.len(),
                        0 <= k < s,
                ;
                assert(es[i] == p[i]);
            }
        }
    }
}

/// The length of `png_write_sPLT`'s data: the keyword, its NUL, the depth
/// and the entries. `None` when that is above `usize::MAX`.
///
/// Verified (verus/theorems/SL1.md): `Some(key_len + 2 + n * size)`, size
/// 6 at depth 8 and 10 otherwise, exactly when it fits a `usize`, with no
/// overflow.
pub fn splt_len(key_len: usize, n: usize, depth: u8) -> (r: Option<usize>)
    ensures
        r is Some <==> key_len + 2 + n * spec_splt_size(depth) <= usize::MAX,
        r matches Some(t) ==> t == key_len + 2 + n * spec_splt_size(depth),
{
    let size: usize = if depth == 8 {
        6
    } else {
        10
    };
    let body = n.checked_mul(size)?;
    let head = key_len.checked_add(2)?;
    head.checked_add(body)
}

/// Writes entry `e`'s bytes at `at`.
///
/// Verified (verus/theorems/SL1.md): `out[at..at + size]` becomes
/// `spec_splt_entry(e, depth)` and nothing else changes.
fn splt_put(out: &mut [u8], at: usize, e: SpltEntry, depth: u8)
    requires
        at + spec_splt_size(depth) <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(0, at as int) == old(out)@.subrange(0, at as int),
        final(out)@.subrange(at as int, at + spec_splt_size(depth)) == spec_splt_entry(e, depth),
{
    if depth == 8 {
        out[at] = lo8(e.red);
        out[at + 1] = lo8(e.green);
        out[at + 2] = lo8(e.blue);
        out[at + 3] = lo8(e.alpha);
        out[at + 4] = hi8(e.frequency);
        out[at + 5] = lo8(e.frequency);
    } else {
        out[at] = hi8(e.red);
        out[at + 1] = lo8(e.red);
        out[at + 2] = hi8(e.green);
        out[at + 3] = lo8(e.green);
        out[at + 4] = hi8(e.blue);
        out[at + 5] = lo8(e.blue);
        out[at + 6] = hi8(e.alpha);
        out[at + 7] = lo8(e.alpha);
        out[at + 8] = hi8(e.frequency);
        out[at + 9] = lo8(e.frequency);
    }
    assert(out@.subrange(0, at as int) =~= old(out)@.subrange(0, at as int));
    assert(out@.subrange(at as int, at + spec_splt_size(depth)) =~= spec_splt_entry(e, depth));
}

/// `png_write_sPLT`'s data after the keyword: its NUL, the depth, then
/// each entry. Returns false, writing nothing, unless `out` holds exactly
/// those bytes.
///
/// Verified (verus/theorems/SL1.md), for every `out`, `depth` and
/// `entries`: true exactly when `out.len() == 2 + entries.len() * size`
/// (size 6 at depth 8, else 10); then `out` is 0, `depth` and
/// `spec_splt_entries`, entry `i`'s bytes at `2 + i * size`; every index
/// is in bounds, nothing overflows, and the loop ends after
/// `entries.len()` passes.
pub fn splt_fill(out: &mut [u8], depth: u8, entries: &[SpltEntry]) -> (r: bool)
    ensures
        r == (old(out)@.len() == 2 + entries@.len() * spec_splt_size(depth)),
        !r ==> final(out)@ == old(out)@,
        r ==> final(out)@ == seq![0u8, depth] + spec_splt_entries(entries@, depth),
        r ==> forall|i: int, k: int|
            0 <= i < entries@.len() && 0 <= k < spec_splt_size(depth) ==> #[trigger] spec_splt_entry(
                entries@[i],
                depth,
            )[k] == final(out)@[2 + i * spec_splt_size(depth) + k],
{
    let size: usize = if depth == 8 {
        6
    } else {
        10
    };
    let n = entries.len();
    let len = out.len();
    let body = match n.checked_mul(size) {
        Some(body) => body,
        None => return false,
    };
    if len < 2 || len - 2 != body {
        return false;
    }
    out[0] = 0;
    out[1] = depth;
    let mut i: usize = 0;
    let mut at: usize = 2;
    assert(out@.subrange(0, 2) =~= seq![0u8, depth] + spec_splt_entries(
        entries@.subrange(0, 0),
        depth,
    ));
    while i < n
        invariant
            n == entries@.len(),
            size == spec_splt_size(depth),
            i <= n,
            at == 2 + i * size,
            out@.len() == 2 + n * size,
            len == out@.len(),
            out@.subrange(0, at as int) == seq![0u8, depth] + spec_splt_entries(
                entries@.subrange(0, i as int),
                depth,
            ),
        decreases n - i,
    {
        assert(at + size <= out@.len()) by (nonlinear_arith)
            requires
                at == 2 + i * size,
                i < n,
                out@.len() == 2 + n * size,
        ;
        let e = entries[i];
        let ghost before = out@.subrange(0, at as int);
        splt_put(out, at, e, depth);
        assert(out@.subrange(0, at + size) =~= before + spec_splt_entry(e, depth)) by {
            assert(out@.subrange(0, at as int) =~= before);
        }
        assert(entries@.subrange(0, i + 1).drop_last() =~= entries@.subrange(0, i as int));
        assert(at + size == 2 + (i + 1) * size) by (nonlinear_arith)
            requires
                at == 2 + i * size,
        ;
        at += size;
        i += 1;
    }
    proof {
        assert(out@.subrange(0, at as int) =~= out@);
        assert(entries@.subrange(0, n as int) =~= entries@);
        lemma_splt_entries(entries@, depth);
    }
    true
}

} // verus!

verus! {

/// `png_write_sPLT`. A depth of 8 writes 6-byte entries; any other depth
/// writes 10-byte ones. The depth itself is not checked. The bytes are
/// the verified `splt_len` and `splt_fill`'s.
pub fn write_splt<'a>(
    name: Option<&[u8]>,
    depth: u8,
    entries: &'a [SpltEntry],
) -> Result<Built<'a>, Fatal> {
    let (key, warnings) = keyword(name, Msg::SpltInvalidKeyword)?;
    let data = Data::Splt {
        key,
        depth,
        entries,
    };
    if data.size().is_none() {
        return Err(Fatal {
            warnings,
            message: Msg::LengthExceedsPngMaximum,
        });
    }
    Ok(Built {
        name: *b"sPLT",
        body: Body::Data(data),
        warnings,
    })
}

} // verus!

verus! {

/// `png_write_sBIT`. `usr_bit_depth` is the png_struct's (the header's bit
/// depth unless a transform changed it); a palette image allows 8.
pub fn write_sbit(sbit: &Color8, color_type: u8, usr_bit_depth: u8) -> Built<'static> {
    match sbit_bytes(sbit, color_type, usr_bit_depth) {
        Some(b) => data(b"sBIT", &b.bytes[..b.len]),
        None => nothing(b"sBIT", Msg::InvalidSbitDepthSpecified),
    }
}

} // verus!

verus! {

/// `png_write_cHRM_fixed`: white, red, green, blue, each x then y. The
/// bytes are the verified `chrm_bytes`'.
pub fn write_chrm(xy: &Chromaticities) -> Built<'static> {
    data(b"cHRM", &chrm_bytes(xy))
}

} // verus!

verus! {

/// `png_write_cICP`: the four values, unchecked. The bytes are the
/// verified `cicp_bytes`'.
pub fn write_cicp(cicp: &Cicp) -> Built<'static> {
    data(b"cICP", &cicp_bytes(cicp))
}

} // verus!

verus! {

/// `png_write_cLLI_fixed`. The bytes are the verified `clli_bytes`'.
pub fn write_clli(max_cll: u32, max_fall: u32) -> Built<'static> {
    data(b"cLLI", &clli_bytes(max_cll, max_fall))
}

} // verus!

verus! {

/// `png_write_mDCV_fixed`: red, green, blue, white, then the light levels.
/// The bytes are the verified `mdcv_bytes`'.
pub fn write_mdcv(m: &Mastering) -> Built<'static> {
    data(b"mDCV", &mdcv_bytes(m))
}

} // verus!

// ------------------------------------------------------------------ tRNS, bKGD

verus! {

/// What `png_write_tRNS` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrnsVerdict {
    /// A palette image: the first `n` alpha values are written.
    Palette(usize),
    /// A gray image: the gray key is written.
    Gray,
    /// An RGB image: the colour key is written.
    Rgb,
    /// "Invalid number of transparent colors specified".
    BadCount,
    /// "Ignoring attempt to write tRNS chunk out-of-range for bit_depth".
    GrayRange,
    /// "Ignoring attempt to write 16-bit tRNS chunk when bit_depth is 8".
    Rgb16,
    /// "Can't write tRNS with an alpha channel".
    Alpha,
}

/// `png_write_tRNS`'s checks by colour type: a count from 1 to
/// `num_palette` for a palette image, a gray key below `1 << bit_depth`,
/// an RGB key whose channels fit a byte at depth 8; any other colour type
/// is refused.
pub open spec fn spec_trns_verdict(
    num_trans: i32,
    color: Color16,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
) -> TrnsVerdict {
    if color_type == COLOR_TYPE_PALETTE {
        if num_trans <= 0 || num_trans > num_palette as i32 {
            TrnsVerdict::BadCount
        } else {
            TrnsVerdict::Palette(num_trans as usize)
        }
    } else if color_type == COLOR_TYPE_GRAY {
        if bit_depth < 16 && color.gray as nat >= pow2(bit_depth as nat) {
            TrnsVerdict::GrayRange
        } else {
            TrnsVerdict::Gray
        }
    } else if color_type == COLOR_TYPE_RGB {
        if bit_depth == 8 && (color.red > 0xff || color.green > 0xff || color.blue > 0xff) {
            TrnsVerdict::Rgb16
        } else {
            TrnsVerdict::Rgb
        }
    } else {
        TrnsVerdict::Alpha
    }
}

/// `png_write_tRNS`'s verdict.
///
/// Verified (verus/theorems/WV1.md), for every input:
/// `spec_trns_verdict`; the count of alpha values written is from 1 to
/// `num_palette` (so at most 256 when the palette is), and a gray key
/// written fits the bit depth.
pub fn trns_verdict(
    num_trans: i32,
    color: &Color16,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
) -> (r: TrnsVerdict)
    ensures
        r == spec_trns_verdict(num_trans, *color, color_type, bit_depth, num_palette),
        r matches TrnsVerdict::Palette(n) ==> 1 <= n <= num_palette && n == num_trans,
        r == TrnsVerdict::Gray ==> bit_depth >= 16 || color.gray < pow2(bit_depth as nat),
{
    if color_type == COLOR_TYPE_PALETTE {
        if num_trans <= 0 || num_trans > num_palette as i32 {
            TrnsVerdict::BadCount
        } else {
            #[allow(clippy::cast_sign_loss)]  // 1 or more
            let n = num_trans as usize;
            TrnsVerdict::Palette(n)
        }
    } else if color_type == COLOR_TYPE_GRAY {
        if exceeds_depth(color.gray, bit_depth) {
            TrnsVerdict::GrayRange
        } else {
            TrnsVerdict::Gray
        }
    } else if color_type == COLOR_TYPE_RGB {
        if bit_depth == 8 && high_bytes(color) {
            TrnsVerdict::Rgb16
        } else {
            TrnsVerdict::Rgb
        }
    } else {
        TrnsVerdict::Alpha
    }
}

/// What `png_write_bKGD` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BkgdVerdict {
    /// A palette image: the index is written.
    Index,
    /// A colour image: red, green and blue are written.
    Rgb,
    /// A gray image: gray is written.
    Gray,
    /// "Invalid background palette index".
    BadIndex,
    /// "Ignoring attempt to write 16-bit bKGD chunk when bit_depth is 8".
    Rgb16,
    /// "Ignoring attempt to write bKGD chunk out-of-range for bit_depth".
    GrayRange,
}

/// `png_write_bKGD`'s checks: a palette index below `num_palette` (not
/// checked when the palette is empty and MNG empty palettes are
/// permitted), colour channels that fit a byte at depth 8, a gray value
/// below `1 << bit_depth`.
pub open spec fn spec_bkgd_verdict(
    back: Color16,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
    mng_features_permitted: u32,
) -> BkgdVerdict {
    if color_type == COLOR_TYPE_PALETTE {
        if (num_palette != 0 || mng_features_permitted & MNG_EMPTY_PLTE == 0) && back.index
            >= num_palette {
            BkgdVerdict::BadIndex
        } else {
            BkgdVerdict::Index
        }
    } else if color_type & COLOR_MASK_COLOR != 0 {
        if bit_depth == 8 && (back.red > 0xff || back.green > 0xff || back.blue > 0xff) {
            BkgdVerdict::Rgb16
        } else {
            BkgdVerdict::Rgb
        }
    } else if bit_depth < 16 && back.gray as nat >= pow2(bit_depth as nat) {
        BkgdVerdict::GrayRange
    } else {
        BkgdVerdict::Gray
    }
}

/// `png_write_bKGD`'s verdict.
///
/// Verified (verus/theorems/WV1.md), for every input:
/// `spec_bkgd_verdict`; an index written is below `num_palette` unless
/// the palette is empty and MNG empty palettes are permitted.
pub fn bkgd_verdict(
    back: &Color16,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
    mng_features_permitted: u32,
) -> (r: BkgdVerdict)
    ensures
        r == spec_bkgd_verdict(*back, color_type, bit_depth, num_palette, mng_features_permitted),
        r == BkgdVerdict::Index ==> back.index < num_palette || (num_palette == 0
            && mng_features_permitted & MNG_EMPTY_PLTE != 0),
{
    if color_type == COLOR_TYPE_PALETTE {
        let checked = num_palette != 0 || mng_features_permitted & MNG_EMPTY_PLTE == 0;
        if checked && (back.index as u16) >= num_palette {
            BkgdVerdict::BadIndex
        } else {
            BkgdVerdict::Index
        }
    } else if color_type & COLOR_MASK_COLOR != 0 {
        if bit_depth == 8 && high_bytes(back) {
            BkgdVerdict::Rgb16
        } else {
            BkgdVerdict::Rgb
        }
    } else if exceeds_depth(back.gray, bit_depth) {
        BkgdVerdict::GrayRange
    } else {
        BkgdVerdict::Gray
    }
}

} // verus!

verus! {

/// `png_write_tRNS`. `num_palette` is the png_struct's (see `write_plte`),
/// `bit_depth` the header's. Its warnings are application warnings: when
/// `app_warnings_warn` is false (`png_set_benign_errors(.., 0)`) they are
/// errors.
///
/// Upstream copies `num_trans` bytes from `trans_alpha` whatever its size;
/// here bytes past its end are written as 255, the value the info pads its
/// 256-entry array with.
pub fn write_trns<'a>(
    trans_alpha: &'a [u8],
    color: &Color16,
    num_trans: i32,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
    app_warnings_warn: bool,
) -> Result<Built<'a>, Fatal> {
    let refuse = |message: Msg| {
        if app_warnings_warn {
            Ok(nothing(b"tRNS", message))
        } else {
            Err(fatal(message))
        }
    };
    match trns_verdict(num_trans, color, color_type, bit_depth, num_palette) {
        TrnsVerdict::Palette(n) => Ok(Built {
            name: *b"tRNS",
            body: Body::Data(Data::Alpha {
                alpha: trans_alpha,
                n,
            }),
            warnings: Warnings::new(),
        }),
        TrnsVerdict::Gray => Ok(data(b"tRNS", &be16(color.gray))),
        TrnsVerdict::Rgb => Ok(data(b"tRNS", &rgb16(color))),
        TrnsVerdict::BadCount => refuse(Msg::InvalidNumberOfTransparentColorsSpecified),
        TrnsVerdict::GrayRange => {
            refuse(Msg::IgnoringAttemptToWriteTrnsChunkOutOfRangeForBitDepth)
        }
        TrnsVerdict::Rgb16 => {
            refuse(Msg::IgnoringAttemptToWriteSixteenBitTrnsChunkWhenBitDepthIs8)
        }
        TrnsVerdict::Alpha => refuse(Msg::CannotWriteTrnsWithAnAlphaChannel),
    }
}

} // verus!

verus! {

/// The red, green and blue samples, each big-endian.
fn rgb16(c: &Color16) -> (r: Fixed<6>)
    ensures
        r@ == spec_be16(c.red) + spec_be16(c.green) + spec_be16(c.blue),
{
    let mut bytes = Fixed::new();
    bytes.extend_from_slice(&be16(c.red));
    bytes.extend_from_slice(&be16(c.green));
    bytes.extend_from_slice(&be16(c.blue));
    bytes
}

} // verus!

verus! {

/// `png_write_bKGD`. `num_palette` is the png_struct's (see `write_plte`).
/// With MNG empty palettes permitted and no palette, any index is written.
pub fn write_bkgd(
    back: &Color16,
    color_type: u8,
    bit_depth: u8,
    num_palette: u16,
    mng_features_permitted: u32,
) -> Built<'static> {
    match bkgd_verdict(
        back,
        color_type,
        bit_depth,
        num_palette,
        mng_features_permitted,
    ) {
        BkgdVerdict::Index => data(b"bKGD", &[back.index]),
        BkgdVerdict::Rgb => data(b"bKGD", &rgb16(back)),
        BkgdVerdict::Gray => data(b"bKGD", &be16(back.gray)),
        BkgdVerdict::BadIndex => nothing(b"bKGD", Msg::InvalidBackgroundPaletteIndex),
        BkgdVerdict::Rgb16 => nothing(
            b"bKGD",
            Msg::IgnoringAttemptToWriteSixteenBitBkgdChunkWhenBitDepthIs8,
        ),
        BkgdVerdict::GrayRange => nothing(
            b"bKGD",
            Msg::IgnoringAttemptToWriteBkgdChunkOutOfRangeForBitDepth,
        ),
    }
}

} // verus!

// ------------------------------------------------------------------ eXIf, hIST

verus! {

/// Whether `png_write_hIST` writes `num_hist` entries.
///
/// Verified (verus/theorems/WV1.md): exactly when they are at most
/// `num_palette`.
fn hist_fits(num_hist: usize, num_palette: u16) -> (r: bool)
    ensures
        r == (num_hist <= num_palette),
{
    num_hist <= num_palette as usize
}

/// Whether `png_write_sCAL_s`' unit byte, width, NUL and height fit its
/// buffer.
///
/// Verified (verus/theorems/WV1.md): exactly when `width_len +
/// height_len + 2 <= 64`, for every length, with no overflow.
fn scal_fits(width_len: usize, height_len: usize) -> (r: bool)
    ensures
        r == (width_len + height_len + 2 <= SCAL_BUFFER),
{
    width_len <= SCAL_BUFFER - 2 && height_len <= SCAL_BUFFER - 2 - width_len
}

/// The sCAL bytes: the first `len` of `bytes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScalBytes {
    pub bytes: [u8; SCAL_BUFFER],
    pub len: usize,
}

/// `png_write_sCAL_s`' data: the unit's low byte, the width and its NUL,
/// and the height without one. `None` where it refuses.
///
/// Verified (verus/theorems/SL1.md), for every unit and string:
/// `Some` exactly when `scal_fits` (`width.len() + height.len() + 2 <=
/// 64`), its bytes the unit modulo 256, `width`, 0 and `height`; every
/// index is in bounds and nothing overflows.
fn scal_bytes(unit: i32, width: &[u8], height: &[u8]) -> (r: Option<ScalBytes>)
    ensures
        r is Some <==> width@.len() + height@.len() + 2 <= SCAL_BUFFER,
        r matches Some(b) ==> b.len == width@.len() + height@.len() + 2 && b.bytes@.subrange(
            0,
            b.len as int,
        ) == seq![(unit as int % 256) as u8] + width@ + seq![0u8] + height@,
{
    let (w, h) = (width.len(), height.len());
    if !scal_fits(w, h) {
        return None;
    }
    let mut bytes = [0u8; SCAL_BUFFER];
    bytes[0] = low_byte(unit);
    bytes[1..1 + w].copy_from_slice(width);
    let ghost first = bytes@;
    bytes[1 + w] = 0;
    bytes[2 + w..2 + w + h].copy_from_slice(height);
    let len = 2 + w + h;
    assert(bytes@.subrange(0, 2 + w) == first.subrange(0, 1 + w).push(0u8));
    assert(first.subrange(1, 1 + w) == width@);
    assert(bytes@.subrange(2 + w, len as int) == height@);
    assert(bytes@.subrange(0, len as int) =~= seq![(unit as int % 256) as u8] + width@ + seq![0u8]
        + height@);
    Some(ScalBytes { bytes, len })
}

/// The times `png_write_tIME` writes.
pub open spec fn spec_time_valid(t: Time) -> bool {
    !(t.month > 12 || t.month < 1 || t.day > 31 || t.day < 1 || t.hour > 23 || t.second > 60)
}

/// Whether `png_write_tIME` writes a time.
///
/// Verified (verus/theorems/WV1.md): `spec_time_valid`, upstream's check
/// (the minute is not checked).
fn time_valid(t: &Time) -> (r: bool)
    ensures
        r == spec_time_valid(*t),
{
    !(t.month > 12 || t.month < 1 || t.day > 31 || t.day < 1 || t.hour > 23 || t.second > 60)
}

/// The hIST entries' bytes: each big-endian, one after another.
pub open spec fn spec_hist(h: Seq<u16>) -> Seq<u8>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        spec_hist(h.drop_last()) + spec_be16(h.last())
    }
}

/// The hIST bytes are 2 per entry, entry `i` at `2 * i`.
proof fn lemma_hist(h: Seq<u16>)
    ensures
        spec_hist(h).len() == 2 * h.len(),
        forall|i: int, k: int|
            0 <= i < h.len() && 0 <= k < 2 ==> #[trigger] spec_be16(h[i])[k] == spec_hist(h)[2 * i
                + k],
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_hist(p);
        assert forall|i: int, k: int| 0 <= i < h.len() && 0 <= k < 2 implies #[trigger] spec_be16(
            h[i],
        )[k] == spec_hist(h)[2 * i + k] by {
            if i < p.len() {
                assert(h[i] == p[i]);
            }
        }
    }
}

/// The length of `png_write_hIST`'s data, or `None` where it refuses.
///
/// Verified (verus/theorems/SL1.md): `Some(2 * num_hist)` exactly when
/// `hist_fits` (`num_hist <= num_palette`), with no overflow.
fn hist_size(num_hist: usize, num_palette: u16) -> (r: Option<usize>)
    ensures
        r is Some <==> num_hist <= num_palette,
        r matches Some(n) ==> n == 2 * num_hist,
{
    if hist_fits(num_hist, num_palette) {
        Some(num_hist * 2)
    } else {
        None
    }
}

/// `png_write_hIST`'s data: each entry big-endian. Returns false, writing
/// nothing, unless `out` holds exactly those bytes.
///
/// Verified (verus/theorems/SL1.md), for every `out` and `hist`: true
/// exactly when `out.len() == 2 * hist.len()`; then `out` is `spec_hist`,
/// entry `i` at `2 * i`; every index is in bounds, nothing overflows, and
/// the loop ends after `hist.len()` passes.
fn hist_fill(out: &mut [u8], hist: &[u16]) -> (r: bool)
    ensures
        r == (old(out)@.len() == 2 * hist@.len()),
        !r ==> final(out)@ == old(out)@,
        r ==> final(out)@ == spec_hist(hist@),
        r ==> forall|i: int, k: int|
            0 <= i < hist@.len() && 0 <= k < 2 ==> #[trigger] spec_be16(hist@[i])[k]
                == final(out)@[2 * i + k],
{
    let n = hist.len();
    let len = out.len();
    if len / 2 != n || !len.is_multiple_of(2) {
        return false;
    }
    let mut i: usize = 0;
    assert(out@.subrange(0, 0) =~= spec_hist(hist@.subrange(0, 0)));
    while i < n
        invariant
            n == hist@.len(),
            i <= n,
            out@.len() == 2 * n,
            len == 2 * n,
            out@.subrange(0, 2 * i) == spec_hist(hist@.subrange(0, i as int)),
        decreases n - i,
    {
        let v = hist[i];
        let ghost before = out@.subrange(0, 2 * i);
        out[2 * i] = hi8(v);
        out[2 * i + 1] = lo8(v);
        assert(out@.subrange(0, 2 * i + 2) =~= before + spec_be16(v));
        assert(hist@.subrange(0, i + 1).drop_last() =~= hist@.subrange(0, i as int));
        i += 1;
    }
    proof {
        assert(out@.subrange(0, 2 * n) =~= out@);
        assert(hist@.subrange(0, n as int) =~= hist@);
        lemma_hist(hist@);
    }
    true
}

} // verus!

verus! {

/// `png_write_eXIf`.
pub fn write_exif(exif: &[u8]) -> Built<'_> {
    Built {
        name: *b"eXIf",
        body: Body::Data(Data::Bytes(exif)),
        warnings: Warnings::new(),
    }
}

} // verus!

verus! {

/// `png_write_hIST`. `hist` holds the info's `num_palette` entries;
/// `num_palette` is the png_struct's (see `write_plte`). The bytes are the
/// verified `hist_size` and `hist_fill`'s.
pub fn write_hist(hist: &[u16], num_palette: u16) -> Built<'_> {
    if hist_size(hist.len(), num_palette).is_none() {
        return nothing(b"hIST", Msg::InvalidNumberOfHistogramEntriesSpecified);
    }
    Built {
        name: *b"hIST",
        body: Body::Data(Data::Hist(hist)),
        warnings: Warnings::new(),
    }
}

} // verus!

// ------------------------------------------------------------------ text

verus! {

/// Which chunk `png_write_info` writes for a text entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextChunk {
    /// Above 0: `png_write_iTXt`.
    Itxt,
    /// `PNG_TEXT_COMPRESSION_zTXt`: `png_write_zTXt`.
    Ztxt,
    /// `PNG_TEXT_COMPRESSION_NONE`: `png_write_tEXt`.
    Text,
    /// Anything else, such as an entry already written: nothing.
    Skip,
}

/// `png_write_info`'s choice of writer for a text entry's compression.
///
/// Verified (verus/theorems/KW1.md): upstream's choice for every value.
pub fn text_chunk(compression: i32) -> (r: TextChunk)
    ensures
        r == (if compression > 0 {
            TextChunk::Itxt
        } else if compression == TEXT_COMPRESSION_ZTXT {
            TextChunk::Ztxt
        } else if compression == TEXT_COMPRESSION_NONE {
            TextChunk::Text
        } else {
            TextChunk::Skip
        }),
{
    if compression > 0 {
        TextChunk::Itxt
    } else if compression == TEXT_COMPRESSION_ZTXT {
        TextChunk::Ztxt
    } else if compression == TEXT_COMPRESSION_NONE {
        TextChunk::Text
    } else {
        TextChunk::Skip
    }
}

/// `PNG_UINT_31_MAX` as a length.
///
/// Verified (verus/theorems/KW1.md): `2^31 - 1`.
fn uint31() -> (r: usize)
    ensures
        r == UINT_31_MAX,
{
    UINT_31_MAX as usize
}

/// Whether `used` bytes and `more` bytes together fit a chunk: at most
/// `2^31 - 1`.
///
/// Verified (verus/theorems/KW1.md): exactly `used + more <= 2^31 - 1`,
/// for every `used` and `more`, with no overflow.
fn fits(used: usize, more: usize) -> (r: bool)
    ensures
        r == (used + more <= UINT_31_MAX),
{
    let max = uint31();
    used <= max && more <= max - used
}

/// `prefix_len` plus a part of `part_len` bytes and its NUL, saturating at
/// `2^31 - 1` as `png_write_iTXt` counts its prefix.
///
/// Verified (verus/theorems/KW1.md): the smaller of `prefix_len +
/// part_len + 1` and `2^31 - 1`, for every input, with no overflow.
fn add_part(prefix_len: usize, part_len: usize) -> (r: usize)
    ensures
        r == (if prefix_len + part_len + 1 <= UINT_31_MAX {
            prefix_len + part_len + 1
        } else {
            UINT_31_MAX as int
        }),
{
    let max = uint31();
    if prefix_len >= max || part_len >= max - prefix_len {
        max
    } else {
        prefix_len + part_len + 1
    }
}

} // verus!

verus! {

/// `png_write_tEXt`.
pub fn write_text<'a>(key: Option<&[u8]>, text: Option<&'a [u8]>) -> Result<Built<'a>, Fatal> {
    let (key, warnings) = keyword(key, Msg::TextInvalidKeyword)?;
    let text = match text {
        Some(t) => c_str(t),
        None => &[],
    };
    if !fits(key.len() + 1, text.len()) {
        return Err(Fatal {
            warnings,
            message: Msg::TextTextTooLong,
        });
    }
    Ok(Built {
        name: *b"tEXt",
        body: Body::Data(Data::Text { key, text }),
        warnings,
    })
}

} // verus!

verus! {

/// `png_write_zTXt`. `PNG_TEXT_COMPRESSION_NONE` writes a tEXt chunk
/// instead; any compression but that and zTXt is an error, before the
/// keyword is looked at.
pub fn write_ztxt<'a>(
    key: Option<&[u8]>,
    text: Option<&'a [u8]>,
    compression: i32,
) -> Result<Built<'a>, Fatal> {
    if compression == TEXT_COMPRESSION_NONE {
        return write_text(key, text);
    }
    if compression != TEXT_COMPRESSION_ZTXT {
        return Err(fatal(Msg::ZtxtInvalidCompressionType));
    }
    let (key, warnings) = keyword(key, Msg::ZtxtInvalidKeyword)?;
    Ok(Built {
        name: *b"zTXt",
        body: Body::Deflate {
            prefix: keyed(&key, &[0, 0]),
            input: match text {
                Some(t) => c_str(t),
                None => &[],
            },
        },
        warnings,
    })
}

} // verus!

verus! {

/// `png_write_iTXt`. Compression -1 and 1 write the text as it is; 0 and
/// 2 deflate it; anything else is an error, raised after the keyword's
/// warning. The language tag and translated keyword are not checked.
pub fn write_itxt<'a>(
    compression: i32,
    key: Option<&[u8]>,
    lang: Option<&'a [u8]>,
    lang_key: Option<&'a [u8]>,
    text: Option<&'a [u8]>,
) -> Result<Built<'a>, Fatal> {
    let (key, warnings) = keyword(key, Msg::ItxtInvalidKeyword)?;
    let compressed = match compression {
        ITXT_COMPRESSION_NONE | TEXT_COMPRESSION_NONE => false,
        TEXT_COMPRESSION_ZTXT | ITXT_COMPRESSION_ZTXT => true,
        _ => {
            return Err(Fatal {
                warnings,
                message: Msg::ItxtInvalidCompression,
            });
        }
    };
    let lang = match lang {
        Some(t) => c_str(t),
        None => &[],
    };
    let lang_key = match lang_key {
        Some(t) => c_str(t),
        None => &[],
    };
    let text = match text {
        Some(t) => c_str(t),
        None => &[],
    };
    let prefix_len = add_part(add_part(key.len() + 3, lang.len()), lang_key.len());
    let head = |body| Data::Itxt {
        key,
        compressed,
        lang,
        lang_key,
        body,
    };
    let body = if compressed {
        Body::Deflate {
            prefix: head(None),
            input: text,
        }
    } else {
        if !fits(prefix_len, text.len()) {
            return Err(Fatal {
                warnings,
                message: Msg::ItxtUncompressedTextTooLong,
            });
        }
        Body::Data(head(Some(text)))
    };
    Ok(Built {
        name: *b"iTXt",
        body,
        warnings,
    })
}

} // verus!

// ------------------------------------------------------------------ the rest

verus! {

/// `png_write_oFFs`: a unit of 2 or more warns but is written as its low
/// byte.
pub fn write_offs(x_offset: i32, y_offset: i32, unit_type: i32) -> Built<'static> {
    let mut b = data(b"oFFs", &offs_bytes(x_offset, y_offset, unit_type));
    if unit_warns(unit_type, OFFSET_LAST) {
        b.warnings
            .push(Warning::Text(Msg::UnrecognizedUnitTypeForOffsChunk));
    }
    b
}

} // verus!

// ------------------------------------------------------------------ pCAL

verus! {

/// The bytes `strlen` sees in `s`: those before its first NUL, all of `s`
/// when it has none.
pub open spec fn spec_c_str(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() == 0 || s[0] == 0 {
        Seq::empty()
    } else {
        seq![s[0]] + spec_c_str(s.drop_first())
    }
}

/// What `c_str` ensures of its result pins it: it is `spec_c_str(s)`.
proof fn lemma_c_str(s: Seq<u8>, r: Seq<u8>)
    requires
        r.len() <= s.len(),
        r == s.subrange(0, r.len() as int),
        forall|i: int| 0 <= i < r.len() ==> r[i] != 0,
        r.len() < s.len() ==> s[r.len() as int] == 0,
    ensures
        r == spec_c_str(s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(r =~= Seq::<u8>::empty());
    } else if r.len() == 0 {
        assert(r =~= Seq::<u8>::empty());
    } else {
        assert(s[0] == r[0]);
        let (s2, r2) = (s.drop_first(), r.drop_first());
        assert(r2 =~= s2.subrange(0, r2.len() as int));
        assert forall|i: int| 0 <= i < r2.len() implies r2[i] != 0 by {
            assert(r2[i] == r[i + 1]);
        }
        if r2.len() < s2.len() {
            assert(s2[r2.len() as int] == s[r.len() as int]);
        }
        lemma_c_str(s2, r2);
        assert(r =~= seq![s[0]] + r2);
    }
}

/// The parameters as `png_write_pCAL` writes them after the units: each
/// one's `strlen` bytes after a NUL, the NUL that ends the units or the
/// parameter before it.
pub open spec fn spec_pcal_params(ps: Seq<&[u8]>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        spec_pcal_params(ps.drop_last()) + seq![0u8] + spec_c_str(ps.last()@)
    }
}

/// `png_write_pCAL`'s data after the purpose: its NUL, `X0` and `X1`
/// big-endian, the equation type and the parameter count as bytes, the
/// units, then the parameters. The units end with a NUL only when there
/// are parameters; the last parameter has none.
pub open spec fn spec_pcal_tail(x0: i32, x1: i32, kind: i32, units: Seq<u8>, ps: Seq<&[u8]>) -> Seq<
    u8,
> {
    seq![0u8] + spec_be32(x0 as u32) + spec_be32(x1 as u32) + seq![
        (kind as int % 256) as u8,
        (ps.len() % 256) as u8,
    ] + spec_c_str(units) + spec_pcal_params(ps)
}

/// The parameters' bytes grow with each one: the first `i` and the next
/// one's NUL and bytes fit within the first `k`, for `i < k`.
proof fn lemma_pcal_params_grow(ps: Seq<&[u8]>, i: int, k: int)
    requires
        0 <= i < k <= ps.len(),
    ensures
        spec_pcal_params(ps.subrange(0, i)).len() + 1 + spec_c_str(ps[i]@).len()
            == spec_pcal_params(ps.subrange(0, i + 1)).len(),
        spec_pcal_params(ps.subrange(0, i + 1)).len() <= spec_pcal_params(ps.subrange(0, k)).len(),
    decreases k - i,
{
    assert(ps.subrange(0, i + 1).drop_last() =~= ps.subrange(0, i));
    assert(ps.subrange(0, i + 1).last() == ps[i]);
    if i + 1 < k {
        lemma_pcal_params_grow(ps, i + 1, k);
    }
}

/// The length of `png_write_pCAL`'s data: the purpose's `key_len` bytes,
/// then `spec_pcal_tail`. `None` when that is above `usize::MAX`.
///
/// Verified (verus/theorems/SA1.md), for every input: `Some(key_len + 11 +
/// strlen(units) + the parameters' strlens + one NUL per parameter)`, the
/// length of the purpose and `spec_pcal_tail`, exactly when it fits a
/// `usize`; no addition overflows, and the loop ends after one pass per
/// parameter.
pub fn pcal_len(key_len: usize, units: &[u8], params: &[&[u8]]) -> (r: Option<usize>)
    ensures
        r is Some <==> key_len + 11 + spec_c_str(units@).len() + spec_pcal_params(params@).len()
            <= usize::MAX,
        r matches Some(t) ==> t == key_len + spec_pcal_tail(0, 0, 0, units@, params@).len(),
{
    let ghost full = key_len + 11 + spec_c_str(units@).len() + spec_pcal_params(params@).len();
    let n = params.len();
    proof {
        assert(params@.subrange(0, n as int) =~= params@);
        assert(params@.subrange(0, 0) =~= Seq::<&[u8]>::empty());
    }
    let u = c_str(units);
    proof {
        lemma_c_str(units@, u@);
        if n > 0 {
            lemma_pcal_params_grow(params@, 0, n as int);
        }
    }
    let mut total = key_len.checked_add(11)?;
    total = total.checked_add(u.len())?;
    let mut i: usize = 0;
    while i < n
        invariant
            n == params@.len(),
            params@.subrange(0, n as int) == params@,
            i <= n,
            full == key_len + 11 + spec_c_str(units@).len() + spec_pcal_params(params@).len(),
            total == key_len + 11 + spec_c_str(units@).len() + spec_pcal_params(
                params@.subrange(0, i as int),
            ).len(),
        decreases n - i,
    {
        let p = c_str(params[i]);
        proof {
            lemma_c_str(params@[i as int]@, p@);
            lemma_pcal_params_grow(params@, i as int, n as int);
        }
        total = total.checked_add(1)?;
        total = total.checked_add(p.len())?;
        i += 1;
    }
    Some(total)
}

/// The bytes `spec_pcal_params` is at most: each parameter's whole length
/// and its NUL, before looking for NULs inside it.
pub open spec fn spec_pcal_raw(ps: Seq<&[u8]>) -> int
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        spec_pcal_raw(ps.drop_last()) + ps.last()@.len() + 1
    }
}

/// `strlen` stops within the string.
proof fn lemma_c_str_len(s: Seq<u8>)
    ensures
        spec_c_str(s).len() <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 && s[0] != 0 {
        lemma_c_str_len(s.drop_first());
    }
}

/// The parameters as written are at most `spec_pcal_raw` bytes.
proof fn lemma_pcal_raw_bounds(ps: Seq<&[u8]>)
    ensures
        spec_pcal_params(ps).len() <= spec_pcal_raw(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_pcal_raw_bounds(ps.drop_last());
        lemma_c_str_len(ps.last()@);
    }
}

/// `spec_pcal_raw` grows with each parameter: the first `i` and the next
/// one's length and NUL fit within the first `k`, for `i < k`.
proof fn lemma_pcal_raw_grow(ps: Seq<&[u8]>, i: int, k: int)
    requires
        0 <= i < k <= ps.len(),
    ensures
        spec_pcal_raw(ps.subrange(0, i)) + ps[i]@.len() + 1 == spec_pcal_raw(ps.subrange(0, i + 1)),
        spec_pcal_raw(ps.subrange(0, i + 1)) <= spec_pcal_raw(ps.subrange(0, k)),
    decreases k - i,
{
    assert(ps.subrange(0, i + 1).drop_last() =~= ps.subrange(0, i));
    assert(ps.subrange(0, i + 1).last() == ps[i]);
    if i + 1 < k {
        lemma_pcal_raw_grow(ps, i + 1, k);
    }
}

/// An upper bound on `pcal_len` read from the slices' lengths alone:
/// `key_len + 11`, all of `units`, and each parameter's length plus one.
/// `None` when that is above `usize::MAX`.
///
/// Verified (verus/theorems/PC1.md), for every input: `Some` of that sum
/// exactly when it fits a `usize`; no addition overflows, and the loop ends
/// after one pass per parameter.
fn pcal_bound(key_len: usize, units: &[u8], params: &[&[u8]]) -> (r: Option<usize>)
    ensures
        r is Some <==> key_len + 11 + units@.len() + spec_pcal_raw(params@) <= usize::MAX,
        r matches Some(t) ==> t == key_len + 11 + units@.len() + spec_pcal_raw(params@),
{
    let n = params.len();
    proof {
        assert(params@.subrange(0, n as int) =~= params@);
        assert(params@.subrange(0, 0) =~= Seq::<&[u8]>::empty());
        if n > 0 {
            lemma_pcal_raw_grow(params@, 0, n as int);
        }
    }
    let mut total = key_len.checked_add(11)?;
    total = total.checked_add(units.len())?;
    let mut i: usize = 0;
    while i < n
        invariant
            n == params@.len(),
            params@.subrange(0, n as int) == params@,
            i <= n,
            total == key_len + 11 + units@.len() + spec_pcal_raw(params@.subrange(0, i as int)),
        decreases n - i,
    {
        proof {
            lemma_pcal_raw_grow(params@, i as int, n as int);
        }
        total = total.checked_add(params[i].len())?;
        total = total.checked_add(1)?;
        i += 1;
    }
    Some(total)
}

/// A size for a buffer that holds `png_write_pCAL`'s data, the purpose's
/// `key_len` bytes then `spec_pcal_tail`: `pcal_bound`, which reads only
/// lengths, or `pcal_len`, which looks for each NUL, only when the bound
/// does not fit a `usize`. `None` when the data does not fit one.
///
/// Verified (verus/theorems/PC1.md), for every input: `Some` exactly when
/// `key_len + spec_pcal_tail(..).len() <= usize::MAX`, and then at least
/// that and at most `pcal_bound`'s sum.
pub fn pcal_size(key_len: usize, units: &[u8], params: &[&[u8]]) -> (r: Option<usize>)
    ensures
        r is Some <==> key_len + spec_pcal_tail(0, 0, 0, units@, params@).len() <= usize::MAX,
        r matches Some(t) ==> key_len + spec_pcal_tail(0, 0, 0, units@, params@).len() <= t
            <= key_len + 11 + units@.len() + spec_pcal_raw(params@),
{
    proof {
        lemma_c_str_len(units@);
        lemma_pcal_raw_bounds(params@);
    }
    match pcal_bound(key_len, units, params) {
        Some(t) => Some(t),
        None => pcal_len(key_len, units, params),
    }
}

/// `png_write_pCAL`'s 11 bytes after the purpose: its NUL, `X0`, `X1`,
/// the equation type and the count.
///
/// Verified (verus/theorems/PC1.md): those bytes, as `spec_pcal_tail`
/// starts.
#[allow(clippy::cast_possible_truncation)]  // `n % 256`
fn pcal_head(x0: i32, x1: i32, kind: i32, n: usize) -> (r: [u8; 11])
    ensures
        r@ == seq![0u8] + spec_be32(x0 as u32) + spec_be32(x1 as u32) + seq![
            (kind as int % 256) as u8,
            (n % 256) as u8,
        ],
{
    let (a, b) = (be32i(x0), be32i(x1));
    let r = [0, a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3], low_byte(kind), (n % 256) as u8];
    assert(r@ =~= seq![0u8] + spec_be32(x0 as u32) + spec_be32(x1 as u32) + seq![
        (kind as int % 256) as u8,
        (n % 256) as u8,
    ]);
    r
}

/// Copies `src` into `out` at `at`.
///
/// Verified (verus/theorems/SA1.md): `out[at..at + src.len()]` becomes
/// `src` and nothing before it changes.
pub(crate) fn put_bytes(out: &mut [u8], at: usize, src: &[u8])
    requires
        at + src@.len() <= old(out)@.len() <= usize::MAX,
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(0, at + src@.len()) == old(out)@.subrange(0, at as int) + src@,
        forall|j: int|
            at + src@.len() <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == old(out)@[j],
{
    let ghost o = out@;
    out[at..at + src.len()].copy_from_slice(src);
    assert(out@.subrange(0, at + src@.len()) =~= o.subrange(0, at as int) + src@);
}

/// A string whose first `k + 1` bytes are not NUL has more than `k` bytes
/// before its first NUL.
proof fn lemma_c_str_past(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
        forall|i: int| 0 <= i <= k ==> s[i] != 0,
    ensures
        spec_c_str(s).len() > k,
    decreases k,
{
    if k > 0 {
        let t = s.drop_first();
        assert forall|i: int| 0 <= i <= k - 1 implies t[i] != 0 by {
            assert(t[i] == s[i + 1]);
        }
        lemma_c_str_past(t, k - 1);
    }
}

/// Copies `s` up to its first NUL into `out` at `at`, reading each byte
/// once, and returns how many it copied. `None` when they do not fit.
///
/// Verified (verus/theorems/PC1.md): `Some(k)` exactly when `at` plus the
/// length `k` of `spec_c_str(s)` is at most `out.len()`, and then
/// `out[at..at + k]` is `spec_c_str(s)` and nothing before it changes;
/// `out`'s length never changes.
fn put_c_str(out: &mut [u8], at: usize, s: &[u8]) -> (r: Option<usize>)
    requires
        at <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r is Some <==> at + spec_c_str(s@).len() <= old(out)@.len(),
        r matches Some(k) ==> k == spec_c_str(s@).len() && final(out)@.subrange(0, at + k)
            == old(out)@.subrange(0, at as int) + spec_c_str(s@),
{
    let len = out.len();
    let mut k: usize = 0;
    while k < s.len() && s[k] != 0
        invariant
            k <= s@.len(),
            at + k <= len,
            len == out@.len(),
            len == old(out)@.len(),
            forall|i: int| 0 <= i < k ==> s@[i] != 0,
            out@.subrange(0, at + k) == old(out)@.subrange(0, at as int) + s@.subrange(
                0,
                k as int,
            ),
        decreases s@.len() - k,
    {
        if k == len - at {
            proof {
                lemma_c_str_past(s@, k as int);
            }
            return None;
        }
        let ghost before = out@.subrange(0, at + k);
        out[at + k] = s[k];
        assert(out@.subrange(0, at + k + 1) =~= before.push(s@[k as int]));
        assert(s@.subrange(0, k + 1) =~= s@.subrange(0, k as int).push(s@[k as int]));
        k += 1;
    }
    proof {
        lemma_c_str(s@, s@.subrange(0, k as int));
    }
    Some(k)
}

/// Writes `png_write_pCAL`'s data after the purpose at the start of `out`,
/// looking for each parameter's NUL once, and returns its length. `None`
/// when `out` is too short.
///
/// Verified (verus/theorems/PC1.md), for every `out` and every argument:
/// `Some(n)` exactly when `out.len()` is at least `spec_pcal_tail`'s
/// length `n`, and then `out[..n]` is `spec_pcal_tail(x0, x1, kind, units,
/// params)`; `out`'s length never changes. Every index and copy is in
/// bounds, nothing overflows, and the loop ends after one pass per
/// parameter.
pub fn pcal_fill(out: &mut [u8], x0: i32, x1: i32, kind: i32, units: &[u8], params: &[&[u8]]) -> (r:
    Option<usize>)
    ensures
        final(out)@.len() == old(out)@.len(),
        r is Some <==> spec_pcal_tail(x0, x1, kind, units@, params@).len() <= old(out)@.len(),
        r matches Some(n) ==> n == spec_pcal_tail(x0, x1, kind, units@, params@).len()
            && final(out)@.subrange(0, n as int) == spec_pcal_tail(x0, x1, kind, units@, params@),
{
    let len = out.len();
    let n = params.len();
    proof {
        assert(params@.subrange(0, n as int) =~= params@);
        assert(params@.subrange(0, 0) =~= Seq::<&[u8]>::empty());
        if n > 0 {
            lemma_pcal_params_grow(params@, 0, n as int);
        }
    }
    if len < 11 {
        return None;
    }
    let h = pcal_head(x0, x1, kind, n);
    put_bytes(out, 0, h.as_slice());
    let mut at = 11 + put_c_str(out, 11, units)?;
    let mut i: usize = 0;
    assert(out@.subrange(0, at as int) =~= h@ + spec_c_str(units@) + spec_pcal_params(
        params@.subrange(0, 0),
    ));
    while i < n
        invariant
            n == params@.len(),
            params@.subrange(0, n as int) == params@,
            i <= n,
            len == out@.len(),
            len == old(out)@.len(),
            at <= len,
            at == 11 + spec_c_str(units@).len() + spec_pcal_params(
                params@.subrange(0, i as int),
            ).len(),
            out@.subrange(0, at as int) == h@ + spec_c_str(units@) + spec_pcal_params(
                params@.subrange(0, i as int),
            ),
        decreases n - i,
    {
        proof {
            lemma_pcal_params_grow(params@, i as int, n as int);
        }
        if at == len {
            return None;
        }
        let ghost before = out@.subrange(0, at as int);
        out[at] = 0;
        assert(out@.subrange(0, at + 1) =~= before + seq![0u8]);
        let k = put_c_str(out, at + 1, params[i])?;
        let ghost p = spec_c_str(params@[i as int]@);
        assert(params@.subrange(0, i + 1).drop_last() =~= params@.subrange(0, i as int));
        assert(params@.subrange(0, i + 1).last() == params@[i as int]);
        assert(out@.subrange(0, at + 1 + k) =~= before + seq![0u8] + p);
        at = at + 1 + k;
        i += 1;
    }
    Some(at)
}

} // verus!

verus! {

/// `png_write_pCAL`. The equation type is checked (only from above) before
/// the purpose. The units end with a NUL only when there are parameters,
/// and the last parameter has none; the count is written as its low byte.
/// The length check and the bytes are the verified `pcal_size` and
/// `pcal_fill`'s.
pub fn write_pcal<'a>(
    purpose: Option<&[u8]>,
    x0: i32,
    x1: i32,
    kind: i32,
    units: &'a [u8],
    params: &'a [&'a [u8]],
) -> Result<Built<'a>, Fatal> {
    if kind >= EQUATION_LAST {
        return Err(fatal(Msg::UnrecognizedEquationTypeForPcalChunk));
    }
    let (key, warnings) = keyword(purpose, Msg::PcalInvalidKeyword)?;
    let data = Data::Pcal {
        key,
        x0,
        x1,
        kind,
        units,
        params,
    };
    if data.size().is_none() {
        return Err(Fatal {
            warnings,
            message: Msg::LengthExceedsPngMaximum,
        });
    }
    Ok(Built {
        name: *b"pCAL",
        body: Body::Data(data),
        warnings,
    })
}

} // verus!

verus! {

/// `png_write_sCAL_s`: the unit's low byte, the width and its NUL, and the
/// height without one. Nothing is written when that would exceed 64 bytes.
pub fn write_scal(unit: i32, width: &[u8], height: &[u8]) -> Built<'static> {
    let Some(b) = scal_bytes(unit, c_str(width), c_str(height)) else {
        return nothing(b"sCAL", Msg::CannotWriteScalBufferTooSmall);
    };
    data(b"sCAL", &b.bytes[..b.len])
}

} // verus!

verus! {

/// `png_write_pHYs`: a unit of 2 or more warns but is written as its low
/// byte.
pub fn write_phys(
    x_pixels_per_unit: u32,
    y_pixels_per_unit: u32,
    unit_type: i32,
) -> Built<'static> {
    let bytes = phys_bytes(x_pixels_per_unit, y_pixels_per_unit, unit_type);
    let mut b = data(b"pHYs", &bytes);
    if unit_warns(unit_type, RESOLUTION_LAST) {
        b.warnings
            .push(Warning::Text(Msg::UnrecognizedUnitTypeForPhysChunk));
    }
    b
}

} // verus!

verus! {

/// `png_write_tIME`. The minute is not checked.
pub fn write_time(t: &Time) -> Built<'static> {
    if !time_valid(t) {
        return nothing(b"tIME", Msg::InvalidTimeSpecifiedForTimeChunk);
    }
    data(b"tIME", &time_bytes(t))
}

} // verus!

// ------------------------------------------------------------------ data

verus! {

/// A writer's chunk data, in the memory it comes from. The fence takes
/// `size()` bytes and `fill` writes the data there: the core computes what
/// it needs and fills memory the fence gives it (design 5.5).
#[derive(Clone, Copy, Debug)]
pub enum Data<'a> {
    /// A few bytes built here.
    Small(Fixed<96>),
    /// `png_write_PLTE`'s entries: red, green, blue.
    Palette(&'a [Color]),
    /// `png_write_sPLT`'s data: the keyword, its NUL, the depth, the entries.
    Splt { key: Fixed<79>, depth: u8, entries: &'a [SpltEntry] },
    /// A palette image's tRNS: `n` alpha values, 255 past the array.
    Alpha { alpha: &'a [u8], n: usize },
    /// Bytes as they are (eXIf).
    Bytes(&'a [u8]),
    /// `png_write_hIST`'s entries, big-endian.
    Hist(&'a [u16]),
    /// tEXt: the keyword, its NUL, the text.
    Text { key: Fixed<79>, text: &'a [u8] },
    /// iTXt: the keyword and its NUL, the compression flag and method, the
    /// language tag and the translated keyword each with its NUL, then the
    /// text unless it is deflated.
    Itxt {
        key: Fixed<79>,
        compressed: bool,
        lang: &'a [u8],
        lang_key: &'a [u8],
        body: Option<&'a [u8]>,
    },
    /// pCAL: the purpose, then `pcal_fill`'s data.
    Pcal {
        key: Fixed<79>,
        x0: i32,
        x1: i32,
        kind: i32,
        units: &'a [u8],
        params: &'a [&'a [u8]],
    },
}

/// A palette entry's channel `k` (0 red, 1 green, 2 blue).
pub open spec fn spec_channel(c: Color, k: int) -> u8 {
    if k == 0 {
        c.red
    } else if k == 1 {
        c.green
    } else {
        c.blue
    }
}

/// The data's bytes.
pub open spec fn spec_data(d: Data) -> Seq<u8> {
    match d {
        Data::Small(f) => f@,
        Data::Palette(c) => Seq::new(c@.len() * 3, |k: int| spec_channel(c@[k / 3], k % 3)),
        Data::Splt { key, depth, entries } => key@ + seq![0u8, depth] + spec_splt_entries(
            entries@,
            depth,
        ),
        Data::Alpha { alpha, n } => Seq::new(
            n as nat,
            |k: int|
                if k < alpha@.len() {
                    alpha@[k]
                } else {
                    255u8
                },
        ),
        Data::Bytes(b) => b@,
        Data::Hist(h) => spec_hist(h@),
        Data::Text { key, text } => key@ + seq![0u8] + text@,
        Data::Itxt { key, compressed, lang, lang_key, body } => key@ + seq![
            0u8,
            if compressed {
                1u8
            } else {
                0u8
            },
            0u8,
        ] + lang@ + seq![0u8] + lang_key@ + seq![0u8] + match body {
            Some(t) => t@,
            None => Seq::<u8>::empty(),
        },
        Data::Pcal { key, x0, x1, kind, units, params } => key@ + spec_pcal_tail(
            x0,
            x1,
            kind,
            units@,
            params@,
        ),
    }
}

/// `a + b`, or `None` past `usize::MAX`.
fn add(a: Option<usize>, b: usize) -> (r: Option<usize>)
    ensures
        r is Some <==> (a is Some && a->Some_0 + b <= usize::MAX),
        r matches Some(t) ==> t == a->Some_0 + b,
{
    match a {
        Some(x) => x.checked_add(b),
        None => None,
    }
}

impl<'a> Data<'a> {
    /// The bytes `fill` needs: the data's length, or for pCAL a bound on it
    /// (`pcal_size`); `None` when that is past `usize::MAX`.
    pub fn size(&self) -> (r: Option<usize>)
        ensures
            r matches Some(n) ==> spec_data(*self).len() <= n,
            r matches Some(n) ==> !(*self is Pcal) ==> n == spec_data(*self).len(),
            r is None ==> spec_data(*self).len() > usize::MAX || *self is Pcal,
    {
        match self {
            Data::Small(f) => Some(f.len()),
            Data::Palette(c) => c.len().checked_mul(3),
            Data::Splt { key, depth, entries } => {
                proof {
                    lemma_splt_entries(entries@, *depth);
                }
                splt_len(key.len(), entries.len(), *depth)
            },
            Data::Alpha { n, .. } => Some(*n),
            Data::Bytes(b) => Some(b.len()),
            Data::Hist(h) => {
                proof {
                    lemma_hist(h@);
                }
                h.len().checked_mul(2)
            },
            Data::Text { key, text } => add(add(Some(key.len()), 1), text.len()),
            Data::Itxt { key, lang, lang_key, body, .. } => {
                let head = add(add(add(add(Some(key.len()), 3), lang.len()), 1), lang_key.len());
                let head = add(head, 1);
                match body {
                    Some(t) => add(head, t.len()),
                    None => head,
                }
            },
            Data::Pcal { key, units, params, .. } => {
                proof {
                    let (x0, x1, kind) = match *self {
                        Data::Pcal { x0, x1, kind, .. } => (x0, x1, kind),
                        _ => (0, 0, 0),
                    };
                    assert(spec_pcal_tail(x0, x1, kind, units@, params@).len() == spec_pcal_tail(
                        0,
                        0,
                        0,
                        units@,
                        params@,
                    ).len());
                }
                pcal_size(key.len(), units, params)
            },
        }
    }

    /// Writes the data at the start of `out`, which has room for it (the
    /// `size()` bytes the fence took do), and returns its length.
    pub fn fill(&self, out: &mut [u8]) -> (r: usize)
        requires
            spec_data(*self).len() <= old(out)@.len(),
        ensures
            final(out)@.len() == old(out)@.len(),
            r == spec_data(*self).len(),
            final(out)@.subrange(0, r as int) == spec_data(*self),
    {
        // Read for its bound: the length fits a usize.
        let _olen = out.len();
        match self {
            Data::Small(f) => {
                put_bytes(out, 0, f.as_slice());
                f.len()
            },
            Data::Bytes(b) => {
                put_bytes(out, 0, b);
                b.len()
            },
            Data::Palette(c) => fill_palette(out, c),
            Data::Alpha { alpha, n } => fill_alpha(out, alpha, *n),
            Data::Hist(h) => fill_hist(out, h),
            Data::Splt { key, depth, entries } => fill_splt(out, key, *depth, entries),
            Data::Pcal { key, x0, x1, kind, units, params } => fill_pcal(
                out,
                key,
                *x0,
                *x1,
                *kind,
                units,
                params,
            ),
            Data::Text { key, text } => fill_text(out, key, text),
            Data::Itxt { key, compressed, lang, lang_key, body } => fill_itxt(
                out,
                key,
                *compressed,
                lang,
                lang_key,
                *body,
            ),
        }
    }
}

/// hIST's entries, big-endian, at the start of `out`.
fn fill_hist(out: &mut [u8], h: &[u16]) -> (r: usize)
    requires
        spec_hist(h@).len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == spec_hist(h@).len(),
        final(out)@.subrange(0, r as int) == spec_hist(h@),
{
    proof {
        lemma_hist(h@);
    }
    let _olen = out.len();
    let t = h.len() * 2;
    let _filled = hist_fill(&mut out[..t], h);
    proof {
        assert(_filled);
        assert(out@.subrange(0, t as int) =~= spec_hist(h@));
    }
    t
}

/// sPLT's data at the start of `out`: the keyword, its NUL, the depth, the
/// entries.
fn fill_splt(out: &mut [u8], key: &Fixed<KEYWORD_MAX>, depth: u8, entries: &[SpltEntry]) -> (r:
    usize)
    requires
        key@.len() + 2 + spec_splt_entries(entries@, depth).len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == key@.len() + 2 + spec_splt_entries(entries@, depth).len(),
        final(out)@.subrange(0, r as int) == key@ + seq![0u8, depth] + spec_splt_entries(
            entries@,
            depth,
        ),
{
    proof {
        lemma_splt_entries(entries@, depth);
    }
    let _olen = out.len();
    let k = key.len();
    put_bytes(out, 0, key.as_slice());
    let size: usize = if depth == 8 {
        6
    } else {
        10
    };
    let t = k + 2 + entries.len() * size;
    let ghost head = out@.subrange(0, k as int);
    let _filled = splt_fill(&mut out[k..t], depth, entries);
    proof {
        assert(_filled);
        assert(out@.subrange(0, k as int) =~= head);
        assert(out@.subrange(0, t as int) =~= out@.subrange(0, k as int) + out@.subrange(
            k as int,
            t as int,
        ));
    }
    t
}

/// pCAL's data at the start of `out`: the purpose, then `pcal_fill`'s.
fn fill_pcal(
    out: &mut [u8],
    key: &Fixed<KEYWORD_MAX>,
    x0: i32,
    x1: i32,
    kind: i32,
    units: &[u8],
    params: &[&[u8]],
) -> (r: usize)
    requires
        key@.len() + spec_pcal_tail(x0, x1, kind, units@, params@).len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == key@.len() + spec_pcal_tail(x0, x1, kind, units@, params@).len(),
        final(out)@.subrange(0, r as int) == key@ + spec_pcal_tail(x0, x1, kind, units@, params@),
{
    let olen = out.len();
    let k = key.len();
    put_bytes(out, 0, key.as_slice());
    let ghost head = out@.subrange(0, k as int);
    let m = match pcal_fill(&mut out[k..olen], x0, x1, kind, units, params) {
        Some(m) => m,
        None => {
            proof {
                assert(false);
            }
            0
        },
    };
    proof {
        assert(out@.subrange(0, k as int) =~= head);
        assert(out@.subrange(0, k + m) =~= out@.subrange(0, k as int) + out@.subrange(
            k as int,
            olen as int,
        ).subrange(0, m as int));
    }
    k + m
}

/// tEXt's data at the start of `out`: the keyword, its NUL, the text.
fn fill_text(out: &mut [u8], key: &Fixed<KEYWORD_MAX>, text: &[u8]) -> (r: usize)
    requires
        key@.len() + 1 + text@.len() <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == key@.len() + 1 + text@.len(),
        final(out)@.subrange(0, r as int) == key@ + seq![0u8] + text@,
{
    let _olen = out.len();
    let k = key.len();
    put_bytes(out, 0, key.as_slice());
    put_byte(out, k, 0);
    put_bytes(out, k + 1, text);
    proof {
        assert(out@.subrange(0, k + 1 + text@.len()) =~= key@ + seq![0u8] + text@);
    }
    k + 1 + text.len()
}

/// iTXt's data at the start of `out` (`spec_data` of `Data::Itxt`).
fn fill_itxt(
    out: &mut [u8],
    key: &Fixed<KEYWORD_MAX>,
    compressed: bool,
    lang: &[u8],
    lang_key: &[u8],
    body: Option<&[u8]>,
) -> (r: usize)
    requires
        spec_data(Data::Itxt { key: *key, compressed, lang, lang_key, body }).len() <= old(
            out,
        )@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == spec_data(Data::Itxt { key: *key, compressed, lang, lang_key, body }).len(),
        final(out)@.subrange(0, r as int) == spec_data(
            Data::Itxt { key: *key, compressed, lang, lang_key, body },
        ),
{
    let _olen = out.len();
    let k = key.len();
    put_bytes(out, 0, key.as_slice());
    put_byte(out, k, 0);
    put_byte(
        out,
        k + 1,
        if compressed {
            1
        } else {
            0
        },
    );
    put_byte(out, k + 2, 0);
    let at = k + 3;
    put_bytes(out, at, lang);
    let at = at + lang.len();
    put_byte(out, at, 0);
    let at = at + 1;
    put_bytes(out, at, lang_key);
    let at = at + lang_key.len();
    put_byte(out, at, 0);
    let at = at + 1;
    let end = match body {
        Some(t) => {
            put_bytes(out, at, t);
            at + t.len()
        },
        None => at,
    };
    proof {
        assert(out@.subrange(0, end as int) =~= spec_data(
            Data::Itxt { key: *key, compressed, lang, lang_key, body },
        ));
    }
    end
}

/// Writes `v` at `at`.
pub(crate) fn put_byte(out: &mut [u8], at: usize, v: u8)
    requires
        at < old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(0, at + 1) == old(out)@.subrange(0, at as int) + seq![v],
        forall|j: int| at < j < old(out)@.len() ==> #[trigger] final(out)@[j] == old(out)@[j],
{
    out[at] = v;
    assert(out@.subrange(0, at + 1) =~= old(out)@.subrange(0, at as int) + seq![v]);
}

/// Writes the palette's entries, red, green, blue, at the start of `out`.
fn fill_palette(out: &mut [u8], c: &[Color]) -> (r: usize)
    requires
        c@.len() * 3 <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == c@.len() * 3,
        final(out)@.subrange(0, r as int) == Seq::new(
            c@.len() * 3,
            |k: int| spec_channel(c@[k / 3], k % 3),
        ),
{
    let n = c.len();
    // Read for its bound: the length fits a usize.
    let _olen = out.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == c@.len(),
            _olen == out@.len(),
            n * 3 <= out@.len(),
            out@.len() == old(out)@.len(),
            i <= n,
            forall|k: int| 0 <= k < i * 3 ==> #[trigger] out@[k] == spec_channel(c@[k / 3], k % 3),
        decreases n - i,
    {
        let e = c[i];
        assert(i * 3 + 3 <= n * 3) by (nonlinear_arith)
            requires
                i < n,
        ;
        let at = i * 3;
        out[at] = e.red;
        out[at + 1] = e.green;
        out[at + 2] = e.blue;
        assert forall|k: int| 0 <= k < (i + 1) * 3 implies #[trigger] out@[k] == spec_channel(
            c@[k / 3],
            k % 3,
        ) by {
            if k >= at {
                assert(k / 3 == i && k % 3 == k - at) by (nonlinear_arith)
                    requires
                        at == i * 3,
                        at <= k < at + 3,
                ;
            }
        }
        i += 1;
    }
    assert(out@.subrange(0, (n * 3) as int) =~= Seq::new(
        c@.len() * 3,
        |k: int| spec_channel(c@[k / 3], k % 3),
    ));
    n * 3
}

/// Writes `n` alpha values at the start of `out`: `alpha`'s, then 255.
fn fill_alpha(out: &mut [u8], alpha: &[u8], n: usize) -> (r: usize)
    requires
        n <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        r == n,
        final(out)@.subrange(0, n as int) == Seq::new(
            n as nat,
            |k: int|
                if k < alpha@.len() {
                    alpha@[k]
                } else {
                    255u8
                },
        ),
{
    let mut k: usize = 0;
    while k < n
        invariant
            n <= out@.len(),
            out@.len() == old(out)@.len(),
            k <= n,
            forall|j: int|
                0 <= j < k ==> #[trigger] out@[j] == if j < alpha@.len() {
                    alpha@[j]
                } else {
                    255u8
                },
        decreases n - k,
    {
        out[k] = if k < alpha.len() {
            alpha[k]
        } else {
            255
        };
        k += 1;
    }
    assert(out@.subrange(0, n as int) =~= Seq::new(
        n as nat,
        |k: int|
            if k < alpha@.len() {
                alpha@[k]
            } else {
                255u8
            },
    ));
    n
}

} // verus!

// The builders are checked against libpng itself in
// tests/wchunk_oracle.rs; these tests cover what those vectors cannot
// show: the values returned besides the chunk, and the deflate helpers.
#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn c_str_is_the_fences_first_split() {
        // The write fence's earlier `nul_end`: the bytes before the first
        // NUL.
        let earlier = |s: &[u8]| -> Vec<u8> { s.split(|&b| b == 0).next().unwrap_or(&[]).to_vec() };
        for s in [
            &b""[..],
            b"\0",
            b"\0abc",
            b"abc",
            b"abc\0",
            b"abc\0def\0",
            b"a\0\0",
            b"\xff\x01\0\xff",
        ] {
            assert_eq!(c_str(s), &earlier(s)[..], "{s:?}");
        }
    }

    /// What the fence writes for a body: the data's bytes, or the deflate
    /// prefix's and the input, taken through `size` and `fill`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    enum Got {
        Nothing,
        Data(Vec<u8>),
        Deflate { prefix: Vec<u8>, input: Vec<u8> },
    }

    fn bytes(d: &Data) -> Vec<u8> {
        let mut v = vec![0; d.size().expect("a writer checks the size")];
        let n = d.fill(&mut v);
        v.truncate(n);
        v
    }

    impl Built<'_> {
        fn got(&self) -> Got {
            match self.body {
                Body::Nothing => Got::Nothing,
                Body::Data(d) => Got::Data(bytes(&d)),
                Body::Deflate { prefix, input } => Got::Deflate {
                    prefix: bytes(&prefix),
                    input: input.to_vec(),
                },
            }
        }
    }

    fn key(k: &[u8]) -> (Vec<u8>, Option<Vec<u8>>) {
        let r = check_keyword(Some(k));
        let w = r.warning.map(|w| w.as_c_str().to_bytes().to_vec());
        (r.key.to_vec(), w)
    }

    fn some(s: &str) -> Option<Vec<u8>> {
        Some(s.as_bytes().to_vec())
    }

    #[test]
    fn keyword_spaces_and_bad_bytes() {
        assert_eq!(key(b"Title"), (b"Title".to_vec(), None));
        assert_eq!(
            key(b"  a   b  "),
            (
                b"a b".to_vec(),
                some("keyword \"  a   b  \": bad character '0x20'")
            )
        );
        // A bad byte after a space is skipped; the first bad byte is named.
        assert_eq!(
            key(b"a \x01\x02b"),
            (
                b"a b".to_vec(),
                some("keyword \"a \x01\x02b\": bad character '0x01'")
            )
        );
        // A bad byte after a printable one becomes a space.
        assert_eq!(
            key(b"a\x7fb"),
            (
                b"a b".to_vec(),
                some("keyword \"a\x7fb\": bad character '0x7F'")
            )
        );
        // Latin-1 from 161 is printable; 127 to 160 are not.
        assert_eq!(key(b"\xa1\xff"), (b"\xa1\xff".to_vec(), None));
        assert_eq!(key(b"~!"), (b"~!".to_vec(), None));
        assert_eq!(key(b"x\xa0").0, b"x".to_vec());
        assert_eq!(key(b"x\x80").0, b"x".to_vec());
        // Nothing usable: no warning, and the caller raises its error.
        assert_eq!(key(b"   "), (Vec::new(), None));
        assert_eq!(key(b""), (Vec::new(), None));
        assert_eq!(key(b"\0abc"), (Vec::new(), None));
        assert!(check_keyword(None).key.is_empty());
    }

    /// png_check_keyword (pngset.c): a lone space is the leading-space skip, then the trailing-space trim leaves length 0, and the length-0 return comes before the warning code, so there is no warning; the caller raises its own error.
    #[test]
    fn keyword_one_space_is_refused_without_a_warning() {
        assert_eq!(key(b" "), (Vec::new(), None));
        assert!(check_keyword(Some(b" ")).key.is_empty());
        let e = |r: Result<Built, Fatal>| r.map(|_| ()).map_err(|f| f.message.text());
        assert_eq!(
            e(write_text(Some(b" "), None)),
            Err(Msg::TextInvalidKeyword.text())
        );
    }

    #[test]
    fn keyword_length_limit_and_truncation() {
        let k79 = [b'k'; 79];
        assert_eq!(key(&k79), (k79.to_vec(), None));
        let k80 = [b'k'; 80];
        assert_eq!(key(&k80), (k79.to_vec(), some("keyword truncated")));
        // A 79th byte that is a space is dropped; truncation is reported
        // rather than the space.
        let mut s = [b'k'; 81];
        s[78] = b' ';
        assert_eq!(key(&s), (vec![b'k'; 78], some("keyword truncated")));
        // Skipped bytes do not count towards the limit.
        let mut lead = vec![b' '; 100];
        lead.extend_from_slice(&k79);
        let msg = format!("keyword \"{}\": bad character '0x20'", " ".repeat(31));
        assert_eq!(key(&lead), (k79.to_vec(), some(&msg)));
    }

    #[test]
    fn keyword_warning_cuts_the_key_to_31_bytes() {
        let k = b"0123456789012345678901234567890123456789\x05";
        assert_eq!(
            key(k).1,
            some("keyword \"0123456789012345678901234567890\": bad character '0x05'")
        );
        assert_eq!(
            key(b"abc\xfe\x9b").1,
            Some(b"keyword \"abc\xfe\x9b\": bad character '0x9B'".to_vec())
        );
    }

    #[test]
    fn keyword_errors_name_the_chunk() {
        let e = |r: Result<Built, Fatal>| r.map(|_| ()).map_err(|f| f.message.text());
        assert_eq!(
            e(write_text(None, None)),
            Err(Msg::TextInvalidKeyword.text())
        );
        assert_eq!(
            e(write_ztxt(Some(b" "), None, 0)),
            Err(Msg::ZtxtInvalidKeyword.text())
        );
        assert_eq!(
            e(write_itxt(1, Some(b""), None, None, None)),
            Err(Msg::ItxtInvalidKeyword.text())
        );
        assert_eq!(
            e(write_splt(None, 8, &[])),
            Err(Msg::SpltInvalidKeyword.text())
        );
        assert_eq!(
            e(write_pcal(None, 0, 0, 0, b"", &[])),
            Err(Msg::PcalInvalidKeyword.text())
        );
        let mut p = vec![0u8; 132];
        p[3] = 132;
        assert_eq!(
            e(write_iccp(Some(b"\x01"), Some(&p))),
            Err(Msg::IccpInvalidKeyword.text())
        );
    }

    #[test]
    fn ihdr_derived_values_and_default_filters() {
        let h = Ihdr {
            width: 3,
            height: 1,
            bit_depth: 16,
            color_type: 6,
            ..Ihdr::default()
        };
        let w = write_ihdr(&h, 0, true, NO_FILTERS).unwrap();
        assert_eq!((w.channels, w.pixel_depth, w.rowbytes), (4, 64, 24));
        // PNG_ALL_FILTERS: none, sub, up, average and Paeth.
        assert_eq!(w.do_filter, 0x08 | 0x10 | 0x20 | 0x40 | 0x80);
        let w = write_ihdr(&h, 0, true, 0x10).unwrap();
        assert_eq!(w.do_filter, 0x10);
        for (bit_depth, color_type, channels, rowbytes, filter) in [
            (1, 0, 1, 1, FILTER_NONE),
            (4, 0, 1, 2, FILTER_NONE),
            (8, 0, 1, 3, ALL_FILTERS),
            (8, 2, 3, 9, ALL_FILTERS),
            (8, 3, 1, 3, FILTER_NONE),
            (2, 3, 1, 1, FILTER_NONE),
            (8, 4, 2, 6, ALL_FILTERS),
            (16, 4, 2, 12, ALL_FILTERS),
        ] {
            let h = Ihdr {
                width: 3,
                height: 1,
                bit_depth,
                color_type,
                ..Ihdr::default()
            };
            let w = write_ihdr(&h, 0, true, NO_FILTERS).unwrap();
            assert_eq!(w.channels, channels, "{bit_depth} {color_type}");
            assert_eq!(w.pixel_depth, channels * bit_depth);
            assert_eq!(w.rowbytes, rowbytes, "{bit_depth} {color_type}");
            assert_eq!(w.do_filter, filter, "{bit_depth} {color_type}");
        }
    }

    #[test]
    fn ihdr_rewrites_are_returned() {
        let h = Ihdr {
            width: 1,
            height: 1,
            bit_depth: 8,
            color_type: 2,
            compression_type: 3,
            filter_type: 64,
            interlace_type: 9,
        };
        let w = write_ihdr(&h, MNG_FILTER_64, true, NO_FILTERS).unwrap();
        let i = w.ihdr;
        assert_eq!(
            (i.compression_type, i.filter_type, i.interlace_type),
            (0, 0, 1)
        );
        assert_eq!(w.built.warnings.len(), 3);
        // Without a signature, filter 64 is kept.
        let w = write_ihdr(&h, MNG_FILTER_64, false, NO_FILTERS).unwrap();
        assert_eq!(w.ihdr.filter_type, 64);
        assert_eq!(w.built.warnings.len(), 2);
    }

    #[test]
    fn mng_features_with_a_signature_are_dropped() {
        assert_eq!(check_mng_features(false, 5), (5, None));
        assert_eq!(check_mng_features(true, 0), (0, None));
        let (m, w) = check_mng_features(true, 4);
        assert_eq!(m, 0);
        assert_eq!(
            w.map(|w| w.as_c_str().to_owned()),
            Some(
                Msg::MngFeaturesAreNotAllowedInAPngDatastream
                    .text()
                    .to_owned()
            )
        );
    }

    #[test]
    fn text_dispatch() {
        assert_eq!(text_chunk(3), TextChunk::Itxt);
        assert_eq!(text_chunk(2), TextChunk::Itxt);
        assert_eq!(text_chunk(1), TextChunk::Itxt);
        assert_eq!(text_chunk(0), TextChunk::Ztxt);
        assert_eq!(text_chunk(-1), TextChunk::Text);
        assert_eq!(text_chunk(-2), TextChunk::Skip);
        assert_eq!(text_chunk(-3), TextChunk::Skip);
        assert_eq!(text_chunk(i32::MIN), TextChunk::Skip);
    }

    #[test]
    fn ztxt_none_writes_text_and_other_values_are_refused_first() {
        let b = write_ztxt(Some(b"k"), Some(b"v"), -1).unwrap();
        assert_eq!(b.name, *b"tEXt");
        assert_eq!(b.got(), Got::Data(b"k\0v".to_vec()));
        for c in [1, 2, -2] {
            let f = write_ztxt(None, None, c).unwrap_err();
            assert_eq!(f.message.text(), Msg::ZtxtInvalidCompressionType.text());
        }
    }

    #[test]
    fn itxt_refusal_keeps_the_keyword_warning() {
        let f = write_itxt(3, Some(b"a  b"), None, None, None).unwrap_err();
        assert_eq!(f.message.text(), Msg::ItxtInvalidCompression.text());
        assert_eq!(f.warnings.len(), 1);
        let b = write_itxt(-1, Some(b"k"), None, None, None).unwrap();
        assert_eq!(b.got(), Got::Data(b"k\0\0\0\0\0".to_vec()));
        let b = write_itxt(0, Some(b"k"), Some(b"en"), Some(b"K"), Some(b"t")).unwrap();
        assert_eq!(
            b.got(),
            Got::Deflate {
                prefix: b"k\0\x01\0en\0K\0".to_vec(),
                input: b"t".to_vec()
            }
        );
    }

    #[test]
    fn strings_end_at_a_nul() {
        let b = write_text(Some(b"k\0ignored"), Some(b"ab\0cd")).unwrap();
        assert_eq!(b.got(), Got::Data(b"k\0ab".to_vec()));
        let b = write_scal(1, b"1\0x", b"2\0y");
        assert_eq!(b.got(), Got::Data(b"\x011\x002".to_vec()));
    }

    #[test]
    fn trns_pads_a_short_alpha_array_with_opaque() {
        let b = write_trns(&[1], &Color16::default(), 3, 3, 8, 3, true).unwrap();
        assert_eq!(b.got(), Got::Data(vec![1, 255, 255]));
    }

    /// `png_write_info` cannot reach a palette image with no palette and
    /// no MNG empty palettes (PLTE is an error first), so the vectors do
    /// not show that the index is then checked against 0.
    #[test]
    fn bkgd_index_is_checked_without_a_palette_unless_mng_allows_it() {
        let back = Color16::default();
        let b = write_bkgd(&back, 3, 8, 0, 0);
        assert_eq!(b.got(), Got::Nothing);
        assert_eq!(warned(&b), vec![Msg::InvalidBackgroundPaletteIndex.text()]);
        let b = write_bkgd(&back, 3, 8, 0, MNG_EMPTY_PLTE);
        assert_eq!(b.got(), Got::Data(vec![0]));
        assert!(b.warnings.is_empty());
    }

    #[test]
    fn bit_depths_past_16_never_overflow() {
        assert!(!exceeds_depth(u16::MAX, 32));
        assert!(exceeds_depth(2, 1));
        assert!(!exceeds_depth(1, 1));
        assert!(!exceeds_depth(u16::MAX, 16));
    }

    #[test]
    fn plte_bit_depth_limits_the_count() {
        let pal = [Color::default(); 3];
        assert!(write_plte(3, 1, 0, &pal).is_err());
        assert!(write_plte(3, 2, 0, &pal).is_ok());
        assert!(write_plte(3, 40, 0, &pal).is_err());
    }

    fn warned<'a>(b: &'a Built<'_>) -> Vec<&'a CStr> {
        (0..b.warnings.len())
            .map(|i| b.warnings.get(i).as_c_str())
            .collect()
    }

    /// Every colour type and bit depth: png.h's table of allowed depths,
    /// the channels of each colour type and `png_write_IHDR`'s messages.
    #[test]
    fn ihdr_every_color_type_and_depth() {
        for color_type in 0..=u8::MAX {
            for bit_depth in 0..=u8::MAX {
                let h = Ihdr {
                    width: 1,
                    height: 1,
                    bit_depth,
                    color_type,
                    ..Ihdr::default()
                };
                let (depths, channels, message): (&[u8], u8, &CStr) = match color_type {
                    0 => (
                        &[1, 2, 4, 8, 16],
                        1,
                        Msg::InvalidBitDepthForGrayscaleImage.text(),
                    ),
                    2 => (&[8, 16], 3, Msg::InvalidBitDepthForRgbImage.text()),
                    3 => (
                        &[1, 2, 4, 8],
                        1,
                        Msg::InvalidBitDepthForPalettedImage.text(),
                    ),
                    4 => (
                        &[8, 16],
                        2,
                        Msg::InvalidBitDepthForGrayscaleAlphaImage.text(),
                    ),
                    6 => (&[8, 16], 4, Msg::InvalidBitDepthForRgbaImage.text()),
                    _ => (&[], 0, Msg::InvalidImageColorTypeSpecified.text()),
                };
                match write_ihdr(&h, 0, true, NO_FILTERS) {
                    Ok(w) => {
                        assert!(depths.contains(&bit_depth), "{color_type} {bit_depth}");
                        assert_eq!(w.channels, channels);
                        assert_eq!(w.pixel_depth, channels * bit_depth);
                        assert!(w.built.warnings.is_empty());
                    }
                    Err(f) => {
                        assert!(!depths.contains(&bit_depth), "{color_type} {bit_depth}");
                        assert_eq!(f.message.text(), message);
                        assert!(f.warnings.is_empty());
                    }
                }
            }
        }
    }

    #[test]
    fn ihdr_warnings_come_in_upstreams_order() {
        let h = Ihdr {
            width: 1,
            height: 2,
            bit_depth: 8,
            color_type: 2,
            compression_type: 1,
            filter_type: 1,
            interlace_type: 2,
        };
        let w = write_ihdr(&h, 0, true, NO_FILTERS).unwrap();
        assert_eq!(
            warned(&w.built),
            [
                Msg::InvalidCompressionTypeSpecified.text(),
                Msg::InvalidFilterTypeSpecified.text(),
                Msg::InvalidInterlaceTypeSpecified.text()
            ]
        );
        assert_eq!(
            w.built.got(),
            Got::Data(vec![0, 0, 0, 1, 0, 0, 0, 2, 8, 2, 0, 0, 1])
        );
    }

    #[test]
    fn plte_verdicts_carry_upstreams_messages() {
        let count = Msg::InvalidNumberOfColorsInPalette.text();
        assert_eq!(write_plte(3, 8, 0, &[]).unwrap_err().message.text(), count);
        let b = write_plte(2, 8, 0, &[]).unwrap();
        assert_eq!((b.got(), warned(&b)), (Got::Nothing, vec![count]));
        let pal = [Color::default(); 2];
        let b = write_plte(0, 8, 0, &pal).unwrap();
        assert_eq!(
            (b.got(), warned(&b)),
            (
                Got::Nothing,
                vec![Msg::IgnoringRequestToWriteAPlteChunkInGrayscalePng.text()]
            )
        );
        assert_eq!(
            write_plte(3, 8, MNG_EMPTY_PLTE, &[]).unwrap().got(),
            Got::Data(Vec::new())
        );
        // A colour image that is not a palette image takes 256 colours at
        // any depth.
        let pal = [Color::default(); 256];
        let b = write_plte(2, 16, 0, &pal).unwrap();
        assert!(b.warnings.is_empty());
        let pal = [Color::default(); 257];
        let b = write_plte(6, 16, 0, &pal).unwrap();
        assert_eq!(warned(&b), [count]);
    }

    #[test]
    fn trns_and_bkgd_refusals_carry_upstreams_messages() {
        let c = Color16 {
            pad: 0,
            index: 5,
            red: 256,
            green: 0,
            blue: 0,
            gray: 4,
        };
        let count = Msg::InvalidNumberOfTransparentColorsSpecified.text();
        let alpha = Msg::CannotWriteTrnsWithAnAlphaChannel.text();
        for (num_trans, color_type, bit_depth, message) in [
            (0, 3, 8, count),
            (4, 3, 8, count),
            (
                1,
                0,
                2,
                Msg::IgnoringAttemptToWriteTrnsChunkOutOfRangeForBitDepth.text(),
            ),
            (
                1,
                2,
                8,
                Msg::IgnoringAttemptToWriteSixteenBitTrnsChunkWhenBitDepthIs8.text(),
            ),
            (1, 4, 8, alpha),
            (1, 6, 8, alpha),
            (1, 7, 8, alpha),
        ] {
            let b = write_trns(&[], &c, num_trans, color_type, bit_depth, 3, true).unwrap();
            assert_eq!((b.got(), warned(&b)), (Got::Nothing, vec![message]));
            let f = write_trns(&[], &c, num_trans, color_type, bit_depth, 3, false).unwrap_err();
            assert_eq!(f.message.text(), message);
        }
        let body = |r: Result<Built, Fatal>| r.unwrap().got();
        assert_eq!(
            body(write_trns(&[7], &c, 3, 3, 8, 3, false)),
            Got::Data(vec![7, 255, 255])
        );
        assert_eq!(
            body(write_trns(&[], &c, 0, 0, 4, 0, false)),
            Got::Data(vec![0, 4])
        );
        assert_eq!(
            body(write_trns(&[], &c, 0, 2, 16, 0, false)),
            Got::Data(vec![1, 0, 0, 0, 0, 0])
        );
        let rgb16 = Msg::IgnoringAttemptToWriteSixteenBitBkgdChunkWhenBitDepthIs8.text();
        let range = Msg::IgnoringAttemptToWriteBkgdChunkOutOfRangeForBitDepth.text();
        for (color_type, bit_depth, message) in [
            (3, 8, Msg::InvalidBackgroundPaletteIndex.text()),
            (2, 8, rgb16),
            (6, 8, rgb16),
            (0, 2, range),
            (4, 2, range),
        ] {
            let b = write_bkgd(&c, color_type, bit_depth, 5, 0);
            assert_eq!((b.got(), warned(&b)), (Got::Nothing, vec![message]));
        }
        assert_eq!(write_bkgd(&c, 3, 8, 6, 0).got(), Got::Data(vec![5]));
        assert_eq!(
            write_bkgd(&c, 2, 16, 0, 0).got(),
            Got::Data(vec![1, 0, 0, 0, 0, 0])
        );
        assert_eq!(write_bkgd(&c, 4, 4, 0, 0).got(), Got::Data(vec![0, 4]));
    }

    #[test]
    fn sbit_bytes_follow_the_colour_type() {
        let s = Color8 {
            red: 1,
            green: 2,
            blue: 3,
            gray: 4,
            alpha: 5,
        };
        for (color_type, depth, bytes) in [
            (0, 8, Some(vec![4])),
            (0, 3, None),
            (2, 8, Some(vec![1, 2, 3])),
            (2, 2, None),
            // A palette image allows 8 for red, green and blue.
            (3, 2, Some(vec![1, 2, 3])),
            (4, 8, Some(vec![4, 5])),
            (4, 4, None),
            (6, 8, Some(vec![1, 2, 3, 5])),
            (6, 4, None),
        ] {
            let b = write_sbit(&s, color_type, depth);
            match bytes {
                Some(v) => {
                    assert_eq!(b.got(), Got::Data(v));
                    assert!(b.warnings.is_empty());
                }
                None => {
                    assert_eq!(b.got(), Got::Nothing);
                    assert_eq!(warned(&b), [Msg::InvalidSbitDepthSpecified.text()]);
                }
            }
        }
        assert_eq!(write_sbit(&Color8::default(), 0, 8).got(), Got::Nothing);
    }

    #[test]
    fn iccp_checks_come_in_upstreams_order() {
        let e = |r: Result<Built, Fatal>| r.map(|_| ()).map_err(|f| f.message.text());
        let mut p = vec![0u8; 136];
        p[3] = 133;
        assert_eq!(e(write_iccp(Some(b"k"), Some(&p[..133]))), Ok(()));
        assert_eq!(
            e(write_iccp(Some(b"k"), Some(&p[..131]))),
            Err(Msg::IccProfileTooShort.text())
        );
        assert_eq!(
            e(write_iccp(Some(b"k"), Some(&p[..134]))),
            Err(Msg::IncorrectDataInIccp.text())
        );
        p[8] = 4;
        assert_eq!(
            e(write_iccp(Some(b"k"), Some(&p[..133]))),
            Err(Msg::IccProfileLengthInvalidNotAMultipleOf4.text())
        );
        p[3] = 136;
        assert_eq!(
            e(write_iccp(None, Some(&p))),
            Err(Msg::IccpInvalidKeyword.text())
        );
    }

    #[test]
    fn scal_and_hist_limits() {
        assert_eq!(
            write_scal(1, &[b'1'; 31], &[b'2'; 31]).got(),
            Got::Data([&[1][..], &[b'1'; 31], &[0], &[b'2'; 31]].concat())
        );
        let b = write_scal(1, &[b'1'; 32], &[b'2'; 31]);
        assert_eq!(warned(&b), [Msg::CannotWriteScalBufferTooSmall.text()]);
        assert_eq!(write_hist(&[1, 2], 2).got(), Got::Data(vec![0, 1, 0, 2]));
        let b = write_hist(&[1, 2, 3], 2);
        assert_eq!(
            warned(&b),
            [Msg::InvalidNumberOfHistogramEntriesSpecified.text()]
        );
    }

    /// CVE-2015-8540: upstream read before the keyword when trimming a
    /// trailing space. Keywords of spaces, bad bytes or both, of every
    /// length to 100, keep the shape KW1 proves.
    #[test]
    fn keywords_of_spaces_and_bad_bytes_keep_their_shape() {
        let mut seed: u32 = 0x2015_8540;
        for len in 0..=100usize {
            for _ in 0..50 {
                let orig: Vec<u8> = (0..len)
                    .map(|_| {
                        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                        [b' ', b'a', 0x01, 0x7f, 0xa0, 0xa1][(seed >> 16) as usize % 6]
                    })
                    .collect();
                let mut out = [0u8; KEYWORD_MAX];
                let s = scan_keyword(&orig, &mut out);
                let k = &out[..s.len];
                assert!(s.len <= KEYWORD_MAX && s.consumed <= orig.len());
                assert!(
                    k.iter()
                        .all(|&b| b == 32 || (33..=126).contains(&b) || b >= 161)
                );
                assert!(k.first() != Some(&32) && k.last() != Some(&32));
                assert!(k.windows(2).all(|w| w != [32, 32]));
                assert!(s.consumed == orig.len() || s.len >= KEYWORD_MAX - 1);
            }
        }
    }

    #[test]
    fn c_strings_end_at_the_first_nul() {
        assert_eq!(c_str(b"ab\0cd\0"), b"ab");
        assert_eq!(c_str(b"\0"), b"");
        assert_eq!(c_str(b"abc"), b"abc");
        assert_eq!(c_str(b""), b"");
    }

    #[test]
    fn c_str_finds_the_first_nul_at_every_place_in_and_after_a_word() {
        // Lengths 0 to 40, the NUL at every place and nowhere, with byte
        // values that set and clear the high bit (0x80 and 0x01 pass the
        // word test, a 0 among them must not): the word loop and the byte
        // loop after it, against the first split.
        let oracle = |s: &[u8]| -> Vec<u8> { s.split(|&b| b == 0).next().unwrap_or(&[]).to_vec() };
        for fill in [0x01u8, 0x7f, 0x80, 0xff, b'a'] {
            for len in 0..=40usize {
                for nul in 0..=len {
                    let mut s = vec![fill; len];
                    if nul < len {
                        s[nul] = 0;
                    }
                    if len > 1 && nul != 1 {
                        s[1] = 0x80;
                    }
                    assert_eq!(
                        c_str(&s),
                        oracle(&s).as_slice(),
                        "fill {fill:#x} len {len} nul {nul}"
                    );
                }
            }
        }
    }

    #[test]
    fn low_bytes_are_modulo_256() {
        for v in (-600..600).chain([i32::MIN, i32::MIN + 1, i32::MAX]) {
            assert_eq!(i32::from(low_byte(v)), v.rem_euclid(256));
        }
    }

    #[test]
    fn chunk_lengths_stop_at_2_to_the_31_less_1() {
        assert!(fits(0, 0x7fff_ffff));
        assert!(fits(80, 0x7fff_ffff - 80));
        assert!(!fits(80, 0x7fff_ffff - 79));
        assert!(!fits(0x8000_0000, 0));
        assert!(!fits(usize::MAX, usize::MAX));
        assert_eq!(add_part(3, 4), 8);
        assert_eq!(add_part(3, 0x7fff_fffb), 0x7fff_ffff);
        assert_eq!(add_part(3, 0x7fff_fffc), 0x7fff_ffff);
        assert_eq!(add_part(0x7fff_ffff, 0), 0x7fff_ffff);
        assert_eq!(add_part(usize::MAX, usize::MAX), 0x7fff_ffff);
    }

    /// `png_write_sPLT`'s entry loop as upstream writes it.
    fn splt_reference(key: &[u8], depth: u8, entries: &[SpltEntry]) -> Vec<u8> {
        let mut v = key.to_vec();
        v.extend_from_slice(&[0, depth]);
        for e in entries {
            if depth == 8 {
                for c in [e.red, e.green, e.blue, e.alpha] {
                    v.push(c.to_be_bytes()[1]);
                }
            } else {
                for c in [e.red, e.green, e.blue, e.alpha] {
                    v.extend_from_slice(&c.to_be_bytes());
                }
            }
            v.extend_from_slice(&e.frequency.to_be_bytes());
        }
        v
    }

    /// `n` entries whose channels differ in both bytes.
    fn splt_entries(n: u16) -> Vec<SpltEntry> {
        (0..n)
            .map(|i| SpltEntry {
                red: i.wrapping_mul(0x0101),
                green: 0xff00 ^ i,
                blue: i.wrapping_mul(0x1f3d),
                alpha: 0xffff - i,
                frequency: i.wrapping_mul(0x7a69) ^ 0x8001,
            })
            .collect()
    }

    #[test]
    fn splt_writes_0_1_and_many_entries_at_each_depth() {
        for depth in [8, 16, 0, 4, 255] {
            for n in [0u16, 1, 2, 300] {
                let entries = splt_entries(n);
                let b = write_splt(Some(b"pal"), depth, &entries).unwrap();
                let size = if depth == 8 { 6 } else { 10 };
                let Got::Data(bytes) = b.got() else {
                    panic!("sPLT: got = no data, wanted = data");
                };
                assert_eq!(
                    bytes.len(),
                    3 + 2 + usize::from(n) * size,
                    "depth {depth}, {n}"
                );
                assert_eq!(bytes, splt_reference(b"pal", depth, &entries));
                assert!(b.warnings.is_empty());
            }
        }
        let one = [SpltEntry {
            red: 0x1234,
            green: 0x5678,
            blue: 0x9abc,
            alpha: 0xdef0,
            frequency: 0x0102,
        }];
        let body = |depth| write_splt(Some(b"k"), depth, &one).unwrap().got();
        assert_eq!(
            body(8),
            Got::Data(vec![b'k', 0, 8, 0x34, 0x78, 0xbc, 0xf0, 1, 2])
        );
        assert_eq!(
            body(16),
            Got::Data(vec![
                b'k', 0, 16, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0, 1, 2
            ])
        );
    }

    #[test]
    fn splt_fill_refuses_a_buffer_of_another_size() {
        let entries = splt_entries(3);
        for (depth, len) in [(8u8, 20usize), (16, 32)] {
            for wrong in [0, 1, len - 1, len + 1] {
                let mut out = vec![0xa5; wrong];
                assert!(!splt_fill(&mut out, depth, &entries));
                assert_eq!(out, vec![0xa5; wrong]);
            }
            let mut out = vec![0xa5; len];
            assert!(splt_fill(&mut out, depth, &entries));
        }
        assert_eq!(splt_len(3, 2, 8), Some(17));
        assert_eq!(splt_len(3, 2, 16), Some(25));
        assert_eq!(splt_len(usize::MAX - 1, 0, 8), None);
        assert_eq!(splt_len(usize::MAX - 2, 0, 8), Some(usize::MAX));
        assert_eq!(splt_len(0, usize::MAX / 6 + 1, 8), None);
        assert_eq!(
            splt_len(0, usize::MAX / 10, 16),
            Some(2 + usize::MAX / 10 * 10)
        );
    }

    #[test]
    fn hist_writes_0_1_and_many_entries() {
        for n in [0u16, 1, 2, 256] {
            let hist: Vec<u16> = (0..n).map(|i| i.wrapping_mul(0x1f3d) ^ 0x8001).collect();
            let want: Vec<u8> = hist.iter().flat_map(|v| v.to_be_bytes()).collect();
            let b = write_hist(&hist, n);
            assert_eq!(b.got(), Got::Data(want));
            assert!(b.warnings.is_empty());
        }
        let mut out = [0xa5; 3];
        assert!(!hist_fill(&mut out, &[1]));
        assert_eq!(out, [0xa5; 3]);
        assert_eq!(hist_size(256, 256), Some(512));
        assert_eq!(hist_size(257, 256), None);
        assert_eq!(hist_size(usize::MAX, u16::MAX), None);
    }

    #[test]
    fn fixed_builders_write_big_endian() {
        let xy = Chromaticities {
            white_x: 31270,
            white_y: -32900,
            red_x: i32::MIN,
            red_y: i32::MAX,
            green_x: -1,
            green_y: 0x0102_0304,
            blue_x: 0,
            blue_y: -0x0102_0304,
        };
        let want: Vec<u8> = [
            xy.white_x, xy.white_y, xy.red_x, xy.red_y, xy.green_x, xy.green_y, xy.blue_x,
            xy.blue_y,
        ]
        .iter()
        .flat_map(|v| v.to_be_bytes())
        .collect();
        assert_eq!(write_chrm(&xy).got(), Got::Data(want));
        let m = Mastering {
            red_x: 0x0102,
            red_y: 0xfffe,
            green_x: 0x8000,
            green_y: 0x00ff,
            blue_x: 0xff00,
            blue_y: 1,
            white_x: 0,
            white_y: 0xffff,
            max_dl: 0x0102_0304,
            min_dl: 0xfedc_ba98,
        };
        let mut want: Vec<u8> = [
            m.red_x, m.red_y, m.green_x, m.green_y, m.blue_x, m.blue_y, m.white_x, m.white_y,
        ]
        .iter()
        .flat_map(|v| v.to_be_bytes())
        .collect();
        want.extend_from_slice(&m.max_dl.to_be_bytes());
        want.extend_from_slice(&m.min_dl.to_be_bytes());
        assert_eq!(write_mdcv(&m).got(), Got::Data(want));
        assert_eq!(
            write_clli(0x0102_0304, 0xfedc_ba98).got(),
            Got::Data(vec![1, 2, 3, 4, 0xfe, 0xdc, 0xba, 0x98])
        );
        for g in [0, 45455, -1, i32::MIN, i32::MAX] {
            assert_eq!(write_gama(g).got(), Got::Data(g.to_be_bytes().to_vec()));
        }
        let mut want = (-2i32).to_be_bytes().to_vec();
        want.extend_from_slice(&0x7f00_00ffi32.to_be_bytes());
        want.push(0xff);
        assert_eq!(write_offs(-2, 0x7f00_00ff, -1).got(), Got::Data(want));
        assert_eq!(
            write_phys(0xfedc_ba98, 2835, 257).got(),
            Got::Data(vec![0xfe, 0xdc, 0xba, 0x98, 0, 0, 0x0b, 0x13, 1])
        );
        let t = Time {
            pad: 0,
            year: 0x07e9,
            month: 11,
            day: 15,
            hour: 23,
            minute: 59,
            second: 60,
        };
        assert_eq!(
            write_time(&t).got(),
            Got::Data(vec![0x07, 0xe9, 11, 15, 23, 59, 60])
        );
    }

    #[test]
    fn scal_writes_unit_width_nul_height() {
        assert_eq!(
            write_scal(257, b"1.5\0x", b"2e3").got(),
            Got::Data(b"\x011.5\x002e3".to_vec())
        );
        assert_eq!(write_scal(-1, b"", b"").got(), Got::Data(vec![0xff, 0]));
        let w = [b'9'; 40];
        let b = write_scal(1, &w, &w[..22]);
        let mut want = vec![1];
        want.extend_from_slice(&w);
        want.push(0);
        want.extend_from_slice(&w[..22]);
        assert_eq!(b.got(), Got::Data(want));
        assert_eq!(write_scal(1, &w, &w[..23]).got(), Got::Nothing);
    }

    /// `png_write_pCAL`'s data built by pushes, as upstream writes it
    /// piece by piece: an oracle for `pcal_len` and `pcal_fill`.
    fn pcal_reference(
        key: &[u8],
        x0: i32,
        x1: i32,
        kind: i32,
        units: &[u8],
        params: &[&[u8]],
    ) -> Vec<u8> {
        let mut want = key.to_vec();
        want.push(0);
        want.extend_from_slice(&x0.to_be_bytes());
        want.extend_from_slice(&x1.to_be_bytes());
        want.extend_from_slice(&kind.to_le_bytes()[..1]);
        want.extend_from_slice(&params.len().to_le_bytes()[..1]);
        want.extend_from_slice(c_str(units));
        for p in params {
            want.push(0);
            want.extend_from_slice(c_str(p));
        }
        want
    }

    #[test]
    fn pcal_writes_0_1_and_many_parameters() {
        let many: Vec<Vec<u8>> = (0..300)
            .map(|i| format!("{i}e-{}", i % 7).into_bytes())
            .collect();
        let many: Vec<&[u8]> = many.iter().map(Vec::as_slice).collect();
        let cases: [(&[u8], &[&[u8]]); 6] = [
            (b"", &[]),
            (b"mm", &[]),
            (b"mm", &[b"1.5"]),
            (b"", &[b"", b""]),
            (b"m\0ignored", &[b"1\0x", b"-2", b""]),
            (b"units", &many),
        ];
        for (units, params) in cases {
            for (x0, x1, kind) in [(0, 0, 0), (-1, i32::MAX, 3), (i32::MIN, 0x0102_0304, -1)] {
                let b = write_pcal(Some(b"purpose"), x0, x1, kind, units, params).unwrap();
                let want = pcal_reference(b"purpose", x0, x1, kind, units, params);
                assert_eq!(
                    pcal_len(7, units, params),
                    Some(want.len()),
                    "{} params",
                    params.len()
                );
                assert_eq!(b.got(), Got::Data(want), "{} params", params.len());
                assert!(b.warnings.is_empty());
            }
        }
        assert_eq!(
            write_pcal(Some(b"p"), 1, 2, 1, b"m", &[b"3"])
                .unwrap()
                .got(),
            Got::Data(vec![b'p', 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, b'm', 0, b'3'])
        );
        // 256 parameters write a count of 0, as upstream's `(png_byte)nparams`.
        let ones: Vec<&[u8]> = vec![b"1"; 256];
        let Got::Data(bytes) = write_pcal(Some(b"p"), 0, 0, 0, b"", &ones).unwrap().got() else {
            panic!("pCAL: got = no data, wanted = data");
        };
        assert_eq!(bytes[11], 0);
        assert_eq!(bytes.len(), 2 + 10 + 256 * 2);
    }

    #[test]
    fn pcal_refusals_and_size_limits() {
        assert_eq!(
            write_pcal(Some(b"p"), 0, 0, 4, b"", &[])
                .unwrap_err()
                .message
                .text(),
            Msg::UnrecognizedEquationTypeForPcalChunk.text()
        );
        assert_eq!(
            write_pcal(Some(b" "), 0, 0, 0, b"", &[])
                .unwrap_err()
                .message
                .text(),
            Msg::PcalInvalidKeyword.text()
        );
        let m = usize::MAX;
        assert_eq!(pcal_len(0, b"", &[]), Some(11));
        assert_eq!(pcal_len(m - 11, b"", &[]), Some(m));
        assert_eq!(pcal_len(m - 10, b"", &[]), None);
        assert_eq!(pcal_len(m - 14, b"u", &[b"a"]), Some(m));
        assert_eq!(pcal_len(m - 13, b"u", &[b"a"]), None);
        // The separator alone overflows.
        assert_eq!(pcal_len(m - 11, b"", &[b""]), None);
        assert_eq!(pcal_len(m - 12, b"", &[b""]), Some(m));
        assert_eq!(pcal_len(m, b"", &[]), None);
        // The bound reads only lengths: the units' and each parameter's
        // bytes past a NUL count, and so does the parameter's own NUL.
        assert_eq!(
            pcal_bound(0, b"u\0v", &[b"a\0b", b""]),
            Some(11 + 3 + 4 + 1)
        );
        assert_eq!(pcal_bound(m - 14, b"u", &[b"a"]), Some(m));
        assert_eq!(pcal_bound(m - 13, b"u", &[b"a"]), None);
        assert_eq!(pcal_bound(m - 11, b"", &[b""]), None);
        // An overflowing bound falls back to the exact length.
        assert_eq!(pcal_size(m - 13, b"u\0", &[b"a"]), None);
        assert_eq!(pcal_size(m - 14, b"u\0", &[b"a"]), Some(m));
        assert_eq!(pcal_size(m - 14, b"u", &[b"a\0\0"]), Some(m));
        assert_eq!(pcal_size(m - 13, b"u", &[b"a\0\0"]), None);
        assert_eq!(pcal_size(7, b"u\0v", &[b"a\0b"]), Some(7 + 11 + 3 + 4));
    }

    #[test]
    fn pcal_fill_writes_its_length_or_nothing_past_its_buffer() {
        let want = pcal_reference(b"", 1, 2, 3, b"u", &[b"a", b"bc"]);
        assert_eq!(want.len(), 17);
        for len in [17, 18, 40] {
            let mut out = vec![0xa5; len];
            assert_eq!(pcal_fill(&mut out, 1, 2, 3, b"u", &[b"a", b"bc"]), Some(17));
            assert_eq!(out[..17], want[..]);
            assert!(
                out[17..].iter().all(|&b| b == 0xa5),
                "{len}: bytes past the data"
            );
        }
        // One short at each piece: the head, the units, each parameter.
        for len in [0, 10, 11, 12, 13, 14, 15, 16] {
            let mut out = vec![0xa5; len];
            assert_eq!(
                pcal_fill(&mut out, 1, 2, 3, b"u", &[b"a", b"bc"]),
                None,
                "{len}"
            );
            assert_eq!(out.len(), len);
        }
        // Embedded NULs end each string: only the bytes before them count.
        let want = pcal_reference(b"", 0, 0, 0, b"m\0x", &[b"1\0y", b"\0z", b"22"]);
        assert_eq!(want.len(), 11 + 1 + 2 + 1 + 3);
        let mut out = vec![0xa5; want.len()];
        let r = pcal_fill(&mut out, 0, 0, 0, b"m\0x", &[b"1\0y", b"\0z", b"22"]);
        assert_eq!(r, Some(want.len()));
        assert_eq!(out, want);
        let mut out = vec![0xa5; want.len() - 1];
        let r = pcal_fill(&mut out, 0, 0, 0, b"m\0x", &[b"1\0y", b"\0z", b"22"]);
        assert_eq!(r, None);
    }

    #[test]
    fn cicp_writes_the_four_values_in_order() {
        let c = Cicp {
            colour_primaries: 9,
            transfer_function: 16,
            matrix_coefficients: 0xff,
            video_full_range_flag: 1,
        };
        assert_eq!(write_cicp(&c).got(), Got::Data(vec![9, 16, 0xff, 1]));
        assert_eq!(
            write_cicp(&Cicp::default()).got(),
            Got::Data(vec![0, 0, 0, 0])
        );
    }
}
