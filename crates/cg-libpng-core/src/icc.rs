//! The checks libpng makes of an embedded ICC profile before it keeps one.
//!
//! Each check returns the complaints upstream raises as benign errors, in
//! the order it raises them, and whether the profile passed. A complaint
//! that is not followed by a failure is a warning about a profile that is
//! still used.
//!
//! Upstream: `png_icc_check_length`, `png_icc_check_header`,
//! `png_icc_check_tag_table` and `png_icc_profile_error` in png.c.
//!
//! The checks are verified (verus/theorems/IC1.md): each gives exactly
//! upstream's complaints and verdict, and the tag scan reads only the
//! table it is given. The complaint's text up to the reason is verified
//! too (verus/theorems/IC2.md).

use vstd::prelude::*;

use crate::chunk::be32;
#[cfg(verus_keep_ghost)]
use crate::chunk::spec_be32;
use crate::chunkdata::first_nul;
#[cfg(verus_keep_ghost)]
use crate::chunkdata::{lemma_first_nul, spec_first_nul};
use crate::fixed::Fixed;
use crate::report::hex_digit;
#[cfg(verus_keep_ghost)]
use crate::report::spec_hex;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power::pow;

impl Reason {
    /// The words upstream's message ends with.
    pub fn text(self) -> &'static str {
        match self {
            Reason::TooShort => "too short",
            Reason::ProfileTooLong => "profile too long",
            Reason::LengthMismatch => "length does not match profile",
            Reason::InvalidLength => "invalid length",
            Reason::TagCountTooLarge => "tag count too large",
            Reason::InvalidIntent => "invalid rendering intent",
            Reason::IntentOutOfRange => "intent outside defined range",
            Reason::InvalidSignature => "invalid signature",
            Reason::NotD50 => "PCS illuminant is not D50",
            Reason::RgbOnGray => "RGB color space not permitted on grayscale PNG",
            Reason::GrayOnRgb => "Gray color space not permitted on RGB PNG",
            Reason::InvalidColorSpace => "invalid ICC profile color space",
            Reason::AbstractClass => "invalid embedded Abstract ICC profile",
            Reason::DeviceLinkClass => "unexpected DeviceLink ICC profile class",
            Reason::NamedColorClass => "unexpected NamedColor ICC profile class",
            Reason::UnrecognizedClass => "unrecognized ICC profile class",
            Reason::UnexpectedPcs => "unexpected ICC PCS encoding",
            Reason::TagOutside => "ICC profile tag outside profile",
            Reason::TagMisaligned => "ICC profile tag start not a multiple of 4",
        }
    }
}

impl Verdict {
    /// The complaints, in the order upstream raises them.
    pub fn complaints(&self) -> &[Complaint] {
        &self.list[..self.count]
    }
}

verus! {

/// What is wrong with a profile (`text` gives upstream's words).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    TooShort,
    ProfileTooLong,
    LengthMismatch,
    InvalidLength,
    TagCountTooLarge,
    InvalidIntent,
    IntentOutOfRange,
    InvalidSignature,
    NotD50,
    RgbOnGray,
    GrayOnRgb,
    InvalidColorSpace,
    AbstractClass,
    DeviceLinkClass,
    NamedColorClass,
    UnrecognizedClass,
    UnexpectedPcs,
    TagOutside,
    TagMisaligned,
}

/// One thing wrong with a profile.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Complaint {
    /// The value the message shows: a four-character tag, if it is one, else
    /// a number.
    pub value: u32,
    pub reason: Reason,
}

/// The outcome of a check: its complaints, in order, and whether the
/// profile may be used. A check makes at most four complaints (three
/// warnings and a failure), so they are held in place.
#[derive(Clone, Copy, Debug)]
pub struct Verdict {
    list: [Complaint; 4],
    count: usize,
    passed: bool,
}

pub open spec fn spec_complaint(value: u32, reason: Reason) -> Complaint {
    Complaint { value, reason }
}

impl Verdict {
    #[verifier::type_invariant]
    spec fn fits(&self) -> bool {
        self.count <= 4
    }

    /// The complaints, in the order they were made.
    pub closed spec fn found(&self) -> Seq<Complaint> {
        self.list@.subrange(0, self.count as int)
    }

    pub closed spec fn passes(&self) -> bool {
        self.passed
    }

    /// The profile may be used.
    pub fn passed(&self) -> (r: bool)
        ensures
            r == self.passes(),
    {
        self.passed
    }

    /// No complaints yet, and passing.
    fn empty() -> (r: Verdict)
        ensures
            r.found() == Seq::<Complaint>::empty(),
            r.passes(),
    {
        let r = Verdict {
            list: [Complaint { value: 0, reason: Reason::TooShort };4],
            count: 0,
            passed: true,
        };
        assert(r.found() =~= Seq::<Complaint>::empty());
        r
    }

    /// `self` with `c` after its complaints, failing if `fails`.
    fn with(self, c: Complaint, fails: bool) -> (r: Verdict)
        requires
            self.found().len() < 4,
        ensures
            r.found() == self.found().push(c),
            r.passes() == (self.passes() && !fails),
    {
        proof {
            use_type_invariant(&self);
        }
        let mut list = self.list;
        list[self.count] = c;
        let r = Verdict { list, count: self.count + 1, passed: self.passed && !fails };
        assert(r.found() =~= self.found().push(c));
        r
    }
}

/// `is_ICC_signature_char`: a space, a digit or a letter.
pub open spec fn spec_is_signature_char(c: u32) -> bool {
    c == 32 || (48 <= c && c <= 57) || (65 <= c && c <= 90) || (97 <= c && c <= 122)
}

/// `is_ICC_signature`: each of the four bytes, high first, is such a
/// character.
pub open spec fn spec_is_signature(v: u32) -> bool {
    spec_is_signature_char(v >> 24u32) && spec_is_signature_char((v >> 16u32) & 0xffu32)
        && spec_is_signature_char((v >> 8u32) & 0xffu32) && spec_is_signature_char(v & 0xffu32)
}

// The ranges written out, as in libpng's macro, so that Verus reads the
// comparisons themselves (const, since `contains` is not).
const fn is_signature_char(c: u32) -> (r: bool)
    ensures
        r == spec_is_signature_char(c),
{
    c == 32 || (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122)
}

const fn is_signature(v: u32) -> (r: bool)
    ensures
        r == spec_is_signature(v),
{
    is_signature_char(v >> 24) && is_signature_char((v >> 16) & 0xff) && is_signature_char(
        (v >> 8) & 0xff,
    ) && is_signature_char(v & 0xff)
}

/// `png_handle_iCCP`'s first split of a chunk of `length` bytes: the bytes
/// read with the keyword (at most 81), the bytes left, and whether those
/// are too few for a deflate stream (under `LZ77Min`, 11), which upstream
/// refuses as "too short".
///
/// Verified (verus/theorems/IK1.md): exactly that.
pub fn iccp_split(length: u32) -> (r: (usize, u32, bool))
    ensures
        r.0 == if length < 81 {
            length as usize
        } else {
            81usize
        },
        r.1 == length - r.0,
        r.2 == (r.1 < 11),
{
    let read: u32 = if length < 81 {
        length
    } else {
        81
    };
    let rest = length - read;
    (read as usize, rest, rest < 11)
}

/// The bound of `png_handle_iCCP`'s keyword scan: 80 bytes, or the bytes
/// read when fewer.
pub open spec fn spec_iccp_scan_end(read: int) -> int {
    if read < 80 {
        read
    } else {
        80
    }
}

/// `png_handle_iCCP`'s refusals of the bytes read with the keyword.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IccpHead {
    /// "bad keyword": a keyword of 0 or 80 bytes.
    BadKeyword,
    /// "bad compression method": no NUL then a 0 method byte within the
    /// bytes read.
    BadMethod,
}

/// `png_handle_iCCP`'s parse of the `read` bytes it read with the keyword
/// (`keyword` holds 81): the keyword length and the compressed bytes left
/// after the keyword, its NUL and the method byte; or the refusal.
///
/// Verified (verus/theorems/IK1.md): the keyword length is upstream's
/// scan, the first NUL before 80 or `read` bytes (`spec_first_nul`, with
/// `chunkdata::first_nul`'s proof), refused outside 1 to 79, then refused
/// unless a 0 method byte follows the NUL within `read`, in upstream's
/// order; the bytes left are `read` less the length and 2.
pub fn iccp_keyword(keyword: &[u8], read: usize) -> (r: Result<(usize, usize), IccpHead>)
    requires
        keyword.len() == 81,
    ensures
        ({
            let k = spec_first_nul(keyword@, 0, spec_iccp_scan_end(read as int));
            r == if !(1 <= k <= 79) {
                Err::<(usize, usize), IccpHead>(IccpHead::BadKeyword)
            } else if !(k + 1 < read && keyword@[k + 1] == 0) {
                Err(IccpHead::BadMethod)
            } else {
                Ok((k as usize, (read - (k + 2)) as usize))
            }
        }),
{
    let end = if read < 80 {
        read
    } else {
        80
    };
    let k = first_nul(keyword, 0, end);
    proof {
        lemma_first_nul(keyword@, 0, end as int);
    }
    if k == 0 || k > 79 {
        return Err(IccpHead::BadKeyword);
    }
    if !(k + 1 < read && keyword[k + 1] == 0) {
        return Err(IccpHead::BadMethod);
    }
    Ok((k, read - (k + 2)))
}

} // verus!

verus! {

/// `png_format_number`'s `PNG_NUMBER_FORMAT_x` text of `v`: upper-case
/// hexadecimal, at least one digit, no leading zeros.
pub open spec fn spec_hex_text(v: nat) -> Seq<u8>
    decreases v,
{
    if v < 16 {
        seq![spec_hex(v as int)]
    } else {
        spec_hex_text(v / 16).push(spec_hex((v % 16) as int))
    }
}

/// A value below `16^k` (`k >= 1`) has at most `k` digits.
proof fn lemma_hex_text_len(v: nat, k: nat)
    requires
        1 <= k,
        v < pow(16, k),
    ensures
        1 <= spec_hex_text(v).len() <= k,
    decreases v,
{
    reveal(pow);
    if v >= 16 {
        assert(k >= 2) by {
            if k == 1 {
                assert(pow(16, 1) == 16 * pow(16, 0));
            }
        }
        assert(pow(16, k) == 16 * pow(16, (k - 1) as nat));
        assert(v / 16 < pow(16, (k - 1) as nat)) by (nonlinear_arith)
            requires
                v < 16 * pow(16, (k - 1) as nat),
        ;
        lemma_hex_text_len(v / 16, (k - 1) as nat);
    }
}

/// `v` in hexadecimal at the end of an 8-byte array, from the returned
/// start.
#[allow(clippy::cast_possible_truncation)]  // each digit is below 16
fn hex_text(v: u32) -> (r: ([u8; 8], usize))
    ensures
        r.1 < 8,
        r.0@.subrange(r.1 as int, 8) == spec_hex_text(v as nat),
{
    proof {
        reveal(pow);
        assert(pow(16, 8) == 0x1_0000_0000) by (compute);
        lemma_hex_text_len(v as nat, 8);
    }
    let mut out = [0u8;8];
    let mut x = v;
    let mut j: usize = 8;
    while x >= 16
        invariant
            j <= 8,
            1 <= spec_hex_text(x as nat).len() <= j,
            spec_hex_text(v as nat) == spec_hex_text(x as nat) + out@.subrange(j as int, 8),
        decreases x,
    {
        let ghost tail = out@.subrange(j as int, 8);
        let d = (x % 16) as u8;
        out[j - 1] = hex_digit(d);
        assert(out@.subrange(j as int, 8) =~= tail);
        assert(out@.subrange(j - 1, 8) =~= seq![spec_hex(d as int)] + tail);
        assert(spec_hex_text(x as nat) == spec_hex_text((x / 16) as nat).push(spec_hex(d as int)));
        assert(spec_hex_text((x / 16) as nat) + out@.subrange(j - 1, 8) =~= spec_hex_text(
            (x / 16) as nat,
        ).push(spec_hex(d as int)) + tail);
        x /= 16;
        j -= 1;
        proof {
            reveal_with_fuel(spec_hex_text, 1);
        }
    }
    let ghost tail = out@.subrange(j as int, 8);
    out[j - 1] = hex_digit(x as u8);
    assert(out@.subrange(j as int, 8) =~= tail);
    assert(out@.subrange(j - 1, 8) =~= seq![spec_hex(x as int)] + tail);
    (out, j - 1)
}

/// `profile '`.
pub open spec fn spec_profile_quote() -> Seq<u8> {
    seq![112u8, 114, 111, 102, 105, 108, 101, 32, 39]
}

/// `': `.
pub open spec fn spec_quote_colon() -> Seq<u8> {
    seq![39u8, 58, 32]
}

/// The four bytes of `v`, most significant first.
pub open spec fn spec_tag_bytes(v: u32) -> Seq<u8> {
    seq![(v >> 24u32) as u8, (v >> 16u32) as u8, (v >> 8u32) as u8, v as u8]
}

/// `png_icc_profile_error`'s text up to the reason:
/// `profile '<name>': ` with the name cut to 78 bytes (`png_safecat`
/// stops one short of the 79 it is given), then `'<tag>': ` for a value
/// that is a signature, or `<hex>h: ` for any other.
pub open spec fn spec_message_head(name: Seq<u8>, value: u32) -> Seq<u8> {
    spec_profile_quote() + name.subrange(0, if name.len() <= 78 { name.len() as int } else { 78 })
        + spec_quote_colon() + if spec_is_signature(value) {
        seq![39u8] + spec_tag_bytes(value) + spec_quote_colon()
    } else {
        spec_hex_text(value as nat) + seq![104u8, 58, 32]
    }
}

/// `png_icc_profile_error`'s text up to the reason (`spec_message_head`).
///
/// Verified (verus/theorems/IC2.md): exactly that text, for every name and
/// value; the head is at most 101 bytes, so the 196-byte buffer, and the
/// reason after it, never cut it.
#[allow(clippy::cast_possible_truncation)]  // the tag is the value's four bytes
pub fn message_head(name: &[u8], value: u32) -> (r: Fixed<196>)
    ensures
        r@ == spec_message_head(name@, value),
        r@.len() <= 101,
{
    let mut m = Fixed::<196>::new();
    let quote: [u8; 9] = [112, 114, 111, 102, 105, 108, 101, 32, 39];
    let colon: [u8; 3] = [39, 58, 32];
    m.extend_from_slice(quote.as_slice());
    let cut = if name.len() <= 78 {
        name.len()
    } else {
        78
    };
    m.extend_from_slice(vstd::slice::slice_subrange(name, 0, cut));
    m.extend_from_slice(colon.as_slice());
    proof {
        assert(quote@ =~= spec_profile_quote());
        assert(colon@ =~= spec_quote_colon());
        assert(m@ =~= spec_profile_quote() + name@.subrange(0, cut as int) + spec_quote_colon());
    }
    let ghost head = m@;
    if is_signature(value) {
        let tag: [u8; 5] = [39, (value >> 24) as u8, (value >> 16) as u8, (value >> 8) as u8, value as u8];
        m.extend_from_slice(tag.as_slice());
        m.extend_from_slice(colon.as_slice());
        proof {
            assert(tag@ =~= seq![39u8] + spec_tag_bytes(value));
            assert(m@ =~= head + (seq![39u8] + spec_tag_bytes(value) + spec_quote_colon()));
        }
    } else {
        let (digits, start) = hex_text(value);
        let h: [u8; 3] = [104, 58, 32];
        m.extend_from_slice(vstd::slice::slice_subrange(digits.as_slice(), start, 8));
        m.extend_from_slice(h.as_slice());
        proof {
            assert(h@ =~= seq![104u8, 58, 32]);
            assert(m@ =~= head + (spec_hex_text(value as nat) + seq![104u8, 58, 32]));
        }
    }
    m
}

} // verus!

/// `png_icc_profile_error`'s text: `message_head`, then the reason. The
/// longest head is 101 bytes and the longest reason 46, well inside
/// upstream's 196-byte buffer, so nothing is cut after the name.
pub fn message(name: &[u8], c: Complaint) -> Fixed<196> {
    let mut m = message_head(name, c.value);
    m.extend_from_slice(c.reason.text().as_bytes());
    m
}

verus! {

/// `png_icc_check_length`'s complaints: too short for a header, then
/// longer than `chunk_max`.
pub open spec fn spec_length(profile_length: u32, chunk_max: usize) -> Seq<Complaint> {
    if profile_length < 132 {
        Seq::empty().push(spec_complaint(profile_length, Reason::TooShort))
    } else if profile_length as int > chunk_max as int {
        Seq::empty().push(spec_complaint(profile_length, Reason::ProfileTooLong))
    } else {
        Seq::empty()
    }
}

/// `png_icc_check_length`: the profile is at least a header long and no
/// longer than `chunk_max`.
pub fn check_length(profile_length: u32, chunk_max: usize) -> (r: Verdict)
    ensures
        r.found() == spec_length(profile_length, chunk_max),
        r.passes() == (132 <= profile_length && profile_length as int <= chunk_max as int),
{
    let ok = Verdict::empty();
    if profile_length < 132 {
        return ok.with(Complaint { value: profile_length, reason: Reason::TooShort }, true);
    }
    if profile_length as usize > chunk_max {
        return ok.with(Complaint { value: profile_length, reason: Reason::ProfileTooLong }, true);
    }
    ok
}

// The constants are public because `spec_header`, which states the check,
// is.

/// The PCS illuminant of a valid profile (D50).
pub const D50: [u8; 12] = [0x00, 0x00, 0xf6, 0xd6, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0xd3, 0x2d];

/// 'acsp', the profile file signature.
pub const ACSP: u32 = 0x6163_7370;

/// The colour spaces 'RGB ' and 'GRAY'.
pub const RGB: u32 = 0x5247_4220;

pub const GRAY: u32 = 0x4752_4159;

/// The device classes 'scnr', 'mntr', 'prtr', 'spac', 'abst', 'link' and
/// 'nmcl'.
pub const SCNR: u32 = 0x7363_6e72;

pub const MNTR: u32 = 0x6d6e_7472;

pub const PRTR: u32 = 0x7072_7472;

pub const SPAC: u32 = 0x7370_6163;

pub const ABST: u32 = 0x6162_7374;

pub const LINK: u32 = 0x6c69_6e6b;

pub const NMCL: u32 = 0x6e6d_636c;

/// The PCS encodings 'XYZ ' and 'Lab '.
pub const XYZ: u32 = 0x5859_5a20;

pub const LAB: u32 = 0x4c61_6220;

/// `png_icc_check_header`'s complaints about the header `p` of a profile of
/// `profile_length` bytes in an image of `color_type`, in the order it
/// raises them, and whether the profile passes. Each test that fails the
/// profile ends the list; the intent, illuminant and class warnings do not.
pub open spec fn spec_header(profile_length: u32, p: Seq<u8>, color_type: u8) -> (
    Seq<Complaint>,
    bool,
) {
    let stated = spec_be32(p, 0);
    let tags = spec_be32(p, 128);
    let intent = spec_be32(p, 64);
    let sig = spec_be32(p, 36);
    let space = spec_be32(p, 16);
    let class = spec_be32(p, 12);
    let pcs = spec_be32(p, 20);
    let none = Seq::<Complaint>::empty();
    if stated != profile_length {
        (none.push(spec_complaint(stated, Reason::LengthMismatch)), false)
    } else if p[8] > 3 && profile_length & 3 != 0 {
        (none.push(spec_complaint(profile_length, Reason::InvalidLength)), false)
    } else if tags > 357_913_930 || (profile_length as int) < 132 + 12 * (tags as int) {
        (none.push(spec_complaint(tags, Reason::TagCountTooLarge)), false)
    } else if intent >= 0xffff {
        (none.push(spec_complaint(intent, Reason::InvalidIntent)), false)
    } else {
        let w1 = if intent >= 4 {
            none.push(spec_complaint(intent, Reason::IntentOutOfRange))
        } else {
            none
        };
        if sig != ACSP {
            (w1.push(spec_complaint(sig, Reason::InvalidSignature)), false)
        } else {
            let w2 = if p.subrange(68, 80) != D50@ {
                w1.push(spec_complaint(0, Reason::NotD50))
            } else {
                w1
            };
            if space == RGB && color_type & 2 == 0 {
                (w2.push(spec_complaint(space, Reason::RgbOnGray)), false)
            } else if space == GRAY && color_type & 2 != 0 {
                (w2.push(spec_complaint(space, Reason::GrayOnRgb)), false)
            } else if space != RGB && space != GRAY {
                (w2.push(spec_complaint(space, Reason::InvalidColorSpace)), false)
            } else if class == ABST {
                (w2.push(spec_complaint(class, Reason::AbstractClass)), false)
            } else if class == LINK {
                (w2.push(spec_complaint(class, Reason::DeviceLinkClass)), false)
            } else {
                let w3 = if class == SCNR || class == MNTR || class == PRTR || class == SPAC {
                    w2
                } else if class == NMCL {
                    w2.push(spec_complaint(class, Reason::NamedColorClass))
                } else {
                    w2.push(spec_complaint(class, Reason::UnrecognizedClass))
                };
                if pcs != XYZ && pcs != LAB {
                    (w3.push(spec_complaint(pcs, Reason::UnexpectedPcs)), false)
                } else {
                    (w3, true)
                }
            }
        }
    }
}

/// Whether bytes 68 to 79 of the header are the D50 illuminant.
fn is_d50(p: &[u8; 132]) -> (r: bool)
    ensures
        r == (p@.subrange(68, 80) == D50@),
{
    let illuminant = &p.as_slice()[68..80];
    let r = *illuminant == D50;
    proof {
        if r {
            assert(illuminant@ =~= D50@);
        } else {
            assert(illuminant@ != D50@);
        }
    }
    r
}

/// `png_icc_check_header`: the 132 bytes of header and tag count, for a
/// profile of `profile_length` bytes in an image of `color_type`.
pub fn check_header(profile_length: u32, profile: &[u8; 132], color_type: u8) -> (r: Verdict)
    ensures
        r.found() == spec_header(profile_length, profile@, color_type).0,
        r.passes() == spec_header(profile_length, profile@, color_type).1,
{
    let p = profile.as_slice();
    let found = Verdict::empty();
    let stated = be32(p, 0);
    if stated != profile_length {
        return found.with(Complaint { value: stated, reason: Reason::LengthMismatch }, true);
    }
    if profile[8] > 3 && profile_length & 3 != 0 {
        return found.with(Complaint { value: profile_length, reason: Reason::InvalidLength }, true);
    }
    let tags = be32(p, 128);
    // 357913930 is (2^32 - 4 - 132) / 12: the most tags that can fit.
    if tags > 357_913_930 || (profile_length as u64) < 132 + 12 * (tags as u64) {
        return found.with(Complaint { value: tags, reason: Reason::TagCountTooLarge }, true);
    }
    let intent = be32(p, 64);
    if intent >= 0xffff {
        return found.with(Complaint { value: intent, reason: Reason::InvalidIntent }, true);
    }
    let found = if intent >= 4 {
        found.with(Complaint { value: intent, reason: Reason::IntentOutOfRange }, false)
    } else {
        found
    };
    let sig = be32(p, 36);
    if sig != ACSP {
        return found.with(Complaint { value: sig, reason: Reason::InvalidSignature }, true);
    }
    let found = if !is_d50(profile) {
        found.with(Complaint { value: 0, reason: Reason::NotD50 }, false)
    } else {
        found
    };
    let space = be32(p, 16);
    if space == RGB && color_type & 2 == 0 {
        return found.with(Complaint { value: space, reason: Reason::RgbOnGray }, true);
    }
    if space == GRAY && color_type & 2 != 0 {
        return found.with(Complaint { value: space, reason: Reason::GrayOnRgb }, true);
    }
    if space != RGB && space != GRAY {
        return found.with(Complaint { value: space, reason: Reason::InvalidColorSpace }, true);
    }
    let class = be32(p, 12);
    if class == ABST {
        return found.with(Complaint { value: class, reason: Reason::AbstractClass }, true);
    }
    if class == LINK {
        return found.with(Complaint { value: class, reason: Reason::DeviceLinkClass }, true);
    }
    let found = if class == NMCL {
        found.with(Complaint { value: class, reason: Reason::NamedColorClass }, false)
    } else if class != SCNR && class != MNTR && class != PRTR && class != SPAC {
        found.with(Complaint { value: class, reason: Reason::UnrecognizedClass }, false)
    } else {
        found
    };
    let pcs = be32(p, 20);
    if pcs != XYZ && pcs != LAB {
        return found.with(Complaint { value: pcs, reason: Reason::UnexpectedPcs }, true);
    }
    found
}

/// Where `png_handle_iCCP` reads the rest of a profile after its 132 byte
/// header: the tag table of `table_len` bytes at 132, then the body of
/// `body_len` bytes at `body_at`, to the profile's end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IccpLayout {
    /// The header's tag count.
    pub tag_count: usize,
    /// 12 bytes for each tag.
    pub table_len: usize,
    /// 132 plus the table.
    pub body_at: usize,
    /// The profile's bytes after the table.
    pub body_len: usize,
}

/// The layout of a profile of `profile_length` bytes whose header is
/// `profile`: none when the tag table does not fit (a tag count above
/// 357913930, or a profile shorter than its table), which `check_header`
/// refuses first, so every profile it passes has one.
pub fn iccp_layout(profile_length: u32, profile: &[u8; 132]) -> (r: Option<IccpLayout>)
    ensures
        r.is_some() <==> (spec_be32(profile@, 128) <= 357_913_930 && 132 + 12 * (spec_be32(
            profile@,
            128,
        ) as int) <= profile_length as int),
        r matches Some(l) ==> {
            &&& l.tag_count == spec_be32(profile@, 128) as int
            &&& l.table_len == 12 * l.tag_count
            &&& l.body_at == 132 + l.table_len
            &&& l.body_at + l.body_len == profile_length as int
        },
        forall|c: u8| #[trigger] spec_header(profile_length, profile@, c).1 ==> r.is_some(),
{
    let tags = be32(profile.as_slice(), 128);
    if tags > 357_913_930 {
        return None;
    }
    let tag_count = tags as usize;
    assert(12 * (tags as int) <= 4_294_967_160) by (nonlinear_arith)
        requires
            tags <= 357_913_930,
    ;
    let table_len = 12 * tag_count;
    let body_at = 132 + table_len;
    let length = profile_length as usize;
    if length < body_at {
        return None;
    }
    Some(IccpLayout { tag_count, table_len, body_at, body_len: length - body_at })
}

/// What the next step of a tag table scan found.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scan {
    /// A complaint that does not stop the scan.
    Warning(Complaint),
    /// A complaint that fails the profile.
    Failed(Complaint),
    /// Every tag was checked.
    Done,
}

/// What `png_icc_check_tag_table` says of tag `i` of the table in `p`, for
/// a profile of `profile_length` bytes: it fails the profile if its offset
/// or its end is past the profile, else it is warned about if its offset is
/// not a multiple of 4, else nothing.
pub open spec fn spec_tag(p: Seq<u8>, profile_length: u32, i: int) -> Option<Scan> {
    let at = 132 + 12 * i;
    let id = spec_be32(p, at);
    let start = spec_be32(p, at + 4);
    let length = spec_be32(p, at + 8);
    if start > profile_length || length as int > profile_length as int - start as int {
        Some(Scan::Failed(spec_complaint(id, Reason::TagOutside)))
    } else if start & 3 != 0 {
        Some(Scan::Warning(spec_complaint(id, Reason::TagMisaligned)))
    } else {
        None
    }
}

/// The first tag from `from` on, below `count`, that `spec_tag` has
/// something to say about, or `count` if there is none (`from` itself when
/// `from >= count`).
pub open spec fn spec_next_tag(p: Seq<u8>, profile_length: u32, from: int, count: int) -> int
    decreases count - from,
{
    if from >= count {
        from
    } else if spec_tag(p, profile_length, from).is_some() {
        from
    } else {
        spec_next_tag(p, profile_length, from + 1, count)
    }
}

/// `png_icc_check_tag_table`: every tag lies inside the profile. Each call
/// to `step` checks tags until one has something to say, so the caller
/// raises the complaints one at a time, as upstream does, with no frame of
/// this scan beneath it. A profile can name hundreds of millions of tags, so
/// the complaints are not collected.
#[derive(Debug)]
pub struct TagScan<'a> {
    /// The header and the whole tag table.
    profile: &'a [u8],
    profile_length: u32,
    count: usize,
    next: usize,
    done: bool,
}

impl<'a> TagScan<'a> {
    /// The whole table is in `profile`, so no step reads past it.
    #[verifier::type_invariant]
    spec fn table_fits(&self) -> bool {
        132 + 12 * self.count <= self.profile@.len()
    }

    /// The header and table being scanned.
    pub closed spec fn bytes(&self) -> Seq<u8> {
        self.profile@
    }

    pub closed spec fn profile_length(&self) -> u32 {
        self.profile_length
    }

    /// The number of tags.
    pub closed spec fn count(&self) -> int {
        self.count as int
    }

    /// The tag the next step starts at.
    pub closed spec fn next(&self) -> int {
        self.next as int
    }

    /// The scan has ended.
    pub closed spec fn done(&self) -> bool {
        self.done
    }

    /// A scan of the table in `profile`, which must hold the header and the
    /// whole table the header's tag count gives.
    pub fn new(profile_length: u32, profile: &'a [u8]) -> (r: TagScan<'a>)
        requires
            132 <= profile@.len(),
            132 + 12 * (spec_be32(profile@, 128) as int) <= profile@.len(),
        ensures
            r.bytes() == profile@,
            r.profile_length() == profile_length,
            r.count() == spec_be32(profile@, 128) as int,
            r.next() == 0,
            !r.done(),
    {
        TagScan { profile, profile_length, count: be32(profile, 128) as usize, next: 0, done: false }
    }

    /// Check tags from the next one on, and return the first complaint, or
    /// `Done` when the table is finished. A failure finishes it.
    pub fn step(&mut self) -> (r: Scan)
        ensures
            final(self).bytes() == old(self).bytes(),
            final(self).profile_length() == old(self).profile_length(),
            final(self).count() == old(self).count(),
            ({
                let i = spec_next_tag(
                    old(self).bytes(),
                    old(self).profile_length(),
                    old(self).next(),
                    old(self).count(),
                );
                if old(self).done() || i >= old(self).count() {
                    r == Scan::Done && final(self).done()
                } else {
                    &&& spec_tag(old(self).bytes(), old(self).profile_length(), i) == Some(r)
                    &&& final(self).next() == i + 1
                    &&& final(self).done() == (r matches Scan::Failed(_))
                }
            }),
    {
        proof {
            use_type_invariant(&*self);
        }
        // Read for the loop invariant only, which gets from it that the
        // table offsets fit in a usize. Ordinary builds erase the invariant.
        #[allow(unused_variables)]
        let len = self.profile.len();
        while !self.done && self.next < self.count
            invariant
                len == self.profile@.len(),
                132 + 12 * self.count <= len,
                self.profile == old(self).profile,
                self.profile_length == old(self).profile_length,
                self.count == old(self).count,
                self.done == old(self).done,
                old(self).done ==> self.next == old(self).next,
                !old(self).done ==> old(self).next <= self.next,
                !old(self).done ==> spec_next_tag(
                    self.profile@,
                    self.profile_length,
                    old(self).next as int,
                    self.count as int,
                ) == spec_next_tag(
                    self.profile@,
                    self.profile_length,
                    self.next as int,
                    self.count as int,
                ),
            decreases self.count - self.next,
        {
            let at = 132 + 12 * self.next;
            self.next += 1;
            let id = be32(self.profile, at);
            let start = be32(self.profile, at + 4);
            let length = be32(self.profile, at + 8);
            if start > self.profile_length || length > self.profile_length - start {
                self.done = true;
                return Scan::Failed(Complaint { value: id, reason: Reason::TagOutside });
            }
            if start & 3 != 0 {
                return Scan::Warning(Complaint { value: id, reason: Reason::TagMisaligned });
            }
        }
        self.done = true;
        Scan::Done
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// `iccp_split` and `iccp_keyword` against the fence's earlier code,
    /// `png_handle_iCCP`'s as upstream writes it.
    #[test]
    fn iccp_head_is_the_fences() {
        for length in (0..200u32).chain([u32::MAX - 1, u32::MAX]) {
            let read = 81u32.min(length) as usize;
            let rest = length - u32::try_from(read).unwrap();
            assert_eq!(
                iccp_split(length),
                (read, rest, rest < 2 + 5 + 4),
                "{length}"
            );
        }
        let earlier = |keyword: &[u8; 81], read: usize| {
            let mut kl = 0;
            while kl < 80 && kl < read && keyword[kl] != 0 {
                kl += 1;
            }
            if !(1..=79).contains(&kl) {
                return Err(IccpHead::BadKeyword);
            }
            if !(kl + 1 < read && keyword[kl + 1] == 0) {
                return Err(IccpHead::BadMethod);
            }
            Ok((kl, read - (kl + 2)))
        };
        let mut seen = [false; 3];
        for nul in [
            None,
            Some(0),
            Some(1),
            Some(2),
            Some(40),
            Some(78),
            Some(79),
            Some(80),
        ] {
            for method in [0u8, 1, 8] {
                let mut keyword = [b'k'; 81];
                if let Some(n) = nul {
                    keyword[n] = 0;
                    if n < 80 {
                        keyword[n + 1] = method;
                    }
                }
                for read in (0..=81).chain([82, 1000, usize::MAX]) {
                    let got = iccp_keyword(&keyword, read);
                    assert_eq!(got, earlier(&keyword, read), "{nul:?} {method} {read}");
                    seen[match got {
                        Ok(_) => 0,
                        Err(IccpHead::BadKeyword) => 1,
                        Err(IccpHead::BadMethod) => 2,
                    }] = true;
                }
            }
        }
        assert_eq!(seen, [true; 3]);
    }

    /// The profile fields the checks read.
    #[derive(Clone, Copy)]
    struct Spec {
        total: u32,
        stated: u32,
        version: u8,
        tags: u32,
        intent: u32,
        sig: u32,
        space: u32,
        class: u32,
        pcs: u32,
        d50: bool,
        tag_id: u32,
        tag_start: u32,
        tag_len: u32,
    }

    #[test]
    fn iccp_layout_is_the_fences() {
        // The fence's earlier arithmetic, over each passing header: the
        // table, the body's offset and its size.
        let mut seen = [false; 2];
        let mut passed = 0;
        for tags in [
            0u32,
            1,
            2,
            5,
            100,
            357_913_929,
            357_913_930,
            357_913_931,
            u32::MAX,
        ] {
            for total in [
                0u32,
                131,
                132,
                143,
                144,
                145,
                200,
                1332,
                1333,
                u32::MAX - 3,
                u32::MAX,
            ] {
                let s = Spec {
                    total,
                    stated: total,
                    tags,
                    version: 2,
                    ..OK
                };
                let h = head(&s);
                let got = iccp_layout(total, &h);
                let fits = tags <= 357_913_930 && u64::from(total) >= 132 + 12 * u64::from(tags);
                assert_eq!(got.is_some(), fits, "{tags} {total}");
                seen[usize::from(fits)] = true;
                if let Some(l) = got {
                    let n = tags as usize;
                    assert_eq!(
                        (l.tag_count, l.table_len, l.body_at, l.body_len),
                        (n, 12 * n, 132 + 12 * n, total as usize - 132 - 12 * n),
                        "{tags} {total}"
                    );
                }
                for color_type in [0, 2] {
                    if check_header(total, &h, color_type).passed() {
                        assert!(got.is_some(), "{tags} {total} {color_type}");
                        passed += 1;
                    }
                }
            }
        }
        assert_eq!(seen, [true, true]);
        assert!(passed > 0);
    }

    const OK: Spec = Spec {
        total: 200,
        stated: 200,
        version: 2,
        tags: 1,
        intent: 0,
        sig: 0x6163_7370,
        space: 0x5247_4220,
        class: 0x6d6e_7472,
        pcs: 0x5859_5a20,
        d50: true,
        tag_id: 0x7774_7074,
        tag_start: 144,
        tag_len: 20,
    };

    fn profile(s: &Spec) -> Vec<u8> {
        let mut p = vec![0x55u8; 4096];
        let put =
            |p: &mut Vec<u8>, at: usize, v: u32| p[at..at + 4].copy_from_slice(&v.to_be_bytes());
        put(&mut p, 0, s.stated);
        p[8] = s.version;
        put(&mut p, 12, s.class);
        put(&mut p, 16, s.space);
        put(&mut p, 20, s.pcs);
        put(&mut p, 36, s.sig);
        put(&mut p, 64, s.intent);
        p[68..80].copy_from_slice(if s.d50 { &D50 } else { &[0; 12] });
        put(&mut p, 128, s.tags);
        for i in 0..s.tags.min(100) as usize {
            put(&mut p, 132 + 12 * i, s.tag_id);
            put(&mut p, 136 + 12 * i, s.tag_start);
            put(&mut p, 140 + 12 * i, s.tag_len);
        }
        p
    }

    /// The 132 bytes `check_header` reads.
    fn head(s: &Spec) -> [u8; 132] {
        profile(s)[..132].try_into().unwrap()
    }

    /// The messages of a header check, as the benign errors read, and
    /// whether it passed.
    fn header(s: &Spec, color_type: u8) -> (Vec<String>, bool) {
        let v = check_header(s.total, &head(s), color_type);
        let texts = v
            .complaints()
            .iter()
            .map(|c| String::from_utf8(message(b"test profile", *c).to_vec()).unwrap())
            .collect();
        (texts, v.passed())
    }

    fn one(text: &str) -> (Vec<String>, bool) {
        (vec![format!("profile 'test profile': {text}")], false)
    }

    fn warned(text: &str) -> (Vec<String>, bool) {
        (vec![format!("profile 'test profile': {text}")], true)
    }

    // The expected messages in these tests were produced by Wolfi's libpng
    // 1.6.59 reading a PNG with an iCCP chunk of each profile.

    #[test]
    fn a_good_profile_passes_in_silence() {
        assert_eq!(header(&OK, 2), (vec![], true));
        let gray = Spec {
            space: 0x4752_4159,
            ..OK
        };
        assert_eq!(header(&gray, 0), (vec![], true));
        assert_eq!(header(&Spec { tags: 0, ..OK }, 2), (vec![], true));
    }

    #[test]
    fn the_colour_space_must_suit_the_image() {
        assert_eq!(
            header(&OK, 0),
            one("'RGB ': RGB color space not permitted on grayscale PNG")
        );
        let gray = Spec {
            space: 0x4752_4159,
            ..OK
        };
        assert_eq!(
            header(&gray, 2),
            one("'GRAY': Gray color space not permitted on RGB PNG")
        );
        let cmyk = Spec {
            space: 0x434d_594b,
            ..OK
        };
        assert_eq!(
            header(&cmyk, 2),
            one("'CMYK': invalid ICC profile color space")
        );
    }

    #[test]
    fn lengths_and_counts() {
        let v4 = Spec {
            total: 201,
            stated: 201,
            version: 4,
            ..OK
        };
        assert_eq!(header(&v4, 2), one("C9h: invalid length"));
        let v2 = Spec {
            total: 201,
            stated: 201,
            version: 2,
            ..OK
        };
        assert_eq!(header(&v2, 2), (vec![], true));
        assert_eq!(
            header(&Spec { tags: 1000, ..OK }, 2),
            one("3E8h: tag count too large")
        );
        assert_eq!(
            header(
                &Spec {
                    tags: 400_000_000,
                    ..OK
                },
                2
            ),
            one("17D78400h: tag count too large")
        );
    }

    #[test]
    fn the_tag_table_must_fit_in_the_profile() {
        let fits = Spec {
            total: 144,
            stated: 144,
            ..OK
        };
        assert_eq!(header(&fits, 2), (vec![], true));
        let short = Spec {
            total: 143,
            stated: 143,
            ..OK
        };
        assert_eq!(header(&short, 2), one("1h: tag count too large"));
    }

    #[test]
    fn a_header_that_states_the_wrong_length_is_refused() {
        let v = check_header(200, &head(&Spec { stated: 199, ..OK }), 2);
        assert!(!v.passed());
        assert_eq!(
            v.complaints(),
            [Complaint {
                value: 199,
                reason: Reason::LengthMismatch
            }]
        );
        assert_eq!(
            Reason::LengthMismatch.text(),
            "length does not match profile"
        );
    }

    #[test]
    fn the_rendering_intent() {
        assert_eq!(
            header(
                &Spec {
                    intent: 0xffff,
                    ..OK
                },
                2
            ),
            one("FFFFh: invalid rendering intent")
        );
        assert_eq!(
            header(&Spec { intent: 7, ..OK }, 2),
            warned("7h: intent outside defined range")
        );
        assert_eq!(header(&Spec { intent: 3, ..OK }, 2), (vec![], true));
        assert_eq!(
            header(&Spec { intent: 4, ..OK }, 2),
            warned("4h: intent outside defined range")
        );
        assert!(
            header(
                &Spec {
                    intent: 0xfffe,
                    ..OK
                },
                2
            )
            .1
        );
    }

    #[test]
    fn the_signature_and_illuminant() {
        assert_eq!(
            header(
                &Spec {
                    sig: 0x6163_7371,
                    ..OK
                },
                2
            ),
            one("'acsq': invalid signature")
        );
        assert_eq!(
            header(&Spec { d50: false, ..OK }, 2),
            warned("0h: PCS illuminant is not D50")
        );
    }

    #[test]
    fn the_device_class() {
        for (class, text, passes) in [
            (
                0x6162_7374,
                "'abst': invalid embedded Abstract ICC profile",
                false,
            ),
            (
                0x6c69_6e6b,
                "'link': unexpected DeviceLink ICC profile class",
                false,
            ),
            (
                0x6e6d_636c,
                "'nmcl': unexpected NamedColor ICC profile class",
                true,
            ),
            (0x4142_4344, "'ABCD': unrecognized ICC profile class", true),
            (
                0x0102_0304,
                "1020304h: unrecognized ICC profile class",
                true,
            ),
        ] {
            let (texts, passed) = header(&Spec { class, ..OK }, 2);
            assert_eq!(
                texts,
                vec![format!("profile 'test profile': {text}")],
                "{class:#x}"
            );
            assert_eq!(passed, passes, "{class:#x}");
        }
        for class in [0x7363_6e72, 0x6d6e_7472, 0x7072_7472, 0x7370_6163] {
            assert_eq!(header(&Spec { class, ..OK }, 2), (vec![], true));
        }
    }

    #[test]
    fn the_pcs_encoding() {
        assert_eq!(
            header(
                &Spec {
                    pcs: 0x5859_5a21,
                    ..OK
                },
                2
            ),
            one("58595A21h: unexpected ICC PCS encoding")
        );
        assert_eq!(
            header(&Spec { pcs: 0, ..OK }, 2),
            one("0h: unexpected ICC PCS encoding")
        );
        assert_eq!(
            header(
                &Spec {
                    pcs: 0x4c61_6220,
                    ..OK
                },
                2
            ),
            (vec![], true)
        );
    }

    #[test]
    fn complaints_come_in_the_order_they_are_raised() {
        // A warning, then the failure it precedes.
        let s = Spec {
            intent: 9,
            d50: false,
            pcs: 0,
            ..OK
        };
        let (texts, passed) = header(&s, 2);
        assert!(!passed);
        assert_eq!(
            texts,
            vec![
                "profile 'test profile': 9h: intent outside defined range".to_string(),
                "profile 'test profile': 0h: PCS illuminant is not D50".to_string(),
                "profile 'test profile': 0h: unexpected ICC PCS encoding".to_string(),
            ]
        );
    }

    #[test]
    fn a_verdict_holds_three_warnings_and_the_failure() {
        // The most a header check can say: every warning, then a failure.
        let s = Spec {
            intent: 9,
            d50: false,
            class: 0x4142_4344,
            pcs: 0,
            ..OK
        };
        let (texts, passed) = header(&s, 2);
        assert!(!passed);
        assert_eq!(
            texts,
            vec![
                "profile 'test profile': 9h: intent outside defined range".to_string(),
                "profile 'test profile': 0h: PCS illuminant is not D50".to_string(),
                "profile 'test profile': 'ABCD': unrecognized ICC profile class".to_string(),
                "profile 'test profile': 0h: unexpected ICC PCS encoding".to_string(),
            ]
        );
    }

    fn table(s: &Spec) -> (Vec<String>, bool) {
        let p = profile(s);
        let mut scan = TagScan::new(s.total, &p);
        let mut texts = Vec::new();
        loop {
            match scan.step() {
                Scan::Warning(c) => {
                    texts.push(String::from_utf8(message(b"test profile", c).to_vec()).unwrap())
                }
                Scan::Failed(c) => {
                    texts.push(String::from_utf8(message(b"test profile", c).to_vec()).unwrap());
                    return (texts, false);
                }
                Scan::Done => return (texts, true),
            }
        }
    }

    #[test]
    fn the_tag_table() {
        assert_eq!(table(&OK), (vec![], true));
        assert_eq!(
            table(&Spec {
                tag_start: 190,
                tag_len: 20,
                ..OK
            }),
            one("'wtpt': ICC profile tag outside profile")
        );
        assert_eq!(
            table(&Spec {
                tag_start: 0xffff_fff0,
                ..OK
            }),
            one("'wtpt': ICC profile tag outside profile")
        );
        assert_eq!(
            table(&Spec {
                tag_start: 153,
                tag_len: 4,
                ..OK
            }),
            warned("'wtpt': ICC profile tag start not a multiple of 4")
        );
        // A tag that ends exactly at the end is inside.
        assert_eq!(
            table(&Spec {
                tag_start: 196,
                tag_len: 4,
                ..OK
            }),
            (vec![], true)
        );
        // Every tag is checked.
        let two = Spec { tags: 2, ..OK };
        let (texts, passed) = table(&Spec {
            tag_start: 153,
            tag_len: 4,
            ..two
        });
        assert!(passed);
        assert_eq!(texts.len(), 2);
    }

    #[test]
    fn a_scan_stays_finished() {
        let p = profile(&Spec {
            tag_start: 190,
            tag_len: 20,
            ..OK
        });
        let mut scan = TagScan::new(200, &p);
        assert!(matches!(scan.step(), Scan::Failed(_)));
        assert_eq!(scan.step(), Scan::Done);
        assert_eq!(scan.step(), Scan::Done);
    }

    #[test]
    fn the_length_check() {
        assert!(check_length(132, 1000).passed());
        assert!(check_length(1000, 1000).passed());
        assert!(check_length(1000, 1000).complaints().is_empty());
        let v = check_length(131, 1000);
        assert!(!v.passed());
        assert_eq!(
            v.complaints(),
            [Complaint {
                value: 131,
                reason: Reason::TooShort
            }]
        );
        assert_eq!(Reason::TooShort.text(), "too short");
        let v = check_length(1001, 1000);
        assert!(!v.passed());
        assert_eq!(v.complaints().len(), 1);
        assert_eq!(v.complaints()[0].reason.text(), "profile too long");
    }

    #[test]
    fn long_names_are_cut_and_values_are_hex_or_tags() {
        let name = [b'n'; 100];
        let m = message(
            &name,
            Complaint {
                value: 0,
                reason: Reason::TooShort,
            },
        );
        let m = String::from_utf8(m.to_vec()).unwrap();
        // `png_safecat(message, pos + 79, pos, name)` keeps 78 bytes: Wolfi's
        // libpng 1.6.59 reading an iCCP chunk with a 79-byte keyword prints
        // 78 of them.
        assert_eq!(m, format!("profile '{}': 0h: too short", "n".repeat(78)));
        let m = message(
            b"x",
            Complaint {
                value: 0x1f,
                reason: Reason::TooShort,
            },
        );
        assert_eq!(
            String::from_utf8(m.to_vec()).unwrap(),
            "profile 'x': 1Fh: too short"
        );
        let m = message(
            b"x",
            Complaint {
                value: 0x4142_2020,
                reason: Reason::TooShort,
            },
        );
        assert_eq!(
            String::from_utf8(m.to_vec()).unwrap(),
            "profile 'x': 'AB  ': too short"
        );
        let m = message(
            b"x",
            Complaint {
                value: 0x4142_2021,
                reason: Reason::TooShort,
            },
        );
        assert_eq!(
            String::from_utf8(m.to_vec()).unwrap(),
            "profile 'x': 41422021h: too short"
        );
    }

    #[test]
    fn the_signature_tests_are_upstreams_macros() {
        // is_ICC_signature_char, written with ranges.
        for c in 0..=300u32 {
            let want = c == 32
                || (48..=57).contains(&c)
                || (65..=90).contains(&c)
                || (97..=122).contains(&c);
            assert_eq!(is_signature_char(c), want, "{c}");
        }
        assert!(is_signature(0x4142_2020));
        assert!(is_signature(0x6d6e_7472));
        assert!(!is_signature(0x4142_2021));
        assert!(!is_signature(0x0041_4243));
        assert!(!is_signature(0x5841_4243 | 0x8000_0000));
    }
}
