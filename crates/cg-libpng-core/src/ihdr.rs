//! The IHDR values, their validation and the sizes derived from them.
//!
//! Upstream: `png_check_IHDR` (png.c) and `png_set_IHDR` (pngset.c). The
//! check reports every problem it finds, in upstream's order, so the fence
//! can raise a warning for each and then the error.
//!
//! `Ihdr::check`, `channels`, `pixel_depth` and `rowbytes`, and the
//! problem set they fill, are verified (verus/theorems/IH1.md).

use std::ffi::CStr;
use vstd::prelude::*;

verus! {

/// `PNG_UINT_31_MAX`.
pub const UINT_31_MAX: u32 = 0x7fff_ffff;

/// `PNG_INTRAPIXEL_DIFFERENCING`: filter method 64, which MNG uses.
pub const INTRAPIXEL_DIFFERENCING: u8 = 64;

/// `PNG_FLAG_MNG_FILTER_64`, a bit of `png_permit_mng_features`' mask.
pub const MNG_FILTER_64: u32 = 0x04;

const COLOR_TYPE_RGB: u8 = 2;
const COLOR_TYPE_PALETTE: u8 = 3;
const COLOR_TYPE_GRAY_ALPHA: u8 = 4;
const COLOR_TYPE_RGB_ALPHA: u8 = 6;

/// The seven IHDR fields, as `png_set_IHDR` stores them (each of the
/// small ones truncated to a byte).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ihdr {
    pub width: u32,
    pub height: u32,
    pub bit_depth: u8,
    pub color_type: u8,
    pub interlace_type: u8,
    pub compression_type: u8,
    pub filter_type: u8,
}

/// What the check needs to know besides the IHDR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Context {
    /// `png_set_user_limits`.
    pub width_max: u32,
    pub height_max: u32,
    /// The PNG signature has been read (`PNG_HAVE_PNG_SIGNATURE`).
    pub have_signature: bool,
    /// The mask given to `png_permit_mng_features`.
    pub mng_features_permitted: u32,
}

/// One thing wrong with an IHDR. The messages are upstream's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    WidthZero,
    InvalidWidth,
    WidthTooLarge,
    WidthExceedsLimit,
    HeightZero,
    InvalidHeight,
    HeightExceedsLimit,
    InvalidBitDepth,
    InvalidColorType,
    InvalidColorTypeBitDepth,
    UnknownInterlace,
    UnknownCompression,
    MngInSignedStream,
    UnknownFilter,
    InvalidFilter,
}

} // verus!

/// Every problem, in the order upstream warns about them. A problem's
/// index here is its `spec_index`.
const ALL: [Problem; 15] = [
    Problem::WidthZero,
    Problem::InvalidWidth,
    Problem::WidthTooLarge,
    Problem::WidthExceedsLimit,
    Problem::HeightZero,
    Problem::InvalidHeight,
    Problem::HeightExceedsLimit,
    Problem::InvalidBitDepth,
    Problem::InvalidColorType,
    Problem::InvalidColorTypeBitDepth,
    Problem::UnknownInterlace,
    Problem::UnknownCompression,
    Problem::MngInSignedStream,
    Problem::UnknownFilter,
    Problem::InvalidFilter,
];

impl Problem {
    /// The warning text upstream raises for it.
    pub fn message(self) -> &'static CStr {
        match self {
            Problem::WidthZero => c"Image width is zero in IHDR",
            Problem::InvalidWidth => c"Invalid image width in IHDR",
            Problem::WidthTooLarge => c"Image width is too large for this architecture",
            Problem::WidthExceedsLimit => c"Image width exceeds user limit in IHDR",
            Problem::HeightZero => c"Image height is zero in IHDR",
            Problem::InvalidHeight => c"Invalid image height in IHDR",
            Problem::HeightExceedsLimit => c"Image height exceeds user limit in IHDR",
            Problem::InvalidBitDepth => c"Invalid bit depth in IHDR",
            Problem::InvalidColorType => c"Invalid color type in IHDR",
            Problem::InvalidColorTypeBitDepth => {
                c"Invalid color type/bit depth combination in IHDR"
            }
            Problem::UnknownInterlace => c"Unknown interlace method in IHDR",
            Problem::UnknownCompression => c"Unknown compression method in IHDR",
            Problem::MngInSignedStream => c"MNG features are not allowed in a PNG datastream",
            Problem::UnknownFilter => c"Unknown filter method in IHDR",
            Problem::InvalidFilter => c"Invalid filter method in IHDR",
        }
    }
}

impl Problems {
    /// The problems in the order upstream warns about them.
    pub fn iter(self) -> impl Iterator<Item = Problem> {
        // A slice iterator: it has no drop, and the C API raises a warning
        // (which may jump) for each problem while it is live.
        ALL.iter().copied().filter(move |p| self.contains(*p))
    }
}

verus! {

impl Problem {
    /// The problem's place in upstream's order: its index in `ALL`.
    pub open spec fn spec_index(self) -> u16 {
        match self {
            Problem::WidthZero => 0,
            Problem::InvalidWidth => 1,
            Problem::WidthTooLarge => 2,
            Problem::WidthExceedsLimit => 3,
            Problem::HeightZero => 4,
            Problem::InvalidHeight => 5,
            Problem::HeightExceedsLimit => 6,
            Problem::InvalidBitDepth => 7,
            Problem::InvalidColorType => 8,
            Problem::InvalidColorTypeBitDepth => 9,
            Problem::UnknownInterlace => 10,
            Problem::UnknownCompression => 11,
            Problem::MngInSignedStream => 12,
            Problem::UnknownFilter => 13,
            Problem::InvalidFilter => 14,
        }
    }

    /// The problem's bit in a `Problems`.
    fn bit(self) -> (r: u16)
        ensures
            r == 1u16 << self.spec_index(),
    {
        let i: u16 = match self {
            Problem::WidthZero => 0,
            Problem::InvalidWidth => 1,
            Problem::WidthTooLarge => 2,
            Problem::WidthExceedsLimit => 3,
            Problem::HeightZero => 4,
            Problem::InvalidHeight => 5,
            Problem::HeightExceedsLimit => 6,
            Problem::InvalidBitDepth => 7,
            Problem::InvalidColorType => 8,
            Problem::InvalidColorTypeBitDepth => 9,
            Problem::UnknownInterlace => 10,
            Problem::UnknownCompression => 11,
            Problem::MngInSignedStream => 12,
            Problem::UnknownFilter => 13,
            Problem::InvalidFilter => 14,
        };
        1 << i
    }
}

/// Distinct problems have distinct indices, all below 15.
proof fn lemma_index_injective(p: Problem, q: Problem)
    ensures
        (p.spec_index() == q.spec_index()) == (p == q),
        p.spec_index() < 15,
{
}

/// Setting bit `k` of `x` sets bit `k` and leaves the others as they were.
proof fn lemma_or_bit(x: u16, k: u16, j: u16)
    requires
        k < 15,
        j < 15,
    ensures
        ((x | (1u16 << k)) & (1u16 << j) != 0) == ((x & (1u16 << j) != 0) || k == j),
        (x >> 15u16 == 0) ==> ((x | (1u16 << k)) >> 15u16 == 0),
{
    assert(((x | (1u16 << k)) & (1u16 << j) != 0) == ((x & (1u16 << j) != 0) || k == j))
        by (bit_vector)
        requires
            k < 15,
            j < 15,
    ;
    assert((x >> 15u16 == 0) ==> ((x | (1u16 << k)) >> 15u16 == 0)) by (bit_vector)
        requires
            k < 15,
    ;
}

/// The problems a check found. A value, not a list, so the fence can hold
/// it across a warning callback that jumps away.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Problems(u16);

impl Problems {
    /// Whether the set holds `p`.
    pub closed spec fn has(self, p: Problem) -> bool {
        self.0 & (1u16 << p.spec_index()) != 0
    }

    /// Only the fifteen problems' bits are set.
    pub closed spec fn wf(self) -> bool {
        self.0 >> 15u16 == 0
    }

    fn add(&mut self, p: Problem)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            forall|q: Problem| #[trigger] final(self).has(q) == (old(self).has(q) || q == p),
    {
        let b = p.bit();
        let ghost x = self.0;
        proof {
            lemma_index_injective(p, p);
            lemma_or_bit(x, p.spec_index(), 0);
            assert forall|q: Problem| #[trigger]
                Problems(x | b).has(q) == (Problems(x).has(q) || q == p) by {
                lemma_index_injective(p, q);
                lemma_index_injective(q, q);
                lemma_or_bit(x, p.spec_index(), q.spec_index());
            }
        }
        self.0 |= b;
    }

    pub fn contains(self, p: Problem) -> (r: bool)
        ensures
            r == self.has(p),
    {
        self.0 & p.bit() != 0
    }

    /// Whether the check found anything that makes the IHDR invalid. The MNG
    /// warning alone does not: upstream raises it without setting `error`.
    pub fn is_error(self) -> (r: bool)
        ensures
            self.wf() ==> (r == exists|q: Problem|
                q != Problem::MngInSignedStream && #[trigger] self.has(q)),
    {
        let r = self.0 & !Problem::MngInSignedStream.bit() != 0;
        proof {
            if self.wf() {
                lemma_is_error(self);
            }
        }
        r
    }
}

/// The empty set holds nothing.
proof fn lemma_empty()
    ensures
        Problems(0).wf(),
        forall|q: Problem| !#[trigger] Problems(0).has(q),
{
    assert((0u16 >> 15u16) == 0) by (bit_vector);
    assert forall|q: Problem| !#[trigger] Problems(0).has(q) by {
        let j = q.spec_index();
        assert((0u16 & (1u16 << j)) == 0) by (bit_vector);
    }
}

/// A set has a bit other than the MNG warning's exactly when it holds a
/// problem other than the MNG warning.
proof fn lemma_is_error(s: Problems)
    requires
        s.wf(),
    ensures
        (s.0 & !(1u16 << 12u16) != 0) == exists|q: Problem|
            q != Problem::MngInSignedStream && #[trigger] s.has(q),
{
    let x = s.0;
    if x & !(1u16 << 12u16) != 0 {
        if !exists|q: Problem| q != Problem::MngInSignedStream && #[trigger] s.has(q) {
            assert(!s.has(Problem::WidthZero));
            assert(!s.has(Problem::InvalidWidth));
            assert(!s.has(Problem::WidthTooLarge));
            assert(!s.has(Problem::WidthExceedsLimit));
            assert(!s.has(Problem::HeightZero));
            assert(!s.has(Problem::InvalidHeight));
            assert(!s.has(Problem::HeightExceedsLimit));
            assert(!s.has(Problem::InvalidBitDepth));
            assert(!s.has(Problem::InvalidColorType));
            assert(!s.has(Problem::InvalidColorTypeBitDepth));
            assert(!s.has(Problem::UnknownInterlace));
            assert(!s.has(Problem::UnknownCompression));
            assert(!s.has(Problem::UnknownFilter));
            assert(!s.has(Problem::InvalidFilter));
            assert(x & !(1u16 << 12u16) == 0) by (bit_vector)
                requires
                    x >> 15u16 == 0,
                    x & (1u16 << 0u16) == 0,
                    x & (1u16 << 1u16) == 0,
                    x & (1u16 << 2u16) == 0,
                    x & (1u16 << 3u16) == 0,
                    x & (1u16 << 4u16) == 0,
                    x & (1u16 << 5u16) == 0,
                    x & (1u16 << 6u16) == 0,
                    x & (1u16 << 7u16) == 0,
                    x & (1u16 << 8u16) == 0,
                    x & (1u16 << 9u16) == 0,
                    x & (1u16 << 10u16) == 0,
                    x & (1u16 << 11u16) == 0,
                    x & (1u16 << 13u16) == 0,
                    x & (1u16 << 14u16) == 0,
            ;
        }
    } else {
        assert forall|q: Problem| q != Problem::MngInSignedStream implies !#[trigger] s.has(q) by {
            lemma_index_injective(q, Problem::MngInSignedStream);
            let j = q.spec_index();
            assert(x & (1u16 << j) == 0) by (bit_vector)
                requires
                    x & !(1u16 << 12u16) == 0,
                    j < 15,
                    j != 12,
            ;
        }
    }
}

/// `s` holds exactly the problems before index `k` in upstream's order
/// that apply to `h` in `ctx`.
pub open spec fn upto(s: Problems, h: Ihdr, ctx: Context, k: u16) -> bool {
    s.wf() && forall|q: Problem| #[trigger]
        s.has(q) == (q.spec_index() < k && h.spec_problem(ctx, q))
}

/// The check starts from the empty set.
proof fn lemma_start(h: Ihdr, ctx: Context)
    ensures
        upto(Problems(0), h, ctx, 0),
{
    lemma_empty();
}

/// One step of the check: adding `p` exactly when it applies extends
/// `upto` past `p`.
proof fn lemma_step(s: Problems, t: Problems, h: Ihdr, ctx: Context, p: Problem)
    requires
        upto(s, h, ctx, p.spec_index()),
        t.wf(),
        h.spec_problem(ctx, p) ==> forall|q: Problem| #[trigger]
            t.has(q) == (s.has(q) || q == p),
        !h.spec_problem(ctx, p) ==> t == s,
    ensures
        upto(t, h, ctx, (p.spec_index() + 1) as u16),
{
    assert forall|q: Problem| #[trigger]
        t.has(q) == (q.spec_index() < p.spec_index() + 1 && h.spec_problem(ctx, q)) by {
        lemma_index_injective(p, q);
        lemma_index_injective(q, q);
    }
}

/// After the last problem, the set is exactly the problems that apply.
proof fn lemma_upto_all(s: Problems, h: Ihdr, ctx: Context)
    requires
        upto(s, h, ctx, 15),
    ensures
        forall|q: Problem| #[trigger] s.has(q) == h.spec_problem(ctx, q),
{
    assert forall|q: Problem| #[trigger] s.has(q) == h.spec_problem(ctx, q) by {
        lemma_index_injective(q, q);
    }
}

/// A `usize` with its low three bits cleared is within 7 of it.
proof fn lemma_round_down_8(y: usize)
    ensures
        y & !7usize <= y,
        y <= (y & !7usize) + 7,
{
    assert(y & !7usize <= y) by (bit_vector);
    assert(y - (y & !7usize) <= 7) by (bit_vector);
}

impl Ihdr {
    /// `png_check_IHDR`'s row-size test: the width plus 7 (saturating),
    /// rounded down to a multiple of 8, is above
    /// `(usize::MAX - 48 - 1) / 8 - 1`.
    pub open spec fn spec_width_too_large(self) -> bool {
        let w = self.width as int;
        let plus7: usize = if w + 7 > usize::MAX {
            usize::MAX
        } else {
            (w + 7) as usize
        };
        (plus7 & !7usize) > (usize::MAX - 48 - 1) / 8 - 1
    }

    /// Whether `png_check_IHDR` (png.c, with PNG_MNG_FEATURES_SUPPORTED)
    /// reports `p` for this header in this context. The constants are
    /// png.h's: `PNG_UINT_31_MAX`, the colour types (2 RGB, 3 palette,
    /// 4 gray-alpha, 6 RGBA), `PNG_FLAG_MNG_FILTER_64` (4) and
    /// `PNG_INTRAPIXEL_DIFFERENCING` (64).
    pub open spec fn spec_problem(self, ctx: Context, p: Problem) -> bool {
        let bd = self.bit_depth;
        let ct = self.color_type;
        match p {
            Problem::WidthZero => self.width == 0,
            Problem::InvalidWidth => self.width > 0x7fff_ffff,
            Problem::WidthTooLarge => self.spec_width_too_large(),
            Problem::WidthExceedsLimit => self.width > ctx.width_max,
            Problem::HeightZero => self.height == 0,
            Problem::InvalidHeight => self.height > 0x7fff_ffff,
            Problem::HeightExceedsLimit => self.height > ctx.height_max,
            Problem::InvalidBitDepth => !(bd == 1 || bd == 2 || bd == 4 || bd == 8 || bd == 16),
            Problem::InvalidColorType => ct == 1 || ct == 5 || ct > 6,
            Problem::InvalidColorTypeBitDepth => (ct == 3 && bd > 8) || ((ct == 2 || ct == 4
                || ct == 6) && bd < 8),
            Problem::UnknownInterlace => self.interlace_type >= 2,
            Problem::UnknownCompression => self.compression_type != 0,
            Problem::MngInSignedStream => ctx.have_signature && ctx.mng_features_permitted != 0,
            Problem::UnknownFilter => self.filter_type != 0 && !(ctx.mng_features_permitted & 4
                != 0 && self.filter_type == 64 && !ctx.have_signature && (ct == 2 || ct == 6)),
            Problem::InvalidFilter => self.filter_type != 0 && ctx.have_signature,
        }
    }

    /// `png_set_IHDR`'s channels: 1 for a palette, else 3 with the colour
    /// bit (2) and 1 without, plus 1 with the alpha bit (4).
    pub open spec fn spec_channels(self) -> u8 {
        let ct = self.color_type;
        let base: u8 = if ct == 3 {
            1
        } else if ct & 2 != 0 {
            3
        } else {
            1
        };
        if ct & 4 != 0 {
            (base + 1) as u8
        } else {
            base
        }
    }

    /// `png_set_IHDR`'s pixel depth: channels times bit depth, truncated
    /// to a byte.
    pub open spec fn spec_pixel_depth(self) -> u8 {
        ((self.spec_channels() * self.bit_depth) % 256) as u8
    }

    /// `PNG_ROWBYTES` over `usize`, saturating where the product or sum
    /// does not fit.
    pub open spec fn spec_rowbytes(self) -> usize {
        let w = self.width as int;
        let d = self.spec_pixel_depth() as int;
        if d >= 8 {
            spec_saturate(w * (d / 8))
        } else {
            (spec_saturate(spec_saturate(w * d) + 7) / 8) as usize
        }
    }

    /// `png_check_IHDR`.
    pub fn check(&self, ctx: &Context) -> (r: Problems)
        ensures
            r.wf(),
            forall|q: Problem| #[trigger] r.has(q) == self.spec_problem(*ctx, q),
    {
        // Each step checks the next problem in upstream's order and keeps
        // `upto`: the set holds exactly the problems so far that apply.
        let mut found = Problems(0);
        proof {
            lemma_start(*self, *ctx);
        }
        let width = self.width as usize;

        let ghost s = found;
        if self.width == 0 {
            found.add(Problem::WidthZero);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::WidthZero);
        }
        let ghost s = found;
        if self.width > UINT_31_MAX {
            found.add(Problem::InvalidWidth);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidWidth);
        }
        // The row must fit this architecture: 8 bytes per pixel, the
        // filter byte, the big_row_buf hack and a pad.
        let wide = width.saturating_add(7) & !7;
        let ghost s = found;
        if wide > ((usize::MAX - 48 - 1) / 8) - 1 {
            found.add(Problem::WidthTooLarge);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::WidthTooLarge);
        }
        let ghost s = found;
        if self.width > ctx.width_max {
            found.add(Problem::WidthExceedsLimit);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::WidthExceedsLimit);
        }
        let ghost s = found;
        if self.height == 0 {
            found.add(Problem::HeightZero);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::HeightZero);
        }
        let ghost s = found;
        if self.height > UINT_31_MAX {
            found.add(Problem::InvalidHeight);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidHeight);
        }
        let ghost s = found;
        if self.height > ctx.height_max {
            found.add(Problem::HeightExceedsLimit);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::HeightExceedsLimit);
        }
        let bd = self.bit_depth;
        let ghost s = found;
        if !(bd == 1 || bd == 2 || bd == 4 || bd == 8 || bd == 16) {
            found.add(Problem::InvalidBitDepth);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidBitDepth);
        }
        let ct = self.color_type;
        let ghost s = found;
        if ct == 1 || ct == 5 || ct > 6 {
            found.add(Problem::InvalidColorType);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidColorType);
        }
        let needs_8 = ct == COLOR_TYPE_RGB || ct == COLOR_TYPE_GRAY_ALPHA
            || ct == COLOR_TYPE_RGB_ALPHA;
        let ghost s = found;
        if (ct == COLOR_TYPE_PALETTE && bd > 8) || (needs_8 && bd < 8) {
            found.add(Problem::InvalidColorTypeBitDepth);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidColorTypeBitDepth);
        }
        let ghost s = found;
        if self.interlace_type >= 2 {
            found.add(Problem::UnknownInterlace);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::UnknownInterlace);
        }
        let ghost s = found;
        if self.compression_type != 0 {
            found.add(Problem::UnknownCompression);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::UnknownCompression);
        }
        // MNG features (PNG_MNG_FEATURES_SUPPORTED): filter method 64 is
        // accepted only when permitted, in a stream without a PNG
        // signature, on RGB or RGBA.
        let ghost s = found;
        if ctx.have_signature && ctx.mng_features_permitted != 0 {
            found.add(Problem::MngInSignedStream);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::MngInSignedStream);
        }
        let rgb = ct == COLOR_TYPE_RGB || ct == COLOR_TYPE_RGB_ALPHA;
        let allowed = ctx.mng_features_permitted & MNG_FILTER_64 != 0
            && self.filter_type == INTRAPIXEL_DIFFERENCING && !ctx.have_signature && rgb;
        let ghost s = found;
        if self.filter_type != 0 && !allowed {
            found.add(Problem::UnknownFilter);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::UnknownFilter);
        }
        let ghost s = found;
        if self.filter_type != 0 && ctx.have_signature {
            found.add(Problem::InvalidFilter);
        }
        proof {
            lemma_step(s, found, *self, *ctx, Problem::InvalidFilter);
            lemma_upto_all(found, *self, *ctx);
        }
        found
    }

    /// Samples per pixel (`channels` in upstream's png_info).
    pub fn channels(&self) -> (r: u8)
        ensures
            r == self.spec_channels(),
            1 <= r <= 4,
    {
        let ct = self.color_type;
        let base = if ct == COLOR_TYPE_PALETTE {
            1
        } else if ct & 2 != 0 {
            3
        } else {
            1
        };
        if ct & 4 != 0 {
            base + 1
        } else {
            base
        }
    }

    /// Bits per pixel, truncated to a byte as upstream does. Valid IHDRs
    /// never exceed 64.
    pub fn pixel_depth(&self) -> (r: u8)
        ensures
            r == self.spec_pixel_depth(),
    {
        let c = self.channels() as u32;
        let bd = self.bit_depth as u32;
        proof {
            assert(c * bd <= 4 * 255) by (nonlinear_arith)
                requires
                    c <= 4,
                    bd <= 255,
            ;
        }
        #[allow(clippy::cast_possible_truncation)]  // the remainder is below 256
        let depth = ((c * bd) % 256) as u8;
        depth
    }

    /// `PNG_ROWBYTES`: bytes in one row, without the filter byte.
    pub fn rowbytes(&self) -> (r: usize)
        ensures
            r == self.spec_rowbytes(),
    {
        let width = self.width as usize;
        let depth = self.pixel_depth() as usize;
        if depth >= 8 {
            width.saturating_mul(depth / 8)
        } else {
            width.saturating_mul(depth).saturating_add(7) / 8
        }
    }
}

/// `x` as a `usize`, or `usize::MAX` when it does not fit.
pub open spec fn spec_saturate(x: int) -> usize {
    if x > usize::MAX {
        usize::MAX
    } else {
        x as usize
    }
}

/// For a bit depth and colour type `check` accepts, the channels and
/// pixel depth are table 11.1's and the pixel depth is the product; with
/// a width it accepts as well, `rowbytes` is `ceil(width * depth / 8)`
/// with no saturation.
pub proof fn lemma_valid_sizes(h: Ihdr, ctx: Context)
    requires
        !h.spec_problem(ctx, Problem::InvalidBitDepth),
        !h.spec_problem(ctx, Problem::InvalidColorType),
        !h.spec_problem(ctx, Problem::InvalidColorTypeBitDepth),
    ensures
        h.color_type == 0 ==> h.spec_channels() == 1,
        h.color_type == 2 ==> h.spec_channels() == 3,
        h.color_type == 3 ==> h.spec_channels() == 1,
        h.color_type == 4 ==> h.spec_channels() == 2,
        h.color_type == 6 ==> h.spec_channels() == 4,
        h.spec_pixel_depth() == h.spec_channels() * h.bit_depth,
        h.spec_pixel_depth() <= 64,
        !h.spec_problem(ctx, Problem::WidthTooLarge) ==> h.spec_rowbytes() == (h.width
            * h.spec_pixel_depth() + 7) / 8,
{
    let ct = h.color_type;
    assert(ct == 0 ==> (ct & 2 == 0 && ct & 4 == 0)) by (bit_vector);
    assert(ct == 2 ==> (ct & 2 != 0 && ct & 4 == 0)) by (bit_vector);
    assert(ct == 3 ==> ct & 4 == 0) by (bit_vector);
    assert(ct == 4 ==> (ct & 2 == 0 && ct & 4 != 0)) by (bit_vector);
    assert(ct == 6 ==> (ct & 2 != 0 && ct & 4 != 0)) by (bit_vector);
    let c = h.spec_channels() as int;
    let bd = h.bit_depth as int;
    assert(c == 1 || c == 2 || c == 3 || c == 4);
    assert(bd < 8 ==> c == 1);
    assert(c * bd <= 64 && (c * bd >= 8 ==> (c * bd) % 8 == 0)) by (nonlinear_arith)
        requires
            c == 1 || c == 2 || c == 3 || c == 4,
            bd == 1 || bd == 2 || bd == 4 || bd == 8 || bd == 16,
            bd < 8 ==> c == 1,
    ;
    if !h.spec_problem(ctx, Problem::WidthTooLarge) {
        let w = h.width as int;
        let plus7: usize = if w + 7 > usize::MAX {
            usize::MAX
        } else {
            (w + 7) as usize
        };
        lemma_round_down_8(plus7);
        assert(w * 8 + 7 <= usize::MAX);
        let d = h.spec_pixel_depth() as int;
        assert(d >= 8 ==> w * (d / 8) <= w * 8 && w * (d / 8) == (w * d + 7) / 8)
            by (nonlinear_arith)
            requires
                d >= 8 ==> d % 8 == 0,
                d <= 64,
                0 <= w,
        ;
        assert(d < 8 ==> w * d <= w * 8) by (nonlinear_arith)
            requires
                0 <= d,
                0 <= w,
        ;
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// Whether a value of `T` has drop glue.
    fn needs_drop_of<T>(_: &T) -> bool {
        std::mem::needs_drop::<T>()
    }

    /// The C API raises a warning for each problem while the iterator is
    /// live, and a warning may jump past it: it must have nothing to drop.
    #[test]
    fn the_problem_iterator_has_nothing_to_drop() {
        assert!(!needs_drop_of(&Problems::default().iter()));
    }

    const CTX: Context = Context {
        width_max: 1_000_000,
        height_max: 1_000_000,
        have_signature: false,
        mng_features_permitted: 0,
    };

    fn ok() -> Ihdr {
        Ihdr {
            width: 10,
            height: 10,
            bit_depth: 8,
            color_type: COLOR_TYPE_RGB,
            ..Ihdr::default()
        }
    }

    fn found(h: Ihdr, ctx: Context) -> Vec<Problem> {
        h.check(&ctx).iter().collect()
    }

    #[test]
    fn a_valid_header_has_no_problem() {
        assert!(found(ok(), CTX).is_empty());
        assert!(!ok().check(&CTX).is_error());
    }

    #[test]
    fn every_valid_color_type_and_depth_pair_passes() {
        let pairs: [(u8, &[u8]); 5] = [
            (0, &[1, 2, 4, 8, 16]),
            (2, &[8, 16]),
            (3, &[1, 2, 4, 8]),
            (4, &[8, 16]),
            (6, &[8, 16]),
        ];
        for (color_type, depths) in pairs {
            for bit_depth in depths {
                let h = Ihdr {
                    color_type,
                    bit_depth: *bit_depth,
                    ..ok()
                };
                assert!(found(h, CTX).is_empty(), "{color_type}/{bit_depth}");
            }
        }
    }

    #[test]
    fn each_problem_is_reported_alone() {
        let cases = [
            (Ihdr { width: 0, ..ok() }, Problem::WidthZero),
            (
                Ihdr {
                    width: 0x8000_0000,
                    ..ok()
                },
                Problem::InvalidWidth,
            ),
            (
                Ihdr {
                    width: 1_000_001,
                    ..ok()
                },
                Problem::WidthExceedsLimit,
            ),
            (Ihdr { height: 0, ..ok() }, Problem::HeightZero),
            (
                Ihdr {
                    height: 0x8000_0000,
                    ..ok()
                },
                Problem::InvalidHeight,
            ),
            (
                Ihdr {
                    height: 1_000_001,
                    ..ok()
                },
                Problem::HeightExceedsLimit,
            ),
            (
                Ihdr {
                    bit_depth: 3,
                    color_type: 0,
                    ..ok()
                },
                Problem::InvalidBitDepth,
            ),
            (
                Ihdr {
                    color_type: 1,
                    ..ok()
                },
                Problem::InvalidColorType,
            ),
            (
                Ihdr {
                    color_type: 5,
                    ..ok()
                },
                Problem::InvalidColorType,
            ),
            (
                Ihdr {
                    color_type: 7,
                    ..ok()
                },
                Problem::InvalidColorType,
            ),
            (
                Ihdr {
                    color_type: 3,
                    bit_depth: 16,
                    ..ok()
                },
                Problem::InvalidColorTypeBitDepth,
            ),
            (
                Ihdr {
                    color_type: 2,
                    bit_depth: 4,
                    ..ok()
                },
                Problem::InvalidColorTypeBitDepth,
            ),
            (
                Ihdr {
                    interlace_type: 2,
                    ..ok()
                },
                Problem::UnknownInterlace,
            ),
            (
                Ihdr {
                    compression_type: 1,
                    ..ok()
                },
                Problem::UnknownCompression,
            ),
            (
                Ihdr {
                    filter_type: 1,
                    ..ok()
                },
                Problem::UnknownFilter,
            ),
        ];
        for (h, expected) in cases {
            // The width and height cases that exceed a limit alone must
            // also fit the 31-bit rule they sit below.
            let limits = Context {
                width_max: u32::MAX,
                height_max: u32::MAX,
                ..CTX
            };
            let ctx = if matches!(expected, Problem::InvalidWidth | Problem::InvalidHeight) {
                limits
            } else {
                CTX
            };
            assert_eq!(found(h, ctx), vec![expected], "{h:?}");
            assert!(h.check(&ctx).is_error());
        }
    }

    #[test]
    fn the_limits_are_the_contexts() {
        let h = Ihdr {
            width: 500,
            height: 500,
            ..ok()
        };
        let tight = Context {
            width_max: 499,
            height_max: 499,
            ..CTX
        };
        assert_eq!(
            found(h, tight),
            vec![Problem::WidthExceedsLimit, Problem::HeightExceedsLimit]
        );
        let wide = Context {
            width_max: UINT_31_MAX,
            height_max: UINT_31_MAX,
            ..CTX
        };
        let big = Ihdr {
            width: UINT_31_MAX,
            height: UINT_31_MAX,
            ..ok()
        };
        assert!(found(big, wide).is_empty());
    }

    #[test]
    fn each_problems_bit_is_its_place_in_all() {
        for (i, p) in ALL.into_iter().enumerate() {
            assert_eq!(p.bit(), 1 << i, "{p:?}");
            let mut one = Problems::default();
            one.add(p);
            assert_eq!(one.iter().collect::<Vec<_>>(), vec![p]);
        }
    }

    #[test]
    fn problems_come_in_upstreams_order() {
        let h = Ihdr {
            width: 0,
            height: 0,
            bit_depth: 3,
            color_type: 1,
            interlace_type: 9,
            compression_type: 1,
            filter_type: 1,
        };
        assert_eq!(
            found(h, CTX),
            vec![
                Problem::WidthZero,
                Problem::HeightZero,
                Problem::InvalidBitDepth,
                Problem::InvalidColorType,
                Problem::UnknownInterlace,
                Problem::UnknownCompression,
                Problem::UnknownFilter,
            ]
        );
    }

    #[test]
    fn mng_filter_64_needs_permission_no_signature_and_rgb() {
        let h = Ihdr {
            filter_type: INTRAPIXEL_DIFFERENCING,
            ..ok()
        };
        let permitted = Context {
            mng_features_permitted: MNG_FILTER_64,
            ..CTX
        };
        assert!(found(h, permitted).is_empty());
        assert_eq!(found(h, CTX), vec![Problem::UnknownFilter]);
        let signed = Context {
            have_signature: true,
            ..permitted
        };
        assert_eq!(
            found(h, signed),
            vec![
                Problem::MngInSignedStream,
                Problem::UnknownFilter,
                Problem::InvalidFilter
            ]
        );
        let gray = Ihdr { color_type: 0, ..h };
        assert_eq!(found(gray, permitted), vec![Problem::UnknownFilter]);
    }

    #[test]
    fn the_mng_warning_alone_is_not_an_error() {
        let signed = Context {
            have_signature: true,
            mng_features_permitted: 1,
            ..CTX
        };
        let p = ok().check(&signed);
        assert_eq!(
            p.iter().collect::<Vec<_>>(),
            vec![Problem::MngInSignedStream]
        );
        assert!(!p.is_error());
    }

    #[test]
    fn channels_depth_and_rowbytes() {
        let case = |color_type, bit_depth, width| Ihdr {
            color_type,
            bit_depth,
            width,
            ..ok()
        };
        assert_eq!(case(0, 1, 9).channels(), 1);
        assert_eq!(case(2, 8, 1).channels(), 3);
        assert_eq!(case(3, 8, 1).channels(), 1);
        assert_eq!(case(4, 8, 1).channels(), 2);
        assert_eq!(case(6, 16, 1).channels(), 4);
        assert_eq!(case(6, 16, 1).pixel_depth(), 64);
        // Sub-byte pixels pack, and the row rounds up to a whole byte.
        assert_eq!(case(0, 1, 9).rowbytes(), 2);
        assert_eq!(case(0, 1, 8).rowbytes(), 1);
        assert_eq!(case(0, 4, 3).rowbytes(), 2);
        assert_eq!(case(2, 8, 10).rowbytes(), 30);
        assert_eq!(case(6, 16, 10).rowbytes(), 80);
    }
}
