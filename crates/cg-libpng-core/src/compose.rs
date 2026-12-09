//! Replacing alpha and transparency with a background colour, encoding the
//! alpha channel, RGB to gray and gamma correction: `png_do_compose`,
//! `png_do_encode_alpha`, `png_do_rgb_to_gray` and `png_do_gamma`
//! (pngrtran.c).
//!
//! The row functions work on rows the colour type of `RowInfo` describes and
//! update nothing in it. `Tables` holds the gamma tables the capi layer built
//! (`png_build_gamma_table`); a missing table makes the function take the
//! upstream branch that has no gamma.
//!
//! Verified (verus/theorems/CP1.md, and RT6.md for `do_gamma`): every
//! output byte is the one upstream
//! writes, stated pixel by pixel; bytes past the pixels are unchanged; no
//! index leaves the row or a table, and nothing overflows.

use crate::info::{Color, Color16};
use crate::transform::{RowInfo, row_bytes, ux};
#[cfg(verus_keep_ghost)]
use crate::wchunk::spec_be16;
use vstd::prelude::*;

verus! {

pub const GRAY: u8 = 0;
pub const RGB: u8 = 2;
pub const GRAY_ALPHA: u8 = 4;
pub const RGB_ALPHA: u8 = 6;

/// The gamma tables of a read struct. The 16 bit ones are flat: the
/// subtable for the low bits `n` is `[n * 256..][..256]`, indexed by the
/// high byte; `shift` is `gamma_shift`. Every table present is long
/// enough for every index a lookup makes (the type's invariant): 256
/// entries for an 8 bit one, `(256 >> shift) * 256` for a 16 bit one.
#[derive(Clone, Copy)]
pub struct Tables<'a> {
    table8: Option<&'a [u8]>,
    to_1: Option<&'a [u8]>,
    from_1: Option<&'a [u8]>,
    table16: Option<&'a [u16]>,
    to_1_16: Option<&'a [u16]>,
    from_1_16: Option<&'a [u16]>,
    shift: u32,
}

/// An 8 bit table, present, has an entry for every byte.
pub open spec fn spec_ok8(t: Option<&[u8]>) -> bool {
    t matches Some(s) ==> s@.len() >= 256
}

/// The entries a 16 bit table of `shift` needs: `256 >> shift` subtables of
/// 256.
pub open spec fn spec_len16(shift: u32) -> int {
    (256u32 >> shift) as int * 256
}

/// A 16 bit table, present, has an entry for every lookup at `shift`.
pub open spec fn spec_ok16(t: Option<&[u16]>, shift: u32) -> bool {
    t matches Some(s) ==> s@.len() >= spec_len16(shift)
}

/// `table[(lo >> shift) * 256 + hi]`: the 16 bit lookup of the sample
/// `[hi, lo]`.
pub open spec fn spec_lookup16(t: Seq<u16>, shift: u32, hi: u8, lo: u8) -> u16 {
    t[((lo as u32) >> shift) as int * 256 + hi as int]
}

impl<'a> Tables<'a> {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        &&& self.shift <= 8
        &&& spec_ok8(self.table8) && spec_ok8(self.to_1) && spec_ok8(self.from_1)
        &&& spec_ok16(self.table16, self.shift) && spec_ok16(self.to_1_16, self.shift)
            && spec_ok16(self.from_1_16, self.shift)
    }

    pub closed spec fn spec_table8(&self) -> Option<&'a [u8]> {
        self.table8
    }

    pub closed spec fn spec_to_1(&self) -> Option<&'a [u8]> {
        self.to_1
    }

    pub closed spec fn spec_from_1(&self) -> Option<&'a [u8]> {
        self.from_1
    }

    pub closed spec fn spec_table16(&self) -> Option<&'a [u16]> {
        self.table16
    }

    pub closed spec fn spec_to_1_16(&self) -> Option<&'a [u16]> {
        self.to_1_16
    }

    pub closed spec fn spec_from_1_16(&self) -> Option<&'a [u16]> {
        self.from_1_16
    }

    pub closed spec fn spec_shift(&self) -> u32 {
        self.shift
    }

    /// No tables: every row function takes its branch without gamma.
    pub fn none() -> (r: Tables<'a>)
        ensures
            r.spec_table8() is None && r.spec_to_1() is None && r.spec_from_1() is None
                && r.spec_table16() is None && r.spec_to_1_16() is None
                && r.spec_from_1_16() is None,
    {
        Tables {
            table8: None,
            to_1: None,
            from_1: None,
            table16: None,
            to_1_16: None,
            from_1_16: None,
            shift: 0,
        }
    }

    /// The tables, each kept only when it is long enough (`spec_ok8`,
    /// `spec_ok16`); a short one is dropped, as a missing one, and `shift`
    /// is taken at most 8.
    pub fn new(
        table8: Option<&'a [u8]>,
        to_1: Option<&'a [u8]>,
        from_1: Option<&'a [u8]>,
        table16: Option<&'a [u16]>,
        to_1_16: Option<&'a [u16]>,
        from_1_16: Option<&'a [u16]>,
        shift: u32,
    ) -> (r: Tables<'a>)
        ensures
            r.spec_shift() == if shift < 8 { shift } else { 8 },
            spec_ok8(table8) ==> r.spec_table8() == table8,
            spec_ok8(to_1) ==> r.spec_to_1() == to_1,
            spec_ok8(from_1) ==> r.spec_from_1() == from_1,
            spec_ok16(table16, r.spec_shift()) ==> r.spec_table16() == table16,
            spec_ok16(to_1_16, r.spec_shift()) ==> r.spec_to_1_16() == to_1_16,
            spec_ok16(from_1_16, r.spec_shift()) ==> r.spec_from_1_16() == from_1_16,
    {
        let shift = if shift < 8 {
            shift
        } else {
            8
        };
        let need = len16(shift);
        Tables {
            table8: keep8(table8),
            to_1: keep8(to_1),
            from_1: keep8(from_1),
            table16: keep16(table16, need),
            to_1_16: keep16(to_1_16, need),
            from_1_16: keep16(from_1_16, need),
            shift,
        }
    }
}

/// `spec_len16(shift)` for a `shift` of at most 8.
fn len16(shift: u32) -> (r: usize)
    requires
        shift <= 8,
    ensures
        r == spec_len16(shift),
        256 <= r <= 65536,
{
    let n = 256u32 >> shift;
    assert(1 <= n <= 256) by (bit_vector)
        requires
            n == 256u32 >> shift,
            shift <= 8,
    ;
    (n as usize) * 256
}

fn keep8(t: Option<&[u8]>) -> (r: Option<&[u8]>)
    ensures
        spec_ok8(r),
        spec_ok8(t) ==> r == t,
{
    match t {
        Some(s) if s.len() >= 256 => Some(s),
        _ => None,
    }
}

fn keep16(t: Option<&[u16]>, need: usize) -> (r: Option<&[u16]>)
    ensures
        r matches Some(s) ==> s@.len() >= need,
        (t matches Some(s) ==> s@.len() >= need) ==> r == t,
{
    match t {
        Some(s) if s.len() >= need => Some(s),
        _ => None,
    }
}

/// An 8 bit table's entry for `v`.
fn lookup8(t: &[u8], v: u8) -> (r: u8)
    requires
        t@.len() >= 256,
    ensures
        r == t@[v as int],
{
    t[v as usize]
}

/// A 16 bit table's entry for the sample `[hi, lo]` (`spec_lookup16`).
fn lookup16(t: &[u16], shift: u32, hi: u8, lo: u8) -> (r: u16)
    requires
        shift <= 8,
        t@.len() >= spec_len16(shift),
    ensures
        r == spec_lookup16(t@, shift, hi, lo),
{
    let sub = (lo as u32) >> shift;
    assert(sub < 256u32 >> shift && sub <= 255) by (bit_vector)
        requires
            sub == (lo as u32) >> shift,
            lo <= 255,
            shift <= 8,
    ;
    assert((sub as int) * 256 + (hi as int) < ((256u32 >> shift) as int) * 256) by (nonlinear_arith)
        requires
            sub < 256u32 >> shift,
            hi <= 255,
    ;
    t[(sub as usize) * 256 + hi as usize]
}

/// `png_composite`, the division-free form pnglibconf.h selects
/// (`PNG_READ_COMPOSITE_NODIV_SUPPORTED`): `fg` over `bg` by `alpha`, with
/// the 16 bit `temp` of the macro.
pub open spec fn spec_composite8(fg: u8, alpha: u8, bg: u16) -> u8 {
    let temp = (fg as int * alpha as int + bg as int * (255 - alpha as int) + 128) % 65536;
    (((temp + temp / 256) / 256) % 256) as u8
}

/// `png_composite_16`, in the macro's 32 bit arithmetic.
pub open spec fn spec_composite16(fg: u16, alpha: u16, bg: u16) -> u16 {
    let temp = fg as int * alpha as int + bg as int * (65535 - alpha as int) + 32768;
    (((temp + temp / 65536) / 65536) % 65536) as u16
}

/// `png_composite` (`spec_composite8`). The fence calls it for the palette
/// entries too (verus/theorems/FV1.md).
#[allow(clippy::cast_possible_truncation)]  // masked to 8 bits
pub fn composite8(fg: u8, alpha: u8, bg: u16) -> (r: u8)
    ensures
        r == spec_composite8(fg, alpha, bg),
{
    let (f, a, b) = (fg as u32, alpha as u32, bg as u32);
    assert(f * a + b * (255 - a) + 128 <= 0xffff_ffff) by (nonlinear_arith)
        requires
            f <= 255,
            a <= 255,
            b <= 65535,
    ;
    let x = f * a + b * (255 - a) + 128;
    let temp = x & 0xffff;
    let hi = temp >> 8;
    assert(temp == x % 65536 && temp <= 0xffff) by (bit_vector)
        requires
            temp == x & 0xffffu32,
    ;
    assert(hi == temp / 256) by (bit_vector)
        requires
            hi == temp >> 8u32,
    ;
    let s = temp + hi;
    let out = (s >> 8) & 0xff;
    proof {
        assert(out == (s / 256) % 256) by (bit_vector)
            requires
                out == (s >> 8u32) & 0xffu32,
        ;
    }
    out as u8
}

/// `png_composite_16` (`spec_composite16`).
#[allow(clippy::cast_possible_truncation)]  // masked to 16 bits
fn composite16(fg: u16, alpha: u16, bg: u16) -> (r: u16)
    ensures
        r == spec_composite16(fg, alpha, bg),
{
    let (f, a, b) = (fg as u32, alpha as u32, bg as u32);
    assert(f * a + b * (65535 - a) + 32768 <= 4294868993) by (nonlinear_arith)
        requires
            f <= 65535,
            a <= 65535,
            b <= 65535,
    ;
    let temp = f * a + b * (65535 - a) + 32768;
    let hi = temp >> 16;
    assert(hi == temp / 65536) by (bit_vector)
        requires
            hi == temp >> 16u32,
    ;
    let s = temp + hi;
    let out = (s >> 16) & 0xffff;
    proof {
        assert(out == (s / 65536) % 65536) by (bit_vector)
            requires
                out == (s >> 16u32) & 0xffffu32,
        ;
    }
    out as u16
}

/// A 16 bit background sample's entry in an 8 bit table, or 0 past its end.
pub open spec fn spec_at16(t: Seq<u8>, v: u16) -> u8 {
    if (v as int) < t.len() {
        t[v as int]
    } else {
        0
    }
}

/// `spec_at16`.
fn at16(t: &[u8], v: u16) -> (r: u8)
    ensures
        r == spec_at16(t@, v),
{
    if (v as usize) < t.len() {
        t[v as usize]
    } else {
        0
    }
}

/// A palette image's background through one gamma table, sample by sample:
/// for `PNG_BACKGROUND_GAMMA_FILE`, `gamma_table` gives the background at
/// the screen gamma and `gamma_to_1` the one at 1.0.
pub open spec fn spec_palette_back_table(bg: Color16, t: Seq<u8>) -> Color {
    Color { red: spec_at16(t, bg.red), green: spec_at16(t, bg.green), blue: spec_at16(t, bg.blue) }
}

/// `png_init_read_transformations`, the palette's backgrounds for
/// `PNG_BACKGROUND_GAMMA_FILE` (pngrtran.c): `spec_palette_back_table`.
pub fn palette_back_table(bg: Color16, t: &[u8]) -> (r: Color)
    ensures
        r == spec_palette_back_table(bg, t@),
{
    Color { red: at16(t, bg.red), green: at16(t, bg.green), blue: at16(t, bg.blue) }
}

/// A palette image's background for the screen and unique gamma types:
/// `by`, the background's samples the fence corrected by a gamma, when that
/// gamma is significant; else each sample's low byte, uncorrected.
pub open spec fn spec_palette_back(bg: Color16, by: Option<Color>) -> Color {
    match by {
        Some(c) => c,
        None => Color {
            red: (bg.red % 256) as u8,
            green: (bg.green % 256) as u8,
            blue: (bg.blue % 256) as u8,
        },
    }
}

/// `png_init_read_transformations`, the palette's backgrounds for the
/// other gamma types: `spec_palette_back`.
#[allow(clippy::cast_possible_truncation)]  // the low bytes, as upstream's casts
pub fn palette_back(bg: Color16, by: Option<Color>) -> (r: Color)
    ensures
        r == spec_palette_back(bg, by),
{
    match by {
        Some(c) => c,
        None => Color {
            red: (bg.red % 256) as u8,
            green: (bg.green % 256) as u8,
            blue: (bg.blue % 256) as u8,
        },
    }
}

/// A table's entry for `v`, or 0 past its end (an empty table when the
/// fence built none).
pub open spec fn spec_at(t: Seq<u8>, v: u8) -> u8 {
    if (v as int) < t.len() {
        t[v as int]
    } else {
        0
    }
}

/// `spec_at`.
fn at(t: &[u8], v: u8) -> (r: u8)
    ensures
        r == spec_at(t@, v),
{
    if (v as usize) < t.len() {
        t[v as usize]
    } else {
        0
    }
}

/// A palette entry through the gamma table, sample by sample.
pub open spec fn spec_palette_gamma(e: Color, table: Seq<u8>) -> Color {
    Color {
        red: spec_at(table, e.red),
        green: spec_at(table, e.green),
        blue: spec_at(table, e.blue),
    }
}

/// `png_init_read_transformations`, gamma without compose (pngrtran.c): a
/// palette entry through the gamma table (`spec_palette_gamma`).
pub fn palette_gamma(e: Color, table: &[u8]) -> (r: Color)
    ensures
        r == spec_palette_gamma(e, table@),
{
    Color { red: at(table, e.red), green: at(table, e.green), blue: at(table, e.blue) }
}

/// One sample `c` of a palette entry with a partial alpha `a`, in the compose
/// with gamma: to linear light through `to_1`, then either premultiplied
/// (`optimize`, `PNG_FLAG_OPTIMIZE_ALPHA`: `(v * a + 128) / 255`) or
/// composited over the linear background `bg1` (`png_composite`), and back
/// through `from_1`.
pub open spec fn spec_palette_partial(
    to_1: Seq<u8>,
    from_1: Seq<u8>,
    optimize: bool,
    c: u8,
    a: u8,
    bg1: u8,
) -> u8 {
    let v = spec_at(to_1, c);
    if optimize {
        spec_at(from_1, ((v as int * a as int + 128) / 255) as u8)
    } else {
        spec_at(from_1, spec_composite8(v, a, bg1 as u16))
    }
}

/// `png_init_read_transformations`, compose with gamma, for one palette
/// entry `e` whose tRNS alpha is `alpha` (None past the tRNS entries): a
/// transparent entry takes `back`, a partial one is composited sample by
/// sample (`spec_palette_partial`) over `back_1`, and every other one goes
/// through the gamma table.
pub open spec fn spec_palette_compose_gamma(
    e: Color,
    alpha: Option<u8>,
    back: Color,
    back_1: Color,
    table: Seq<u8>,
    to_1: Seq<u8>,
    from_1: Seq<u8>,
    optimize: bool,
) -> Color {
    match alpha {
        Some(a) => if a == 0 {
            back
        } else if a != 255 {
            Color {
                red: spec_palette_partial(to_1, from_1, optimize, e.red, a, back_1.red),
                green: spec_palette_partial(to_1, from_1, optimize, e.green, a, back_1.green),
                blue: spec_palette_partial(to_1, from_1, optimize, e.blue, a, back_1.blue),
            }
        } else {
            spec_palette_gamma(e, table)
        },
        None => spec_palette_gamma(e, table),
    }
}

/// `spec_palette_partial`.
#[allow(clippy::cast_possible_truncation)]  // the premultiplied sample is at most 255
fn palette_partial(to_1: &[u8], from_1: &[u8], optimize: bool, c: u8, a: u8, bg1: u8) -> (r: u8)
    ensures
        r == spec_palette_partial(to_1@, from_1@, optimize, c, a, bg1),
{
    let v = at(to_1, c);
    if optimize {
        let (vv, aa) = (v as u32, a as u32);
        assert(vv * aa + 128 <= 255 * 255 + 128 && (vv * aa + 128) / 255 <= 255) by (nonlinear_arith)
            requires
                vv <= 255,
                aa <= 255,
        ;
        at(from_1, ((vv * aa + 128) / 255) as u8)
    } else {
        at(from_1, composite8(v, a, bg1 as u16))
    }
}

/// `spec_palette_compose_gamma`.
#[allow(clippy::too_many_arguments)]  // the entry, its alpha, two backgrounds, three tables, a flag
pub fn palette_compose_gamma(
    e: Color,
    alpha: Option<u8>,
    back: Color,
    back_1: Color,
    table: &[u8],
    to_1: &[u8],
    from_1: &[u8],
    optimize: bool,
) -> (r: Color)
    ensures
        r == spec_palette_compose_gamma(
            e,
            alpha,
            back,
            back_1,
            table@,
            to_1@,
            from_1@,
            optimize,
        ),
{
    match alpha {
        Some(0) => back,
        Some(a) if a != 255 => Color {
            red: palette_partial(to_1, from_1, optimize, e.red, a, back_1.red),
            green: palette_partial(to_1, from_1, optimize, e.green, a, back_1.green),
            blue: palette_partial(to_1, from_1, optimize, e.blue, a, back_1.blue),
        },
        _ => palette_gamma(e, table),
    }
}

/// `png_init_read_transformations`, compose without gamma, for one palette
/// entry with tRNS alpha `a`: transparent takes `back`, partial is
/// composited sample by sample over it (`png_composite`), opaque is left.
pub open spec fn spec_palette_compose(e: Color, a: u8, back: Color) -> Color {
    if a == 0 {
        back
    } else if a != 255 {
        Color {
            red: spec_composite8(e.red, a, back.red as u16),
            green: spec_composite8(e.green, a, back.green as u16),
            blue: spec_composite8(e.blue, a, back.blue as u16),
        }
    } else {
        e
    }
}

/// `spec_palette_compose`.
pub fn palette_compose(e: Color, a: u8, back: Color) -> (r: Color)
    ensures
        r == spec_palette_compose(e, a, back),
{
    if a == 0 {
        back
    } else if a != 255 {
        Color {
            red: composite8(e.red, a, back.red as u16),
            green: composite8(e.green, a, back.green as u16),
            blue: composite8(e.blue, a, back.blue as u16),
        }
    } else {
        e
    }
}

/// One sample of a palette entry with `bits` significant bits: shifted
/// right by `8 - bits` when that is 1 to 7, else left.
pub open spec fn spec_sig_shift(c: u8, bits: u8) -> u8 {
    if 1 <= bits && bits <= 7 {
        c >> ((8 - bits) as u8)
    } else {
        c
    }
}

/// `png_init_read_transformations`' shift of an unexpanded palette by the
/// sBIT chunk's bits (`png_ptr->sig_bit`): each sample by its channel's
/// `spec_sig_shift`.
pub open spec fn spec_palette_shift(e: Color, red: u8, green: u8, blue: u8) -> Color {
    Color {
        red: spec_sig_shift(e.red, red),
        green: spec_sig_shift(e.green, green),
        blue: spec_sig_shift(e.blue, blue),
    }
}

/// `spec_sig_shift`.
fn sig_shift(c: u8, bits: u8) -> (r: u8)
    ensures
        r == spec_sig_shift(c, bits),
{
    if bits != 0 && bits < 8 {
        c >> (8 - bits)
    } else {
        c
    }
}

/// `spec_palette_shift`.
pub fn palette_shift(e: Color, red: u8, green: u8, blue: u8) -> (r: Color)
    ensures
        r == spec_palette_shift(e, red, green, blue),
{
    Color {
        red: sig_shift(e.red, red),
        green: sig_shift(e.green, green),
        blue: sig_shift(e.blue, blue),
    }
}

/// The tRNS alpha the compose with gamma pairs with palette entry `i`: the
/// `i`th of `alpha` while `i` is below `num_trans` and inside `alpha`, else
/// none.
pub open spec fn spec_entry_alpha(alpha: Seq<u8>, num_trans: usize, i: int) -> Option<u8> {
    if i < num_trans && i < alpha.len() {
        Some(alpha[i])
    } else {
        None
    }
}

/// `png_init_read_transformations`' palette loop of the compose with gamma
/// (PL1): each of the first `n` entries (at most the slice) becomes
/// `spec_palette_compose_gamma` of itself with its tRNS alpha
/// (`spec_entry_alpha`); the rest are kept.
///
/// Verified (verus/theorems/PL1.md).
#[allow(clippy::too_many_arguments)]  // the palette, its count, the alphas, two backgrounds, three tables, a flag
pub fn palette_compose_gamma_entries(
    palette: &mut [Color],
    n: usize,
    alpha: &[u8],
    num_trans: usize,
    back: Color,
    back_1: Color,
    table: &[u8],
    to_1: &[u8],
    from_1: &[u8],
    optimize: bool,
)
    ensures
        final(palette)@.len() == old(palette)@.len(),
        forall|i: int|
            0 <= i < final(palette)@.len() ==> #[trigger] final(palette)@[i] == if i < n {
                spec_palette_compose_gamma(
                    old(palette)@[i],
                    spec_entry_alpha(alpha@, num_trans, i),
                    back,
                    back_1,
                    table@,
                    to_1@,
                    from_1@,
                    optimize,
                )
            } else {
                old(palette)@[i]
            },
{
    let m = if n < palette.len() {
        n
    } else {
        palette.len()
    };
    let mut i = 0;
    while i < m
        invariant
            m <= palette@.len(),
            m == n || m == palette@.len(),
            i <= m,
            palette@.len() == old(palette)@.len(),
            forall|j: int|
                0 <= j < palette@.len() ==> #[trigger] palette@[j] == if j < i {
                    spec_palette_compose_gamma(
                        old(palette)@[j],
                        spec_entry_alpha(alpha@, num_trans, j),
                        back,
                        back_1,
                        table@,
                        to_1@,
                        from_1@,
                        optimize,
                    )
                } else {
                    old(palette)@[j]
                },
        decreases m - i,
    {
        let a = if i < num_trans && i < alpha.len() {
            Some(alpha[i])
        } else {
            None
        };
        let e = palette[i];
        palette[i] = palette_compose_gamma(e, a, back, back_1, table, to_1, from_1, optimize);
        i += 1;
    }
}

/// `png_init_read_transformations`' palette loop of gamma without compose
/// (PL1): each of the first `n` entries (at most the slice) becomes
/// `spec_palette_gamma` of itself; the rest are kept.
///
/// Verified (verus/theorems/PL1.md).
pub fn palette_gamma_entries(palette: &mut [Color], n: usize, table: &[u8])
    ensures
        final(palette)@.len() == old(palette)@.len(),
        forall|i: int|
            0 <= i < final(palette)@.len() ==> #[trigger] final(palette)@[i] == if i < n {
                spec_palette_gamma(old(palette)@[i], table@)
            } else {
                old(palette)@[i]
            },
{
    let m = if n < palette.len() {
        n
    } else {
        palette.len()
    };
    let mut i = 0;
    while i < m
        invariant
            m <= palette@.len(),
            m == n || m == palette@.len(),
            i <= m,
            palette@.len() == old(palette)@.len(),
            forall|j: int|
                0 <= j < palette@.len() ==> #[trigger] palette@[j] == if j < i {
                    spec_palette_gamma(old(palette)@[j], table@)
                } else {
                    old(palette)@[j]
                },
        decreases m - i,
    {
        let e = palette[i];
        palette[i] = palette_gamma(e, table);
        i += 1;
    }
}

/// `png_init_read_transformations`' palette loop of compose without gamma
/// (PL1): each of the first `n` entries that has a tRNS alpha (at most the
/// slice and `alpha`) becomes `spec_palette_compose` of itself with that
/// alpha; the rest are kept.
///
/// Verified (verus/theorems/PL1.md).
pub fn palette_compose_entries(palette: &mut [Color], alpha: &[u8], n: usize, back: Color)
    ensures
        final(palette)@.len() == old(palette)@.len(),
        forall|i: int|
            0 <= i < final(palette)@.len() ==> #[trigger] final(palette)@[i] == if i < n && i
                < alpha@.len() {
                spec_palette_compose(old(palette)@[i], alpha@[i], back)
            } else {
                old(palette)@[i]
            },
{
    let m0 = if n < palette.len() {
        n
    } else {
        palette.len()
    };
    let m = if m0 < alpha.len() {
        m0
    } else {
        alpha.len()
    };
    let mut i = 0;
    while i < m
        invariant
            m <= palette@.len(),
            m <= alpha@.len(),
            m == n || m == palette@.len() || m == alpha@.len(),
            m <= n,
            i <= m,
            palette@.len() == old(palette)@.len(),
            forall|j: int|
                0 <= j < palette@.len() ==> #[trigger] palette@[j] == if j < i {
                    spec_palette_compose(old(palette)@[j], alpha@[j], back)
                } else {
                    old(palette)@[j]
                },
        decreases m - i,
    {
        let e = palette[i];
        palette[i] = palette_compose(e, alpha[i], back);
        i += 1;
    }
}

/// `png_init_read_transformations`' shift of an unexpanded palette (PL1):
/// each of the first `n` entries (at most the slice) becomes
/// `spec_palette_shift` of itself by the sBIT bits; the rest are kept.
///
/// Verified (verus/theorems/PL1.md).
pub fn palette_shift_entries(palette: &mut [Color], n: usize, red: u8, green: u8, blue: u8)
    ensures
        final(palette)@.len() == old(palette)@.len(),
        forall|i: int|
            0 <= i < final(palette)@.len() ==> #[trigger] final(palette)@[i] == if i < n {
                spec_palette_shift(old(palette)@[i], red, green, blue)
            } else {
                old(palette)@[i]
            },
{
    let m = if n < palette.len() {
        n
    } else {
        palette.len()
    };
    let mut i = 0;
    while i < m
        invariant
            m <= palette@.len(),
            m == n || m == palette@.len(),
            i <= m,
            palette@.len() == old(palette)@.len(),
            forall|j: int|
                0 <= j < palette@.len() ==> #[trigger] palette@[j] == if j < i {
                    spec_palette_shift(old(palette)@[j], red, green, blue)
                } else {
                    old(palette)@[j]
                },
        decreases m - i,
    {
        let e = palette[i];
        palette[i] = palette_shift(e, red, green, blue);
        i += 1;
    }
}

/// What `png_do_compose` reads from the png_struct.
#[derive(Clone, Copy)]
pub struct Compose<'a> {
    /// `trans_color`: the tRNS colour of a gray or RGB image.
    pub trans: Color16,
    /// `background`, already in the screen gamma, and `background_1` at 1.0.
    pub background: Color16,
    pub background_1: Color16,
    /// `PNG_FLAG_OPTIMIZE_ALPHA`.
    pub optimize: bool,
    pub tables: Tables<'a>,
}

/// The pixel layouts `png_do_compose` handles a whole byte at a time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    Gray8,
    Gray16,
    Rgb8,
    Rgb16,
    Ga8,
    Ga16,
    Rgba8,
    Rgba16,
    /// `png_do_encode_alpha`'s layouts: only the alpha sample changes.
    EncGa8,
    EncGa16,
    EncRgba8,
    EncRgba16,
}

/// The bytes of a pixel of `m`.
pub open spec fn spec_px(m: Mode) -> int {
    match m {
        Mode::Gray8 => 1,
        Mode::Gray16 => 2,
        Mode::Rgb8 => 3,
        Mode::Rgb16 => 6,
        Mode::Ga8 => 2,
        Mode::Ga16 => 4,
        Mode::Rgba8 => 4,
        Mode::Rgba16 => 8,
        Mode::EncGa8 => 2,
        Mode::EncGa16 => 4,
        Mode::EncRgba8 => 4,
        Mode::EncRgba16 => 8,
    }
}

/// The big-endian 16 bit sample `[hi, lo]`.
pub open spec fn spec_word(hi: u8, lo: u8) -> u16 {
    (hi as int * 256 + lo as int) as u16
}

/// The low byte of a 16 bit value, as `(png_byte)` takes it.
pub open spec fn spec_low(v: u16) -> u8 {
    (v % 256) as u8
}

/// An 8 bit sample through an optional table.
pub open spec fn spec_g8(t: Option<&[u8]>, v: u8) -> u8 {
    match t {
        Some(s) => s@[v as int],
        None => v,
    }
}

/// A 16 bit sample `[hi, lo]` through an optional table, as its 2 bytes.
pub open spec fn spec_g16(t: Option<&[u16]>, shift: u32, hi: u8, lo: u8) -> Seq<u8> {
    match t {
        Some(s) => spec_be16(spec_lookup16(s@, shift, hi, lo)),
        None => seq![hi, lo],
    }
}

/// Whether the 8 bit gamma path applies: the to-linear, from-linear and
/// gamma tables are all there.
pub open spec fn spec_gamma8(t: Tables) -> bool {
    t.spec_to_1() is Some && t.spec_from_1() is Some && t.spec_table8() is Some
}

/// Whether the 16 bit gamma path applies.
pub open spec fn spec_gamma16(t: Tables) -> bool {
    t.spec_table16() is Some && t.spec_from_1_16() is Some && t.spec_to_1_16() is Some
}

/// One 8 bit colour sample `v` of a pixel with alpha `a`, against the
/// background `bg` (and `bg1` at 1.0): with the gamma tables, opaque goes
/// through the gamma table, transparent takes the background, and the rest
/// is composited in linear light and, unless `optimize`, taken back through
/// the from-linear table; without them, transparent takes the background,
/// partial alpha is composited, and opaque is left.
pub open spec fn spec_alpha8(t: Tables, optimize: bool, v: u8, a: u8, bg: u16, bg1: u16) -> u8 {
    if spec_gamma8(t) {
        if a == 255 {
            spec_g8(t.spec_table8(), v)
        } else if a == 0 {
            spec_low(bg)
        } else {
            let w = spec_composite8(spec_g8(t.spec_to_1(), v), a, bg1);
            if optimize {
                w
            } else {
                spec_g8(t.spec_from_1(), w)
            }
        }
    } else if a == 0 {
        spec_low(bg)
    } else if a < 255 {
        spec_composite8(v, a, bg)
    } else {
        v
    }
}

/// One 16 bit colour sample `[hi, lo]` of a pixel with alpha `a`, as its 2
/// bytes, by the same rules.
pub open spec fn spec_alpha16(
    t: Tables,
    optimize: bool,
    hi: u8,
    lo: u8,
    a: u16,
    bg: u16,
    bg1: u16,
) -> Seq<u8> {
    let sh = t.spec_shift();
    if spec_gamma16(t) {
        if a == 0xffff {
            spec_g16(t.spec_table16(), sh, hi, lo)
        } else if a == 0 {
            spec_be16(bg)
        } else {
            let g = spec_lookup16(t.spec_to_1_16()->Some_0@, sh, hi, lo);
            let v = spec_composite16(g, a, bg1);
            if optimize {
                spec_be16(v)
            } else {
                spec_g16(t.spec_from_1_16(), sh, (v / 256) as u8, (v % 256) as u8)
            }
        }
    } else if a == 0 {
        spec_be16(bg)
    } else if a < 0xffff {
        spec_be16(spec_composite16(spec_word(hi, lo), a, bg))
    } else {
        seq![hi, lo]
    }
}

/// `png_do_compose`'s result for one pixel `p` of `m`: a pixel equal to the
/// tRNS colour takes the background; any other goes through the gamma
/// table when there is one.
pub open spec fn spec_pixel(m: Mode, c: Compose, p: Seq<u8>) -> Seq<u8> {
    let t = c.tables;
    let sh = t.spec_shift();
    match m {
        Mode::Gray8 => if p[0] as u16 == c.trans.gray {
            seq![spec_low(c.background.gray)]
        } else {
            seq![spec_g8(t.spec_table8(), p[0])]
        },
        Mode::Gray16 => if spec_word(p[0], p[1]) == c.trans.gray {
            spec_be16(c.background.gray)
        } else {
            spec_g16(t.spec_table16(), sh, p[0], p[1])
        },
        Mode::Rgb8 => if p[0] as u16 == c.trans.red && p[1] as u16 == c.trans.green && p[2] as u16
            == c.trans.blue {
            seq![
                spec_low(c.background.red),
                spec_low(c.background.green),
                spec_low(c.background.blue),
            ]
        } else {
            seq![
                spec_g8(t.spec_table8(), p[0]),
                spec_g8(t.spec_table8(), p[1]),
                spec_g8(t.spec_table8(), p[2]),
            ]
        },
        Mode::Rgb16 => if spec_word(p[0], p[1]) == c.trans.red && spec_word(p[2], p[3])
            == c.trans.green && spec_word(p[4], p[5]) == c.trans.blue {
            spec_be16(c.background.red) + spec_be16(c.background.green) + spec_be16(
                c.background.blue,
            )
        } else {
            spec_g16(t.spec_table16(), sh, p[0], p[1]) + spec_g16(t.spec_table16(), sh, p[2], p[3])
                + spec_g16(t.spec_table16(), sh, p[4], p[5])
        },
        Mode::Ga8 => seq![
            spec_alpha8(t, c.optimize, p[0], p[1], c.background.gray, c.background_1.gray),
            p[1],
        ],
        Mode::Ga16 => spec_alpha16(
            t,
            c.optimize,
            p[0],
            p[1],
            spec_word(p[2], p[3]),
            c.background.gray,
            c.background_1.gray,
        ) + seq![p[2], p[3]],
        Mode::Rgba8 => seq![
            spec_alpha8(t, c.optimize, p[0], p[3], c.background.red, c.background_1.red),
            spec_alpha8(t, c.optimize, p[1], p[3], c.background.green, c.background_1.green),
            spec_alpha8(t, c.optimize, p[2], p[3], c.background.blue, c.background_1.blue),
            p[3],
        ],
        Mode::Rgba16 => {
            let a = spec_word(p[6], p[7]);
            spec_alpha16(t, c.optimize, p[0], p[1], a, c.background.red, c.background_1.red)
                + spec_alpha16(
                t,
                c.optimize,
                p[2],
                p[3],
                a,
                c.background.green,
                c.background_1.green,
            ) + spec_alpha16(t, c.optimize, p[4], p[5], a, c.background.blue, c.background_1.blue)
                + seq![p[6], p[7]]
        },
        Mode::EncGa8 => seq![p[0], spec_g8(t.spec_from_1(), p[1])],
        Mode::EncRgba8 => seq![p[0], p[1], p[2], spec_g8(t.spec_from_1(), p[3])],
        Mode::EncGa16 => seq![p[0], p[1]] + spec_g16(t.spec_from_1_16(), sh, p[2], p[3]),
        Mode::EncRgba16 => seq![p[0], p[1], p[2], p[3], p[4], p[5]] + spec_g16(
            t.spec_from_1_16(),
            sh,
            p[6],
            p[7],
        ),
    }
}

/// `spec_alpha8`.
fn alpha8(t: &Tables, optimize: bool, v: u8, a: u8, bg: u16, bg1: u16) -> (r: u8)
    ensures
        r == spec_alpha8(*t, optimize, v, a, bg, bg1),
{
    proof {
        use_type_invariant(t);
    }
    match (t.to_1, t.from_1, t.table8) {
        (Some(to_1), Some(from_1), Some(table)) => {
            if a == 255 {
                lookup8(table, v)
            } else if a == 0 {
                low(bg)
            } else {
                let w = composite8(lookup8(to_1, v), a, bg1);
                if optimize {
                    w
                } else {
                    lookup8(from_1, w)
                }
            }
        },
        _ => {
            if a == 0 {
                low(bg)
            } else if a < 255 {
                composite8(v, a, bg)
            } else {
                v
            }
        },
    }
}

/// `spec_alpha16` of the sample at `at`, written there.
#[allow(clippy::cast_possible_truncation)]  // the bytes of a 16 bit value
fn alpha16_at(
    t: &Tables,
    optimize: bool,
    row: &mut [u8],
    at: usize,
    a: u16,
    bg: u16,
    bg1: u16,
)
    requires
        at + 2 <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + 2) == spec_alpha16(
            *t,
            optimize,
            old(row)@[at as int],
            old(row)@[at + 1],
            a,
            bg,
            bg1,
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + 2) ==> final(row)@[j] == old(row)@[j],
{
    proof {
        use_type_invariant(t);
    }
    let (hi, lo) = (row[at], row[at + 1]);
    match (t.table16, t.from_1_16, t.to_1_16) {
        (Some(table), Some(from_1), Some(to_1)) => {
            if a == 0xffff {
                put16(row, at, lookup16(table, t.shift, hi, lo));
            } else if a == 0 {
                put16(row, at, bg);
            } else {
                let g = lookup16(to_1, t.shift, hi, lo);
                let v = composite16(g, a, bg1);
                if optimize {
                    put16(row, at, v);
                } else {
                    put16(row, at, lookup16(from_1, t.shift, (v / 256) as u8, (v % 256) as u8));
                }
            }
        },
        _ => {
            if a == 0 {
                put16(row, at, bg);
            } else if a < 0xffff {
                put16(row, at, composite16(word(hi, lo), a, bg));
            } else {
                assert(row@.subrange(at as int, at + 2) =~= seq![hi, lo]);
            }
        },
    }
}

/// `spec_word` of two row bytes.
fn word(hi: u8, lo: u8) -> (r: u16)
    ensures
        r == spec_word(hi, lo),
{
    (hi as u16) * 256 + lo as u16
}

/// The low byte of `v`.
#[allow(clippy::cast_possible_truncation)]  // masked to 8 bits
fn low(v: u16) -> (r: u8)
    ensures
        r == spec_low(v),
{
    (v % 256) as u8
}

/// Writes the big-endian bytes of `v` at `at`.
#[allow(clippy::cast_possible_truncation)]  // each at most 255
fn put16(row: &mut [u8], at: usize, v: u16)
    requires
        at + 2 <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + 2) == spec_be16(v),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + 2) ==> final(row)@[j] == old(row)@[j],
{
    row[at] = (v / 256) as u8;
    row[at + 1] = (v % 256) as u8;
    assert(row@.subrange(at as int, at + 2) =~= spec_be16(v));
}

/// A sample at `at` through an optional 8 bit table (`spec_g8`).
fn g8(t: Option<&[u8]>, v: u8) -> (r: u8)
    requires
        spec_ok8(t),
    ensures
        r == spec_g8(t, v),
{
    match t {
        Some(s) => lookup8(s, v),
        None => v,
    }
}

/// The 16 bit sample at `at` through an optional table (`spec_g16`).
fn g16_at(row: &mut [u8], at: usize, t: Option<&[u16]>, shift: u32)
    requires
        at + 2 <= old(row)@.len(),
        shift <= 8,
        spec_ok16(t, shift),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + 2) == spec_g16(
            t,
            shift,
            old(row)@[at as int],
            old(row)@[at + 1],
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + 2) ==> final(row)@[j] == old(row)@[j],
{
    if let Some(s) = t {
        let v = lookup16(s, shift, row[at], row[at + 1]);
        put16(row, at, v);
    } else {
        assert(row@.subrange(at as int, at + 2) =~= seq![row@[at as int], row@[at + 1]]);
    }
}

/// `spec_pixel` of the Gray8 pixel at `at`.
fn pixel_gray8(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Gray8) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Gray8)) == spec_pixel(
            Mode::Gray8,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Gray8)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Gray8)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Gray8;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let b = row[at];
        row[at] = if b as u16 == c.trans.gray {
            low(c.background.gray)
        } else {
            g8(t.table8, b)
        };
        assert(row@.subrange(at as int, at + 1) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Gray16 pixel at `at`.
fn pixel_gray16(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Gray16) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Gray16)) == spec_pixel(
            Mode::Gray16,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Gray16)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Gray16)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Gray16;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        if word(row[at], row[at + 1]) == c.trans.gray {
            put16(row, at, c.background.gray);
        } else {
            g16_at(row, at, t.table16, t.shift);
        }
        assert(row@.subrange(at as int, at + 2) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Rgb8 pixel at `at`.
fn pixel_rgb8(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Rgb8) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Rgb8)) == spec_pixel(
            Mode::Rgb8,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Rgb8)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Rgb8)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Rgb8;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let (r, g, b) = (row[at], row[at + 1], row[at + 2]);
        if r as u16 == c.trans.red && g as u16 == c.trans.green && b as u16 == c.trans.blue {
            row[at] = low(c.background.red);
            row[at + 1] = low(c.background.green);
            row[at + 2] = low(c.background.blue);
        } else {
            row[at] = g8(t.table8, r);
            row[at + 1] = g8(t.table8, g);
            row[at + 2] = g8(t.table8, b);
        }
        assert(row@.subrange(at as int, at + 3) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Rgb16 pixel at `at`.
fn pixel_rgb16(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Rgb16) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Rgb16)) == spec_pixel(
            Mode::Rgb16,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Rgb16)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Rgb16)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Rgb16;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let ghost old_row = row@;
        if word(row[at], row[at + 1]) == c.trans.red && word(row[at + 2], row[at + 3])
            == c.trans.green && word(row[at + 4], row[at + 5]) == c.trans.blue {
            put16(row, at, c.background.red);
            put16(row, at + 2, c.background.green);
            put16(row, at + 4, c.background.blue);
            assert(row@.subrange(at as int, at + 6) =~= row@.subrange(at as int, at + 2)
                + row@.subrange(at + 2, at + 4) + row@.subrange(at + 4, at + 6));
        } else {
            g16_at(row, at, t.table16, t.shift);
            g16_at(row, at + 2, t.table16, t.shift);
            g16_at(row, at + 4, t.table16, t.shift);
            assert(row@.subrange(at as int, at + 6) =~= row@.subrange(at as int, at + 2)
                + row@.subrange(at + 2, at + 4) + row@.subrange(at + 4, at + 6));
        }
        assert(row@.subrange(at as int, at + 6) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Ga8 pixel at `at`.
fn pixel_ga8(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Ga8) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Ga8)) == spec_pixel(
            Mode::Ga8,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Ga8)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Ga8)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Ga8;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let (v, a) = (row[at], row[at + 1]);
        row[at] = alpha8(t, c.optimize, v, a, c.background.gray, c.background_1.gray);
        assert(row@.subrange(at as int, at + 2) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Ga16 pixel at `at`.
fn pixel_ga16(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Ga16) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Ga16)) == spec_pixel(
            Mode::Ga16,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Ga16)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Ga16)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Ga16;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let a = word(row[at + 2], row[at + 3]);
        alpha16_at(t, c.optimize, row, at, a, c.background.gray, c.background_1.gray);
        assert(row@.subrange(at as int, at + 4) =~= row@.subrange(at as int, at + 2)
            + row@.subrange(at + 2, at + 4));
        assert(row@.subrange(at as int, at + 4) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Rgba8 pixel at `at`.
fn pixel_rgba8(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Rgba8) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Rgba8)) == spec_pixel(
            Mode::Rgba8,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Rgba8)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Rgba8)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Rgba8;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let (r, g, b, a) = (row[at], row[at + 1], row[at + 2], row[at + 3]);
        row[at] = alpha8(t, c.optimize, r, a, c.background.red, c.background_1.red);
        row[at + 1] = alpha8(t, c.optimize, g, a, c.background.green, c.background_1.green);
        row[at + 2] = alpha8(t, c.optimize, b, a, c.background.blue, c.background_1.blue);
        assert(row@.subrange(at as int, at + 4) =~= spec_pixel(m, *c, p));
}

/// `spec_pixel` of the Rgba16 pixel at `at`.
fn pixel_rgba16(c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(Mode::Rgba16) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(Mode::Rgba16)) == spec_pixel(
            Mode::Rgba16,
            *c,
            old(row)@.subrange(at as int, at + spec_px(Mode::Rgba16)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(Mode::Rgba16)) ==> final(row)@[j]
                == old(row)@[j],
{
    let ghost m = Mode::Rgba16;
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    // Read for its bound: the length fits a usize.
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
        let a = word(row[at + 6], row[at + 7]);
        alpha16_at(t, c.optimize, row, at, a, c.background.red, c.background_1.red);
        alpha16_at(t, c.optimize, row, at + 2, a, c.background.green, c.background_1.green);
        alpha16_at(t, c.optimize, row, at + 4, a, c.background.blue, c.background_1.blue);
        assert(row@.subrange(at as int, at + 8) =~= row@.subrange(at as int, at + 2)
            + row@.subrange(at + 2, at + 4) + row@.subrange(at + 4, at + 6) + row@.subrange(
            at + 6,
            at + 8,
        ));
        assert(row@.subrange(at as int, at + 8) =~= spec_pixel(m, *c, p));
}

/// The alpha byte of an 8 bit pixel of `px` bytes at `at` through the
/// from-linear table.
fn enc8_at(c: &Compose, row: &mut [u8], at: usize, m: Mode)
    requires
        m == Mode::EncGa8 || m == Mode::EncRgba8,
        at + spec_px(m) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(m)) == spec_pixel(
            m,
            *c,
            old(row)@.subrange(at as int, at + spec_px(m)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(m)) ==> final(row)@[j]
                == old(row)@[j],
{
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
    let last = at + px_bytes(m) - 1;
    row[last] = g8(t.from_1, row[last]);
    assert(row@.subrange(at as int, at + spec_px(m)) =~= spec_pixel(m, *c, p));
}

/// The alpha sample of a 16 bit pixel at `at` through the from-linear
/// table.
fn enc16_at(c: &Compose, row: &mut [u8], at: usize, m: Mode)
    requires
        m == Mode::EncGa16 || m == Mode::EncRgba16,
        at + spec_px(m) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(m)) == spec_pixel(
            m,
            *c,
            old(row)@.subrange(at as int, at + spec_px(m)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(m)) ==> final(row)@[j]
                == old(row)@[j],
{
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    let _len = row.len();
    let ghost p = old(row)@.subrange(at as int, at + spec_px(m));
    let a = at + px_bytes(m) - 2;
    g16_at(row, a, t.from_1_16, t.shift);
    assert(row@.subrange(at as int, at + spec_px(m)) =~= row@.subrange(at as int, a as int)
        + row@.subrange(a as int, a + 2));
    assert(row@.subrange(at as int, at + spec_px(m)) =~= spec_pixel(m, *c, p));
}

/// One pixel of `m` at `at`: `spec_pixel` of its bytes, the rest of the row
/// unchanged.
fn compose_pixel(m: Mode, c: &Compose, row: &mut [u8], at: usize)
    requires
        at + spec_px(m) <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(at as int, at + spec_px(m)) == spec_pixel(
            m,
            *c,
            old(row)@.subrange(at as int, at + spec_px(m)),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(at <= j < at + spec_px(m)) ==> final(row)@[j] == old(
                row,
            )@[j],
{
    match m {
        Mode::Gray8 => pixel_gray8(c, row, at),
        Mode::Gray16 => pixel_gray16(c, row, at),
        Mode::Rgb8 => pixel_rgb8(c, row, at),
        Mode::Rgb16 => pixel_rgb16(c, row, at),
        Mode::Ga8 => pixel_ga8(c, row, at),
        Mode::Ga16 => pixel_ga16(c, row, at),
        Mode::Rgba8 => pixel_rgba8(c, row, at),
        Mode::Rgba16 => pixel_rgba16(c, row, at),
        Mode::EncGa8 | Mode::EncRgba8 => enc8_at(c, row, at, m),
        Mode::EncGa16 | Mode::EncRgba16 => enc16_at(c, row, at, m),
    }
}

/// The first `n` pixels of `m` composed (`spec_pixel` each), every other
/// byte of the row unchanged.
pub open spec fn spec_composed(m: Mode, c: Compose, old: Seq<u8>, new: Seq<u8>, n: int) -> bool {
    &&& new.len() == old.len()
    &&& forall|i: int, k: int|
        0 <= i < n && 0 <= k < spec_px(m) ==> #[trigger] new[i * spec_px(m) + k] == spec_pixel(
            m,
            c,
            old.subrange(i * spec_px(m), i * spec_px(m) + spec_px(m)),
        )[k]
    &&& forall|j: int| n * spec_px(m) <= j < old.len() ==> #[trigger] new[j] == old[j]
}

fn px_bytes(m: Mode) -> (r: usize)
    ensures
        r == spec_px(m),
{
    match m {
        Mode::Gray8 => 1,
        Mode::Gray16 => 2,
        Mode::Rgb8 => 3,
        Mode::Rgb16 => 6,
        Mode::Ga8 => 2,
        Mode::Ga16 => 4,
        Mode::Rgba8 => 4,
        Mode::Rgba16 => 8,
        Mode::EncGa8 => 2,
        Mode::EncGa16 => 4,
        Mode::EncRgba8 => 4,
        Mode::EncRgba16 => 8,
    }
}

/// The first `min(width, len / px)` pixels of `row` composed, as upstream
/// does `width` pixels of a row of `rowbytes` (`len` is the smaller of
/// `rowbytes` and the row).
fn compose_row(m: Mode, c: &Compose, row: &mut [u8], width: usize, len: usize) -> (n: usize)
    requires
        len <= old(row)@.len(),
    ensures
        n * spec_px(m) <= len,
        n == if (width as int) < (len as int) / spec_px(m) { width as int } else { (len as int) / spec_px(m) },
        spec_composed(m, *c, old(row)@, final(row)@, n as int),
{
    let px = px_bytes(m);
    let n = if width < len / px {
        width
    } else {
        len / px
    };
    assert(n * px <= len) by (nonlinear_arith)
        requires
            n <= len / px,
            px >= 1,
    ;
    let ghost old_row = row@;
    let mut i: usize = 0;
    while i < n
        invariant
            px == spec_px(m),
            n * px <= len,
            len <= old_row.len(),
            i <= n,
            old_row == old(row)@,
            row@.len() == old_row.len(),
            forall|q: int, k: int|
                0 <= q < i && 0 <= k < px ==> #[trigger] row@[q * px + k] == spec_pixel(
                    m,
                    *c,
                    old_row.subrange(q * px, q * px + px),
                )[k],
            forall|j: int| i * px <= j < old_row.len() ==> #[trigger] row@[j] == old_row[j],
        decreases n - i,
    {
        assert(i * px + px <= n * px) by (nonlinear_arith)
            requires
                i < n,
        ;
        let at = i * px;
        let ghost before = row@;
        assert(before.subrange(at as int, at + px) =~= old_row.subrange(at as int, at + px));
        compose_pixel(m, c, row, at);
        assert forall|q: int, k: int| 0 <= q < i + 1 && 0 <= k < px implies #[trigger] row@[q * px
            + k] == spec_pixel(m, *c, old_row.subrange(q * px, q * px + px))[k] by {
            if q < i {
                assert(q * px + k < at) by (nonlinear_arith)
                    requires
                        q < i,
                        k < px,
                        at == i * px,
                ;
            } else {
                assert(q == i);
                assert(row@[at + k] == row@.subrange(at as int, at + px)[k]);
            }
        }
        assert forall|j: int| (i + 1) * px <= j < old_row.len() implies #[trigger] row@[j]
            == old_row[j] by {
            assert(at + px == (i + 1) * px) by (nonlinear_arith)
                requires
                    at == i * px,
            ;
        }
        i += 1;
    }
    n
}

/// The 8 bit pattern a 1, 2 or 4 bit gray value repeats to (`p` in every
/// position of the byte): `p * 0x55` at 2 bits, `p * 0x11` at 4.
pub open spec fn spec_replicate(p: u32, bits: u32) -> int {
    if bits == 2 {
        p * 0x55
    } else if bits == 4 {
        p * 0x11
    } else {
        p * 0xff
    }
}

/// One pixel of a packed gray byte `b`, the one at `shift` (`bits` wide):
/// a value equal to the tRNS gray becomes the background gray, shifted in
/// unmasked as upstream does; any other goes through the gamma table when
/// there is one; with neither the byte is left.
pub open spec fn spec_step(
    b: u8,
    shift: u32,
    bits: u32,
    trans: u16,
    bg: u16,
    gamma: Option<&[u8]>,
) -> u8 {
    let mask = ((1u32 << bits) - 1) as u32;
    let p = ((b as u32) >> shift) & mask;
    let keep = (b as u32) & !(mask << shift) & 0xff;
    if p == trans as u32 {
        #[verifier::truncate]
        (((keep | ((bg as u32) << shift)) & 0xff) as u8)
    } else {
        match gamma {
            Some(t) => {
                let g = ((t@[spec_replicate(p, bits) as int] as u32) >> ((8 - bits) as u32)) & mask;
                #[verifier::truncate]
                (((keep | (g << shift)) & 0xff) as u8)
            },
            None => b,
        }
    }
}

/// The packed byte `b` after its first `n` pixels, high bits first.
pub open spec fn spec_after(
    b: u8,
    bits: u32,
    n: nat,
    trans: u16,
    bg: u16,
    gamma: Option<&[u8]>,
) -> u8
    decreases n,
{
    if n == 0 {
        b
    } else {
        spec_step(
            spec_after(b, bits, (n - 1) as nat, trans, bg, gamma),
            (8 - bits - (n - 1) * bits) as u32,
            bits,
            trans,
            bg,
            gamma,
        )
    }
}

/// `spec_step`.
#[allow(clippy::cast_possible_truncation)]  // masked to 8 bits
fn low_step(b: u8, shift: u32, bits: u32, trans: u16, bg: u16, gamma: Option<&[u8]>) -> (r: u8)
    requires
        bits == 1 || bits == 2 || bits == 4,
        shift <= 8 - bits,
        spec_ok8(gamma),
        bits == 1 ==> gamma is None,
    ensures
        r == spec_step(b, shift, bits, trans, bg, gamma),
{
    let one = 1u32 << bits;
    assert(2 <= one <= 16 && (bits == 1 ==> one == 2) && (bits == 2 ==> one == 4) && (bits == 4
        ==> one == 16)) by (bit_vector)
        requires
            one == 1u32 << bits,
            bits == 1 || bits == 2 || bits == 4,
    ;
    let mask = one - 1;
    let p = ((b as u32) >> shift) & mask;
    let keep = (b as u32) & !(mask << shift) & 0xff;
    assert(p <= mask) by (bit_vector)
        requires
            p == ((b as u32) >> shift) & mask,
    ;
    if p == trans as u32 {
        let x = (keep | ((bg as u32) << shift)) & 0xff;
        assert(x <= 255) by (bit_vector)
            requires
                x == (keep | ((bg as u32) << shift)) & 0xffu32,
        ;
        x as u8
    } else {
        match gamma {
            Some(t) => {
                let rep = if bits == 2 {
                    p * 0x55
                } else if bits == 4 {
                    p * 0x11
                } else {
                    p * 0xff
                };
                assert(rep <= 255) by (nonlinear_arith)
                    requires
                        bits == 2 ==> rep == p * 0x55 && p <= 3,
                        bits == 4 ==> rep == p * 0x11 && p <= 15,
                        bits == 2 || bits == 4,
                ;
                let g = ((t[rep as usize] as u32) >> (8 - bits)) & mask;
                let x = (keep | (g << shift)) & 0xff;
                assert(x <= 255) by (bit_vector)
                    requires
                        x == (keep | (g << shift)) & 0xffu32,
                ;
                x as u8
            },
            None => b,
        }
    }
}

/// A packed gray row of `bits` per pixel: the first `min(width, len *
/// 8 / bits)` pixels composed (`spec_after` of each byte), every other byte
/// unchanged. Returns the bytes completed and the pixels done in the next.
fn gray_low(bits: u32, width: usize, row: &mut [u8], len: usize, c: &Compose) -> (r: (
    usize,
    usize,
))
    requires
        bits == 1 || bits == 2 || bits == 4,
        len <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        (r.1 as int) < 8int / (bits as int),
        r.0 <= len,
        r.0 == len ==> r.1 == 0,
        (r.0 as int) * (8int / (bits as int)) + (r.1 as int) == if (width as int) < (len as int)
            * (8int / (bits as int)) {
            width as int
        } else {
            (len as int) * (8int / (bits as int))
        },
        forall|j: int|
            0 <= j < r.0 ==> #[trigger] final(row)@[j] == spec_after(
                old(row)@[j],
                bits,
                (8int / (bits as int)) as nat,
                c.trans.gray,
                c.background.gray,
                if bits == 1 {
                    None
                } else {
                    c.tables.spec_table8()
                },
            ),
        r.0 < len ==> final(row)@[r.0 as int] == spec_after(
            old(row)@[r.0 as int],
            bits,
            r.1 as nat,
            c.trans.gray,
            c.background.gray,
            if bits == 1 {
                None
            } else {
                c.tables.spec_table8()
            },
        ),
        forall|j: int| r.0 < j < old(row)@.len() ==> #[trigger] final(row)@[j] == old(row)@[j],
        r.0 == len ==> forall|j: int| len <= j < old(row)@.len() ==> final(row)@[j] == old(
            row,
        )@[j],
{
    let t = &c.tables;
    proof {
        use_type_invariant(t);
    }
    let gamma = if bits == 1 {
        None
    } else {
        t.table8
    };
    let ppb = (8 / bits) as usize;
    let ghost old_row = row@;
    let mut at: usize = 0;
    let mut k: usize = 0;
    let mut shift: u32 = 8 - bits;
    let mut i: usize = 0;
    while i < width && at < len
        invariant
            bits == 1 || bits == 2 || bits == 4,
            ppb as int == 8int / (bits as int),
            gamma == if bits == 1 {
                None
            } else {
                c.tables.spec_table8()
            },
            spec_ok8(gamma),
            len <= old_row.len(),
            old_row == old(row)@,
            row@.len() == old_row.len(),
            at <= len,
            k < ppb,
            at == len ==> k == 0,
            shift as int == 8 - bits - (k as int) * (bits as int),
            i == at * ppb + k,
            i <= width,
            forall|j: int|
                0 <= j < at ==> #[trigger] row@[j] == spec_after(
                    old_row[j],
                    bits,
                    ppb as nat,
                    c.trans.gray,
                    c.background.gray,
                    gamma,
                ),
            at < len ==> row@[at as int] == spec_after(
                old_row[at as int],
                bits,
                k as nat,
                c.trans.gray,
                c.background.gray,
                gamma,
            ),
            forall|j: int| at < j < old_row.len() ==> #[trigger] row@[j] == old_row[j],
            k == 0 && at < old_row.len() ==> row@[at as int] == old_row[at as int],
        decreases width - i,
    {
        assert((k as int) * (bits as int) + (bits as int) <= 8) by (nonlinear_arith)
            requires
                k < ppb,
                ppb as int == 8int / (bits as int),
                bits == 1 || bits == 2 || bits == 4,
        ;
        let ghost (at0, k0) = (at, k);
        let b = row[at];
        row[at] = low_step(b, shift, bits, c.trans.gray, c.background.gray, gamma);
        if k + 1 == ppb {
            k = 0;
            shift = 8 - bits;
            at += 1;
            proof {
                if at < len {
                    assert(row@[at as int] == old_row[at as int]);
                }
            }
        } else {
            k += 1;
            assert(shift as int - bits as int == 8 - bits - (k as int) * (bits as int)) by (
            nonlinear_arith)
                requires
                    shift as int == 8 - bits - (k as int - 1) * (bits as int),
            ;
            shift -= bits;
        }
        assert((at0 + 1) * ppb == at0 * ppb + ppb) by (nonlinear_arith);
        assert(i + 1 == at * ppb + k);
        i += 1;
    }
    proof {
        if at < len {
            assert((at as int) * (ppb as int) + (k as int) < (len as int) * (ppb as int)) by (
            nonlinear_arith)
                requires
                    at < len,
                    k < ppb,
            ;
        }
    }
    (at, k)
}

/// The gamma table a packed gray row of `bits` uses: none at 1 bit.
pub open spec fn spec_low_gamma<'a>(c: Compose<'a>, bits: u32) -> Option<&'a [u8]> {
    if bits == 1 {
        None
    } else {
        c.tables.spec_table8()
    }
}

/// A packed gray row of `bits` per pixel after `do_compose`: of its first
/// `n = min(width, len * 8 / bits)` pixels, the bytes they fill wholly are
/// `spec_after` of all their pixels, the next byte of the pixels in it, and
/// every other byte is unchanged.
pub open spec fn spec_low_done(
    bits: u32,
    width: int,
    len: int,
    c: Compose,
    old: Seq<u8>,
    new: Seq<u8>,
) -> bool {
    let ppb = 8int / (bits as int);
    let n = if width < len * ppb {
        width
    } else {
        len * ppb
    };
    let at = n / ppb;
    let k = n % ppb;
    &&& new.len() == old.len()
    &&& forall|j: int|
        0 <= j < at ==> #[trigger] new[j] == spec_after(
            old[j],
            bits,
            ppb as nat,
            c.trans.gray,
            c.background.gray,
            spec_low_gamma(c, bits),
        )
    &&& at < len ==> new[at] == spec_after(
        old[at],
        bits,
        k as nat,
        c.trans.gray,
        c.background.gray,
        spec_low_gamma(c, bits),
    )
    &&& forall|j: int| at < j < old.len() ==> #[trigger] new[j] == old[j]
}

/// The whole-byte layout of a row, if `do_compose` treats it as one: gray
/// at 8 or 16 bits; RGB, gray+alpha and RGBA at 8 bits, or as 16 bits at
/// any other depth.
pub open spec fn spec_mode(info: RowInfo) -> Option<Mode> {
    if info.color_type == GRAY {
        if info.bit_depth == 8 {
            Some(Mode::Gray8)
        } else if info.bit_depth == 16 {
            Some(Mode::Gray16)
        } else {
            None
        }
    } else if info.color_type == RGB {
        Some(if info.bit_depth == 8 { Mode::Rgb8 } else { Mode::Rgb16 })
    } else if info.color_type == GRAY_ALPHA {
        Some(if info.bit_depth == 8 { Mode::Ga8 } else { Mode::Ga16 })
    } else if info.color_type == RGB_ALPHA {
        Some(if info.bit_depth == 8 { Mode::Rgba8 } else { Mode::Rgba16 })
    } else {
        None
    }
}

/// Whether the row is packed gray `do_compose` handles: 1, 2 or 4 bits.
pub open spec fn spec_packed(info: RowInfo) -> bool {
    info.color_type == GRAY && (info.bit_depth == 1 || info.bit_depth == 2 || info.bit_depth == 4)
}

/// `png_do_compose`: pixels equal to the tRNS colour, or carrying alpha, take
/// the background. With the gamma tables the colour samples are also gamma
/// corrected, as upstream does in the same pass. Alpha is left in the row
/// (the strip comes later). It works on the first `min(rowbytes, row.len())`
/// bytes.
///
/// Verified (verus/theorems/CP1.md): a whole-byte row is `spec_composed`
/// for its first `min(width, len / px)` pixels; a packed gray row is
/// `spec_low_done`; any other row is unchanged.
pub fn do_compose(info: &RowInfo, row: &mut [u8], c: &Compose)
    ensures
        ({
            let len = if info.rowbytes < old(row)@.len() {
                info.rowbytes as int
            } else {
                old(row)@.len() as int
            };
            &&& spec_mode(*info) matches Some(m) ==> spec_composed(
                m,
                *c,
                old(row)@,
                final(row)@,
                if (info.width as int) < len / spec_px(m) {
                    info.width as int
                } else {
                    len / spec_px(m)
                },
            )
            &&& spec_packed(*info) ==> spec_low_done(
                info.bit_depth as u32,
                info.width as int,
                len,
                *c,
                old(row)@,
                final(row)@,
            )
            &&& (spec_mode(*info) is None && !spec_packed(*info)) ==> final(row)@ == old(row)@
        }),
{
    let width = ux(info.width);
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let d = info.bit_depth;
    if info.color_type == GRAY && (d == 1 || d == 2 || d == 4) {
        let bits = d as u32;
        let (_at, _k) = gray_low(bits, width, row, len, c);
        proof {
            let ppb = 8int / (bits as int);
            let n = (_at as int) * ppb + (_k as int);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(
                n,
                ppb,
                _at as int,
                _k as int,
            );
        }
        return ;
    }
    let mode = if info.color_type == GRAY {
        if d == 8 {
            Mode::Gray8
        } else if d == 16 {
            Mode::Gray16
        } else {
            return ;
        }
    } else if info.color_type == RGB {
        if d == 8 {
            Mode::Rgb8
        } else {
            Mode::Rgb16
        }
    } else if info.color_type == GRAY_ALPHA {
        if d == 8 {
            Mode::Ga8
        } else {
            Mode::Ga16
        }
    } else if info.color_type == RGB_ALPHA {
        if d == 8 {
            Mode::Rgba8
        } else {
            Mode::Rgba16
        }
    } else {
        return ;
    };
    compose_row(mode, c, row, width, len);
}

/// The `Compose` `do_encode_alpha` runs its pixels with: only the tables
/// matter to the encode layouts.
pub open spec fn spec_enc_compose<'a>(t: Tables<'a>) -> Compose<'a> {
    let z = Color16 { pad: 0, index: 0, red: 0, green: 0, blue: 0, gray: 0 };
    Compose { trans: z, background: z, background_1: z, optimize: false, tables: t }
}

/// The encode layout of a row `do_encode_alpha` works on, if any: gray+alpha
/// or RGBA at 8 bits with the from-linear table, or at 16 with the 16 bit
/// one.
pub open spec fn spec_enc_mode(info: RowInfo, t: Tables) -> Option<Mode> {
    let colour = info.color_type & 2 != 0;
    if info.color_type & 4 == 0 {
        None
    } else if info.bit_depth == 8 && t.spec_from_1() is Some {
        Some(if colour { Mode::EncRgba8 } else { Mode::EncGa8 })
    } else if info.bit_depth == 16 && t.spec_from_1_16() is Some {
        Some(if colour { Mode::EncRgba16 } else { Mode::EncGa16 })
    } else {
        None
    }
}

/// `png_do_encode_alpha`: the alpha channel of a gray+alpha or RGBA row goes
/// through the from-linear table. Returns false when it has nothing to do (a
/// row without alpha, or without the table), where upstream warns
/// "png_do_encode_alpha: unexpected call".
///
/// Verified (verus/theorems/CP1.md): true exactly when there is an encode
/// layout (`spec_enc_mode`); then the first `min(width, len / px)` pixels
/// are `spec_composed` (each alpha sample through the table, the rest
/// unchanged), and otherwise the row is unchanged.
pub fn do_encode_alpha(info: &RowInfo, row: &mut [u8], t: &Tables) -> (r: bool)
    ensures
        r == spec_enc_mode(*info, *t) is Some,
        ({
            let len = if info.rowbytes < old(row)@.len() {
                info.rowbytes as int
            } else {
                old(row)@.len() as int
            };
            spec_enc_mode(*info, *t) matches Some(m) ==> spec_composed(
                m,
                spec_enc_compose(*t),
                old(row)@,
                final(row)@,
                if (info.width as int) < len / spec_px(m) {
                    info.width as int
                } else {
                    len / spec_px(m)
                },
            )
        }),
        !r ==> final(row)@ == old(row)@,
{
    if info.color_type & 4 == 0 {
        return false;
    }
    let colour = info.color_type & 2 != 0;
    let mode = if info.bit_depth == 8 && t.from_1.is_some() {
        if colour {
            Mode::EncRgba8
        } else {
            Mode::EncGa8
        }
    } else if info.bit_depth == 16 && t.from_1_16.is_some() {
        if colour {
            Mode::EncRgba16
        } else {
            Mode::EncGa16
        }
    } else {
        return false;
    };
    let z = Color16 { pad: 0, index: 0, red: 0, green: 0, blue: 0, gray: 0 };
    let c = Compose { trans: z, background: z, background_1: z, optimize: false, tables: *t };
    let width = ux(info.width);
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    compose_row(mode, &c, row, width, len);
    true
}

/// What `png_set_rgb_coefficients` decides.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coefficients {
    /// No usable primaries: the historical Rec. 709 values.
    Default,
    /// The red, green and blue coefficients the primaries give, which sum
    /// to 32768; `png_set_rgb_coefficients` stores red's and green's.
    Computed(u16, u16, u16),
    /// Primaries whose coefficients do not fit: the coefficients are left.
    Unfit,
    /// Upstream's "internal error handling cHRM coefficients".
    Internal,
}

/// Whether `n` is a coefficient: 0 to 32768.
// The range written out, so that Verus reads the comparisons themselves
// (const, since `contains` is not).
const fn in_unit(n: i32) -> (r: bool)
    ensures
        r == (0 <= n <= 32768),
{
    0 <= n && n <= 32768
}

/// `png_set_rgb_coefficients`: the red and green coefficients (of 32768)
/// from the primaries `xy` when the colour space chunks give some, else the
/// historical Rec. 709 values.
///
/// Verified (verus/theorems/CP1.md): computed coefficients sum to exactly
/// 32768, so `r + g <= 32768` (what `do_rgb_to_gray` needs); no overflow.
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // each 0 to 32768, checked
pub fn coefficients(xy: Option<&crate::info::Chromaticities>) -> (r: Coefficients)
    ensures
        r matches Coefficients::Computed(rc, gc, bc) ==> rc + gc + bc == 32768,
        xy is None ==> r == Coefficients::Default,
{
    use crate::gamma::muldiv;
    let xyz = match xy {
        Some(c) => crate::xyz::xyz_from_xy(c),
        None => None,
    };
    let Some(xyz) = xyz else {
        return Coefficients::Default;
    };
    let (r, g, b) = (xyz.red_y, xyz.green_y, xyz.blue_y);
    if !(r >= 0 && g >= 0 && b >= 0) {
        return Coefficients::Unfit;
    }
    let total = r.wrapping_add(g).wrapping_add(b);
    if total <= 0 {
        return Coefficients::Unfit;
    }
    let rs = match muldiv(r, 32768, total) {
        Some(n) if in_unit(n) => n,
        _ => return Coefficients::Unfit,
    };
    let gs = match muldiv(g, 32768, total) {
        Some(n) if in_unit(n) => n,
        _ => return Coefficients::Unfit,
    };
    let bs = match muldiv(b, 32768, total) {
        Some(n) if in_unit(n) => n,
        _ => return Coefficients::Unfit,
    };
    let (mut r, mut g, mut b) = (rs, gs, bs);
    if r + g + b > 32769 {
        return Coefficients::Unfit;
    }
    // Two or all of the coefficients may have been rounded up (or down):
    // the largest takes the difference.
    let add: i32 = if r + g + b > 32768 {
        -1
    } else if r + g + b < 32768 {
        1
    } else {
        0
    };
    if add != 0 {
        if g >= r && g >= b {
            g += add;
        } else if r >= g && r >= b {
            r += add;
        } else {
            b += add;
        }
    }
    if r + g + b != 32768 || r < 0 || g < 0 || b < 0 {
        return Coefficients::Internal;
    }
    Coefficients::Computed(r as u16, g as u16, b as u16)
}

/// The samples of a pixel `do_gamma` reads past, by colour type: 3 RGB, 4
/// RGBA, 2 GA, 1 gray, 0 for any other.
pub open spec fn spec_gamma_ch(color_type: u8) -> int {
    if color_type == RGB {
        3
    } else if color_type == RGB_ALPHA {
        4
    } else if color_type == GRAY_ALPHA {
        2
    } else if color_type == GRAY {
        1
    } else {
        0
    }
}

/// The samples of a pixel `do_gamma` corrects: the colour ones, not alpha.
pub open spec fn spec_gamma_cs(color_type: u8) -> int {
    if color_type == RGB || color_type == RGB_ALPHA {
        3
    } else if color_type == GRAY_ALPHA || color_type == GRAY {
        1
    } else {
        0
    }
}

/// Byte `j` of a row whose 16 bit sample `j / 2` went through `t` at
/// `shift`: the high byte of the entry at an even `j`, the low at an odd.
pub open spec fn spec_g16_byte(t: Seq<u16>, shift: u32, f: Seq<u8>, j: int) -> u8 {
    let base = j - j % 2;
    let v = spec_lookup16(t, shift, f[base], f[base + 1]);
    if j % 2 == 0 {
        (v / 256) as u8
    } else {
        (v % 256) as u8
    }
}

/// `png_do_gamma`'s update of a byte of four 2 bit gray pixels: each pixel
/// replicated across a byte, looked up, and its top 2 bits kept.
pub open spec fn spec_gamma2(t: Seq<u8>, b: u8) -> u8 {
    let a = b & 0xc0u8;
    let bb = b & 0x30u8;
    let c = b & 0x0cu8;
    let d = b & 0x03u8;
    (t[(a | (a >> 2u8) | (a >> 4u8) | (a >> 6u8)) as int] & 0xc0u8) | ((t[((bb << 2u8) | bb | (bb
        >> 2u8) | (bb >> 4u8)) as int] >> 2u8) & 0x30u8) | ((t[((c << 4u8) | (c << 2u8) | c | (c
        >> 2u8)) as int] >> 4u8) & 0x0cu8) | (t[((d << 6u8) | (d << 4u8) | (d << 2u8) | d) as int]
        >> 6u8)
}

/// `png_do_gamma`'s update of a byte of two 4 bit gray pixels.
pub open spec fn spec_gamma4(t: Seq<u8>, b: u8) -> u8 {
    let msb = b & 0xf0u8;
    let lsb = b & 0x0fu8;
    (t[(msb | (msb >> 4u8)) as int] & 0xf0u8) | (t[((lsb << 4u8) | lsb) as int] >> 4u8)
}

/// The bytes of `w` packed pixels at `ppb` to a byte: `ceil(w / ppb)`.
pub open spec fn spec_ceil(w: int, ppb: int) -> int {
    w / ppb + if w % ppb != 0 {
        1int
    } else {
        0int
    }
}

/// `spec_gamma2`.
fn gamma2(t: &[u8], b: u8) -> (r: u8)
    requires
        t@.len() >= 256,
    ensures
        r == spec_gamma2(t@, b),
{
    let a = b & 0xc0;
    let bb = b & 0x30;
    let c = b & 0x0c;
    let d = b & 0x03;
    (t[(a | (a >> 2) | (a >> 4) | (a >> 6)) as usize] & 0xc0) | ((t[((bb << 2) | bb | (bb >> 2) | (
    bb >> 4)) as usize] >> 2) & 0x30) | ((t[((c << 4) | (c << 2) | c | (c >> 2)) as usize] >> 4)
        & 0x0c) | (t[((d << 6) | (d << 4) | (d << 2) | d) as usize] >> 6)
}

/// `spec_gamma4`.
fn gamma4(t: &[u8], b: u8) -> (r: u8)
    requires
        t@.len() >= 256,
    ensures
        r == spec_gamma4(t@, b),
{
    let msb = b & 0xf0;
    let lsb = b & 0x0f;
    (t[(msb | (msb >> 4)) as usize] & 0xf0) | (t[((lsb << 4) | lsb) as usize] >> 4)
}

/// Of the first `nb` bytes, each at a position below `cb` in its `px`-byte
/// pixel goes through the 8 bit table.
fn gamma8_bytes(row: &mut [u8], nb: usize, px: usize, cb: usize, t: &[u8])
    requires
        nb <= old(row)@.len(),
        0 < px,
        t@.len() >= 256,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < nb && j % (px as int)
                < cb {
                t@[old(row)@[j] as int]
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut j: usize = 0;
    let mut o: usize = 0;
    while j < nb
        invariant
            nb <= f.len(),
            row@.len() == f.len(),
            0 < px,
            t@.len() >= 256,
            j <= nb,
            o as int == (j as int) % (px as int),
            forall|k: int|
                0 <= k < f.len() ==> #[trigger] row@[k] == if k < j && k % (px as int) < cb {
                    t@[f[k] as int]
                } else {
                    f[k]
                },
        decreases nb - j,
    {
        proof {
            crate::transform::lemma_next_mod(j as int, px as int);
        }
        if o < cb {
            let b = row[j];
            row[j] = t[b as usize];
        }
        j += 1;
        o = if o + 1 == px {
            0
        } else {
            o + 1
        };
    }
}

/// Of the first `ns` 16 bit samples, each at a position below `cs` in its
/// `ch`-sample pixel goes through the 16 bit table.
#[allow(clippy::cast_possible_truncation)]  // the bytes of a 16 bit value
fn gamma16_samples(row: &mut [u8], ns: usize, ch: usize, cs: usize, t: &[u16], shift: u32)
    requires
        2 * ns <= old(row)@.len(),
        0 < ch,
        shift <= 8,
        t@.len() >= spec_len16(shift),
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < 2 * ns && (j / 2) % (
            ch as int) < cs {
                spec_g16_byte(t@, shift, old(row)@, j)
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let _len = row.len();
    let mut k: usize = 0;
    let mut c: usize = 0;
    while k < ns
        invariant
            2 * ns <= f.len(),
            row@.len() == f.len(),
            _len == f.len(),
            0 < ch,
            shift <= 8,
            t@.len() >= spec_len16(shift),
            k <= ns,
            c as int == (k as int) % (ch as int),
            forall|j: int|
                0 <= j < f.len() ==> #[trigger] row@[j] == if j < 2 * k && (j / 2) % (ch as int)
                    < cs {
                    spec_g16_byte(t@, shift, f, j)
                } else {
                    f[j]
                },
        decreases ns - k,
    {
        proof {
            crate::transform::lemma_next_mod(k as int, ch as int);
            crate::transform::lemma_block(2 * k as int, k as int, 2);
            crate::transform::lemma_block(2 * k as int + 1, k as int, 2);
        }
        if c < cs {
            let v = lookup16(t, shift, row[2 * k], row[2 * k + 1]);
            row[2 * k] = (v / 256) as u8;
            row[2 * k + 1] = (v % 256) as u8;
        }
        proof {
            assert forall|j: int| 0 <= j < f.len() implies #[trigger] row@[j] == if j < 2 * (k + 1)
                && (j / 2) % (ch as int) < cs {
                spec_g16_byte(t@, shift, f, j)
            } else {
                f[j]
            } by {
                if j < 2 * k {
                    crate::transform::lemma_block(j, j / 2, 2);
                }
            }
        }
        k += 1;
        c = if c + 1 == ch {
            0
        } else {
            c + 1
        };
    }
}

/// Each of the first `nb` bytes of a packed gray row of `bits` (2 or 4)
/// takes `spec_gamma2` or `spec_gamma4`.
fn gamma_packed(row: &mut [u8], nb: usize, bits: u8, t: &[u8])
    requires
        nb <= old(row)@.len(),
        bits == 2 || bits == 4,
        t@.len() >= 256,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < nb {
                if bits == 2 {
                    spec_gamma2(t@, old(row)@[j])
                } else {
                    spec_gamma4(t@, old(row)@[j])
                }
            } else {
                old(row)@[j]
            },
{
    let ghost f = row@;
    let mut j: usize = 0;
    while j < nb
        invariant
            nb <= f.len(),
            row@.len() == f.len(),
            bits == 2 || bits == 4,
            t@.len() >= 256,
            j <= nb,
            forall|k: int|
                0 <= k < f.len() ==> #[trigger] row@[k] == if k < j {
                    if bits == 2 {
                        spec_gamma2(t@, f[k])
                    } else {
                        spec_gamma4(t@, f[k])
                    }
                } else {
                    f[k]
                },
        decreases nb - j,
    {
        let b = row[j];
        row[j] = if bits == 2 {
            gamma2(t, b)
        } else {
            gamma4(t, b)
        };
        j += 1;
    }
}

/// The 8 bit branch of `do_gamma`: the colour bytes of the first
/// `min(width, len / ch)` pixels of `ch` samples.
fn gamma_row8(row: &mut [u8], width: usize, len: usize, ch: usize, cs: usize, t: &[u8])
    requires
        len <= old(row)@.len(),
        0 < ch,
        t@.len() >= 256,
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let n = crate::transform::spec_min(width as int, len as int / ch as int);
            forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < n * ch && j % (
                ch as int) < cs {
                    t@[old(row)@[j] as int]
                } else {
                    old(row)@[j]
                }
        }),
{
    let n = if width < len / ch {
        width
    } else {
        len / ch
    };
    proof {
        crate::transform::lemma_blocks_fit(n as int, len as int, ch as int);
    }
    gamma8_bytes(row, n * ch, ch, cs, t);
}

/// The 16 bit branch of `do_gamma`: the colour samples of the first
/// `min(width, len / (2 * ch))` pixels of `ch` samples.
fn gamma_row16(
    row: &mut [u8],
    width: usize,
    len: usize,
    ch: usize,
    cs: usize,
    t: &[u16],
    shift: u32,
)
    requires
        len <= old(row)@.len(),
        0 < ch <= 4,
        shift <= 8,
        t@.len() >= spec_len16(shift),
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let n = crate::transform::spec_min(width as int, len as int / (2 * ch as int));
            forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < n * (2 * ch)
                    && (j / 2) % (ch as int) < cs {
                    spec_g16_byte(t@, shift, old(row)@, j)
                } else {
                    old(row)@[j]
                }
        }),
{
    let px = 2 * ch;
    let n = if width < len / px {
        width
    } else {
        len / px
    };
    proof {
        crate::transform::lemma_blocks_fit(n as int, len as int, px as int);
        assert(2 * (n * ch) == n * px) by (nonlinear_arith)
            requires
                px == 2 * ch,
        ;
    }
    gamma16_samples(row, n * ch, ch, cs, t, shift);
}

/// The packed branch of `do_gamma`: the first `min(ceil(width / ppb), len)`
/// bytes of a gray row of `bits` (2 or 4).
fn gamma_row_packed(row: &mut [u8], width: usize, len: usize, bits: u8, t: &[u8])
    requires
        len <= old(row)@.len(),
        bits == 2 || bits == 4,
        t@.len() >= 256,
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let nb = crate::transform::spec_min(
                spec_ceil(width as int, 8int / (bits as int)),
                len as int,
            );
            forall|j: int|
                0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < nb {
                    if bits == 2 {
                        spec_gamma2(t@, old(row)@[j])
                    } else {
                        spec_gamma4(t@, old(row)@[j])
                    }
                } else {
                    old(row)@[j]
                }
        }),
{
    let ppb: usize = if bits == 2 {
        4
    } else {
        2
    };
    let need = width / ppb + if !width.is_multiple_of(ppb) {
        1
    } else {
        0
    };
    let nb = if need < len {
        need
    } else {
        len
    };
    gamma_packed(row, nb, bits, t);
}

/// `png_do_gamma`: the colour samples of the row go through the gamma
/// tables, the 8 bit one for rows of 8 bits and gray rows of 2 or 4, the
/// 16 bit one (at `shift`) for rows of 16; alpha is left alone, and so are
/// gray rows of 1 bit, palette rows, and rows whose table is missing.
/// Updates nothing in `info`.
///
/// Verified (verus/theorems/RT6.md): of the first `min(width, len / px)`
/// whole-byte pixels, or the first `min(ceil(width / ppb), len)` packed
/// bytes, where `len` is `min(rowbytes, row.len())`, each colour byte is
/// upstream's lookup, and every other byte is unchanged.
pub fn do_gamma(info: &RowInfo, row: &mut [u8], t: &Tables)
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let ch = spec_gamma_ch(info.color_type);
            let cs = spec_gamma_cs(info.color_type);
            let len = crate::transform::spec_min(info.rowbytes as int, old(row)@.len() as int);
            if ch > 0 && info.bit_depth == 8 && t.spec_table8() is Some {
                let n = crate::transform::spec_min(info.width as int, len / ch);
                forall|j: int|
                    0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < n * ch && j
                        % ch < cs {
                        t.spec_table8().unwrap()@[old(row)@[j] as int]
                    } else {
                        old(row)@[j]
                    }
            } else if ch > 0 && info.bit_depth == 16 && t.spec_table16() is Some {
                let n = crate::transform::spec_min(info.width as int, len / (2 * ch));
                forall|j: int|
                    0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < n * (2 * ch)
                        && (j / 2) % ch < cs {
                        spec_g16_byte(t.spec_table16().unwrap()@, t.spec_shift(), old(row)@, j)
                    } else {
                        old(row)@[j]
                    }
            } else if info.color_type == GRAY && (info.bit_depth == 2 || info.bit_depth == 4)
                && t.spec_table8() is Some {
                let nb = crate::transform::spec_min(
                    spec_ceil(info.width as int, 8int / (info.bit_depth as int)),
                    len,
                );
                forall|j: int|
                    0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if j < nb {
                        if info.bit_depth == 2 {
                            spec_gamma2(t.spec_table8().unwrap()@, old(row)@[j])
                        } else {
                            spec_gamma4(t.spec_table8().unwrap()@, old(row)@[j])
                        }
                    } else {
                        old(row)@[j]
                    }
            } else {
                final(row)@ == old(row)@
            }
        }),
{
    proof {
        use_type_invariant(t);
    }
    let (ch, cs): (usize, usize) = if info.color_type == RGB {
        (3, 3)
    } else if info.color_type == RGB_ALPHA {
        (4, 3)
    } else if info.color_type == GRAY_ALPHA {
        (2, 1)
    } else if info.color_type == GRAY {
        (1, 1)
    } else {
        return ;
    };
    let len = if info.rowbytes < row.len() {
        info.rowbytes
    } else {
        row.len()
    };
    let width = ux(info.width);
    match (info.bit_depth, t.table8, t.table16) {
        (8, Some(t8), _) => gamma_row8(row, width, len, ch, cs, t8),
        (16, _, Some(t16)) => gamma_row16(row, width, len, ch, cs, t16, t.shift),
        (2, Some(t8), _) if info.color_type == GRAY => gamma_row_packed(row, width, len, 2, t8),
        (4, Some(t8), _) if info.color_type == GRAY => gamma_row_packed(row, width, len, 4, t8),
        _ => {},
    }
}

/// `coefficients` as `png_set_rgb_coefficients`' callers take it: the red
/// and green coefficients, `Ok(None)` for primaries whose coefficients do
/// not fit, and `Err` for upstream's "internal error handling cHRM
/// coefficients", which the fence raises.
///
/// Verified (verus/theorems/SM1.md): it is `coefficient_pair` of
/// `coefficients(xy)`, so without primaries the historical Rec. 709 pair
/// (6968, 23434), and any pair it gives has `red + green <= 32768`, what
/// `do_rgb_to_gray` needs.
pub fn default_coefficients(xy: Option<&crate::info::Chromaticities>) -> (r: Result<
    Option<(u16, u16)>,
    CoefficientsInternal,
>)
    ensures
        xy is None ==> r == Ok::<Option<(u16, u16)>, CoefficientsInternal>(
            Some((6968u16, 23434u16)),
        ),
        r matches Ok(Some((rc, gc))) ==> rc + gc <= 32768,
{
    coefficient_pair(coefficients(xy))
}

/// What `png_set_rgb_coefficients`' callers store for `c`.
pub open spec fn spec_coefficient_pair(c: Coefficients) -> Result<
    Option<(u16, u16)>,
    CoefficientsInternal,
> {
    match c {
        Coefficients::Default => Ok(Some((6968u16, 23434u16))),
        Coefficients::Computed(r, g, _) => Ok(Some((r, g))),
        Coefficients::Unfit => Ok(None),
        Coefficients::Internal => Err(CoefficientsInternal),
    }
}

/// The red and green coefficients `c` gives: the Rec. 709 pair for
/// `Default`, the computed red and green for `Computed`, none for `Unfit`,
/// and the internal error for `Internal`.
///
/// Verified (verus/theorems/SM1.md): exactly `spec_coefficient_pair(c)`.
pub fn coefficient_pair(c: Coefficients) -> (r: Result<Option<(u16, u16)>, CoefficientsInternal>)
    ensures
        r == spec_coefficient_pair(c),
{
    match c {
        Coefficients::Default => Ok(Some((6968, 23434))),
        Coefficients::Computed(r, g, _) => Ok(Some((r, g))),
        Coefficients::Unfit => Ok(None),
        Coefficients::Internal => Err(CoefficientsInternal),
    }
}

/// `default_coefficients`' refusal: upstream's "internal error handling
/// cHRM coefficients", which the fence raises as the error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoefficientsInternal;

/// An application's coefficient (fixed point, of 100,000) as the
/// transform's 15 bit one: `v * 32768 / 100000`, not rounded, as upstream.
pub open spec fn spec_user_coefficient(v: i32) -> int {
    v * 32768 / 100000
}

/// `png_set_rgb_to_gray_fixed`'s scaling of the application's red and
/// green: the pair when both are non-negative and sum to at most 100,000,
/// else none (upstream then warns when both are non-negative, and keeps
/// what it had otherwise).
///
/// Verified (verus/theorems/UC1.md): `Some` exactly then, each value
/// `spec_user_coefficient`, and the pair's sum at most 32768, what
/// `do_rgb_to_gray` tests before it converts (CP1).
#[allow(clippy::cast_sign_loss, clippy::cast_possible_truncation)]  // non-negative; at most 32768
pub fn user_coefficients(red: i32, green: i32) -> (r: Option<(u16, u16)>)
    ensures
        r is Some <==> (red >= 0 && green >= 0 && red + green <= 100000),
        r matches Some((rc, gc)) ==> rc == spec_user_coefficient(red) && gc
            == spec_user_coefficient(green) && rc + gc <= 32768,
{
    if red < 0 || green < 0 || red as i64 + green as i64 > 100000 {
        return None;
    }
    let r = red as u64;
    let g = green as u64;
    let rc = r * 32768 / 100000;
    let gc = g * 32768 / 100000;
    proof {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((r * 32768) as int, 100000);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod((g * 32768) as int, 100000);
        assert(rc + gc <= 32768) by (nonlinear_arith)
            requires
                100000 * rc <= r * 32768,
                100000 * gc <= g * 32768,
                r + g <= 100000,
        ;
    }
    Some((rc as u16, gc as u16))
}

/// Whether an RGB pixel is not gray.
pub open spec fn spec_not_gray<T>(r: T, g: T, b: T) -> bool {
    r != g || r != b
}

/// `png_do_rgb_to_gray`'s gray for an 8 bit RGB pixel, with blue's
/// coefficient the rest of 32768: through the linear tables when there are
/// both (rounded, `gamma_from_1[(rc*r + gc*g + bc*b + 16384) >> 15]`), a
/// gray pixel through the gamma table; without them the weighted sum,
/// truncated.
pub open spec fn spec_gray8(t: Tables, rc: u32, gc: u32, r: u8, g: u8, b: u8) -> u8 {
    let bc = 32768 - rc - gc;
    if t.spec_from_1() is Some && t.spec_to_1() is Some {
        if spec_not_gray(r, g, b) {
            let to1 = t.spec_to_1()->Some_0@;
            let s = (rc * to1[r as int] + gc * to1[g as int] + bc * to1[b as int] + 16384) / 32768;
            t.spec_from_1()->Some_0@[s]
        } else {
            spec_g8(t.spec_table8(), r)
        }
    } else if spec_not_gray(r, g, b) {
        ((rc * r + gc * g + bc * b) / 32768) as u8
    } else {
        r
    }
}

/// The same for a 16 bit pixel `[rh, rl, gh, gl, bh, bl]`, as 2 bytes.
pub open spec fn spec_gray16(t: Tables, rc: u32, gc: u32, p: Seq<u8>) -> Seq<u8> {
    let bc = 32768 - rc - gc;
    let sh = t.spec_shift();
    let (red, green, blue) = (spec_word(p[0], p[1]), spec_word(p[2], p[3]), spec_word(p[4], p[5]));
    if t.spec_to_1_16() is Some && t.spec_from_1_16() is Some {
        if !spec_not_gray(red, green, blue) {
            spec_g16(t.spec_table16(), sh, p[0], p[1])
        } else {
            let to1 = t.spec_to_1_16()->Some_0@;
            let g16 = ((rc * spec_lookup16(to1, sh, p[0], p[1]) + gc * spec_lookup16(
                to1,
                sh,
                p[2],
                p[3],
            ) + bc * spec_lookup16(to1, sh, p[4], p[5]) + 16384) / 32768) % 65536;
            spec_g16(t.spec_from_1_16(), sh, (g16 / 256) as u8, (g16 % 256) as u8)
        }
    } else {
        spec_be16((((rc * red + gc * green + bc * blue + 16384) / 32768) % 65536) as u16)
    }
}

/// The gray (and alpha) bytes an RGB(A) pixel `p` becomes, and whether it
/// was not gray.
pub open spec fn spec_to_gray(t: Tables, rc: u32, gc: u32, p: Seq<u8>, eight: bool, alpha: bool) -> Seq<u8> {
    if eight {
        seq![spec_gray8(t, rc, gc, p[0], p[1], p[2])] + if alpha {
            seq![p[3]]
        } else {
            Seq::empty()
        }
    } else {
        spec_gray16(t, rc, gc, p) + if alpha {
            seq![p[6], p[7]]
        } else {
            Seq::empty()
        }
    }
}

/// Whether the RGB samples of pixel `p` are not all equal.
pub open spec fn spec_pixel_not_gray(p: Seq<u8>, depth: u8) -> bool {
    if depth == 8 {
        spec_not_gray(p[0], p[1], p[2])
    } else {
        spec_not_gray(spec_word(p[0], p[1]), spec_word(p[2], p[3]), spec_word(p[4], p[5]))
    }
}

/// `spec_gray8`.
#[allow(clippy::cast_possible_truncation)]  // at most 255
fn gray8(t: &Tables, rc: u32, gc: u32, r: u8, g: u8, b: u8) -> (out: u8)
    requires
        rc + gc <= 32768,
    ensures
        out == spec_gray8(*t, rc, gc, r, g, b),
{
    proof {
        use_type_invariant(t);
    }
    let bc = 32768 - rc - gc;
    match (t.from_1, t.to_1) {
        (Some(from_1), Some(to_1)) => {
            if r != g || r != b {
                let (r1, g1, b1) = (
                    lookup8(to_1, r) as u32,
                    lookup8(to_1, g) as u32,
                    lookup8(to_1, b) as u32,
                );
                assert(rc * r1 + gc * g1 + bc * b1 <= 32768 * 255) by (nonlinear_arith)
                    requires
                        rc + gc + bc == 32768,
                        r1 <= 255,
                        g1 <= 255,
                        b1 <= 255,
                ;
                let s = (rc * r1 + gc * g1 + bc * b1 + 16384) / 32768;
                from_1[s as usize]
            } else {
                g8(t.table8, r)
            }
        },
        _ => {
            if r != g || r != b {
                let (r1, g1, b1) = (r as u32, g as u32, b as u32);
                assert(rc * r1 + gc * g1 + bc * b1 <= 32768 * 255) by (nonlinear_arith)
                    requires
                        rc + gc + bc == 32768,
                        r1 <= 255,
                        g1 <= 255,
                        b1 <= 255,
                ;
                ((rc * r1 + gc * g1 + bc * b1) / 32768) as u8
            } else {
                r
            }
        },
    }
}

/// `spec_gray16` of the pixel at `from`, written at `to` (`to <= from`).
#[allow(clippy::cast_possible_truncation)]  // the bytes of a 16 bit value
fn gray16_at(t: &Tables, rc: u32, gc: u32, row: &mut [u8], from: usize, to: usize)
    requires
        rc + gc <= 32768,
        to <= from,
        from + 6 <= old(row)@.len(),
    ensures
        final(row)@.len() == old(row)@.len(),
        final(row)@.subrange(to as int, to + 2) == spec_gray16(
            *t,
            rc,
            gc,
            old(row)@.subrange(from as int, from + 6),
        ),
        forall|j: int|
            0 <= j < old(row)@.len() && !(to <= j < to + 2) ==> final(row)@[j] == old(row)@[j],
{
    proof {
        use_type_invariant(t);
    }
    let ghost p = old(row)@.subrange(from as int, from + 6);
    let bc = 32768 - rc - gc;
    let (rh, rl, gh, gl, bh, bl) = (
        row[from],
        row[from + 1],
        row[from + 2],
        row[from + 3],
        row[from + 4],
        row[from + 5],
    );
    assert(p[0] == rh && p[1] == rl && p[2] == gh && p[3] == gl && p[4] == bh && p[5] == bl);
    let (red, green, blue) = (word(rh, rl), word(gh, gl), word(bh, bl));
    let w = match (t.to_1_16, t.from_1_16) {
        (Some(to_1), Some(from_1)) => {
            if red == green && red == blue {
                match t.table16 {
                    Some(table) => lookup16(table, t.shift, rh, rl),
                    None => red,
                }
            } else {
                let (r1, g1, b1) = (
                    lookup16(to_1, t.shift, rh, rl) as u32,
                    lookup16(to_1, t.shift, gh, gl) as u32,
                    lookup16(to_1, t.shift, bh, bl) as u32,
                );
                assert(rc * r1 + gc * g1 + bc * b1 <= 32768 * 65535) by (nonlinear_arith)
                    requires
                        rc + gc + bc == 32768,
                        r1 <= 65535,
                        g1 <= 65535,
                        b1 <= 65535,
                ;
                let g16 = ((rc * r1 + gc * g1 + bc * b1 + 16384) / 32768) % 65536;
                lookup16(from_1, t.shift, (g16 / 256) as u8, (g16 % 256) as u8)
            }
        },
        _ => {
            let (r1, g1, b1) = (red as u32, green as u32, blue as u32);
            assert(rc * r1 + gc * g1 + bc * b1 <= 32768 * 65535) by (nonlinear_arith)
                requires
                    rc + gc + bc == 32768,
                    r1 <= 65535,
                    g1 <= 65535,
                    b1 <= 65535,
            ;
            (((rc * r1 + gc * g1 + bc * b1 + 16384) / 32768) % 65536) as u16
        },
    };
    put16(row, to, w);
    proof {
        if t.to_1_16 is Some && t.from_1_16 is Some && red == green && red == blue
            && t.table16 is None {
            assert(spec_be16(red) =~= seq![rh, rl]);
        }
    }
}

/// The bytes of an input pixel of an RGB(A) row: 3 or 4 samples of 1 or 2.
pub open spec fn spec_pin(info: RowInfo) -> int {
    (3 + if info.color_type & 4 != 0 { 1int } else { 0 }) * if info.bit_depth == 8 { 1int } else { 2 }
}

/// The bytes of its gray(+alpha) output pixel.
pub open spec fn spec_pout(info: RowInfo) -> int {
    (1 + if info.color_type & 4 != 0 { 1int } else { 0 }) * if info.bit_depth == 8 { 1int } else { 2 }
}

/// Whether `do_rgb_to_gray` converts the row: RGB or RGBA, coefficients
/// within 32768, and `width` pixels in the row.
pub open spec fn spec_rtg_applies(info: RowInfo, len: int, rc: u32, gc: u32) -> bool {
    info.color_type & 2 != 0 && info.color_type != 3 && rc + gc <= 32768 && info.width * spec_pin(
        info,
    ) <= len
}

/// One pixel of `png_do_rgb_to_gray`: the input pixel at `sp` written as
/// its gray(+alpha) pixel at `dp`, at or before it. Returns whether it was
/// not gray.
fn rtg_pixel(
    t: &Tables,
    coef: (u32, u32),
    row: &mut [u8],
    sp: usize,
    dp: usize,
    depth: u8,
    alpha: bool,
) -> (not_gray: bool)
    requires
        coef.0 + coef.1 <= 32768,
        dp <= sp,
        sp + (3 + if alpha { 1int } else { 0 }) * (if depth == 8 { 1int } else { 2 }) <= old(row)@.len(),
        dp + (1 + if alpha { 1int } else { 0 }) * (if depth == 8 { 1int } else { 2 }) <= sp + (3
            + if alpha { 1int } else { 0 }) * (if depth == 8 { 1int } else { 2 }),
    ensures
        ({
            let s: int = if depth == 8 { 1 } else { 2 };
            let pin = (3 + if alpha { 1int } else { 0 }) * s;
            let pout = (1 + if alpha { 1int } else { 0 }) * s;
            let px = old(row)@.subrange(sp as int, sp + pin);
            &&& final(row)@.len() == old(row)@.len()
            &&& final(row)@.subrange(dp as int, dp + pout) == spec_to_gray(
                *t,
                coef.0,
                coef.1,
                px,
                depth == 8,
                alpha,
            )
            &&& forall|j: int|
                0 <= j < old(row)@.len() && !(dp <= j < dp + pout) ==> final(row)@[j] == old(
                    row,
                )@[j]
            &&& not_gray == spec_pixel_not_gray(px, depth)
        }),
{
    let (rc, gc) = coef;
    let ghost s: int = if depth == 8 { 1 } else { 2 };
    let ghost pin = (3 + if alpha { 1int } else { 0 }) * s;
    let ghost px = old(row)@.subrange(sp as int, sp + pin);
    let not_gray;
    if depth == 8 {
        let (r, g, b) = (row[sp], row[sp + 1], row[sp + 2]);
        not_gray = r != g || r != b;
        let out = gray8(t, rc, gc, r, g, b);
        let a = if alpha {
            row[sp + 3]
        } else {
            0
        };
        row[dp] = out;
        if alpha {
            row[dp + 1] = a;
        }
    } else {
        not_gray = word(row[sp], row[sp + 1]) != word(row[sp + 2], row[sp + 3]) || word(
            row[sp],
            row[sp + 1],
        ) != word(row[sp + 4], row[sp + 5]);
        let (a0, a1) = if alpha {
            (row[sp + 6], row[sp + 7])
        } else {
            (0, 0)
        };
        gray16_at(t, rc, gc, row, sp, dp);
        if alpha {
            row[dp + 2] = a0;
            row[dp + 3] = a1;
        }
    }
    proof {
        let pout = (1 + if alpha { 1int } else { 0 }) * s;
        assert(row@.subrange(dp as int, dp + pout) =~= spec_to_gray(
            *t,
            rc,
            gc,
            px,
            depth == 8,
            alpha,
        ));
    }
    not_gray
}

/// `png_do_rgb_to_gray`: an RGB or RGBA row of 8 or 16 bit samples becomes a
/// gray or gray+alpha one, with `rc`, `gc` and the rest of 32768 as the
/// coefficients. With the to and from linear tables a pixel that is not gray
/// is mixed in linear light; a gray one only goes through the gamma table.
/// Updates `channels`, `color_type`, `pixel_depth` and `rowbytes`. Returns
/// true when a pixel was not gray. Other rows, a row shorter than `width`
/// pixels, and coefficients past 32768 (which `png_set_rgb_to_gray` never
/// makes) are left alone (false).
///
/// Verified (verus/theorems/CP1.md): for a row it converts, pixel `i`'s
/// output is `spec_to_gray` of its input bytes, at `i * pout`, every byte
/// from `width * pout` on is unchanged, the result is whether some pixel
/// was not gray, and the info is upstream's; no index leaves the row or a
/// table, and nothing overflows.
pub fn do_rgb_to_gray(info: &mut RowInfo, row: &mut [u8], rc: u32, gc: u32, t: &Tables) -> (r:
    bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        !spec_rtg_applies(*old(info), old(row)@.len() as int, rc, gc) ==> !r && final(row)@
            == old(row)@ && *final(info) == *old(info),
        spec_rtg_applies(*old(info), old(row)@.len() as int, rc, gc) ==> forall|i: int, k: int|
            0 <= i < old(info).width && 0 <= k < spec_pout(*old(info)) ==> #[trigger] final(row)@[i * spec_pout(*old(info)) + k] == spec_to_gray(
                *t,
                rc,
                gc,
                old(row)@.subrange(
                    i * spec_pin(*old(info)),
                    i * spec_pin(*old(info)) + spec_pin(*old(info)),
                ),
                old(info).bit_depth == 8,
                old(info).color_type & 4 != 0,
            )[k],
        spec_rtg_applies(*old(info), old(row)@.len() as int, rc, gc) ==> forall|j: int|
            old(info).width * spec_pout(*old(info)) <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == old(row)@[j],
        spec_rtg_applies(*old(info), old(row)@.len() as int, rc, gc) ==> r == exists|i: int|
            0 <= i < old(info).width && #[trigger] spec_pixel_not_gray(
                old(row)@.subrange(
                    i * spec_pin(*old(info)),
                    i * spec_pin(*old(info)) + spec_pin(*old(info)),
                ),
                old(info).bit_depth,
            ),
        spec_rtg_applies(*old(info), old(row)@.len() as int, rc, gc) ==> final(info).channels as int
            == (old(info).channels as int - 2) % 256 && final(info).color_type == old(info).color_type & !2u8 && final(info).pixel_depth as int == (final(info).channels as int
            * old(info).bit_depth as int) % 256 && final(info).rowbytes
            == crate::transform::spec_row_bytes(final(info).pixel_depth as int, old(info).width as int)
            && final(info).width == old(info).width && final(info).bit_depth == old(info).bit_depth,
{
    if info.color_type & 2 == 0 || info.color_type == 3 || rc > 32768 || gc > 32768 - rc {
        return false;
    }
    let depth = info.bit_depth;
    let eight = depth == 8;
    let alpha = info.color_type & 4 != 0;
    let s: usize = if eight {
        1
    } else {
        2
    };
    let pin = (3 + if alpha {
        1
    } else {
        0
    }) * s;
    let pout = (1 + if alpha {
        1
    } else {
        0
    }) * s;
    let width = ux(info.width);
    let olen = row.len();
    let need = match width.checked_mul(pin) {
        Some(n) => n,
        None => return false,
    };
    if olen < need {
        return false;
    }
    let ghost old_row = row@;
    let mut error = false;
    let mut i: usize = 0;
    while i < width
        invariant
            rc + gc <= 32768,
            s == (if eight { 1usize } else { 2 }),
            pin == (3 + if alpha { 1usize } else { 0 }) * s,
            pout == (1 + if alpha { 1usize } else { 0 }) * s,
            width * pin <= olen,
            olen == old_row.len(),
            old_row == old(row)@,
            row@.len() == olen,
            i <= width,
            forall|q: int, k: int|
                0 <= q < i && 0 <= k < pout ==> #[trigger] row@[q * pout + k] == spec_to_gray(
                    *t,
                    rc,
                    gc,
                    old_row.subrange(q * pin, q * pin + pin),
                    eight,
                    alpha,
                )[k],
            forall|j: int| i * pout <= j < olen ==> #[trigger] row@[j] == old_row[j],
            eight == (depth == 8),
            depth == old(info).bit_depth,
            error == exists|q: int|
                0 <= q < i && #[trigger] spec_pixel_not_gray(
                    old_row.subrange(q * pin, q * pin + pin),
                    depth,
                ),
        decreases width - i,
    {
        assert(i * pin + pin <= width * pin) by (nonlinear_arith)
            requires
                i < width,
        ;
        assert(i * pout <= i * pin && i * pout + pout <= i * pin + pin && (i + 1) * pout
            <= i * pin + pin) by (nonlinear_arith)
            requires
                pout <= pin,
        ;
        let sp = i * pin;
        let dp = i * pout;
        let ghost before = row@;
        let ghost px = old_row.subrange(sp as int, sp + pin);
        assert(before.subrange(sp as int, sp + pin) =~= px) by {
            assert forall|j: int| sp <= j < sp + pin implies before[j] == old_row[j] by {}
        }
        let not_gray = rtg_pixel(t, (rc, gc), row, sp, dp, depth, alpha);
        assert(not_gray == spec_pixel_not_gray(px, depth));
        assert(row@.subrange(dp as int, dp + pout) =~= spec_to_gray(*t, rc, gc, px, eight, alpha));
        assert forall|q: int, k: int| 0 <= q < i + 1 && 0 <= k < pout implies #[trigger] row@[q
            * pout + k] == spec_to_gray(
            *t,
            rc,
            gc,
            old_row.subrange(q * pin, q * pin + pin),
            eight,
            alpha,
        )[k] by {
            if q < i {
                assert(q * pout + k < dp) by (nonlinear_arith)
                    requires
                        q < i,
                        k < pout,
                        dp == i * pout,
                ;
            } else {
                assert(row@[dp + k] == row@.subrange(dp as int, dp + pout)[k]);
            }
        }
        assert forall|j: int| (i + 1) * pout <= j < olen implies #[trigger] row@[j] == old_row[j] by {
            assert(dp + pout == (i + 1) * pout) by (nonlinear_arith)
                requires
                    dp == i * pout,
            ;
        }
        if not_gray {
            error = true;
        }
        proof {
            if not_gray {
                assert(spec_pixel_not_gray(old_row.subrange(i * pin, i * pin + pin), depth));
            }
        }
        i += 1;
    }
    info.channels = info.channels.wrapping_sub(2);
    info.color_type &= !2;
    info.pixel_depth = info.channels.wrapping_mul(info.bit_depth);
    info.rowbytes = row_bytes(info.pixel_depth, info.width);
    error
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    /// For an 8 bit background `png_composite`'s sum stays under 2^16, so
    /// the 16 bit `temp` of `composite8` drops nothing: it is the fence's
    /// earlier palette form, `((t + (t >> 8)) >> 8) & 0xff` in 32 bits.
    #[test]
    fn composite8_is_the_palette_form_for_8_bit_backgrounds() {
        for fg in 0..=255u8 {
            for alpha in 0..=255u8 {
                for bg in (0..=255u8).step_by(5).chain([254]) {
                    let t = u32::from(fg) * u32::from(alpha)
                        + u32::from(bg) * (255 - u32::from(alpha))
                        + 128;
                    let want = u8::try_from(((t + (t >> 8)) >> 8) & 0xff).unwrap();
                    assert_eq!(composite8(fg, alpha, u16::from(bg)), want);
                }
            }
        }
    }

    /// The unexpanded palette's sBIT shift, against the fence's earlier
    /// form (`by = 8 - bits`, shifted only for 0 < by < 8), for every sample
    /// and every bit count.
    #[test]
    fn palette_shift_follows_png_init_read_transformations() {
        let old = |c: u8, bits: u8| {
            let by = 8 - i32::from(bits);
            if by > 0 && by < 8 { c >> by } else { c }
        };
        for c in 0..=255u8 {
            for bits in 0..=255u8 {
                let e = Color {
                    red: c,
                    green: c.wrapping_add(85),
                    blue: !c,
                };
                let want = Color {
                    red: old(e.red, bits),
                    green: old(e.green, 8),
                    blue: old(e.blue, 1),
                };
                assert_eq!(palette_shift(e, bits, 8, 1), want, "c {c} bits {bits}");
            }
        }
        // Pinned: 5 significant bits shift by 3, 1 by 7 and 7 by 1; 0, 8
        // and 9 leave the sample.
        let e = Color {
            red: 0xff,
            green: 0xff,
            blue: 0xff,
        };
        assert_eq!(
            palette_shift(e, 5, 1, 0),
            Color {
                red: 0x1f,
                green: 0x01,
                blue: 0xff
            }
        );
        assert_eq!(
            palette_shift(e, 8, 9, 7),
            Color {
                red: 0xff,
                green: 0xff,
                blue: 0x7f
            }
        );
    }

    /// PL1's four palette loops against the fence's earlier loops
    /// (`iter_mut().take(n)`, the compose zipped with the 256 alphas, the
    /// compose with gamma pairing entry `i` with alpha `i` below `num_trans`),
    /// for palettes of 0 to 300 entries and counts around them.
    #[test]
    #[allow(clippy::cast_possible_truncation)] // test patterns, masked to a byte
    fn palette_loops_are_the_fences() {
        let table: Vec<u8> = (0..256u32).map(|v| (v * 7 + 3) as u8).collect();
        let to_1: Vec<u8> = (0..256u32).map(|v| (v * 5 + 1) as u8).collect();
        let from_1: Vec<u8> = (0..200u32).map(|v| (v * 3 + 2) as u8).collect();
        let back = Color {
            red: 10,
            green: 20,
            blue: 30,
        };
        let back_1 = Color {
            red: 40,
            green: 50,
            blue: 60,
        };
        let mut trns = [0u8; 256];
        for (i, a) in trns.iter_mut().enumerate() {
            *a = match i % 5 {
                0 => 0,
                1 => 255,
                _ => (i * 37) as u8,
            };
        }
        for len in [0usize, 1, 2, 17, 255, 256, 300] {
            let start: Vec<Color> = (0..len)
                .map(|i| Color {
                    red: (i * 3) as u8,
                    green: (i * 11 + 5) as u8,
                    blue: (i * 29 + 7) as u8,
                })
                .collect();
            for n in [0usize, 1, 3, 16, 17, 100, 255, 256, 257, 1000] {
                let mut want = start.clone();
                for e in want.iter_mut().take(n) {
                    *e = palette_gamma(*e, &table);
                }
                let mut got = start.clone();
                palette_gamma_entries(&mut got, n, &table);
                assert_eq!(got, want, "gamma len {len} n {n}");

                let mut want = start.clone();
                for e in want.iter_mut().take(n) {
                    *e = palette_shift(*e, 5, 3, 0);
                }
                let mut got = start.clone();
                palette_shift_entries(&mut got, n, 5, 3, 0);
                assert_eq!(got, want, "shift len {len} n {n}");

                let mut want = start.clone();
                for (e, &a) in want.iter_mut().zip(&trns).take(n) {
                    *e = palette_compose(*e, a, back);
                }
                let mut got = start.clone();
                palette_compose_entries(&mut got, &trns, n, back);
                assert_eq!(got, want, "compose len {len} n {n}");

                for num_trans in [0usize, 1, 7, 256, 400] {
                    for optimize in [false, true] {
                        let mut want = start.clone();
                        for (i, e) in want.iter_mut().enumerate().take(n) {
                            let a = trns.get(i).copied().filter(|_| i < num_trans);
                            *e = palette_compose_gamma(
                                *e, a, back, back_1, &table, &to_1, &from_1, optimize,
                            );
                        }
                        let mut got = start.clone();
                        palette_compose_gamma_entries(
                            &mut got, n, &trns, num_trans, back, back_1, &table, &to_1, &from_1,
                            optimize,
                        );
                        assert_eq!(got, want, "compose gamma len {len} n {n} t {num_trans}");
                    }
                }
            }
        }
    }

    /// The palette's backgrounds, against the fence's earlier forms
    /// (`t.get(v).unwrap_or(0)` for the file gamma type, the corrected
    /// sample or `v & 0xff` for the others), with full, short and empty
    /// tables and samples past 255.
    #[test]
    fn palette_backs_follow_png_init_read_transformations() {
        let table: Vec<u8> = (0..=255u8).map(|v| v ^ 0xa5).collect();
        let short = &table[..150];
        let at = |t: &[u8], v: u16| t.get(usize::from(v)).copied().unwrap_or(0);
        let byte = |v: u16| u8::try_from(v & 0xff).unwrap();
        let c16 = |red, green, blue| Color16 {
            pad: 0,
            index: 0,
            red,
            green,
            blue,
            gray: 0,
        };
        for bg in [
            c16(0, 0, 0),
            c16(10, 200, 77),
            c16(149, 150, 255),
            c16(256, 300, 65535),
        ] {
            for t in [&table[..], short, &[][..]] {
                let want = Color {
                    red: at(t, bg.red),
                    green: at(t, bg.green),
                    blue: at(t, bg.blue),
                };
                assert_eq!(palette_back_table(bg, t), want);
            }
            let fixed = Color {
                red: 1,
                green: 2,
                blue: 3,
            };
            assert_eq!(palette_back(bg, Some(fixed)), fixed);
            let want = Color {
                red: byte(bg.red),
                green: byte(bg.green),
                blue: byte(bg.blue),
            };
            assert_eq!(palette_back(bg, None), want);
        }
        // Pinned: 300 is 44 in its low byte; 150 is past a 150 entry table.
        assert_eq!(
            palette_back(c16(300, 0x1ff, 7), None),
            Color {
                red: 44,
                green: 255,
                blue: 7
            }
        );
        assert_eq!(
            palette_back_table(c16(149, 150, 0), short),
            Color {
                red: 149 ^ 0xa5,
                green: 0,
                blue: 0xa5
            }
        );
    }

    /// The palette entries' compose and gamma, against the fence's earlier
    /// forms (pngrtran.c, `png_init_read_transformations`), over every
    /// alpha, with and without `optimize`, and with full, short and empty
    /// tables.
    #[test]
    fn palette_entries_follow_png_init_read_transformations() {
        let table: Vec<u8> = (0..=255u8).map(|v| v.wrapping_mul(7) ^ 0x5a).collect();
        let to_1: Vec<u8> = (0..=255u8).map(|v| v / 2 + 3).collect();
        let from_1: Vec<u8> = (0..=255u8).map(|v| 255 - v).collect();
        let short = &table[..100];
        let at = |t: &[u8], v: u8| t.get(usize::from(v)).copied().unwrap_or(0);
        let back = Color {
            red: 10,
            green: 200,
            blue: 77,
        };
        let back_1 = Color {
            red: 1,
            green: 254,
            blue: 128,
        };
        let entries = [
            Color {
                red: 0,
                green: 0,
                blue: 0,
            },
            Color {
                red: 255,
                green: 255,
                blue: 255,
            },
            Color {
                red: 99,
                green: 150,
                blue: 201,
            },
            Color {
                red: 250,
                green: 3,
                blue: 120,
            },
        ];
        for e in entries {
            for t in [&table[..], short, &[][..]] {
                let want = Color {
                    red: at(t, e.red),
                    green: at(t, e.green),
                    blue: at(t, e.blue),
                };
                assert_eq!(palette_gamma(e, t), want);
                assert_eq!(
                    palette_compose_gamma(e, None, back, back_1, t, &to_1, &from_1, false),
                    want
                );
            }
            for a in 0..=255u8 {
                for optimize in [false, true] {
                    let sample = |c: u8, bg: u8| {
                        let linear = at(&to_1, c);
                        if optimize {
                            let component = (u32::from(linear) * u32::from(a) + 128) / 255;
                            at(&from_1, u8::try_from(component & 0xff).unwrap())
                        } else {
                            at(&from_1, composite8(linear, a, u16::from(bg)))
                        }
                    };
                    let want = match a {
                        0 => back,
                        255 => Color {
                            red: table[usize::from(e.red)],
                            green: table[usize::from(e.green)],
                            blue: table[usize::from(e.blue)],
                        },
                        _ => Color {
                            red: sample(e.red, back_1.red),
                            green: sample(e.green, back_1.green),
                            blue: sample(e.blue, back_1.blue),
                        },
                    };
                    let got = palette_compose_gamma(
                        e,
                        Some(a),
                        back,
                        back_1,
                        &table,
                        &to_1,
                        &from_1,
                        optimize,
                    );
                    assert_eq!(got, want, "a {a} optimize {optimize}");
                }
                let want = match a {
                    0 => back,
                    255 => e,
                    _ => Color {
                        red: composite8(e.red, a, u16::from(back.red)),
                        green: composite8(e.green, a, u16::from(back.green)),
                        blue: composite8(e.blue, a, u16::from(back.blue)),
                    },
                };
                assert_eq!(palette_compose(e, a, back), want, "a {a}");
            }
        }
        // Pinned values: half alpha over the background, and premultiply.
        let half = palette_compose(
            Color {
                red: 200,
                green: 0,
                blue: 100,
            },
            128,
            back,
        );
        assert_eq!(
            half,
            Color {
                red: 105,
                green: 100,
                blue: 89
            }
        );
        let id: Vec<u8> = (0..=255u8).collect();
        let pm = palette_compose_gamma(
            Color {
                red: 255,
                green: 100,
                blue: 0,
            },
            Some(51),
            back,
            back_1,
            &id,
            &id,
            &id,
            true,
        );
        assert_eq!(
            pm,
            Color {
                red: 51,
                green: 20,
                blue: 0
            }
        );
    }

    fn info(color_type: u8, bit_depth: u8, width: u32) -> RowInfo {
        let channels = match color_type {
            0 | 3 => 1,
            2 => 3,
            4 => 2,
            _ => 4,
        };
        let pixel_depth = channels * bit_depth;
        RowInfo {
            width,
            rowbytes: (usize::try_from(width).unwrap() * usize::from(pixel_depth)).div_ceil(8),
            color_type,
            bit_depth,
            channels,
            pixel_depth,
        }
    }

    fn colour(r: u16, g: u16, b: u16, gray: u16) -> Color16 {
        Color16 {
            pad: 0,
            index: 0,
            red: r,
            green: g,
            blue: b,
            gray,
        }
    }

    #[test]
    fn the_composite_macros_round_like_upstream() {
        assert_eq!(composite8(255, 255, 0), 255);
        assert_eq!(composite8(0, 0, 255), 255);
        assert_eq!(composite8(100, 128, 200), 150);
        assert_eq!(composite16(65535, 65535, 0), 65535);
        assert_eq!(composite16(0, 0, 65535), 65535);
        assert_eq!(composite16(1000, 32768, 3000), 2000);
        // The macro's rounding term, 128: (7 * 164 + 128) is 1276, and
        // (1276 + (1276 >> 8)) >> 8 is 5 (with 127 it would be 4).
        assert_eq!(composite8(0, 91, 7), 5);
    }

    #[test]
    fn rgba_without_tables_blends_over_the_background() {
        let i = info(RGB_ALPHA, 8, 3);
        let mut row = [10, 20, 30, 255, 40, 50, 60, 0, 100, 100, 100, 128];
        let c = Compose {
            trans: Color16::default(),
            background: colour(200, 210, 220, 0),
            background_1: Color16::default(),
            optimize: false,
            tables: Tables::none(),
        };
        do_compose(&i, &mut row, &c);
        assert_eq!(row[..4], [10, 20, 30, 255]);
        assert_eq!(row[4..8], [200, 210, 220, 0]);
        assert_eq!(
            row[8..11],
            [
                composite8(100, 128, 200),
                composite8(100, 128, 210),
                composite8(100, 128, 220)
            ]
        );
        assert_eq!(row[11], 128);
    }

    #[test]
    fn a_transparent_colour_is_replaced_and_low_bit_gray_is_packed() {
        let c = Compose {
            trans: colour(0, 0, 0, 2),
            background: colour(0, 0, 0, 3),
            background_1: Color16::default(),
            optimize: false,
            tables: Tables::none(),
        };
        // 2 bit gray 0b10_01_10_00: the pixels equal to 2 become 3.
        let i = info(GRAY, 2, 4);
        let mut row = [0b10_01_10_00];
        do_compose(&i, &mut row, &c);
        assert_eq!(row, [0b11_01_11_00]);
        let i = info(GRAY, 1, 8);
        let c1 = Compose {
            trans: colour(0, 0, 0, 1),
            background: colour(0, 0, 0, 0),
            ..c
        };
        let mut row = [0b1010_1100];
        do_compose(&i, &mut row, &c1);
        assert_eq!(row, [0b0000_0000]);
    }

    /// The gamma path of an 8 bit gray+alpha row: opaque through the gamma
    /// table, transparent to the background, the rest composited in linear
    /// light and taken back unless `optimize`.
    #[test]
    fn gray_alpha_with_tables_takes_the_gamma_path() {
        let gamma: Vec<u8> = (0..=255u8).map(|v| v / 2).collect();
        let to_1: Vec<u8> = (0..=255u8).map(|v| v.saturating_add(1)).collect();
        let from_1: Vec<u8> = (0..=255u8).map(|v| 255 - v).collect();
        let t = Tables::new(
            Some(&gamma),
            Some(&to_1),
            Some(&from_1),
            None,
            None,
            None,
            0,
        );
        let c = Compose {
            trans: Color16::default(),
            background: colour(0, 0, 0, 7),
            background_1: colour(0, 0, 0, 9),
            optimize: false,
            tables: t,
        };
        let i = info(GRAY_ALPHA, 8, 3);
        let mut row = [100, 255, 100, 0, 100, 128];
        do_compose(&i, &mut row, &c);
        let w = composite8(101, 128, 9);
        assert_eq!(row, [50, 255, 7, 0, 255 - w, 128]);
        let mut row = [100, 128];
        do_compose(
            &info(GRAY_ALPHA, 8, 1),
            &mut row,
            &Compose {
                optimize: true,
                ..c
            },
        );
        assert_eq!(row, [w, 128]);
        // A short table is dropped: the row takes the path without gamma.
        let short = [0u8; 10];
        let t = Tables::new(
            Some(&short),
            Some(&to_1),
            Some(&from_1),
            None,
            None,
            None,
            0,
        );
        let mut row = [100, 255];
        do_compose(
            &info(GRAY_ALPHA, 8, 1),
            &mut row,
            &Compose { tables: t, ..c },
        );
        assert_eq!(row, [100, 255]);
    }

    /// A 16 bit RGB row through a 16 bit table at shift 8 (one subtable,
    /// indexed by the high byte), and the tRNS colour replaced.
    #[test]
    fn rgb16_with_a_table_and_a_transparent_colour() {
        let table: Vec<u16> = (0..256u16).map(|h| h * 2).collect();
        let t = Tables::new(None, None, None, Some(&table), None, None, 8);
        let c = Compose {
            trans: colour(0x0102, 0x0304, 0x0506, 0),
            background: colour(0xa1a2, 0xb1b2, 0xc1c2, 0),
            background_1: Color16::default(),
            optimize: false,
            tables: t,
        };
        let i = info(RGB, 16, 2);
        let mut row = [1, 2, 3, 4, 5, 6, 0x10, 0xff, 0x20, 0, 0x30, 1];
        do_compose(&i, &mut row, &c);
        assert_eq!(
            row,
            [
                0xa1, 0xa2, 0xb1, 0xb2, 0xc1, 0xc2, 0, 0x20, 0, 0x40, 0, 0x60
            ]
        );
    }
    #[test]
    fn default_coefficients_follow_the_primaries() {
        assert_eq!(default_coefficients(None), Ok(Some((6968, 23434))));
        let srgb = crate::info::Chromaticities {
            white_x: 31270,
            white_y: 32900,
            red_x: 64000,
            red_y: 33000,
            green_x: 30000,
            green_y: 60000,
            blue_x: 15000,
            blue_y: 6000,
        };
        let (r, g) = default_coefficients(Some(&srgb)).unwrap().unwrap();
        // Close to the Rec. 709 luma weights, and the blue one is the rest.
        assert!((6900..7100).contains(&r), "{r}");
        assert!((23300..23600).contains(&g), "{g}");
        let nonsense = crate::info::Chromaticities::default();
        assert_eq!(
            default_coefficients(Some(&nonsense)),
            Ok(Some((6968, 23434)))
        );
    }

    #[test]
    fn coefficient_pair_maps_each_outcome() {
        assert_eq!(
            coefficient_pair(Coefficients::Default),
            Ok(Some((6968, 23434)))
        );
        assert_eq!(
            coefficient_pair(Coefficients::Computed(1, 2, 32765)),
            Ok(Some((1, 2)))
        );
        assert_eq!(coefficient_pair(Coefficients::Unfit), Ok(None));
        assert_eq!(
            coefficient_pair(Coefficients::Internal),
            Err(CoefficientsInternal)
        );
    }

    #[test]
    fn rgb_to_gray_mixes_with_the_coefficients_and_keeps_gray_and_alpha() {
        let t = Tables::none();
        let mut i = info(RGB_ALPHA, 8, 2);
        let mut row = [10, 20, 30, 99, 50, 50, 50, 77, 0, 0, 0, 0, 0, 0, 0, 0];
        let found = do_rgb_to_gray(&mut i, &mut row, 16384, 8192, &t);
        assert!(found);
        // (16384 * 10 + 8192 * 20 + 8192 * 30) >> 15 = 17.
        assert_eq!(row[..4], [17, 99, 50, 77]);
        assert_eq!(
            (i.color_type, i.channels, i.pixel_depth, i.rowbytes),
            (GRAY_ALPHA, 2, 16, 4)
        );
        let mut i = info(RGB, 16, 1);
        let mut row = [0x12, 0x34, 0x12, 0x34, 0x12, 0x34, 0, 0];
        assert!(!do_rgb_to_gray(&mut i, &mut row, 6968, 23434, &t));
        assert_eq!(row[..2], [0x12, 0x34]);
        assert_eq!((i.color_type, i.rowbytes), (GRAY, 2));
        let mut i = info(GRAY, 8, 1);
        assert!(!do_rgb_to_gray(&mut i, &mut [1], 1, 1, &t));
        assert_eq!(i.channels, 1);
        // Coefficients past 32768, which the setter never makes, are left.
        let mut i = info(RGB, 8, 1);
        let mut row = [1, 2, 3];
        assert!(!do_rgb_to_gray(&mut i, &mut row, 30000, 3000, &t));
        assert_eq!((row, i.color_type), ([1, 2, 3], RGB));
    }

    #[test]
    fn encode_alpha_maps_only_the_alpha_samples() {
        let table: Vec<u8> = (0..=255u8).map(|v| 255 - v).collect();
        let t = Tables::new(None, None, Some(&table), None, None, None, 0);
        let i = info(RGB_ALPHA, 8, 2);
        let mut row = [1, 2, 3, 4, 5, 6, 7, 8];
        assert!(do_encode_alpha(&i, &mut row, &t));
        assert_eq!(row, [1, 2, 3, 251, 5, 6, 7, 247]);
        let i = info(RGB, 8, 2);
        let mut row = [1; 6];
        assert!(!do_encode_alpha(&i, &mut row, &t));
        assert_eq!(row, [1; 6]);
        let i = info(GRAY_ALPHA, 8, 1);
        assert!(!do_encode_alpha(&i, &mut [0, 0], &Tables::none()));
    }

    #[test]
    fn user_coefficients_are_the_fences() {
        // The fence's earlier test and scaling in set_rgb_to_gray_fixed.
        let c_pair = |red: i32, green: i32| {
            if red >= 0 && green >= 0 && i64::from(red) + i64::from(green) <= 100_000 {
                let scale = |v: i32| u16::try_from(u64::from(v.unsigned_abs()) * 32768 / 100_000);
                Some((scale(red).unwrap_or(0), scale(green).unwrap_or(0)))
            } else {
                None
            }
        };
        let check = |red: i32, green: i32| {
            let r = user_coefficients(red, green);
            assert_eq!(r, c_pair(red, green), "{red} {green}");
            if let Some((rc, gc)) = r {
                assert!(u32::from(rc) + u32::from(gc) <= 32768, "{red} {green}");
            }
        };
        // Every red with the largest green it allows, and one more.
        for red in 0..=100_000 {
            check(red, 100_000 - red);
            check(red, 100_001 - red);
        }
        let edges = [
            i32::MIN,
            -100_000,
            -1,
            0,
            1,
            3,
            50_000,
            99_999,
            100_000,
            100_001,
            i32::MAX,
        ];
        for red in (0..=100_000).step_by(997).chain(edges) {
            for green in (0..=100_000).step_by(991).chain(edges) {
                check(red, green);
            }
        }
    }
}
