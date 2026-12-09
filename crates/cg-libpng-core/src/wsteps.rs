//! `png_do_write_transformations` (pngwtran.c) after the user transform,
//! and the rest of `png_write_row`'s row chain before the filter
//! (pngwrite.c): each step a verified core function under its flag, in
//! upstream's order. The fence runs the user transform, reads the struct's
//! values into `WriteSteps`, and raises "internal write transform logic
//! error" when `write_row_steps` reports a depth other than the one the
//! rows were planned for.
//!
//! Verified (verus/theorems/WS2.md): the row keeps its length; the depth
//! verdict is the transformed depth against the planned one, and on a
//! refusal neither the intrapixel step nor the palette check runs; the
//! row and its `RowInfo` are the nine steps' chain (`spec_write_row`:
//! each step related by its callee's `ensures` when its flag is set and
//! unchanged when not), then the intrapixel step's when it runs; the
//! largest palette index changes only under WG1's `write_palette_check`,
//! as `palette::largest_index` says; and nothing indexes out of bounds or
//! overflows.

use vstd::prelude::*;

use crate::ihdr::{INTRAPIXEL_DIFFERENCING, MNG_FILTER_64};
use crate::info::Color8;
#[cfg(verus_keep_ghost)]
use crate::interlace::spec_rowbytes;
use crate::palette;
use crate::rtran::flag;
use crate::transform::{self, RowInfo};
#[cfg(verus_keep_ghost)]
use crate::transform::{
    spec_alpha_inverted, spec_alpha_pixel, spec_bgr, spec_bgr_pixel, spec_intra_at, spec_intra_px,
    spec_inverts, spec_min, spec_packswap, spec_row_bytes, spec_sample, spec_sample_bytes,
    spec_strip_count, spec_strip_kept, spec_strip_pixel, spec_stripped, spec_strips,
};
use crate::wset::write_palette_check;
use crate::wtran;
#[cfg(verus_keep_ghost)]
use crate::wtran::{
    spec_handled, spec_packed, spec_refused, spec_rotated_left, spec_sig, spec_write_alpha_pixels,
};

verus! {

/// A row `r` with description `a` and what a step left, `q` and `b`.
/// A step that did not run left both as they were.
pub open spec fn spec_kept(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    b == a && q == r
}

/// `wtran::strip_filler`'s ensures (RT3).
pub open spec fn spec_strip_step(
    filler_after: bool,
    a: RowInfo,
    r: Seq<u8>,
    b: RowInfo,
    q: Seq<u8>,
) -> bool {
    &&& q.len() == r.len()
    &&& !spec_strips(a, r.len() as int) ==> spec_kept(a, r, b, q)
    &&& spec_strips(a, r.len() as int) ==> ({
        let px = spec_strip_pixel(a.channels, a.bit_depth);
        let kept = spec_strip_kept(a.channels, a.bit_depth);
        let m = spec_strip_count(a.rowbytes as int, px, kept, !filler_after);
        &&& forall|j: int|
            0 <= j < r.len() ==> #[trigger] q[j] == spec_stripped(r, px, kept, !filler_after, m, j)
        &&& b.rowbytes == m * kept
        &&& b.channels == a.channels - 1
        &&& b.pixel_depth == a.bit_depth * b.channels
        &&& b.color_type == if a.color_type == 4 && a.channels == 2 {
            0
        } else if a.color_type == 6 && a.channels == 4 {
            2
        } else {
            a.color_type
        }
        &&& b.width == a.width
        &&& b.bit_depth == a.bit_depth
    })
}

/// `transform::packswap`'s ensures (RT1).
pub open spec fn spec_packswap_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    &&& b == a
    &&& q.len() == r.len()
    &&& forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == if i < a.rowbytes && (a.bit_depth == 1
            || a.bit_depth == 2 || a.bit_depth == 4) {
            spec_packswap(a.bit_depth, r[i])
        } else {
            r[i]
        }
}

/// `wtran::pack`'s ensures (WI1), packing to `bit_depth`.
pub open spec fn spec_pack_step(bit_depth: u8, a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    let low = bit_depth == 1 || bit_depth == 2 || bit_depth == 4;
    let packs = a.bit_depth == 8 && a.channels == 1 && !(low && r.len() < a.width);
    &&& q.len() == r.len()
    &&& !packs ==> spec_kept(a, r, b, q)
    &&& packs ==> b.width == a.width && b.color_type == a.color_type && b.channels == 1
        && b.bit_depth == bit_depth && b.pixel_depth == bit_depth && b.rowbytes
        == spec_row_bytes(bit_depth as int, a.width as int)
    &&& !low ==> q == r
    &&& forall|i: int|
        spec_rowbytes(bit_depth as int, a.width as int) <= i < r.len() ==> #[trigger] q[i] == r[i]
    &&& a.bit_depth == 8 && a.channels == 1 && low && a.width <= r.len() ==> forall|j: int|
        0 <= j < a.width ==> #[trigger] spec_sample(q, j, bit_depth) == spec_packed(
            r[j],
            bit_depth,
        )
}

/// `transform::swap`'s ensures (RT1).
pub open spec fn spec_swap_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    &&& b == a
    &&& q.len() == r.len()
    &&& a.bit_depth != 16 ==> q == r
    &&& a.bit_depth == 16 ==> forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == if i < 2 * spec_min(
            (a.width * a.channels) % 0x1_0000_0000,
            r.len() as int / 2,
        ) {
            r[if i % 2 == 0 {
                i + 1
            } else {
                i - 1
            }]
        } else {
            r[i]
        }
}

/// `wtran::shift`'s ensures (WT2), with the significant bits `sig_bit`.
pub open spec fn spec_shift_step(sig_bit: Color8, a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    &&& b == a
    &&& q.len() == r.len()
    &&& a.color_type == 3 ==> q == r
    &&& a.bit_depth > 0 && spec_refused(a.color_type, a.bit_depth, spec_sig(sig_bit)) ==> q == r
    &&& forall|i: int|
        spec_handled(a.color_type, a.bit_depth, a.width, a.rowbytes, r.len() as int) <= i
            < r.len() ==> q[i] == r[i]
}

/// `wtran::write_swap_alpha`'s ensures (WT2).
pub open spec fn spec_swap_alpha_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    let px = spec_alpha_pixel(a.color_type, a.bit_depth);
    &&& b == a
    &&& q.len() == r.len()
    &&& px == 0 ==> q == r
    &&& px != 0 ==> forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == spec_rotated_left(
            r,
            px,
            spec_sample_bytes(a.bit_depth),
            spec_write_alpha_pixels(a.width, r.len() as int, px),
            i,
        )
}

/// `wtran::write_invert_alpha`'s ensures (WT2).
pub open spec fn spec_invert_alpha_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    let px = spec_alpha_pixel(a.color_type, a.bit_depth);
    &&& b == a
    &&& q.len() == r.len()
    &&& px == 0 ==> q == r
    &&& px != 0 ==> forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == spec_alpha_inverted(
            r,
            px,
            spec_sample_bytes(a.bit_depth),
            spec_write_alpha_pixels(a.width, r.len() as int, px),
            i,
        )
}

/// `transform::bgr`'s ensures (RT2).
pub open spec fn spec_bgr_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    let px = spec_bgr_pixel(a.color_type, a.bit_depth);
    &&& b == a
    &&& q.len() == r.len()
    &&& px == 0 ==> q == r
    &&& px != 0 ==> forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == spec_bgr(
            r,
            px,
            spec_sample_bytes(a.bit_depth),
            spec_min(a.width as int, r.len() as int / px),
            i,
        )
}

/// `transform::invert`'s ensures (RT1).
pub open spec fn spec_invert_step(a: RowInfo, r: Seq<u8>, b: RowInfo, q: Seq<u8>) -> bool {
    &&& b == a
    &&& q.len() == r.len()
    &&& forall|i: int|
        0 <= i < r.len() ==> #[trigger] q[i] == if i < a.rowbytes && spec_inverts(
            a.color_type,
            a.bit_depth,
            i,
        ) {
            !r[i]
        } else {
            r[i]
        }
}

/// `transform::intrapixel`'s ensures (RT6) for the write side's
/// differencing over the row described by `a`.
pub open spec fn spec_intrapixel_step(a: RowInfo, r: Seq<u8>, q: Seq<u8>) -> bool {
    let px = spec_intra_px(a.color_type, a.bit_depth);
    &&& q.len() == r.len()
    &&& px == 0 ==> q == r
    &&& px != 0 ==> ({
        let n = spec_min(a.width as int, r.len() as int / px);
        forall|t: int|
            0 <= t < r.len() ==> #[trigger] q[t] == if t < n * px {
                spec_intra_at(r, (t / px) * px, px, false, t % px)
            } else {
                r[t]
            }
    })
}

/// The built-in steps' chain: `st` holds the row and its description
/// before the first step and after each of the nine, and each pair is
/// related by its step's relation when its flag is set and by
/// [`spec_kept`] when it is not, in upstream's order.
pub open spec fn spec_transforms(s: WriteSteps, st: Seq<(RowInfo, Seq<u8>)>) -> bool {
    let f = s.flags;
    &&& st.len() == 10
    &&& if f & flag::FILLER != 0 {
        spec_strip_step(s.filler_after, st[0].0, st[0].1, st[1].0, st[1].1)
    } else {
        spec_kept(st[0].0, st[0].1, st[1].0, st[1].1)
    }
    &&& if f & flag::PACKSWAP != 0 {
        spec_packswap_step(st[1].0, st[1].1, st[2].0, st[2].1)
    } else {
        spec_kept(st[1].0, st[1].1, st[2].0, st[2].1)
    }
    &&& if f & flag::PACK != 0 {
        spec_pack_step(s.bit_depth, st[2].0, st[2].1, st[3].0, st[3].1)
    } else {
        spec_kept(st[2].0, st[2].1, st[3].0, st[3].1)
    }
    &&& if f & flag::SWAP_BYTES != 0 {
        spec_swap_step(st[3].0, st[3].1, st[4].0, st[4].1)
    } else {
        spec_kept(st[3].0, st[3].1, st[4].0, st[4].1)
    }
    &&& if f & flag::SHIFT != 0 {
        spec_shift_step(s.shift, st[4].0, st[4].1, st[5].0, st[5].1)
    } else {
        spec_kept(st[4].0, st[4].1, st[5].0, st[5].1)
    }
    &&& if f & flag::SWAP_ALPHA != 0 {
        spec_swap_alpha_step(st[5].0, st[5].1, st[6].0, st[6].1)
    } else {
        spec_kept(st[5].0, st[5].1, st[6].0, st[6].1)
    }
    &&& if f & flag::INVERT_ALPHA != 0 {
        spec_invert_alpha_step(st[6].0, st[6].1, st[7].0, st[7].1)
    } else {
        spec_kept(st[6].0, st[6].1, st[7].0, st[7].1)
    }
    &&& if f & flag::BGR != 0 {
        spec_bgr_step(st[7].0, st[7].1, st[8].0, st[8].1)
    } else {
        spec_kept(st[7].0, st[7].1, st[8].0, st[8].1)
    }
    &&& if f & flag::INVERT_MONO != 0 {
        spec_invert_step(st[8].0, st[8].1, st[9].0, st[9].1)
    } else {
        spec_kept(st[8].0, st[8].1, st[9].0, st[9].1)
    }
}

/// `write_row_steps`' row chain from (`a`, `r`) to (`b`, `q`) with
/// verdict `ok`: the built-in steps' chain `st` from (`a`, `r`) ends at
/// `b`, the description the call leaves; on a refused depth the row is
/// that chain's last row, and on an accepted one it is that row after the
/// intrapixel step when MNG filtering is on and as it was when it is off.
pub open spec fn spec_write_row(
    s: WriteSteps,
    a: RowInfo,
    r: Seq<u8>,
    st: Seq<(RowInfo, Seq<u8>)>,
    b: RowInfo,
    q: Seq<u8>,
    ok: bool,
) -> bool {
    let intra = s.mng_features_permitted & MNG_FILTER_64 != 0 && s.filter_method
        == INTRAPIXEL_DIFFERENCING;
    &&& spec_transforms(s, st)
    &&& st[0] == (a, r)
    &&& st[9].0 == b
    &&& (!ok || !intra) ==> q == st[9].1
    &&& ok && intra ==> spec_intrapixel_step(b, st[9].1, q)
}

/// The write struct's values the row chain consults, read by the fence.
pub struct WriteSteps {
    /// `transformations`.
    pub flags: u32,
    /// `PNG_FLAG_FILLER_AFTER`: the filler follows the pixel's samples.
    pub filler_after: bool,
    /// The image's bit depth (the IHDR's), which `pack` packs to.
    pub bit_depth: u8,
    /// `shift`: the significant bits `png_set_shift` gave.
    pub shift: Color8,
    /// `mng_features_permitted`.
    pub mng_features_permitted: u32,
    /// The IHDR's filter method.
    pub filter_method: u8,
    /// `num_palette`.
    pub num_palette: u16,
    /// `pixel_depth`: the depth the rows were planned for.
    pub pixel_depth: u8,
}

/// `png_write_row`'s steps after the user transform, in upstream's order:
/// the built-in transforms each under its flag (strip filler, packswap,
/// pack, swap bytes, shift, swap alpha, invert alpha, BGR, invert mono),
/// the depth check, the MNG intrapixel differencing and the palette index
/// check. The result is false when the depth check fails; the fence then
/// raises, and the steps after the check have not run.
///
/// Verified (verus/theorems/WS2.md).
pub fn write_row_steps(
    info: &mut RowInfo,
    row: &mut [u8],
    s: &WriteSteps,
    num_palette_max: &mut i32,
) -> (r: bool)
    ensures
        final(row)@.len() == old(row)@.len(),
        r == (final(info).pixel_depth == s.pixel_depth),
        !r ==> *final(num_palette_max) == *old(num_palette_max),
        *final(num_palette_max) != *old(num_palette_max) ==> *old(num_palette_max) >= 0
            && final(info).color_type == 3,
        exists|st: Seq<(RowInfo, Seq<u8>)>|
            #[trigger] spec_write_row(*s, *old(info), old(row)@, st, *final(info), final(row)@, r),
{
    let ghost a = *info;
    let ghost r0 = row@;
    let _st = steps_transforms(info, row, s);
    if info.pixel_depth != s.pixel_depth {
        assert(spec_write_row(*s, a, r0, _st@, *info, row@, false));
        return false;
    }
    if s.mng_features_permitted & MNG_FILTER_64 != 0 && s.filter_method
        == INTRAPIXEL_DIFFERENCING {
        transform::intrapixel(row, info.color_type, info.bit_depth, info.width, false);
    }
    assert(spec_write_row(*s, a, r0, _st@, *info, row@, true));
    if write_palette_check(info.color_type, *num_palette_max) {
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
    true
}

/// `png_do_write_transformations`' built-in steps, each under its flag,
/// in upstream's order.
#[inline(always)]
fn steps_transforms(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps) -> (st: Ghost<
    Seq<(RowInfo, Seq<u8>)>,
>)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_transforms(*s, st@),
        st@[0] == (*old(info), old(row)@),
        st@[9] == (*final(info), final(row)@),
{
    let ghost mut st = seq![(*info, row@)];
    step_filler(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_packswap(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_pack(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_swap(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_shift(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_swap_alpha(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_invert_alpha(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_bgr(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    step_invert(info, row, s);
    proof {
        st = st.push((*info, row@));
    }
    Ghost(st)
}

/// The filler strip under `PNG_FILLER`.
#[inline(always)]
fn step_filler(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::FILLER != 0 {
            spec_strip_step(s.filler_after, *old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::FILLER != 0 {
        wtran::strip_filler(info, row, s.filler_after);
    }
}

/// The packswap under `PNG_PACKSWAP`.
#[inline(always)]
fn step_packswap(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::PACKSWAP != 0 {
            spec_packswap_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::PACKSWAP != 0 {
        transform::packswap(info, row);
    }
}

/// The pack to the IHDR's bit depth under `PNG_PACK`.
#[inline(always)]
fn step_pack(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::PACK != 0 {
            spec_pack_step(s.bit_depth, *old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::PACK != 0 {
        wtran::pack(info, row, s.bit_depth);
    }
}

/// The byte swap under `PNG_SWAP_BYTES`.
#[inline(always)]
fn step_swap(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::SWAP_BYTES != 0 {
            spec_swap_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::SWAP_BYTES != 0 {
        transform::swap(info, row);
    }
}

/// The shift to the significant bits under `PNG_SHIFT`.
#[inline(always)]
fn step_shift(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::SHIFT != 0 {
            spec_shift_step(s.shift, *old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::SHIFT != 0 {
        wtran::shift(info, row, &s.shift);
    }
}

/// The alpha swap under `PNG_SWAP_ALPHA`.
#[inline(always)]
fn step_swap_alpha(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::SWAP_ALPHA != 0 {
            spec_swap_alpha_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::SWAP_ALPHA != 0 {
        wtran::write_swap_alpha(info, row);
    }
}

/// The alpha inversion under `PNG_INVERT_ALPHA`.
#[inline(always)]
fn step_invert_alpha(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::INVERT_ALPHA != 0 {
            spec_invert_alpha_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::INVERT_ALPHA != 0 {
        wtran::write_invert_alpha(info, row);
    }
}

/// The BGR swap under `PNG_BGR`.
#[inline(always)]
fn step_bgr(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::BGR != 0 {
            spec_bgr_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::BGR != 0 {
        transform::bgr(info, row);
    }
}

/// The gray inversion under `PNG_INVERT_MONO`.
#[inline(always)]
fn step_invert(info: &mut RowInfo, row: &mut [u8], s: &WriteSteps)
    ensures
        final(row)@.len() == old(row)@.len(),
        if s.flags & flag::INVERT_MONO != 0 {
            spec_invert_step(*old(info), old(row)@, *final(info), final(row)@)
        } else {
            spec_kept(*old(info), old(row)@, *final(info), final(row)@)
        },
{
    if s.flags & flag::INVERT_MONO != 0 {
        transform::invert(info, row);
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    /// The fence's chain before WS2 (`do_write_transformations` after the
    /// user transform, then `png_write_row`'s depth check, intrapixel step
    /// and palette check), over the same values: `None` for the depth
    /// check's raise.
    fn fence_chain(
        info: &mut RowInfo,
        row: &mut [u8],
        s: &WriteSteps,
        num_palette_max: &mut i32,
    ) -> Option<()> {
        let flags = s.flags;
        if flags != 0 {
            if flags & flag::FILLER != 0 {
                wtran::strip_filler(info, row, s.filler_after);
            }
            if flags & flag::PACKSWAP != 0 {
                transform::packswap(info, row);
            }
            if flags & flag::PACK != 0 {
                wtran::pack(info, row, s.bit_depth);
            }
            if flags & flag::SWAP_BYTES != 0 {
                transform::swap(info, row);
            }
            if flags & flag::SHIFT != 0 {
                wtran::shift(info, row, &s.shift);
            }
            if flags & flag::SWAP_ALPHA != 0 {
                wtran::write_swap_alpha(info, row);
            }
            if flags & flag::INVERT_ALPHA != 0 {
                wtran::write_invert_alpha(info, row);
            }
            if flags & flag::BGR != 0 {
                transform::bgr(info, row);
            }
            if flags & flag::INVERT_MONO != 0 {
                transform::invert(info, row);
            }
        }
        if s.pixel_depth != info.pixel_depth {
            return None;
        }
        if s.mng_features_permitted & MNG_FILTER_64 != 0
            && s.filter_method == INTRAPIXEL_DIFFERENCING
        {
            transform::intrapixel(row, info.color_type, info.bit_depth, info.width, false);
        }
        if write_palette_check(info.color_type, *num_palette_max) {
            let n = info.rowbytes.min(row.len());
            *num_palette_max = palette::largest_index(
                *num_palette_max,
                s.num_palette,
                info.bit_depth,
                u32::from(info.pixel_depth),
                info.width,
                &row[..n],
            );
        }
        Some(())
    }

    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        /// A value below `n`, as `T`.
        fn below<T: TryFrom<u64>>(&mut self, n: usize) -> T {
            let n = u64::try_from(n).expect("fits");
            T::try_from(self.next() % n).ok().expect("fits")
        }

        /// One of `xs`.
        fn pick<T: Copy>(&mut self, xs: &[T]) -> T {
            xs[self.below::<usize>(xs.len())]
        }

        /// True once in `n`.
        fn one_in(&mut self, n: usize) -> bool {
            self.below::<usize>(n) == 0
        }
    }

    /// The flags the chain reads, and some it does not.
    const FLAGS: [u32; 11] = [
        flag::FILLER,
        flag::PACKSWAP,
        flag::PACK,
        flag::SWAP_BYTES,
        flag::SHIFT,
        flag::SWAP_ALPHA,
        flag::INVERT_ALPHA,
        flag::BGR,
        flag::INVERT_MONO,
        flag::USER_TRANSFORM,
        0x40,
    ];

    /// The fence's earlier chain and `write_row_steps` agree on the row,
    /// its description, the depth verdict and the largest palette index,
    /// over pseudo-random rows, shapes, flags and settings.
    #[test]
    fn write_row_steps_is_the_fences() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        let shapes: [(u8, &[u8], u8); 5] = [
            (0, &[1, 2, 4, 8, 16], 1),
            (2, &[8, 16], 3),
            (3, &[1, 2, 4, 8], 1),
            (4, &[8, 16], 2),
            (6, &[8, 16], 4),
        ];
        for _ in 0..100_000 {
            let (color_type, depths, base_channels) = rng.pick(&shapes);
            let bit_depth = rng.pick(depths);
            // A filler the application adds, for 8 and 16 bit gray and RGB.
            let filler = (color_type == 0 || color_type == 2) && bit_depth >= 8 && rng.one_in(2);
            let channels = base_channels + u8::from(filler);
            // The application's depth: 8 bit samples for a packed image.
            let usr_depth = if rng.one_in(3) && bit_depth < 8 {
                8
            } else {
                bit_depth
            };
            let pixel_depth = usr_depth * channels;
            let width = 1 + rng.below::<u32>(40);
            let columns = usize::try_from(width).expect("fits");
            let rowbytes = (columns * usize::from(pixel_depth)).div_ceil(8);
            let mut info = RowInfo {
                width,
                rowbytes,
                color_type,
                bit_depth: usr_depth,
                channels,
                pixel_depth,
            };
            let mut flags = 0;
            for f in FLAGS {
                if rng.one_in(3) {
                    flags |= f;
                }
            }
            let s = WriteSteps {
                flags,
                filler_after: rng.one_in(2),
                bit_depth,
                shift: Color8 {
                    red: rng.below(18),
                    green: rng.below(18),
                    blue: rng.below(18),
                    gray: rng.below(18),
                    alpha: rng.below(18),
                },
                mng_features_permitted: rng.pick(&[0, 4, 5, 1]),
                filter_method: rng.pick(&[0, 64, 1]),
                num_palette: rng.below(260),
                pixel_depth: rng.pick(&[bit_depth * base_channels, pixel_depth, 8, 16]),
            };
            let len = rowbytes + rng.below::<usize>(3);
            let row: Vec<u8> = (0..len).map(|_| rng.below(256)).collect();
            let max = rng.pick(&[-1, 0, 3, 255]);
            let (mut info2, mut row2, mut max2) = (info, row.clone(), max);
            let mut row1 = row;
            let mut max1 = max;
            let want = fence_chain(&mut info, &mut row1, &s, &mut max1);
            let got = write_row_steps(&mut info2, &mut row2, &s, &mut max2);
            assert_eq!(want.is_some(), got, "flags {flags:#x} {info:?}");
            assert_eq!(info, info2);
            if got {
                assert_eq!(row1, row2);
                assert_eq!(max1, max2);
            }
        }
    }

    /// A depth other than the planned one is refused before the intrapixel
    /// step and the palette check: neither the row nor the index changes.
    #[test]
    fn a_refused_depth_runs_no_later_step() {
        let s = WriteSteps {
            flags: 0,
            filler_after: false,
            bit_depth: 8,
            shift: Color8::default(),
            mng_features_permitted: MNG_FILTER_64,
            filter_method: INTRAPIXEL_DIFFERENCING,
            num_palette: 2,
            pixel_depth: 16,
        };
        let mut info = RowInfo {
            width: 2,
            rowbytes: 2,
            color_type: 3,
            bit_depth: 8,
            channels: 1,
            pixel_depth: 8,
        };
        let mut row = [9u8, 1];
        let mut max = 0;
        assert!(!write_row_steps(&mut info, &mut row, &s, &mut max));
        assert_eq!((row, max), ([9, 1], 0));
        let s = WriteSteps {
            pixel_depth: 8,
            ..s
        };
        assert!(write_row_steps(&mut info, &mut row, &s, &mut max));
        assert_eq!(max, 9);
    }
}
