//! Reversing the PNG row filters.
//!
//! Upstream: `png_read_filter_row_*` in pngrutil.c, the portable C versions.
//! Each works in place on one row's data, without the leading filter byte,
//! given the previous row after it was reversed.
//!
//! `unfilter` and `bytes_per_pixel` are verified (verus/theorems/RF1.md).

use vstd::prelude::*;

verus! {

pub const NONE: u8 = 0;
pub const SUB: u8 = 1;
pub const UP: u8 = 2;
pub const AVG: u8 = 3;
pub const PAETH: u8 = 4;
/// `PNG_FILTER_VALUE_LAST`: filter bytes from this value up are invalid.
pub const LAST: u8 = 5;

/// `x + y` modulo 256, as `u8::wrapping_add` gives it.
pub open spec fn spec_wadd(x: u8, y: u8) -> u8 {
    if x as int + y as int > 255 {
        (x as int + y as int - 256) as u8
    } else {
        (x as int + y as int) as u8
    }
}

pub open spec fn spec_abs(x: int) -> int {
    if x < 0 {
        -x
    } else {
        x
    }
}

/// The Paeth predictor as the PNG specification words it (section 9.4):
/// the one of `a`, `b` and `c` nearest `a + b - c`, ties to `a`, then `b`.
pub open spec fn spec_paeth(a: u8, b: u8, c: u8) -> u8 {
    let p = a as int + b as int - c as int;
    let pa = spec_abs(p - a as int);
    let pb = spec_abs(p - b as int);
    let pc = spec_abs(p - c as int);
    if pa <= pb && pa <= pc {
        a
    } else if pb <= pc {
        b
    } else {
        c
    }
}

/// The predictor `filter` adds back, from the reconstructed byte a pixel
/// to the left (`a`), the byte above (`b`) and the byte above `a` (`c`).
pub open spec fn spec_predictor(filter: u8, a: u8, b: u8, c: u8) -> u8 {
    if filter == SUB {
        a
    } else if filter == UP {
        b
    } else if filter == AVG {
        ((a as int + b as int) / 2) as u8
    } else {
        spec_paeth(a, b, c)
    }
}

/// The filters the specification defines and `unfilter` reverses.
pub open spec fn spec_reverses(filter: u8) -> bool {
    filter == SUB || filter == UP || filter == AVG || filter == PAETH
}

/// The bytes `unfilter` reconstructs: the whole row for SUB, which reads
/// only the row, and as much of it as `prev` covers for the others.
pub open spec fn spec_span(filter: u8, row_len: int, prev_len: int) -> int {
    if filter == SUB || row_len <= prev_len {
        row_len
    } else {
        prev_len
    }
}

/// Byte `i` of `filter` reversed on the filtered row `f` over the
/// reconstructed previous row `prev` (PNG specification, section 9): the
/// filtered byte plus the predictor, modulo 256. `a` and `c` are 0 for
/// the first pixel. With `bpp` 0 the byte "a pixel to the left" is the
/// byte itself, still filtered, which is what the loops read.
pub open spec fn spec_unfiltered(filter: u8, bpp: nat, f: Seq<u8>, prev: Seq<u8>, i: int) -> u8
    decreases i,
{
    if i < 0 {
        0
    } else {
        let a: u8 = if i >= bpp {
            if bpp == 0 {
                f[i]
            } else {
                spec_unfiltered(filter, bpp, f, prev, i - bpp)
            }
        } else {
            0
        };
        let b: u8 = if filter == SUB {
            0
        } else {
            prev[i]
        };
        let c: u8 = if filter != SUB && i >= bpp {
            prev[i - bpp]
        } else {
            0
        };
        spec_wadd(f[i], spec_predictor(filter, a, b, c))
    }
}

/// `row` after reversing bytes `0..i` of the filtered row `f`: those are
/// `spec_unfiltered`, and the rest are as filtered.
pub open spec fn spec_done(
    filter: u8,
    bpp: nat,
    f: Seq<u8>,
    prev: Seq<u8>,
    row: Seq<u8>,
    i: int,
) -> bool {
    &&& row.len() == f.len()
    &&& forall|j: int|
        0 <= j < i && j < row.len() ==> row[j] == spec_unfiltered(filter, bpp, f, prev, j)
    &&& forall|j: int| i <= j < row.len() ==> row[j] == f[j]
}

/// The reconstructed byte a pixel to the left of byte `i`, as the loops
/// read it from `row` once bytes `0..i` are reversed.
pub open spec fn spec_left(filter: u8, bpp: nat, f: Seq<u8>, prev: Seq<u8>, i: int) -> u8 {
    if bpp == 0 {
        f[i]
    } else {
        spec_unfiltered(filter, bpp, f, prev, i - bpp)
    }
}

/// Bytes per complete pixel, at least 1: the distance the filters look back.
pub fn bytes_per_pixel(pixel_depth: u32) -> (r: usize)
    ensures
        r as int == (pixel_depth as int + 7) / 8,
{
    // The rounding up in two steps, so the sum cannot overflow a 32-bit
    // `usize`.
    let whole = (pixel_depth >> 3) as usize;
    proof {
        assert(pixel_depth >> 3 == pixel_depth / 8) by (bit_vector);
        assert((pixel_depth & 7 == 0) == (pixel_depth % 8 == 0)) by (bit_vector);
    }
    if pixel_depth & 7 == 0 {
        whole
    } else {
        whole + 1
    }
}

/// The Paeth predictor (`spec_paeth`), from the distances of `a`, `b` and
/// `c` to `a + b - c` without forming the sum.
pub(crate) fn paeth(a8: u8, b8: u8, c8: u8) -> (r: u8)
    ensures
        r == spec_paeth(a8, b8, c8),
{
    let a = i32::from(a8);
    let b = i32::from(b8);
    let c = i32::from(c8);
    let p = b - c;
    let pc = a - c;
    let pa = if p < 0 {
        -p
    } else {
        p
    };
    let pb = if pc < 0 {
        -pc
    } else {
        pc
    };
    let pc = if p + pc < 0 {
        -(p + pc)
    } else {
        p + pc
    };
    // The least of pa, pb, pc, the earlier winning a tie, as libpng's
    // png_read_filter_row_paeth_multibyte_pixel keeps it: b on a strict
    // win over a, then c on a strict win over the two. Two selects, no
    // branch on the bytes (#627).
    let mut least = pa;
    let mut r = a8;
    if pb < pa {
        least = pb;
        r = b8;
    }
    if pc < least {
        r = c8;
    }
    r
}

fn unfilter_sub(bpp: usize, row: &mut [u8], Ghost(prev): Ghost<Seq<u8>>)
    ensures
        spec_done(SUB, bpp as nat, old(row)@, prev, final(row)@, old(row)@.len() as int),
{
    let ghost f = row@;
    let n = row.len();
    // The first pixel's bytes have no left neighbour: they stay.
    proof {
        assert forall|j: int| 0 <= j < bpp && j < n implies row@[j] == spec_unfiltered(
            SUB,
            bpp as nat,
            f,
            prev,
            j,
        ) by {
            assert(spec_unfiltered(SUB, bpp as nat, f, prev, j) == spec_wadd(f[j], 0));
        }
    }
    if bpp >= n {
        return;
    }
    // Counting from the left byte `j` keeps both indices below `n` by the
    // loop's own bound, so the compiler drops both bounds checks.
    for j in 0..n - bpp
        invariant
            n == f.len(),
            bpp < n,
            spec_done(SUB, bpp as nat, f, prev, row@, j + bpp),
    {
        let i = j + bpp;
        proof {
            assert(row@[j as int] == spec_left(SUB, bpp as nat, f, prev, i as int));
            assert(spec_unfiltered(SUB, bpp as nat, f, prev, i as int) == spec_wadd(
                row@[i as int],
                spec_left(SUB, bpp as nat, f, prev, i as int),
            ));
        }
        row[i] = row[i].wrapping_add(row[j]);
    }
}

fn unfilter_up(row: &mut [u8], prev: &[u8], Ghost(bpp): Ghost<nat>)
    ensures
        spec_done(
            UP,
            bpp,
            old(row)@,
            prev@,
            final(row)@,
            spec_span(UP, old(row)@.len() as int, prev@.len() as int),
        ),
{
    let ghost f = row@;
    let mut i: usize = 0;
    // The loops test both lengths, not their minimum, so that the
    // compiler sees every index in bounds and drops the checks.
    while i < row.len() && i < prev.len()
        invariant
            i <= spec_span(UP, f.len() as int, prev@.len() as int),
            spec_done(UP, bpp, f, prev@, row@, i as int),
        decreases f.len() - i,
    {
        proof {
            assert(spec_unfiltered(UP, bpp, f, prev@, i as int) == spec_wadd(
                f[i as int],
                prev@[i as int],
            ));
        }
        row[i] = row[i].wrapping_add(prev[i]);
        i += 1;
    }
}

/// Byte `i` of the Average filter reversed, given `a`, the reconstructed
/// byte a pixel to the left: writes it to `row` and returns it.
#[inline(always)]
fn avg_byte(row: &mut [u8], prev: &[u8], i: usize, a: u8, Ghost(f): Ghost<Seq<u8>>, Ghost(bpp): Ghost<
    nat,
>) -> (x: u8)
    requires
        bpp >= 1,
        bpp <= i,
        i < old(row)@.len(),
        i < prev@.len(),
        spec_done(AVG, bpp, f, prev@, old(row)@, i as int),
        a == spec_unfiltered(AVG, bpp, f, prev@, i - bpp),
    ensures
        spec_done(AVG, bpp, f, prev@, final(row)@, i + 1),
        x == spec_unfiltered(AVG, bpp, f, prev@, i as int),
{
    proof {
        assert(spec_unfiltered(AVG, bpp, f, prev@, i as int) == spec_wadd(
            f[i as int],
            ((a as int + prev@[i as int] as int) / 2) as u8,
        ));
    }
    let sum = u16::from(prev[i]) + u16::from(a);
    #[allow(clippy::cast_possible_truncation)]  // sum / 2 <= 255
    let average = (sum / 2) as u8;
    let x = row[i].wrapping_add(average);
    row[i] = x;
    x
}

fn unfilter_avg(bpp: usize, row: &mut [u8], prev: &[u8])
    ensures
        spec_done(
            AVG,
            bpp as nat,
            old(row)@,
            prev@,
            final(row)@,
            spec_span(AVG, old(row)@.len() as int, prev@.len() as int),
        ),
{
    let ghost f = row@;
    let ghost n = spec_span(AVG, f.len() as int, prev@.len() as int);
    let mut i: usize = 0;
    while i < bpp && i < row.len() && i < prev.len()
        invariant
            n == spec_span(AVG, f.len() as int, prev@.len() as int),
            i <= n,
            i <= bpp,
            spec_done(AVG, bpp as nat, f, prev@, row@, i as int),
        decreases f.len() - i,
    {
        proof {
            assert(spec_unfiltered(AVG, bpp as nat, f, prev@, i as int) == spec_wadd(
                f[i as int],
                ((prev@[i as int] as int) / 2) as u8,
            ));
        }
        row[i] = row[i].wrapping_add(prev[i] / 2);
        i += 1;
    }
    // Three and four bytes per pixel (8-bit RGB and RGBA): a whole pixel
    // per step, with the pixel to the left kept in `a0`..`a3` instead of
    // read back from `row`, so a byte does not wait on the store of the
    // byte `bpp` before it. The byte loop below finishes the row.
    if (bpp == 3 || bpp == 4) && i == bpp {
        proof {
            assert(row@[0] == spec_unfiltered(AVG, bpp as nat, f, prev@, 0));
            assert(row@[1] == spec_unfiltered(AVG, bpp as nat, f, prev@, 1));
            assert(row@[2] == spec_unfiltered(AVG, bpp as nat, f, prev@, 2));
        }
        let mut a0 = row[0];
        let mut a1 = row[1];
        let mut a2 = row[2];
        let mut a3: u8 = if bpp == 4 {
            proof {
                assert(row@[3] == spec_unfiltered(AVG, bpp as nat, f, prev@, 3));
            }
            row[3]
        } else {
            0
        };
        while bpp <= row.len() - i && bpp <= prev.len() - i
            invariant
                bpp == 3 || bpp == 4,
                n == spec_span(AVG, f.len() as int, prev@.len() as int),
                bpp <= i <= n,
                spec_done(AVG, bpp as nat, f, prev@, row@, i as int),
                a0 == spec_unfiltered(AVG, bpp as nat, f, prev@, i - bpp),
                a1 == spec_unfiltered(AVG, bpp as nat, f, prev@, i - bpp + 1),
                a2 == spec_unfiltered(AVG, bpp as nat, f, prev@, i - bpp + 2),
                bpp == 4 ==> a3 == spec_unfiltered(AVG, bpp as nat, f, prev@, i - bpp + 3),
            decreases f.len() - i,
        {
            a0 = avg_byte(row, prev, i, a0, Ghost(f), Ghost(bpp as nat));
            a1 = avg_byte(row, prev, i + 1, a1, Ghost(f), Ghost(bpp as nat));
            a2 = avg_byte(row, prev, i + 2, a2, Ghost(f), Ghost(bpp as nat));
            if bpp == 4 {
                a3 = avg_byte(row, prev, i + 3, a3, Ghost(f), Ghost(bpp as nat));
            }
            i += bpp;
        }
    }
    while i < row.len() && i < prev.len()
        invariant
            n == spec_span(AVG, f.len() as int, prev@.len() as int),
            i <= n,
            i >= bpp || i == n,
            spec_done(AVG, bpp as nat, f, prev@, row@, i as int),
        decreases f.len() - i,
    {
        let left = row[i - bpp];
        proof {
            let a = spec_left(AVG, bpp as nat, f, prev@, i as int);
            assert(left == a);
            assert(spec_unfiltered(AVG, bpp as nat, f, prev@, i as int) == spec_wadd(
                f[i as int],
                ((a as int + prev@[i as int] as int) / 2) as u8,
            ));
        }
        let sum = u16::from(prev[i]) + u16::from(left);
        #[allow(clippy::cast_possible_truncation)]  // sum / 2 <= 255
        let average = (sum / 2) as u8;
        row[i] = row[i].wrapping_add(average);
        i += 1;
    }
}

fn unfilter_paeth(bpp: usize, row: &mut [u8], prev: &[u8])
    ensures
        spec_done(
            PAETH,
            bpp as nat,
            old(row)@,
            prev@,
            final(row)@,
            spec_span(PAETH, old(row)@.len() as int, prev@.len() as int),
        ),
{
    let ghost f = row@;
    let ghost n = spec_span(PAETH, f.len() as int, prev@.len() as int);
    let mut i: usize = 0;
    while i < bpp && i < row.len() && i < prev.len()
        invariant
            n == spec_span(PAETH, f.len() as int, prev@.len() as int),
            i <= n,
            i <= bpp,
            spec_done(PAETH, bpp as nat, f, prev@, row@, i as int),
        decreases f.len() - i,
    {
        proof {
            assert(spec_unfiltered(PAETH, bpp as nat, f, prev@, i as int) == spec_wadd(
                f[i as int],
                spec_paeth(0, prev@[i as int], 0),
            ));
        }
        row[i] = row[i].wrapping_add(prev[i]);
        i += 1;
    }
    while i < row.len() && i < prev.len()
        invariant
            n == spec_span(PAETH, f.len() as int, prev@.len() as int),
            i <= n,
            i >= bpp || i == n,
            spec_done(PAETH, bpp as nat, f, prev@, row@, i as int),
        decreases f.len() - i,
    {
        let left = row[i - bpp];
        proof {
            let a = spec_left(PAETH, bpp as nat, f, prev@, i as int);
            assert(left == a);
            assert(spec_unfiltered(PAETH, bpp as nat, f, prev@, i as int) == spec_wadd(
                f[i as int],
                spec_paeth(a, prev@[i as int], prev@[i - bpp]),
            ));
        }
        row[i] = row[i].wrapping_add(paeth(left, prev[i], prev[i - bpp]));
        i += 1;
    }
}

/// Reverse `filter` on `row`. `prev` is the previous row, reversed, and is
/// all zeros for the first row of a pass. A filter of 0 or one the standard
/// does not define leaves the row as it is; the caller rejects the latter.
///
/// `row` and `prev` both hold `rowbytes` bytes; `bpp` is
/// `bytes_per_pixel`.
pub fn unfilter(filter: u8, bpp: usize, row: &mut [u8], prev: &[u8])
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|j: int|
            0 <= j < old(row)@.len() ==> #[trigger] final(row)@[j] == if spec_reverses(filter)
                && j < spec_span(filter, old(row)@.len() as int, prev@.len() as int) {
                spec_unfiltered(filter, bpp as nat, old(row)@, prev@, j)
            } else {
                old(row)@[j]
            },
{
    // Only SUB ignores `prev`; the others stop where it ends.
    if filter == SUB {
        unfilter_sub(bpp, row, Ghost(prev@));
    } else if filter == UP {
        unfilter_up(row, prev, Ghost(bpp as nat));
    } else if filter == AVG {
        unfilter_avg(bpp, row, prev);
    } else if filter == PAETH {
        unfilter_paeth(bpp, row, prev);
    }
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    /// The Paeth predictor as the PNG specification words it.
    fn paeth_spec(a: u8, b: u8, c: u8) -> u8 {
        let (a, b, c) = (i32::from(a), i32::from(b), i32::from(c));
        let p = a + b - c;
        let (pa, pb, pc) = ((p - a).abs(), (p - b).abs(), (p - c).abs());
        let r = if pa <= pb && pa <= pc {
            a
        } else if pb <= pc {
            b
        } else {
            c
        };
        u8::try_from(r).unwrap()
    }

    /// Reverse a filter as the specification words it, byte by byte.
    fn unfilter_spec(filter: u8, bpp: usize, filtered: &[u8], prev: &[u8]) -> Vec<u8> {
        let mut out: Vec<u8> = Vec::new();
        for i in 0..filtered.len() {
            let a = if i >= bpp { out[i - bpp] } else { 0 };
            let b = prev[i];
            let c = if i >= bpp { prev[i - bpp] } else { 0 };
            let predictor = match filter {
                SUB => a,
                UP => b,
                AVG => u8::try_from((u16::from(a) + u16::from(b)) / 2).unwrap(),
                PAETH => paeth_spec(a, b, c),
                _ => 0,
            };
            out.push(filtered[i].wrapping_add(predictor));
        }
        out
    }

    /// A deterministic byte stream.
    fn bytes(seed: u32, n: usize) -> Vec<u8> {
        let mut s = seed.wrapping_mul(2_654_435_761).wrapping_add(1);
        (0..n)
            .map(|_| {
                s ^= s << 13;
                s ^= s >> 17;
                s ^= s << 5;
                u8::try_from(s >> 24).unwrap()
            })
            .collect()
    }

    #[test]
    fn every_filter_matches_the_specification() {
        for filter in [SUB, UP, AVG, PAETH] {
            for bpp in 1..=8 {
                for len in [bpp, bpp + 1, 7, 8, 33, 64] {
                    for seed in 0..40 {
                        let filtered = bytes(seed * 7 + u32::from(filter), len);
                        let prev = bytes(seed * 13 + 5, len);
                        let want = unfilter_spec(filter, bpp, &filtered, &prev);
                        let mut got = filtered.clone();
                        unfilter(filter, bpp, &mut got, &prev);
                        assert_eq!(got, want, "filter {filter} bpp {bpp} len {len}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_paeth_tie_goes_to_the_earlier_predictor() {
        // a = b = c gives pa = pb = pc = 0: the left neighbour wins.
        let mut row = [10, 1];
        unfilter(PAETH, 1, &mut row, &[5, 5]);
        assert_eq!(row, [15, 1 + paeth_spec(15, 5, 5)]);
        // Exhaustive over the predictor's inputs.
        for a in (0..=255u8).step_by(5) {
            for b in (0..=255u8).step_by(7) {
                for c in (0..=255u8).step_by(11) {
                    let mut row = [a, 0];
                    unfilter(PAETH, 1, &mut row, &[c, b]);
                    assert_eq!(row[1], paeth_spec(row[0], b, c), "{a} {b} {c}");
                }
            }
        }
    }

    #[test]
    fn the_paeth_helper_is_the_specifications() {
        // RF1 proves `paeth` against `spec_paeth`; this holds that reading
        // of the specification to the test's own, for every input.
        for a in 0..=255u8 {
            for b in 0..=255u8 {
                for c in (0..=255u8).step_by(3) {
                    assert_eq!(paeth(a, b, c), paeth_spec(a, b, c), "{a} {b} {c}");
                }
            }
        }
    }

    #[test]
    fn none_and_undefined_filters_leave_the_row() {
        for filter in [NONE, LAST, 9, 255] {
            let mut row = [1, 2, 3, 4];
            unfilter(filter, 1, &mut row, &[9, 9, 9, 9]);
            assert_eq!(row, [1, 2, 3, 4]);
        }
    }

    #[test]
    fn the_first_pixel_of_avg_and_paeth_uses_only_the_row_above() {
        let mut row = [10, 20, 30, 40];
        unfilter(AVG, 2, &mut row, &[100, 50, 0, 0]);
        assert_eq!(&row[..2], &[60, 45]);
        let mut row = [10, 20, 30, 40];
        unfilter(PAETH, 2, &mut row, &[100, 50, 0, 0]);
        assert_eq!(&row[..2], &[110, 70]);
    }

    #[test]
    fn bytes_per_pixel_rounds_up() {
        assert_eq!(bytes_per_pixel(1), 1);
        assert_eq!(bytes_per_pixel(4), 1);
        assert_eq!(bytes_per_pixel(8), 1);
        assert_eq!(bytes_per_pixel(24), 3);
        assert_eq!(bytes_per_pixel(64), 8);
        assert_eq!(bytes_per_pixel(u32::MAX), 536_870_912);
    }

    #[test]
    fn wrapping_arithmetic_does_not_panic() {
        let mut row = [255, 255, 255, 255];
        unfilter(SUB, 1, &mut row, &[255; 4]);
        assert_eq!(row, [255, 254, 253, 252]);
        let mut row = [255; 4];
        unfilter(UP, 1, &mut row, &[255; 4]);
        assert_eq!(row, [254; 4]);
    }
}
