//! Choosing and applying the PNG row filters when writing.
//!
//! Upstream: `png_write_find_filter`, `png_setup_sub_row`, `png_setup_up_row`,
//! `png_setup_avg_row`, `png_setup_paeth_row` and their `*_only` twins in
//! pngwutil.c; the `do_filter` rules of `png_set_filter` (pngwrite.c),
//! `png_write_IHDR` and `png_write_start_row` (pngwutil.c). This is the
//! default build: `PNG_WRITE_FILTER_SUPPORTED` is on and `PNG_USE_ABS` is
//! off (it computes the same cost). `PNG_WRITE_WEIGHTED_FILTER_SUPPORTED` is
//! on too, but in 1.6.59 `png_set_filter_heuristics` and its `_fixed` twin
//! ignore their arguments, so no weighting exists to port.
//!
//! `do_filter` is a mask of the `FILTER_*` bits. `find_filter` tries each
//! filter in it on a row and keeps the one whose filtered bytes sum least,
//! reading each byte from 128 up as negative: the "minimum sum of absolute
//! differences". A later filter replaces an earlier one only when it sums
//! strictly less, so ties go to the earlier filter in the order NONE, SUB,
//! UP, AVG, PAETH. NONE takes part only when the mask also holds another
//! filter; without NONE the first filter tried wins outright.
//!
//! Rows are laid out as in `filter`: the row's data without the leading
//! filter byte, and the previous row unfiltered, all zeros for the first row
//! of a pass (`png_write_start_row` allocates it zeroed and
//! `png_write_finish_row` clears it at each pass). `find_filter` applies no
//! other rule to the first row. The only pure part of
//! `png_write_filtered_row` is that the row just written, unfiltered,
//! becomes the next row's previous row, when the previous row is kept at
//! all (`needs_prev_row`).
//!
//! Everything here but the tests is verified (verus/theorems/WF1.md).

use crate::filter::{AVG, NONE, PAETH, SUB, UP, bytes_per_pixel, paeth};
#[cfg(verus_keep_ghost)]
use crate::filter::{spec_predictor, spec_reverses, spec_unfiltered, spec_wadd};
use vstd::prelude::*;

verus! {

/// `PNG_NO_FILTERS`: no mask chosen; `png_write_IHDR` picks the default.
pub const NO_FILTERS: u8 = 0x00;
/// `PNG_FILTER_NONE`.
pub const FILTER_NONE: u8 = 0x08;
/// `PNG_FILTER_SUB`.
pub const FILTER_SUB: u8 = 0x10;
/// `PNG_FILTER_UP`.
pub const FILTER_UP: u8 = 0x20;
/// `PNG_FILTER_AVG`.
pub const FILTER_AVG: u8 = 0x40;
/// `PNG_FILTER_PAETH`.
pub const FILTER_PAETH: u8 = 0x80;
/// `PNG_FAST_FILTERS`.
pub const FAST_FILTERS: u8 = FILTER_NONE | FILTER_SUB | FILTER_UP;
/// `PNG_ALL_FILTERS`.
pub const ALL_FILTERS: u8 = FAST_FILTERS | FILTER_AVG | FILTER_PAETH;

/// The filters that read the previous row.
const PREV_ROW_FILTERS: u8 = FILTER_UP | FILTER_AVG | FILTER_PAETH;
/// The filters that read the pixel to the left.
const LEFT_FILTERS: u8 = FILTER_SUB | FILTER_AVG | FILTER_PAETH;

const COLOR_TYPE_PALETTE: u8 = 3;

/// The image as `png_set_filter` sees it once `png_write_start_row` has
/// allocated the row buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Started {
    pub width: u32,
    pub height: u32,
    /// Whether the previous row is kept (`prev_row` is not NULL).
    pub prev_row: bool,
}

/// The outcome of `png_set_filter` for filter method 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SetFilter {
    /// The new `do_filter`.
    pub do_filter: u8,
    /// The low byte of `filters` is 5, 6 or 7: upstream raises the app
    /// error "Unknown row filter for method 0" first, and leaves
    /// `do_filter` alone if that error does not return.
    pub unknown_filter: bool,
    /// UP, AVG or PAETH was asked for after the start without a previous
    /// row and was dropped: the app warning "png_set_filter: UP/AVG/PAETH
    /// cannot be added after start".
    pub late_prev_row_filters: bool,
}

/// `png_set_filter` with filter method 0 (the caller rejects any other
/// method with "Unknown custom filter method", after mapping 64 to 0 when
/// MNG filter 64 is permitted). `started` is `None` before
/// `png_write_start_row`.
///
/// Upstream's switch maps the values 0 to 4 to their mask bits, but the
/// function then stores the low byte of `filters` over that result, so the
/// switch only decides the app error: `png_set_filter(p, 0,
/// PNG_FILTER_VALUE_SUB)` leaves `do_filter` 1, which holds no mask bit, and
/// rows are written unfiltered.
pub fn set_filter(filters: i32, started: Option<Started>) -> SetFilter {
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // masked to the low byte
    let low = (filters & 0xff) as u8;
    #[allow(clippy::manual_range_contains)]  // Verus has no RangeInclusive::contains
    let unknown_filter = 5 <= low && low <= 7;
    let mut filters = low;
    let mut late_prev_row_filters = false;
    if let Some(started) = started {
        // 1 pixel high or wide images cannot use some filters.
        if started.height == 1 {
            filters &= !PREV_ROW_FILTERS;
        }
        if started.width == 1 {
            filters &= !LEFT_FILTERS;
        }
        if filters & PREV_ROW_FILTERS != 0 && !started.prev_row {
            late_prev_row_filters = true;
            filters &= !PREV_ROW_FILTERS;
        }
    }
    SetFilter {
        do_filter: filters,
        unknown_filter,
        late_prev_row_filters,
    }
}

/// `png_write_IHDR`: with no mask chosen, palette images and those under 8
/// bits deep get NONE, the rest all five filters.
pub fn ihdr_filters(do_filter: u8, color_type: u8, bit_depth: u8) -> u8 {
    if do_filter != NO_FILTERS {
        do_filter
    } else if color_type == COLOR_TYPE_PALETTE || bit_depth < 8 {
        FILTER_NONE
    } else {
        ALL_FILTERS
    }
}

/// `png_write_start_row`: a 1 pixel high image drops the filters that read
/// the previous row, a 1 pixel wide one those that read the left pixel, and
/// an empty mask becomes NONE.
pub fn start_row_filters(do_filter: u8, width: u32, height: u32) -> u8 {
    let mut filters = do_filter;
    if height == 1 {
        filters &= !PREV_ROW_FILTERS;
    }
    if width == 1 {
        filters &= !LEFT_FILTERS;
    }
    if filters == 0 { FILTER_NONE } else { filters }
}

/// Whether `png_write_start_row` keeps the previous row for `do_filter`.
pub fn needs_prev_row(do_filter: u8) -> bool {
    do_filter & PREV_ROW_FILTERS != 0
}

/// The rows `png_write_find_filter` sums: shorter than `PNG_SIZE_MAX / 128`
/// bytes, so no sum can overflow.
pub open spec fn spec_summable(row_bytes: int) -> bool {
    row_bytes < usize::MAX / 128
}

/// The filters `png_write_find_filter` considers: the mask, or only its
/// lowest bit for a row too long to sum.
pub open spec fn spec_candidates(do_filter: u8, row_bytes: int) -> u32 {
    if spec_summable(row_bytes) {
        do_filter as u32
    } else {
        (do_filter as u32 & (256 - do_filter as u32) as u32) as u32
    }
}

/// `to_do` holds `bit` and no other bit of the filters SUB to PAETH and
/// NONE: what a mask of at most one bit gives every filter bit.
pub open spec fn spec_alone(to_do: u32, bit: u32) -> bool {
    to_do & bit != 0 ==> to_do == bit
}

/// The filters `png_write_find_filter` considers. A row so long that the
/// sums might overflow keeps only the lowest bit of the mask.
fn candidates(do_filter: u8, row_bytes: usize) -> (r: u32)
    ensures
        r == spec_candidates(do_filter, row_bytes as int),
        !spec_summable(row_bytes as int) ==> {
            &&& spec_alone(r, 0x08)
            &&& spec_alone(r, 0x10)
            &&& spec_alone(r, 0x20)
            &&& spec_alone(r, 0x40)
            &&& spec_alone(r, 0x80)
        },
{
    let filters = do_filter as u32;
    if usize::MAX / 128 <= row_bytes {
        // `256 - filters` is `-filters` in the low byte, the only byte
        // `filters` has.
        let r = filters & (256 - filters);
        proof {
            assert(filters <= 255 ==> {
                let l = filters & (256 - filters) as u32;
                &&& (l & 0x08 != 0 ==> l == 0x08)
                &&& (l & 0x10 != 0 ==> l == 0x10)
                &&& (l & 0x20 != 0 ==> l == 0x20)
                &&& (l & 0x40 != 0 ==> l == 0x40)
                &&& (l & 0x80 != 0 ==> l == 0x80)
            }) by (bit_vector);
        }
        r
    } else {
        filters
    }
}

/// The cost of a filtered byte: its distance from zero, modulo 256.
pub open spec fn spec_cost(v: u8) -> int {
    if v < 128 {
        v as int
    } else {
        256 - v as int
    }
}

/// The cost of one filtered byte: its distance from zero, modulo 256.
fn byte_cost(v: u8) -> (r: usize)
    ensures
        r == spec_cost(v),
        r <= 128,
{
    if v < 128 {
        v as usize
    } else {
        256 - v as usize
    }
}

/// `x - y` modulo 256, as `u8::wrapping_sub` gives it.
pub open spec fn spec_wsub(x: u8, y: u8) -> u8 {
    if x >= y {
        (x - y) as u8
    } else {
        (x as int + 256 - y as int) as u8
    }
}

/// Byte `j` of `s`, or 0 outside it.
pub open spec fn spec_byte(s: Seq<u8>, j: int) -> u8 {
    if 0 <= j < s.len() {
        s[j]
    } else {
        0
    }
}

/// The predictor `filter` subtracts: `spec_predictor` for the four filters
/// the specification defines, 0 for NONE and every other value.
pub open spec fn spec_write_predictor(filter: u8, a: u8, b: u8, c: u8) -> u8 {
    if spec_reverses(filter) {
        spec_predictor(filter, a, b, c)
    } else {
        0
    }
}

/// Byte `i` of `filter` applied to `row` over the previous row `prev`
/// (PNG specification, section 9): the byte minus the predictor, modulo
/// 256, from the raw byte a pixel to the left (`a`), the byte above (`b`)
/// and the byte above `a` (`c`). Bytes before the row's start or past
/// `prev`'s end read as 0; with `bpp` 0 the byte to the left is the byte
/// itself.
pub open spec fn spec_filtered(filter: u8, bpp: nat, row: Seq<u8>, prev: Seq<u8>, i: int) -> u8 {
    spec_wsub(
        row[i],
        spec_write_predictor(
            filter,
            spec_byte(row, i - bpp),
            spec_byte(prev, i),
            spec_byte(prev, i - bpp),
        ),
    )
}

/// Byte `j` of `r`, or 0 past its end.
fn byte_at(r: &[u8], j: usize) -> (v: u8)
    ensures
        v == spec_byte(r@, j as int),
{
    if j < r.len() {
        r[j]
    } else {
        0
    }
}

/// The filtered byte at `i`. Before the first full pixel the left and
/// upper-left neighbours are zero; with `bpp` 0 the left neighbour is the
/// byte itself, as upstream's pointers make it.
fn filtered_byte(filter: u8, bpp: usize, row: &[u8], prev: &[u8], i: usize) -> (r: u8)
    requires
        i < row@.len(),
    ensures
        r == spec_filtered(filter, bpp as nat, row@, prev@, i as int),
{
    let x = row[i];
    let (a, c) = if i >= bpp {
        (row[i - bpp], byte_at(prev, i - bpp))
    } else {
        (0, 0)
    };
    let b = byte_at(prev, i);
    let predictor = if filter == SUB {
        a
    } else if filter == UP {
        b
    } else if filter == AVG {
        #[allow(clippy::cast_possible_truncation)]  // sum / 2 <= 255
        let avg = ((a as u16 + b as u16) / 2) as u8;
        avg
    } else if filter == PAETH {
        paeth(a, b, c)
    } else {
        0
    };
    x.wrapping_sub(predictor)
}

/// The cost of bytes `0..n` of `filter` applied to `row`.
pub open spec fn spec_sum(filter: u8, bpp: nat, row: Seq<u8>, prev: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_sum(filter, bpp, row, prev, n - 1) + spec_cost(
            spec_filtered(filter, bpp, row, prev, n - 1),
        )
    }
}

/// The cost of the whole row: the sum `png_write_find_filter` compares.
pub open spec fn spec_row_cost(filter: u8, bpp: nat, row: Seq<u8>, prev: Seq<u8>) -> int {
    spec_sum(filter, bpp, row, prev, row.len() as int)
}

proof fn lemma_sum_bounds(filter: u8, bpp: nat, row: Seq<u8>, prev: Seq<u8>, n: int)
    requires
        0 <= n,
    ensures
        0 <= spec_sum(filter, bpp, row, prev, n) <= 128 * n,
    decreases n,
{
    if n > 0 {
        lemma_sum_bounds(filter, bpp, row, prev, n - 1);
    }
}

proof fn lemma_sum_grows(filter: u8, bpp: nat, row: Seq<u8>, prev: Seq<u8>, i: int, n: int)
    requires
        0 <= i <= n,
    ensures
        spec_sum(filter, bpp, row, prev, i) <= spec_sum(filter, bpp, row, prev, n),
    decreases n - i,
{
    if i < n {
        lemma_sum_grows(filter, bpp, row, prev, i, n - 1);
    }
}

/// Bytes `cost` sums between its checks against `lmins`.
const BLOCK: usize = 32;

/// The filtered byte at `i`, for a byte that has the bytes `filtered_byte`
/// reads: a left neighbour (`bpp <= i`, which UP does not read) and a byte
/// above. `filter` is a constant where this is inlined, so the choice of
/// predictor is made when the code is compiled.
#[inline(always)]
fn filtered_byte_inner(filter: u8, bpp: usize, row: &[u8], prev: &[u8], i: usize) -> (r: u8)
    requires
        i < row@.len(),
        i < prev@.len(),
        filter == UP || bpp <= i,
    ensures
        r == spec_filtered(filter, bpp as nat, row@, prev@, i as int),
{
    let x = row[i];
    let predictor = if filter == SUB {
        row[i - bpp]
    } else if filter == UP {
        prev[i]
    } else if filter == AVG {
        #[allow(clippy::cast_possible_truncation)]  // sum / 2 <= 255
        let avg = ((row[i - bpp] as u16 + prev[i] as u16) / 2) as u8;
        avg
    } else if filter == PAETH {
        paeth(row[i - bpp], prev[i], prev[i - bpp])
    } else {
        0
    };
    x.wrapping_sub(predictor)
}

/// The cost of bytes `0..end` of `filter` applied to `row`, from the cost of
/// bytes `0..start`, a byte at a time and without stopping.
fn sum_bytes(filter: u8, bpp: usize, row: &[u8], prev: &[u8], start: usize, end: usize, sum: usize) -> (r: usize)
    requires
        spec_summable(row@.len() as int),
        start <= end <= row@.len(),
        sum == spec_sum(filter, bpp as nat, row@, prev@, start as int),
    ensures
        r == spec_sum(filter, bpp as nat, row@, prev@, end as int),
{
    let ghost b = bpp as nat;
    let ghost n = row@.len();
    let mut sum = sum;
    let mut i = start;
    while i < end
        invariant
            n == row@.len(),
            spec_summable(n as int),
            i <= end <= n,
            b == bpp as nat,
            sum == spec_sum(filter, b, row@, prev@, i as int),
        decreases end - i,
    {
        proof {
            lemma_sum_bounds(filter, b, row@, prev@, i as int);
            assert(128 * (i + 1) <= 128 * n) by (nonlinear_arith)
                requires
                    i + 1 <= n,
            ;
            assert(128 * n < usize::MAX) by (nonlinear_arith)
                requires
                    n < usize::MAX / 128,
            ;
        }
        let v = filtered_byte(filter, bpp, row, prev, i);
        proof {
            assert(spec_sum(filter, b, row@, prev@, i + 1) == spec_sum(filter, b, row@, prev@, i as int)
                + spec_cost(v));
        }
        sum += byte_cost(v);
        i += 1;
    }
    sum
}

/// The predictor `filter` subtracts from a byte, from the raw byte a pixel to
/// the left (`a`), the byte above (`b`) and the byte above `a` (`c`): 0 for
/// NONE and every other value.
#[inline(always)]
fn predictor(filter: u8, a: u8, b: u8, c: u8) -> (r: u8)
    ensures
        r == spec_write_predictor(filter, a, b, c),
{
    if filter == SUB {
        a
    } else if filter == UP {
        b
    } else if filter == AVG {
        #[allow(clippy::cast_possible_truncation)]  // sum / 2 <= 255
        let avg = ((a as u16 + b as u16) / 2) as u8;
        avg
    } else if filter == PAETH {
        paeth(a, b, c)
    } else {
        0
    }
}

/// The cost of the first `n` bytes of a block: `x[t]` filtered with the
/// neighbours `a[t]`, `b[t]` and `c[t]`.
pub open spec fn spec_block(filter: u8, x: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_block(filter, x, a, b, c, n - 1) + spec_cost(
            spec_wsub(x[n - 1], spec_write_predictor(filter, a[n - 1], b[n - 1], c[n - 1])),
        )
    }
}

proof fn lemma_block_bounds(filter: u8, x: Seq<u8>, a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, n: int)
    requires
        0 <= n,
    ensures
        0 <= spec_block(filter, x, a, b, c, n) <= 128 * n,
    decreases n,
{
    if n > 0 {
        lemma_block_bounds(filter, x, a, b, c, n - 1);
    }
}

/// The cost of a block of `BLOCK` bytes: `x[t]` filtered with `a[t]`, `b[t]`
/// and `c[t]`. The slices have the length the compiler sees, and the sum is
/// kept in 32 bits and added without a check (it is at most `128 * BLOCK`),
/// so the loop has no panic in it and the compiler vectorizes it.
#[inline(always)]
fn block_cost(filter: u8, x: &[u8], a: &[u8], b: &[u8], c: &[u8]) -> (r: u32)
    requires
        x@.len() == BLOCK,
        a@.len() == BLOCK,
        b@.len() == BLOCK,
        c@.len() == BLOCK,
    ensures
        r as int == spec_block(filter, x@, a@, b@, c@, BLOCK as int),
{
    let mut acc: u32 = 0;
    let mut t: usize = 0;
    while t < BLOCK
        invariant
            t <= BLOCK,
            x@.len() == BLOCK,
            a@.len() == BLOCK,
            b@.len() == BLOCK,
            c@.len() == BLOCK,
            acc as int == spec_block(filter, x@, a@, b@, c@, t as int),
        decreases BLOCK - t,
    {
        proof {
            lemma_block_bounds(filter, x@, a@, b@, c@, t as int);
        }
        let v = x[t].wrapping_sub(predictor(filter, a[t], b[t], c[t]));
        #[allow(clippy::cast_possible_truncation)]  // byte_cost is at most 128
        let k = byte_cost(v) as u32;
        acc = acc.wrapping_add(k);
        t += 1;
    }
    acc
}

/// A block's cost is the cost of its bytes: the sum over `start..start + t`
/// grows by `spec_block` of the first `t` bytes, for the slices of `row` and
/// `prev` that `sum_block` takes.
proof fn lemma_block_sum(
    filter: u8,
    bpp: nat,
    row: Seq<u8>,
    prev: Seq<u8>,
    start: int,
    x: Seq<u8>,
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    t: int,
)
    requires
        0 <= start,
        filter == UP || bpp <= start,
        0 <= t <= x.len(),
        x.len() == a.len() && x.len() == b.len() && x.len() == c.len(),
        start + x.len() <= row.len(),
        start + x.len() <= prev.len(),
        forall|j: int| 0 <= j < x.len() ==> #[trigger] x[j] == row[start + j],
        forall|j: int| 0 <= j < x.len() ==> #[trigger] b[j] == prev[start + j],
        filter == UP || forall|j: int| 0 <= j < x.len() ==> #[trigger] a[j] == row[start + j - bpp],
        filter == UP || forall|j: int| 0 <= j < x.len() ==> #[trigger] c[j] == prev[start + j - bpp],
    ensures
        spec_sum(filter, bpp, row, prev, start + t) == spec_sum(filter, bpp, row, prev, start)
            + spec_block(filter, x, a, b, c, t),
    decreases t,
{
    if t > 0 {
        lemma_block_sum(filter, bpp, row, prev, start, x, a, b, c, t - 1);
        let i = start + t - 1;
        assert(spec_filtered(filter, bpp, row, prev, i) == spec_wsub(
            x[t - 1],
            spec_write_predictor(filter, a[t - 1], b[t - 1], c[t - 1]),
        ));
    }
}

/// The cost of bytes `0..end` of `filter` applied to `row`, from the cost of
/// bytes `0..start`, for a block of `BLOCK` bytes (`end == start + BLOCK`)
/// that all have what `filtered_byte_inner` reads. It stops for no sum, and
/// `filter` is a constant where this is inlined: the loop holds no choice of
/// filter and no bounds the compiler cannot see.
#[inline(always)]
fn sum_block(filter: u8, bpp: usize, row: &[u8], prev: &[u8], start: usize, end: usize, sum: usize) -> (r: usize)
    requires
        spec_summable(row@.len() as int),
        end == start + BLOCK,
        end <= row@.len(),
        end <= prev@.len(),
        filter == UP || bpp <= start,
        sum == spec_sum(filter, bpp as nat, row@, prev@, start as int),
    ensures
        r == spec_sum(filter, bpp as nat, row@, prev@, end as int),
{
    let ghost n = row@.len();
    let x = &row[start..end];
    let b = &prev[start..end];
    // UP reads no left neighbour: its a and c are never read.
    let (a, c) = if filter == UP {
        (b, b)
    } else {
        (&row[start - bpp..end - bpp], &prev[start - bpp..end - bpp])
    };
    let s = block_cost(filter, x, a, b, c);
    proof {
        lemma_block_sum(filter, bpp as nat, row@, prev@, start as int, x@, a@, b@, c@, BLOCK as int);
        lemma_block_bounds(filter, x@, a@, b@, c@, BLOCK as int);
        lemma_sum_bounds(filter, bpp as nat, row@, prev@, end as int);
        assert(128 * end <= 128 * n) by (nonlinear_arith)
            requires
                end <= n,
        ;
        assert(128 * n < usize::MAX) by (nonlinear_arith)
            requires
                n < usize::MAX / 128,
        ;
    }
    sum + s as usize
}

/// `png_setup_*_row`: the cost of bytes `start..` of `filter` on `row`, from
/// the cost of bytes `0..start`, stopping once it exceeds `lmins`, as
/// upstream does past the first pixel (from the first byte for UP), a byte at
/// a time.
fn scan(filter: u8, bpp: usize, row: &[u8], prev: &[u8], lmins: usize, start: usize, sum: usize) -> (r: usize)
    requires
        spec_summable(row@.len() as int),
        start <= row@.len(),
        sum == spec_sum(filter, bpp as nat, row@, prev@, start as int),
    ensures
        r == spec_row_cost(filter, bpp as nat, row@, prev@) || (lmins < r && r <= spec_row_cost(
            filter,
            bpp as nat,
            row@,
            prev@,
        )),
{
    let ghost b = bpp as nat;
    let n = row.len();
    let check_from = if filter == UP {
        0
    } else {
        bpp
    };
    let mut sum = sum;
    let mut i: usize = start;
    while i < n
        invariant
            n == row@.len(),
            spec_summable(n as int),
            i <= n,
            b == bpp as nat,
            sum == spec_sum(filter, b, row@, prev@, i as int),
        decreases n - i,
    {
        proof {
            lemma_sum_bounds(filter, b, row@, prev@, i as int);
            assert(128 * (i + 1) <= 128 * n) by (nonlinear_arith)
                requires
                    i + 1 <= n,
            ;
            assert(128 * n < usize::MAX) by (nonlinear_arith)
                requires
                    n < usize::MAX / 128,
            ;
        }
        let v = filtered_byte(filter, bpp, row, prev, i);
        proof {
            assert(spec_sum(filter, b, row@, prev@, i + 1) == spec_sum(filter, b, row@, prev@, i as int)
                + spec_cost(v));
        }
        sum += byte_cost(v);
        if i >= check_from && sum > lmins {
            proof {
                lemma_sum_grows(filter, b, row@, prev@, i + 1, n as int);
            }
            return sum;
        }
        i += 1;
    }
    sum
}

/// The filters whose predictor reads the byte above: UP, AVG and PAETH. The
/// others (NONE, SUB and every value that is not a filter) filter a byte
/// without it.
pub open spec fn spec_reads_prev(filter: u8) -> bool {
    filter == UP || filter == AVG || filter == PAETH
}

/// `spec_reads_prev`.
#[inline(always)]
fn reads_prev(filter: u8) -> (r: bool)
    ensures
        r == spec_reads_prev(filter),
{
    filter == UP || filter == AVG || filter == PAETH
}

/// A filter that does not read the byte above filters every byte the same
/// over any previous row.
proof fn lemma_filtered_ignores_prev(filter: u8, bpp: nat, row: Seq<u8>, p1: Seq<u8>, p2: Seq<u8>, i: int)
    requires
        !spec_reads_prev(filter),
    ensures
        spec_filtered(filter, bpp, row, p1, i) == spec_filtered(filter, bpp, row, p2, i),
{
}

/// Hence it sums every row the same over any previous row.
proof fn lemma_sum_ignores_prev(filter: u8, bpp: nat, row: Seq<u8>, p1: Seq<u8>, p2: Seq<u8>, n: int)
    requires
        !spec_reads_prev(filter),
    ensures
        spec_sum(filter, bpp, row, p1, n) == spec_sum(filter, bpp, row, p2, n),
    decreases n,
{
    if n > 0 {
        lemma_sum_ignores_prev(filter, bpp, row, p1, p2, n - 1);
        lemma_filtered_ignores_prev(filter, bpp, row, p1, p2, n - 1);
    }
}

/// `png_setup_*_row`: the cost of `filter` on `row`, stopping once it
/// exceeds `lmins`, as upstream does past the first pixel (from the first
/// byte for UP). The early stop only shortens the work: a cost past `lmins`
/// loses either way.
///
/// The bytes are summed `BLOCK` at a time, with no check inside a block; a
/// block that takes the sum past `lmins` is summed again a byte at a time
/// (`scan`), which stops at the byte upstream stops at and returns the sum
/// upstream returns. The bytes before the first pixel are summed a byte at a
/// time (`sum_bytes`). The previous row covers the row (`cost` makes it so).
fn cost_covered(filter: u8, bpp: usize, row: &[u8], prev: &[u8], lmins: usize) -> (r: usize)
    requires
        spec_summable(row@.len() as int),
        row@.len() <= prev@.len(),
    ensures
        r == spec_row_cost(filter, bpp as nat, row@, prev@) || (lmins < r && r <= spec_row_cost(
            filter,
            bpp as nat,
            row@,
            prev@,
        )),
{
    let n = row.len();
    // The bytes before the first pixel have no left neighbour, and upstream
    // checks none of them (UP has no head: it reads no left neighbour).
    let head = if filter == UP || n < bpp {
        if filter == UP {
            0
        } else {
            n
        }
    } else {
        bpp
    };
    let mut sum = sum_bytes(filter, bpp, row, prev, 0, head, 0);
    let mut i = head;
    while i + BLOCK <= n
        invariant
            n == row@.len(),
            spec_summable(n as int),
            n <= prev@.len(),
            head <= i <= n,
            filter == UP || head == bpp || head == n,
            sum == spec_sum(filter, bpp as nat, row@, prev@, i as int),
        decreases n - i,
    {
        let next = if filter == SUB {
            sum_block(SUB, bpp, row, prev, i, i + BLOCK, sum)
        } else if filter == UP {
            sum_block(UP, bpp, row, prev, i, i + BLOCK, sum)
        } else if filter == AVG {
            sum_block(AVG, bpp, row, prev, i, i + BLOCK, sum)
        } else if filter == PAETH {
            sum_block(PAETH, bpp, row, prev, i, i + BLOCK, sum)
        } else if filter == NONE {
            sum_block(NONE, bpp, row, prev, i, i + BLOCK, sum)
        } else {
            sum_block(filter, bpp, row, prev, i, i + BLOCK, sum)
        };
        if next > lmins {
            return scan(filter, bpp, row, prev, lmins, i, sum);
        }
        sum = next;
        i += BLOCK;
    }
    scan(filter, bpp, row, prev, lmins, i, sum)
}

/// `png_setup_*_row`: the cost of `filter` on `row`, stopping once it
/// exceeds `lmins`, as upstream does past the first pixel (from the first
/// byte for UP). The early stop only shortens the work: a cost past `lmins`
/// loses either way.
///
/// A previous row that covers the row is read as it is. One that falls short
/// of it is read as zeros past its end, so a filter that reads it (UP, AVG,
/// PAETH) sums a byte at a time (`scan`); the others do not read it, and sum
/// in blocks over the row itself, which they ignore as they would any
/// previous row (`lemma_sum_ignores_prev`).
fn cost(filter: u8, bpp: usize, row: &[u8], prev: &[u8], lmins: usize) -> (r: usize)
    requires
        spec_summable(row@.len() as int),
    ensures
        r == spec_row_cost(filter, bpp as nat, row@, prev@) || (lmins < r && r <= spec_row_cost(
            filter,
            bpp as nat,
            row@,
            prev@,
        )),
{
    if row.len() <= prev.len() {
        cost_covered(filter, bpp, row, prev, lmins)
    } else if !reads_prev(filter) {
        proof {
            lemma_sum_ignores_prev(filter, bpp as nat, row@, prev@, row@, row@.len() as int);
        }
        cost_covered(filter, bpp, row, row, lmins)
    } else {
        scan(filter, bpp, row, prev, lmins, 0, 0)
    }
}

/// One block of the filtered row: `x[t]` filtered with the neighbours `a[t]`,
/// `b[t]` and `c[t]`, written to `o[t]`. The slices have the length the
/// compiler sees, so the loop holds no panic and the compiler vectorizes it.
#[inline(always)]
fn filter_block(filter: u8, x: &[u8], a: &[u8], b: &[u8], c: &[u8], o: &mut [u8])
    requires
        x@.len() == BLOCK,
        a@.len() == BLOCK,
        b@.len() == BLOCK,
        c@.len() == BLOCK,
        old(o)@.len() == BLOCK,
    ensures
        final(o)@.len() == BLOCK,
        forall|t: int|
            0 <= t < BLOCK ==> #[trigger] final(o)@[t] == spec_wsub(
                x@[t],
                spec_write_predictor(filter, a@[t], b@[t], c@[t]),
            ),
{
    let mut t: usize = 0;
    while t < BLOCK
        invariant
            t <= BLOCK,
            x@.len() == BLOCK,
            a@.len() == BLOCK,
            b@.len() == BLOCK,
            c@.len() == BLOCK,
            o@.len() == BLOCK,
            forall|j: int|
                0 <= j < t ==> #[trigger] o@[j] == spec_wsub(
                    x@[j],
                    spec_write_predictor(filter, a@[j], b@[j], c@[j]),
                ),
        decreases BLOCK - t,
    {
        o[t] = x[t].wrapping_sub(predictor(filter, a[t], b[t], c[t]));
        t += 1;
    }
}

/// Byte `start + t` of `filter` applied to `row` is the block's byte `t`,
/// for the slices of `row` and `prev` that `apply_block` takes.
proof fn lemma_block_byte(
    filter: u8,
    bpp: nat,
    row: Seq<u8>,
    prev: Seq<u8>,
    start: int,
    x: Seq<u8>,
    a: Seq<u8>,
    b: Seq<u8>,
    c: Seq<u8>,
    t: int,
)
    requires
        0 <= start,
        filter == UP || bpp <= start,
        0 <= t < x.len(),
        x.len() == a.len() && x.len() == b.len() && x.len() == c.len(),
        start + x.len() <= row.len(),
        start + x.len() <= prev.len(),
        forall|j: int| 0 <= j < x.len() ==> #[trigger] x[j] == row[start + j],
        forall|j: int| 0 <= j < x.len() ==> #[trigger] b[j] == prev[start + j],
        filter == UP || forall|j: int| 0 <= j < x.len() ==> #[trigger] a[j] == row[start + j - bpp],
        filter == UP || forall|j: int| 0 <= j < x.len() ==> #[trigger] c[j] == prev[start + j - bpp],
    ensures
        spec_filtered(filter, bpp, row, prev, start + t) == spec_wsub(
            x[t],
            spec_write_predictor(filter, a[t], b[t], c[t]),
        ),
{
}

/// Bytes `start..end` of `filter` applied to `row`, written to `out`, for
/// bytes that all have what `filtered_byte_inner` reads. `filter` is a
/// constant where this is inlined. Whole blocks of `BLOCK` bytes are written
/// by `filter_block`, the rest a byte at a time.
#[inline(always)]
fn apply_block(filter: u8, bpp: usize, row: &[u8], prev: &[u8], out: &mut [u8], start: usize, end: usize)
    requires
        start <= end <= row@.len(),
        end <= prev@.len(),
        end <= old(out)@.len(),
        filter == UP || bpp <= start || start == end,
        forall|j: int|
            0 <= j < start ==> #[trigger] old(out)@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|j: int|
            0 <= j < end ==> #[trigger] final(out)@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
        forall|j: int| end <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == old(out)@[j],
{
    let ghost o = out@;
    let mut i = start;
    while end - i >= BLOCK
        invariant
            out@.len() == o.len(),
            i <= end <= row@.len(),
            end <= prev@.len(),
            end <= out@.len(),
            filter == UP || bpp <= i || i == end,
            forall|j: int|
                0 <= j < i ==> #[trigger] out@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
            forall|j: int| end <= j < o.len() ==> #[trigger] out@[j] == o[j],
        decreases end - i,
    {
        let x = &row[i..i + BLOCK];
        let b = &prev[i..i + BLOCK];
        // UP reads no left neighbour: its a and c are never read.
        let (a, c) = if filter == UP {
            (b, b)
        } else {
            (&row[i - bpp..i - bpp + BLOCK], &prev[i - bpp..i - bpp + BLOCK])
        };
        let ghost before = out@;
        filter_block(filter, x, a, b, c, &mut out[i..i + BLOCK]);
        proof {
            assert forall|j: int| 0 <= j < i + BLOCK implies out@[j] == spec_filtered(
                filter,
                bpp as nat,
                row@,
                prev@,
                j,
            ) by {
                if j >= i {
                    lemma_block_byte(filter, bpp as nat, row@, prev@, i as int, x@, a@, b@, c@, j - i);
                }
            }
        }
        i += BLOCK;
    }
    while i < end
        invariant
            out@.len() == o.len(),
            i <= end <= row@.len(),
            end <= prev@.len(),
            end <= out@.len(),
            filter == UP || bpp <= i || i == end,
            forall|j: int|
                0 <= j < i ==> #[trigger] out@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
            forall|j: int| end <= j < o.len() ==> #[trigger] out@[j] == o[j],
        decreases end - i,
    {
        out[i] = filtered_byte_inner(filter, bpp, row, prev, i);
        i += 1;
    }
}

/// `apply` a byte at a time, for any previous row: the generic path.
fn apply_slow(filter: u8, bpp: usize, row: &[u8], prev: &[u8], out: &mut [u8])
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int|
            0 <= i < row@.len() && i < old(out)@.len() ==> #[trigger] final(out)@[i]
                == spec_filtered(filter, bpp as nat, row@, prev@, i),
        forall|i: int| row@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
{
    let ghost o = out@;
    let mut i: usize = 0;
    // Both lengths are tested, so that the compiler sees every index in
    // bounds.
    while i < row.len() && i < out.len()
        invariant
            out@.len() == o.len(),
            i <= row@.len(),
            forall|j: int|
                0 <= j < i ==> #[trigger] out@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
            forall|j: int| i <= j < o.len() ==> #[trigger] out@[j] == o[j],
        decreases row@.len() - i,
    {
        out[i] = filtered_byte(filter, bpp, row, prev, i);
        i += 1;
    }
}

/// `apply` for a previous row that covers the bytes written: the bytes
/// before the first pixel are written by `filtered_byte`, the rest by a loop
/// for each filter that holds no choice of filter (`apply_block`).
fn apply_covered(filter: u8, bpp: usize, row: &[u8], prev: &[u8], out: &mut [u8])
    requires
        (if row@.len() < old(out)@.len() { row@.len() } else { old(out)@.len() }) <= prev@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int|
            0 <= i < row@.len() && i < old(out)@.len() ==> #[trigger] final(out)@[i]
                == spec_filtered(filter, bpp as nat, row@, prev@, i),
        forall|i: int| row@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
{
    let ghost o = out@;
    let n = if row.len() < out.len() {
        row.len()
    } else {
        out.len()
    };
    let head = if filter == UP || n < bpp {
        if filter == UP {
            0
        } else {
            n
        }
    } else {
        bpp
    };
    let mut i: usize = 0;
    // Both lengths are tested, so that the compiler sees every index in
    // bounds.
    while i < head && i < row.len() && i < out.len()
        invariant
            out@.len() == o.len(),
            i <= head <= n,
            n <= row@.len(),
            n <= out@.len(),
            forall|j: int|
                0 <= j < i ==> #[trigger] out@[j] == spec_filtered(filter, bpp as nat, row@, prev@, j),
            forall|j: int| i <= j < o.len() ==> #[trigger] out@[j] == o[j],
        decreases head - i,
    {
        out[i] = filtered_byte(filter, bpp, row, prev, i);
        i += 1;
    }
    if filter == SUB {
        apply_block(SUB, bpp, row, prev, out, i, n);
    } else if filter == UP {
        apply_block(UP, bpp, row, prev, out, i, n);
    } else if filter == AVG {
        apply_block(AVG, bpp, row, prev, out, i, n);
    } else if filter == PAETH {
        apply_block(PAETH, bpp, row, prev, out, i, n);
    } else if filter == NONE {
        apply_block(NONE, bpp, row, prev, out, i, n);
    } else {
        apply_block(filter, bpp, row, prev, out, i, n);
    }
}

/// `png_setup_*_row_only`: apply `filter` to `row`, writing the filtered
/// bytes to `out`, as far as both reach (callers size `out` to the row).
/// `bpp` is `filter::bytes_per_pixel`; a byte missing from `prev` reads as
/// zero. NONE, and any value the standard does not define, copies the row.
///
/// A previous row that covers the bytes written is read as it is
/// (`apply_covered`). One that falls short of them is read as zeros past
/// its end: a filter that reads it (UP, AVG, PAETH) writes a byte at a time
/// (`apply_slow`); the others do not read it, and write with the row itself
/// as the previous row, which they ignore as they would any
/// (`lemma_filtered_ignores_prev`).
pub fn apply(filter: u8, bpp: usize, row: &[u8], prev: &[u8], out: &mut [u8])
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int|
            0 <= i < row@.len() && i < old(out)@.len() ==> #[trigger] final(out)@[i]
                == spec_filtered(filter, bpp as nat, row@, prev@, i),
        forall|i: int| row@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
{
    let n = if row.len() < out.len() {
        row.len()
    } else {
        out.len()
    };
    if n <= prev.len() {
        apply_covered(filter, bpp, row, prev, out);
    } else if !reads_prev(filter) {
        proof {
            assert forall|i: int| 0 <= i < row@.len() implies spec_filtered(filter, bpp as nat, row@, row@, i)
                == spec_filtered(filter, bpp as nat, row@, prev@, i) by {
                lemma_filtered_ignores_prev(filter, bpp as nat, row@, row@, prev@, i);
            }
        }
        apply_covered(filter, bpp, row, row, out);
    } else {
        apply_slow(filter, bpp, row, prev, out);
    }
}

/// The choice so far, `(filter, least sum)`, after `png_write_find_filter`
/// considers `filter` (mask bit `bit`): the only filter in `to_do` wins
/// outright, and another in it replaces the choice when it sums strictly
/// less.
pub open spec fn spec_consider(
    to_do: u32,
    filter: u8,
    bit: u32,
    bpp: nat,
    row: Seq<u8>,
    prev: Seq<u8>,
    best: (u8, int),
) -> (u8, int) {
    if to_do == bit {
        (filter, best.1)
    } else if to_do & bit != 0 {
        let s = spec_row_cost(filter, bpp, row, prev);
        if s < best.1 {
            (filter, s)
        } else {
            best
        }
    } else {
        best
    }
}

/// The choice before SUB: NONE with its sum when the mask holds NONE and
/// another bit, else NONE with upstream's starting bound `PNG_SIZE_MAX -
/// 256`, which every row shorter than `PNG_SIZE_MAX / 128 - 1` bytes sums
/// below.
pub open spec fn spec_first(to_do: u32, bpp: nat, row: Seq<u8>, prev: Seq<u8>) -> (u8, int) {
    if to_do & 0x08 != 0 && to_do != 0x08 {
        (NONE, spec_row_cost(NONE, bpp, row, prev))
    } else {
        (NONE, usize::MAX - 256)
    }
}

/// The filter `png_write_find_filter` picks for `row` from the filters
/// `to_do`: NONE, then SUB, UP, AVG and PAETH, each replacing the choice
/// when it sums strictly less (whole-row sums).
pub open spec fn spec_choice(to_do: u32, bpp: nat, row: Seq<u8>, prev: Seq<u8>) -> u8 {
    let s0 = spec_first(to_do, bpp, row, prev);
    let s1 = spec_consider(to_do, SUB, 0x10, bpp, row, prev, s0);
    let s2 = spec_consider(to_do, UP, 0x20, bpp, row, prev, s1);
    let s3 = spec_consider(to_do, AVG, 0x40, bpp, row, prev, s2);
    spec_consider(to_do, PAETH, 0x80, bpp, row, prev, s3).0
}

/// One filter of `png_write_find_filter`'s loop, given the choice so far,
/// `(filter, least sum)`.
fn consider(
    to_do: u32,
    filter: u8,
    bit: u32,
    bpp: usize,
    row: &[u8],
    prev: &[u8],
    choice: (u8, usize),
) -> (r: (u8, usize))
    requires
        to_do & bit != 0 && to_do != bit ==> spec_summable(row@.len() as int),
    ensures
        r.0 == spec_consider(to_do, filter, bit, bpp as nat, row@, prev@, (choice.0, choice.1 as int)).0,
        r.1 as int == spec_consider(to_do, filter, bit, bpp as nat, row@, prev@, (choice.0, choice.1 as int)).1,
{
    let (best, mins) = choice;
    if to_do == bit {
        // The only filter: nothing to compare.
        (filter, mins)
    } else if to_do & bit != 0 {
        let sum = cost(filter, bpp, row, prev, mins);
        if sum < mins {
            (filter, sum)
        } else {
            (best, mins)
        }
    } else {
        (best, mins)
    }
}

/// `png_write_find_filter`: pick a filter from `do_filter` for `row` and
/// write the filtered bytes to `out` (as `apply` does), returning the
/// filter type byte.
///
/// `pixel_depth` is the row's bits per pixel after the write transforms;
/// the filters look back `(pixel_depth + 7) >> 3` bytes. `row` holds
/// `rowbytes` bytes and `prev` the previous row (see the module notes). A
/// mask with no SUB, UP, AVG or PAETH bit, including 0 and the values 1 to
/// 7, gives NONE.
///
/// Verified (verus/theorems/WF1.md): no panic or overflow for every input;
/// the choice is `spec_choice`, the least whole-row sum with ties to the
/// earlier filter, though the sums stop early as upstream's do; byte `i`
/// of `out` is `spec_filtered` of the choice; bytes of `out` past the row
/// do not change.
pub fn find_filter(do_filter: u8, pixel_depth: u8, row: &[u8], prev: &[u8], out: &mut [u8]) -> (r: u8)
    ensures
        r == spec_choice(
            spec_candidates(do_filter, row@.len() as int),
            ((pixel_depth as int + 7) / 8) as nat,
            row@,
            prev@,
        ),
        r == NONE || spec_reverses(r),
        final(out)@.len() == old(out)@.len(),
        forall|i: int|
            0 <= i < row@.len() && i < old(out)@.len() ==> #[trigger] final(out)@[i]
                == spec_filtered(r, ((pixel_depth as int + 7) / 8) as nat, row@, prev@, i),
        forall|i: int| row@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
{
    let row_bytes = row.len();
    let bpp = bytes_per_pixel(pixel_depth as u32);
    let to_do = candidates(do_filter, row_bytes);
    let none = FILTER_NONE as u32;
    // Large enough that any first filter tried beats it.
    let mut mins = usize::MAX - 256;
    if to_do & none != 0 && to_do != none {
        mins = cost(NONE, bpp, row, prev, usize::MAX);
    }
    let choice = consider(to_do, SUB, FILTER_SUB as u32, bpp, row, prev, (NONE, mins));
    let choice = consider(to_do, UP, FILTER_UP as u32, bpp, row, prev, choice);
    let choice = consider(to_do, AVG, FILTER_AVG as u32, bpp, row, prev, choice);
    let (best, _) = consider(to_do, PAETH, FILTER_PAETH as u32, bpp, row, prev, choice);
    apply(best, bpp, row, prev, out);
    best
}

/// Unfiltering a row `find_filter` or `apply` filtered gives the row back
/// (`filter::unfilter`'s `spec_unfiltered`), for the four filters the
/// specification defines, a look-back of at least one byte, and a
/// previous row that covers the row.
pub proof fn lemma_unfilter_inverts(
    filter: u8,
    bpp: nat,
    row: Seq<u8>,
    prev: Seq<u8>,
    out: Seq<u8>,
    i: int,
)
    requires
        spec_reverses(filter),
        bpp > 0,
        0 <= i < row.len(),
        row.len() <= prev.len(),
        out.len() == row.len(),
        forall|j: int| 0 <= j < row.len() ==> #[trigger] out[j] == spec_filtered(filter, bpp, row, prev, j),
    ensures
        spec_unfiltered(filter, bpp, out, prev, i) == row[i],
    decreases i,
{
    if i >= bpp {
        lemma_unfilter_inverts(filter, bpp, row, prev, out, i - bpp);
    }
    let a: u8 = if i >= bpp {
        row[i - bpp]
    } else {
        0
    };
    let c: u8 = if i >= bpp {
        prev[i - bpp]
    } else {
        0
    };
    let p = spec_predictor(filter, a, prev[i], c);
    assert(out[i] == spec_wsub(row[i], p));
    assert(spec_unfiltered(filter, bpp, out, prev, i) == spec_wadd(out[i], p));
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;
    use crate::filter::unfilter;

    /// `find_filter` into `out`, sized to the row first.
    fn find(do_filter: u8, pixel_depth: u8, row: &[u8], prev: &[u8], out: &mut Vec<u8>) -> u8 {
        out.clear();
        out.resize(row.len(), 0);
        find_filter(do_filter, pixel_depth, row, prev, out)
    }

    /// `apply` into `out`, sized to the row first.
    fn apply_to(filter: u8, bpp: usize, row: &[u8], prev: &[u8], out: &mut Vec<u8>) {
        out.clear();
        out.resize(row.len(), 0);
        apply(filter, bpp, row, prev, out);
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

    /// A filter as the specification words it, byte by byte.
    fn filter_spec(filter: u8, bpp: usize, row: &[u8], prev: &[u8]) -> Vec<u8> {
        (0..row.len())
            .map(|i| {
                let a = if i >= bpp { row[i - bpp] } else { 0 };
                let b = prev[i];
                let c = if i >= bpp { prev[i - bpp] } else { 0 };
                let predictor = match filter {
                    SUB => a,
                    UP => b,
                    AVG => u8::try_from((u16::from(a) + u16::from(b)) / 2).unwrap(),
                    PAETH => {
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
                    _ => 0,
                };
                row[i].wrapping_sub(predictor)
            })
            .collect()
    }

    /// The full sum of absolute differences.
    fn sad(bytes: &[u8]) -> usize {
        bytes
            .iter()
            .map(|&v| {
                if v < 128 {
                    usize::from(v)
                } else {
                    256 - usize::from(v)
                }
            })
            .sum()
    }

    /// The choice as the module notes describe it, from full sums.
    fn choose_spec(do_filter: u8, bpp: usize, row: &[u8], prev: &[u8]) -> u8 {
        let tried: Vec<(u8, u8)> = [
            (SUB, FILTER_SUB),
            (UP, FILTER_UP),
            (AVG, FILTER_AVG),
            (PAETH, FILTER_PAETH),
        ]
        .into_iter()
        .filter(|&(_, bit)| do_filter & bit != 0)
        .collect();
        let mut best: Option<(u8, usize)> = None;
        if do_filter & FILTER_NONE != 0 && !tried.is_empty() {
            best = Some((NONE, sad(row)));
        }
        for (filter, _) in tried {
            let sum = sad(&filter_spec(filter, bpp, row, prev));
            if best.is_none_or(|(_, m)| sum < m) {
                best = Some((filter, sum));
            }
        }
        best.map_or(NONE, |(f, _)| f)
    }

    #[test]
    fn the_choice_and_bytes_match_the_specification() {
        for do_filter in 0..=255u8 {
            for pixel_depth in [1u8, 2, 4, 8, 16, 24, 32, 48, 64] {
                let bpp = bytes_per_pixel(u32::from(pixel_depth));
                for len in [1usize, 2, 3, 7, 8, 9, 31] {
                    let seed = u32::from(do_filter) * 131 + u32::from(pixel_depth) * 7;
                    let seed = seed + u32::try_from(len).unwrap();
                    let row = bytes(seed, len);
                    let prev = bytes(seed ^ 0x5555, len);
                    let mut out = Vec::new();
                    let got = find(do_filter, pixel_depth, &row, &prev, &mut out);
                    let want = choose_spec(do_filter, bpp, &row, &prev);
                    assert_eq!(
                        got, want,
                        "mask {do_filter:#x} depth {pixel_depth} len {len}"
                    );
                    assert_eq!(out, filter_spec(want, bpp, &row, &prev));
                }
            }
        }
    }

    #[test]
    fn smooth_rows_pick_the_filters_that_predict_them() {
        let mut out = Vec::new();
        // A horizontal ramp: SUB leaves all ones, cheaper than the ramp.
        let ramp: Vec<u8> = (0..32).collect();
        assert_eq!(find(ALL_FILTERS, 8, &ramp, &[0; 32], &mut out), SUB);
        assert_eq!(out, [&[0u8][..], &[1; 31]].concat());
        // A row equal to the one above: UP leaves zeros.
        let noise = bytes(9, 32);
        assert_eq!(find(ALL_FILTERS, 8, &noise, &noise, &mut out), UP);
        assert_eq!(out, [0; 32]);
        // A constant row of zeros: NONE already sums 0 and wins every tie.
        assert_eq!(find(ALL_FILTERS, 8, &[0; 32], &noise, &mut out), NONE);
        assert_eq!(out, [0; 32]);
    }

    #[test]
    fn ties_go_to_the_earlier_filter() {
        let mut out = Vec::new();
        // A row of zeros under zeros: every filter sums 0.
        let zero = [0u8; 8];
        let order = [
            (ALL_FILTERS, NONE),
            (FILTER_SUB | FILTER_UP | FILTER_AVG | FILTER_PAETH, SUB),
            (FILTER_UP | FILTER_AVG | FILTER_PAETH, UP),
            (FILTER_AVG | FILTER_PAETH, AVG),
            (FILTER_NONE | FILTER_PAETH, NONE),
            (FILTER_PAETH, PAETH),
        ];
        for (mask, want) in order {
            assert_eq!(find(mask, 8, &zero, &zero, &mut out), want, "{mask:#x}");
        }
        // [0, 1]: NONE sums 1, SUB gives [0, 1] and sums 1 too.
        assert_eq!(
            find(FILTER_NONE | FILTER_SUB, 8, &[0, 1], &[0, 0], &mut out),
            NONE
        );
        // [3, 3] under [0, 3]: SUB and UP both give [3, 0].
        let row = [3u8, 3];
        assert_eq!(
            find(FILTER_SUB | FILTER_UP, 8, &row, &[0, 3], &mut out),
            SUB
        );
        // Under [1, 3], UP gives [2, 0] and wins.
        assert_eq!(find(FILTER_SUB | FILTER_UP, 8, &row, &[1, 3], &mut out), UP);
        // Every pair, on rows where the two sum the same and something else
        // differs: the earlier filter wins.
        let pairs = [
            (SUB, FILTER_SUB),
            (UP, FILTER_UP),
            (AVG, FILTER_AVG),
            (PAETH, FILTER_PAETH),
        ];
        for (i, &(first, first_bit)) in pairs.iter().enumerate() {
            for &(second, second_bit) in &pairs[i + 1..] {
                let mut found = 0;
                for seed in 0..4000 {
                    let row: Vec<u8> = bytes(seed, 3).iter().map(|v| v % 6).collect();
                    let prev: Vec<u8> = bytes(seed + 9999, 3).iter().map(|v| v % 6).collect();
                    let a = filter_spec(first, 1, &row, &prev);
                    let b = filter_spec(second, 1, &row, &prev);
                    if sad(&a) == sad(&b) && a != b {
                        found += 1;
                        let mask = first_bit | second_bit;
                        assert_eq!(find(mask, 8, &row, &prev, &mut out), first);
                        assert_eq!(out, a);
                    }
                }
                assert!(found > 0, "no tie found for {first} and {second}");
            }
        }
    }

    #[test]
    fn a_single_filter_is_used_even_when_it_costs_more() {
        let mut out = Vec::new();
        let zero = [0u8; 4];
        let noise = bytes(3, 4);
        for (mask, want) in [
            (FILTER_SUB, SUB),
            (FILTER_UP, UP),
            (FILTER_AVG, AVG),
            (FILTER_PAETH, PAETH),
        ] {
            assert_eq!(find(mask, 8, &zero, &noise, &mut out), want);
            assert_eq!(out, filter_spec(want, 1, &zero, &noise));
            // With NONE in the mask, the zero row stays as it is.
            assert_eq!(find(mask | FILTER_NONE, 8, &zero, &noise, &mut out), NONE);
        }
    }

    #[test]
    fn masks_without_a_filter_bit_give_none() {
        let mut out = Vec::new();
        let row = bytes(4, 6);
        for mask in [0u8, 1, 2, 3, 4, 5, 7, FILTER_NONE, FILTER_NONE | 1] {
            assert_eq!(find(mask, 8, &row, &[0; 6], &mut out), NONE, "{mask:#x}");
            assert_eq!(out, row);
        }
    }

    #[test]
    fn png_set_filter_stores_the_low_byte() {
        // The values 0 to 4 are not mapped to mask bits.
        for value in 0..=4 {
            let got = set_filter(value, None);
            assert_eq!(got.do_filter, u8::try_from(value).unwrap());
            assert!(!got.unknown_filter);
        }
        for value in 5..=7 {
            assert!(set_filter(value, None).unknown_filter);
            assert!(set_filter(value + 0x100, None).unknown_filter);
            assert!(!set_filter(value + 8, None).unknown_filter);
        }
        assert_eq!(
            set_filter(i32::from(ALL_FILTERS), None).do_filter,
            ALL_FILTERS
        );
        assert_eq!(set_filter(0x1f8, None).do_filter, ALL_FILTERS);
        assert_eq!(set_filter(-1, None).do_filter, 0xff);
        // The low byte 0xff is not 5 to 7: no app error.
        assert!(!set_filter(-1, None).unknown_filter);
        assert!(!set_filter(-1, None).late_prev_row_filters);
    }

    #[test]
    fn png_set_filter_after_the_start_drops_what_cannot_work() {
        let all = i32::from(ALL_FILTERS);
        let wide = Started {
            width: 2,
            height: 2,
            prev_row: true,
        };
        assert_eq!(set_filter(all, Some(wide)).do_filter, ALL_FILTERS);
        let one_high = Started { height: 1, ..wide };
        assert_eq!(
            set_filter(all, Some(one_high)).do_filter,
            FILTER_NONE | FILTER_SUB
        );
        assert!(!set_filter(all, Some(one_high)).late_prev_row_filters);
        let one_wide = Started { width: 1, ..wide };
        assert_eq!(
            set_filter(all, Some(one_wide)).do_filter,
            FILTER_NONE | FILTER_UP
        );
        let no_prev = Started {
            prev_row: false,
            ..wide
        };
        let got = set_filter(all, Some(no_prev));
        assert_eq!(got.do_filter, FILTER_NONE | FILTER_SUB);
        assert!(got.late_prev_row_filters);
        let got = set_filter(i32::from(FILTER_SUB), Some(no_prev));
        assert_eq!(got.do_filter, FILTER_SUB);
        assert!(!got.late_prev_row_filters);
        // An empty result stays empty here; png_write_start_row is past.
        assert_eq!(
            set_filter(i32::from(FILTER_UP), Some(one_high)).do_filter,
            0
        );
    }

    #[test]
    fn png_write_ihdr_picks_the_default_mask() {
        assert_eq!(ihdr_filters(NO_FILTERS, 3, 8), FILTER_NONE);
        assert_eq!(ihdr_filters(NO_FILTERS, 0, 4), FILTER_NONE);
        assert_eq!(ihdr_filters(NO_FILTERS, 0, 7), FILTER_NONE);
        assert_eq!(ihdr_filters(NO_FILTERS, 0, 8), ALL_FILTERS);
        assert_eq!(ihdr_filters(NO_FILTERS, 2, 16), ALL_FILTERS);
        assert_eq!(ihdr_filters(NO_FILTERS, 4, 8), ALL_FILTERS);
        assert_eq!(ihdr_filters(FILTER_SUB, 3, 1), FILTER_SUB);
        assert_eq!(ihdr_filters(1, 0, 8), 1);
    }

    #[test]
    fn png_write_start_row_trims_the_mask() {
        assert_eq!(start_row_filters(ALL_FILTERS, 2, 2), ALL_FILTERS);
        assert_eq!(
            start_row_filters(ALL_FILTERS, 2, 1),
            FILTER_NONE | FILTER_SUB
        );
        assert_eq!(
            start_row_filters(ALL_FILTERS, 1, 2),
            FILTER_NONE | FILTER_UP
        );
        assert_eq!(start_row_filters(ALL_FILTERS, 1, 1), FILTER_NONE);
        assert_eq!(start_row_filters(FILTER_PAETH, 1, 1), FILTER_NONE);
        assert_eq!(start_row_filters(FILTER_UP, 1, 1), FILTER_NONE);
        assert_eq!(start_row_filters(0, 5, 5), FILTER_NONE);
        assert_eq!(start_row_filters(1, 5, 5), 1);
        assert_eq!(start_row_filters(1, 1, 1), 1);
        assert!(needs_prev_row(FILTER_UP));
        assert!(needs_prev_row(FILTER_AVG));
        assert!(needs_prev_row(FILTER_PAETH));
        assert!(!needs_prev_row(FILTER_NONE | FILTER_SUB | 7));
    }

    #[test]
    fn rows_too_long_to_sum_keep_the_lowest_filter() {
        let limit = usize::MAX / 128;
        assert_eq!(candidates(ALL_FILTERS, limit - 1), u32::from(ALL_FILTERS));
        assert_eq!(candidates(ALL_FILTERS, limit), u32::from(FILTER_NONE));
        assert_eq!(
            candidates(FILTER_UP | FILTER_PAETH, usize::MAX),
            u32::from(FILTER_UP)
        );
        assert_eq!(candidates(ALL_FILTERS | 1, limit), 1);
        assert_eq!(candidates(0, limit), 0);
    }

    /// Sums returned by upstream's `png_setup_*_row` (pngwutil.c, compiled
    /// unchanged), for `row` and `prev` below, bpp 2, and each `lmins`.
    #[test]
    fn early_stops_return_upstreams_partial_sums() {
        let row = [200u8, 10, 50, 60, 1, 250, 128, 7];
        let prev = [9u8, 100, 20, 3, 77, 77, 0, 255];
        // (lmins, [sub, up, avg, paeth])
        let want: [(usize, [usize; 4]); 10] = [
            (0, [172, 65, 160, 261]),
            (1, [172, 65, 160, 261]),
            (60, [172, 65, 160, 261]),
            (150, [172, 155, 160, 261]),
            (400, [464, 401, 478, 477]),
            (usize::MAX, [477, 537, 489, 613]),
            // A partial sum equal to `lmins` does not stop the loop.
            (65, [172, 155, 160, 261]),
            (160, [172, 185, 214, 261]),
            (172, [222, 185, 214, 261]),
            (261, [271, 318, 276, 318]),
        ];
        for (lmins, sums) in want {
            for (filter, sum) in [SUB, UP, AVG, PAETH].into_iter().zip(sums) {
                assert_eq!(
                    cost(filter, 2, &row, &prev, lmins),
                    sum,
                    "filter {filter} lmins {lmins}"
                );
            }
        }
    }

    #[test]
    fn the_first_bytes_use_zero_neighbours() {
        let mut out = Vec::new();
        // bpp 3: the first three bytes have no left neighbour.
        let row = [10u8, 20, 30, 40, 50, 60];
        let prev = [100u8, 50, 7, 1, 1, 1];
        apply_to(SUB, 3, &row, &prev, &mut out);
        assert_eq!(out, [10, 20, 30, 30, 30, 30]);
        apply_to(AVG, 3, &row, &prev, &mut out);
        assert_eq!(
            &out[..3],
            &[10u8.wrapping_sub(50), 20u8.wrapping_sub(25), 27]
        );
        apply_to(PAETH, 3, &row, &prev, &mut out);
        assert_eq!(
            &out[..3],
            &[10u8.wrapping_sub(100), 20u8.wrapping_sub(50), 23]
        );
        apply_to(UP, 3, &row, &prev, &mut out);
        assert_eq!(out, [10u8.wrapping_sub(100), 226, 23, 39, 49, 59]);
    }

    #[test]
    fn the_pixel_depth_sets_the_look_back() {
        let row: Vec<u8> = (1..=16).map(|v| v * 3).collect();
        let prev = [0u8; 16];
        let mut out = Vec::new();
        for (depth, bpp) in [
            (1u8, 1usize),
            (7, 1),
            (8, 1),
            (9, 2),
            (16, 2),
            (17, 3),
            (24, 3),
            (57, 8),
            (64, 8),
        ] {
            find(FILTER_SUB, depth, &row, &prev, &mut out);
            assert_eq!(out, filter_spec(SUB, bpp, &row, &prev), "depth {depth}");
        }
        // Depth 0 gives bpp 0: upstream subtracts each byte from itself.
        find(FILTER_SUB, 0, &row, &prev, &mut out);
        assert_eq!(out, [0; 16]);
        find(FILTER_AVG, 0, &row, &prev, &mut out);
        let want: Vec<u8> = row.iter().map(|&x| x - x / 2).collect();
        assert_eq!(out, want);
    }

    #[test]
    fn out_is_written_as_far_as_the_row_and_the_rest_kept() {
        let row = bytes(6, 8);
        let prev = bytes(7, 8);
        let want = filter_spec(SUB, 1, &row, &prev);
        let mut long = vec![0xa5u8; 12];
        assert_eq!(find_filter(FILTER_SUB, 8, &row, &prev, &mut long), SUB);
        assert_eq!(long[..8], want[..]);
        assert_eq!(long[8..], [0xa5; 4]);
        let mut short = [0u8; 3];
        apply(SUB, 1, &row, &prev, &mut short);
        assert_eq!(short[..], want[..3]);
    }

    #[test]
    fn a_short_previous_row_reads_as_zeros() {
        let row = bytes(5, 8);
        let mut out = Vec::new();
        let mut want = Vec::new();
        for filter in [UP, AVG, PAETH] {
            apply_to(filter, 2, &row, &[], &mut out);
            apply_to(filter, 2, &row, &[0; 8], &mut want);
            assert_eq!(out, want);
        }
    }

    #[test]
    fn filtered_rows_unfilter_to_the_input() {
        let mut out = Vec::new();
        for pixel_depth in [1u8, 2, 4, 8, 16, 24, 32, 40, 48, 56, 64] {
            let bpp = bytes_per_pixel(u32::from(pixel_depth));
            for mask in [
                ALL_FILTERS,
                FILTER_SUB,
                FILTER_UP,
                FILTER_AVG,
                FILTER_PAETH,
                FAST_FILTERS,
            ] {
                // Five rows of an image, the first under zeros.
                let mut prev = vec![0u8; 40];
                for y in 0..5u32 {
                    let row: Vec<u8> = if y % 2 == 0 {
                        bytes(y + u32::from(pixel_depth), 40)
                    } else {
                        (0..40u8)
                            .map(|x| x.wrapping_mul(3).wrapping_add(u8::try_from(y).unwrap()))
                            .collect()
                    };
                    let filter = find(mask, pixel_depth, &row, &prev, &mut out);
                    unfilter(filter, bpp, &mut out, &prev);
                    assert_eq!(out, row, "depth {pixel_depth} mask {mask:#x} row {y}");
                    prev = row;
                }
            }
        }
    }
    /// The lengths around the blocks `cost` and `apply` work in: below one,
    /// at its edges, and past two, with the first pixel at each `bpp`.
    const BLOCK_LENS: [usize; 13] = [0, 1, 2, 7, 31, 32, 33, 35, 36, 64, 67, 100, 257];

    /// The filters the standard defines, and a value it does not.
    const FILTERS: [u8; 6] = [NONE, SUB, UP, AVG, PAETH, 9];

    /// `prev` padded with zeros to `len`, as the filters read it.
    fn padded(prev: &[u8], len: usize) -> Vec<u8> {
        let mut p = prev.to_vec();
        p.resize(len.max(p.len()), 0);
        p
    }

    /// The sum `png_setup_*_row` returns: the byte-by-byte cost, stopping
    /// after the byte where the sum passes `lmins`, from the first byte for UP
    /// and the first pixel's end for the rest.
    fn upstream_cost(filter: u8, bpp: usize, row: &[u8], prev: &[u8], lmins: usize) -> usize {
        let filtered = filter_spec(filter, bpp, row, &padded(prev, row.len()));
        let check_from = if filter == UP { 0 } else { bpp };
        let mut sum = 0;
        for (i, &v) in filtered.iter().enumerate() {
            sum += sad(&[v]);
            if i >= check_from && sum > lmins {
                return sum;
            }
        }
        sum
    }

    /// Smooth rows, which the filters predict unequally: a ramp with a little
    /// noise, so that sums stay close and the choice is not decided by a few
    /// bytes.
    fn smooth(seed: u32, n: usize) -> Vec<u8> {
        let noise = bytes(seed, n);
        (0..n)
            .map(|i| u8::try_from((i / 3 + usize::from(noise[i] & 3)) & 0xff).unwrap())
            .collect()
    }

    /// `cost` returns upstream's sum, not just a sum past the bound: the
    /// whole sum, or the sum at the byte upstream stops at, for rows that
    /// span several blocks, `lmins` at and around every point where a
    /// block ends and where the sum crosses it, a previous row that covers
    /// the row or does not, and every filter and look-back.
    #[test]
    fn cost_returns_upstreams_sum_on_rows_of_several_blocks() {
        for filter in FILTERS {
            for bpp in [0usize, 1, 2, 3, 4, 6, 8] {
                for len in BLOCK_LENS {
                    for (k, make) in [bytes as fn(u32, usize) -> Vec<u8>, smooth]
                        .into_iter()
                        .enumerate()
                    {
                        let seed = u32::from(filter) * 977 + u32::try_from(bpp * 31 + len).unwrap();
                        let row = make(seed, len);
                        let prev = make(seed ^ 0x77, len);
                        let filtered = filter_spec(filter, bpp, &row, &prev);
                        // The sums after each byte: where `lmins` can stop it.
                        let mut at = Vec::new();
                        let mut run = 0;
                        for &v in &filtered {
                            run += sad(&[v]);
                            at.push(run);
                        }
                        let mut bounds = vec![0, 1, usize::MAX, run, run + 1];
                        for i in [0, 1, 2, 3, 7, 31, 32, 33, 35, 36, 63, 64, 65, 99, 100] {
                            if let Some(&sum) = at.get(i) {
                                bounds.extend([sum.saturating_sub(1), sum, sum + 1]);
                            }
                        }
                        for lmins in bounds {
                            let want = upstream_cost(filter, bpp, &row, &prev, lmins);
                            assert_eq!(
                                cost(filter, bpp, &row, &prev, lmins),
                                want,
                                "filter {filter} bpp {bpp} len {len} rows {k} lmins {lmins}"
                            );
                            // The previous row short of the row reads as zeros.
                            let short = &prev[..len / 2];
                            assert_eq!(
                                cost(filter, bpp, &row, short, lmins),
                                upstream_cost(filter, bpp, &row, short, lmins),
                                "short prev: filter {filter} bpp {bpp} len {len} rows {k} lmins {lmins}"
                            );
                        }
                    }
                }
            }
        }
    }

    /// The choice and the filtered bytes are the specification's on rows
    /// that span blocks, for every mask that names a filter, every pixel
    /// depth, and a previous row that covers the row or falls short of it.
    #[test]
    fn the_choice_and_bytes_match_the_specification_on_rows_of_several_blocks() {
        let masks = [
            ALL_FILTERS,
            FAST_FILTERS,
            FILTER_SUB,
            FILTER_UP,
            FILTER_AVG,
            FILTER_PAETH,
            FILTER_NONE | FILTER_PAETH,
            FILTER_SUB | FILTER_AVG,
            FILTER_UP | FILTER_PAETH,
        ];
        for mask in masks {
            for pixel_depth in [8u8, 16, 24, 32, 48, 64] {
                let bpp = bytes_per_pixel(u32::from(pixel_depth));
                for len in BLOCK_LENS {
                    for make in [bytes as fn(u32, usize) -> Vec<u8>, smooth] {
                        let seed = u32::from(mask) * 31
                            + u32::from(pixel_depth)
                            + u32::try_from(len).unwrap();
                        let row = make(seed, len);
                        let prev = make(seed ^ 0x33, len);
                        for prev in [&prev[..], &prev[..len / 2], &[]] {
                            let mut out = Vec::new();
                            let got = find(mask, pixel_depth, &row, prev, &mut out);
                            let want = choose_spec(mask, bpp, &row, &padded(prev, len));
                            assert_eq!(
                                got,
                                want,
                                "mask {mask:#x} depth {pixel_depth} len {len} prev {}",
                                prev.len()
                            );
                            assert_eq!(
                                out,
                                filter_spec(want, bpp, &row, &padded(prev, len)),
                                "bytes: mask {mask:#x} depth {pixel_depth} len {len} prev {}",
                                prev.len()
                            );
                        }
                    }
                }
            }
        }
    }

    /// `apply` writes the specification's bytes for rows that span blocks,
    /// stops at the shorter of the row and `out`, and leaves the rest of
    /// `out` alone, with a previous row that covers the row or falls short.
    #[test]
    fn apply_writes_the_specifications_bytes_on_rows_of_several_blocks() {
        for filter in FILTERS {
            for bpp in [0usize, 1, 3, 4, 8] {
                for len in BLOCK_LENS {
                    let row = smooth(u32::from(filter) + u32::try_from(len).unwrap(), len);
                    let prev = bytes(u32::from(filter) * 5 + 1, len);
                    for prev in [&prev[..], &prev[..len / 2], &[]] {
                        let want = filter_spec(filter, bpp, &row, &padded(prev, len));
                        for out_len in [len, len / 2, len + 9] {
                            let mut out = vec![0xa5u8; out_len];
                            apply(filter, bpp, &row, prev, &mut out);
                            let n = len.min(out_len);
                            assert_eq!(
                                out[..n],
                                want[..n],
                                "filter {filter} bpp {bpp} len {len} out {out_len} prev {}",
                                prev.len()
                            );
                            assert!(
                                out[n..].iter().all(|&b| b == 0xa5),
                                "filter {filter} bpp {bpp} len {len} out {out_len}: bytes past the row changed"
                            );
                        }
                    }
                }
            }
        }
    }
}
