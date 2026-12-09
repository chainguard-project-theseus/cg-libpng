//! `png_set_quantize` (pngrtran.c): reducing a palette to a maximum number of
//! colours, the table that maps an index to the one that replaces it, and
//! the cube that maps an RGB colour to its nearest palette entry; and
//! `png_do_quantize`, which applies them to a row.
//!
//! Verified (verus/theorems/QZ1.md): `do_quantize` writes exactly
//! upstream's bytes and nothing past them; each entry of `build_cube`'s
//! cube is upstream's nearest entry; `reduce` never panics, ends, and
//! leaves every index of the table inside the palette it keeps.

use crate::info::Color;
use crate::transform::{RowInfo, ux};
use vstd::prelude::*;

verus! {

/// The entries of the cube: 5 bits of red, green and blue
/// (`PNG_QUANTIZE_RED_BITS` and the others).
pub const CUBE_LEN: usize = 32768;

/// `PNG_MAX_PALETTE_LENGTH`.
pub const MAX_PALETTE: usize = 256;

/// `|a - b|`.
pub open spec fn spec_abs_diff(a: int, b: int) -> int {
    if a >= b {
        a - b
    } else {
        b - a
    }
}

/// `PNG_COLOR_DIST`.
pub open spec fn spec_dist(a: Color, b: Color) -> int {
    spec_abs_diff(a.red as int, b.red as int) + spec_abs_diff(a.green as int, b.green as int)
        + spec_abs_diff(a.blue as int, b.blue as int)
}

fn abs_diff(a: u8, b: u8) -> (r: u32)
    ensures
        r == spec_abs_diff(a as int, b as int),
        r <= 255,
{
    if a >= b {
        (a - b) as u32
    } else {
        (b - a) as u32
    }
}

/// `PNG_COLOR_DIST`.
fn dist(a: Color, b: Color) -> (r: u32)
    ensures
        r == spec_dist(a, b),
        r <= 765,
{
    abs_diff(a.red, b.red) + abs_diff(a.green, b.green) + abs_diff(a.blue, b.blue)
}

// ------------------------------------------------------------- the cube

/// Upstream's distance from palette entry `e` to cube cell `x` (red in
/// bits 10 to 14, green 5 to 9, blue 0 to 4): the largest axis plus the
/// sum of the axes, each axis at 5 bits.
pub open spec fn spec_cell_dist(e: Color, x: int) -> int {
    let dr = spec_abs_diff(x / 1024, (e.red / 8) as int);
    let dg = spec_abs_diff((x / 32) % 32, (e.green / 8) as int);
    let db = spec_abs_diff(x % 32, (e.blue / 8) as int);
    let dm = if dr > dg {
        dr
    } else {
        dg
    };
    let dmax = if dm > db {
        dm
    } else {
        db
    };
    dmax + dr + dg + db
}

/// The distance and entry of cell `x` after the first `k` entries of
/// `pal`: an entry replaces the one before only when strictly nearer, so
/// the first of equally near entries stays; 255 and 0 before any.
pub open spec fn spec_best(pal: Seq<Color>, k: int, x: int) -> (int, int)
    decreases k,
{
    if k <= 0 {
        (255, 0)
    } else {
        let (d0, i0) = spec_best(pal, k - 1, x);
        let d = spec_cell_dist(pal[k - 1], x);
        if d < d0 {
            (d, k - 1)
        } else {
            (d0, i0)
        }
    }
}

/// The entries `build_cube` takes: `num_palette`, but no more than the
/// palette has, nor 256.
pub open spec fn spec_cube_entries(len: int, num_palette: int) -> int {
    let n = if num_palette < len {
        num_palette
    } else {
        len
    };
    if n < 256 {
        n
    } else {
        256
    }
}

/// `spec_best` stays below 256 in both parts once it has an entry, and its
/// entry is one of the first `k`.
proof fn lemma_best_bounds(pal: Seq<Color>, k: int, x: int)
    requires
        0 <= k <= pal.len(),
        k <= 256,
    ensures
        0 <= spec_best(pal, k, x).0 <= 255,
        0 <= spec_best(pal, k, x).1 < 256,
        k > 0 ==> spec_best(pal, k, x).1 < k,
    decreases k,
{
    if k > 0 {
        lemma_best_bounds(pal, k - 1, x);
    }
}

/// `spec_cell_dist` of cell `x`, computed.
#[allow(clippy::cast_possible_truncation)]  // each axis is below 32
fn cell_dist(e: Color, x: usize) -> (r: u32)
    requires
        x < CUBE_LEN,
    ensures
        r == spec_cell_dist(e, x as int),
        r <= 124,
{
    let dr = abs_diff((x / 1024) as u8, e.red / 8);
    let dg = abs_diff(((x / 32) % 32) as u8, e.green / 8);
    let db = abs_diff((x % 32) as u8, e.blue / 8);
    let dm = if dr > dg {
        dr
    } else {
        dg
    };
    let dmax = if dm > db {
        dm
    } else {
        db
    };
    dmax + dr + dg + db
}

/// The cube of `png_set_quantize`'s `full_quantize`: for each of the 32768
/// colours (5 bits each) the index of the nearest of the first
/// `num_palette` palette entries by upstream's distance, the first entry
/// for ties (`spec_best`). `distance` is the scratch upstream allocates for
/// the distances. Short slices are left alone.
#[allow(clippy::cast_possible_truncation)]  // a distance below 125 and an entry below 256
pub fn build_cube(palette: &[Color], num_palette: usize, lookup: &mut [u8], distance: &mut [u8])
    ensures
        final(lookup)@.len() == old(lookup)@.len(),
        final(distance)@.len() == old(distance)@.len(),
        old(lookup)@.len() < CUBE_LEN || old(distance)@.len() < CUBE_LEN ==> final(lookup)@
            == old(lookup)@ && final(distance)@ == old(distance)@,
        old(lookup)@.len() >= CUBE_LEN && old(distance)@.len() >= CUBE_LEN ==> forall|x: int|
            0 <= x < CUBE_LEN ==> {
                let b = spec_best(
                    palette@,
                    spec_cube_entries(palette@.len() as int, num_palette as int),
                    x,
                );
                &&& #[trigger] final(lookup)@[x] == b.1
                &&& final(distance)@[x] == b.0
            },
{
    if lookup.len() < CUBE_LEN || distance.len() < CUBE_LEN {
        return ;
    }
    let n = if num_palette < palette.len() {
        num_palette
    } else {
        palette.len()
    };
    let n = if n < MAX_PALETTE {
        n
    } else {
        MAX_PALETTE
    };
    let ghost pal = palette@;
    let ghost lookup_len = lookup@.len();
    let ghost distance_len = distance@.len();
    let mut x: usize = 0;
    while x < CUBE_LEN
        invariant
            lookup@.len() == lookup_len,
            distance@.len() == distance_len,
            lookup_len >= CUBE_LEN,
            distance_len >= CUBE_LEN,
            x <= CUBE_LEN,
            forall|y: int| 0 <= y < x ==> #[trigger] lookup@[y] == 0,
            forall|y: int| 0 <= y < x ==> #[trigger] distance@[y] == 255,
        decreases CUBE_LEN - x,
    {
        lookup[x] = 0;
        distance[x] = 255;
        x += 1;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            pal == palette@,
            n <= pal.len(),
            n <= 256,
            n == spec_cube_entries(pal.len() as int, num_palette as int),
            lookup@.len() == lookup_len,
            distance@.len() == distance_len,
            lookup_len >= CUBE_LEN,
            distance_len >= CUBE_LEN,
            i <= n,
            forall|y: int|
                0 <= y < CUBE_LEN ==> #[trigger] lookup@[y] == spec_best(pal, i as int, y).1,
            forall|y: int|
                0 <= y < CUBE_LEN ==> #[trigger] distance@[y] == spec_best(pal, i as int, y).0,
        decreases n - i,
    {
        let e = palette[i];
        let ghost l0 = lookup@;
        let ghost d0 = distance@;
        let mut c: usize = 0;
        while c < CUBE_LEN
            invariant
                pal == palette@,
                i < n,
                n <= pal.len(),
                n <= 256,
                e == pal[i as int],
                lookup@.len() == lookup_len,
                distance@.len() == distance_len,
                l0.len() == lookup_len,
                d0.len() == distance_len,
                lookup_len >= CUBE_LEN,
                distance_len >= CUBE_LEN,
                c <= CUBE_LEN,
                forall|y: int|
                    0 <= y < CUBE_LEN ==> #[trigger] l0[y] as int == spec_best(pal, i as int, y).1,
                forall|y: int|
                    0 <= y < CUBE_LEN ==> #[trigger] d0[y] as int == spec_best(pal, i as int, y).0,
                forall|y: int|
                    0 <= y < c ==> #[trigger] lookup@[y] as int == if spec_cell_dist(e, y) < d0[y] {
                        i as int
                    } else {
                        l0[y] as int
                    },
                forall|y: int|
                    0 <= y < c ==> #[trigger] distance@[y] as int == if spec_cell_dist(e, y)
                        < d0[y] {
                        spec_cell_dist(e, y)
                    } else {
                        d0[y] as int
                    },
                forall|y: int| c <= y < CUBE_LEN ==> #[trigger] lookup@[y] == l0[y],
                forall|y: int| c <= y < CUBE_LEN ==> #[trigger] distance@[y] == d0[y],
            decreases CUBE_LEN - c,
        {
            let d = cell_dist(e, c);
            if d < distance[c] as u32 {
                distance[c] = d as u8;
                lookup[c] = i as u8;
            }
            c += 1;
        }
        proof {
            assert forall|y: int| 0 <= y < CUBE_LEN implies #[trigger] lookup@[y] == spec_best(
                pal,
                i + 1,
                y,
            ).1 && distance@[y] == spec_best(pal, i + 1, y).0 by {
                assert(l0[y] as int == spec_best(pal, i as int, y).1);
                assert(d0[y] as int == spec_best(pal, i as int, y).0);
                assert(lookup@[y] as int == if spec_cell_dist(e, y) < d0[y] {
                    i as int
                } else {
                    l0[y] as int
                });
                assert(distance@[y] as int == if spec_cell_dist(e, y) < d0[y] {
                    spec_cell_dist(e, y)
                } else {
                    d0[y] as int
                });
            }
        }
        i += 1;
    }
}

// --------------------------------------------------------------- the row

/// The cube cell of an RGB colour: each sample's top 5 bits.
pub open spec fn spec_cube_index(r: u8, g: u8, b: u8) -> int {
    (r / 8) as int * 1024 + (g / 8) as int * 32 + (b / 8) as int
}

/// Whether `do_quantize` maps an RGB or RGBA row through the cube: 8 bits,
/// and a cube of `CUBE_LEN` entries or more.
pub open spec fn spec_quantize_rgb(info: RowInfo, cube: Option<&[u8]>) -> bool {
    info.bit_depth == 8 && (info.color_type == 2 || info.color_type == 6) && (cube matches Some(
        c,
    ) && c@.len() >= CUBE_LEN)
}

/// Whether `do_quantize` maps a palette row through the index table: 8
/// bits, and a table of 256 entries or more.
pub open spec fn spec_quantize_palette(info: RowInfo, table: Option<&[u8]>) -> bool {
    info.bit_depth == 8 && info.color_type == 3 && (table matches Some(t) && t@.len()
        >= MAX_PALETTE)
}

/// The bytes of an RGB (3) or RGBA (4) pixel.
pub open spec fn spec_quantize_step(info: RowInfo) -> int {
    if info.color_type == 2 {
        3
    } else {
        4
    }
}

/// `spec_cube_index`, computed.
fn cube_index(r: u8, g: u8, b: u8) -> (p: usize)
    ensures
        p == spec_cube_index(r, g, b),
        p < CUBE_LEN,
{
    (r / 8) as usize * 1024 + (g / 8) as usize * 32 + (b / 8) as usize
}

/// The RGB branch of `do_quantize`: pixel `t` of `step` bytes, for each of
/// the first `min(width, len / step)`, becomes the cube's entry at byte `t`.
fn quantize_rgb(row: &mut [u8], width: usize, step: usize, cube: &[u8])
    requires
        step == 3 || step == 4,
        cube@.len() >= CUBE_LEN,
    ensures
        final(row)@.len() == old(row)@.len(),
        ({
            let n = crate::transform::spec_min(width as int, old(row)@.len() as int / step as int);
            forall|t: int|
                0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < n {
                    cube@[spec_cube_index(
                        old(row)@[t * step],
                        old(row)@[t * step + 1],
                        old(row)@[t * step + 2],
                    )]
                } else {
                    old(row)@[t]
                }
        }),
{
    let len = row.len();
    let ghost f = row@;
    let n = if width < len / step {
        width
    } else {
        len / step
    };
    proof {
        crate::transform::lemma_blocks_fit(n as int, len as int, step as int);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            step == 3 || step == 4,
            n * step <= len,
            len == f.len(),
            row@.len() == f.len(),
            cube@.len() >= CUBE_LEN,
            i <= n,
            forall|t: int|
                0 <= t < f.len() ==> #[trigger] row@[t] == if t < i {
                    cube@[spec_cube_index(f[t * step], f[t * step + 1], f[t * step + 2])]
                } else {
                    f[t]
                },
        decreases n - i,
    {
        proof {
            assert((i + 1) * step <= n * step) by (nonlinear_arith)
                requires
                    i < n,
            ;
            assert(i * step + step == (i + 1) * step) by (nonlinear_arith);
            assert(i <= i * step) by (nonlinear_arith)
                requires
                    step >= 1,
            ;
        }
        let at = i * step;
        let p = cube_index(row[at], row[at + 1], row[at + 2]);
        row[i] = cube[p];
        i += 1;
    }
}

/// The palette branch of `do_quantize`: each of the first
/// `min(width, len)` bytes goes through the index table.
fn quantize_palette(row: &mut [u8], width: usize, table: &[u8])
    requires
        table@.len() >= MAX_PALETTE,
    ensures
        final(row)@.len() == old(row)@.len(),
        forall|t: int|
            0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < width {
                table@[old(row)@[t] as int]
            } else {
                old(row)@[t]
            },
{
    let len = row.len();
    let ghost f = row@;
    let n = if width < len {
        width
    } else {
        len
    };
    let mut i: usize = 0;
    while i < n
        invariant
            n <= len,
            len == f.len(),
            row@.len() == f.len(),
            table@.len() >= MAX_PALETTE,
            i <= n,
            n == crate::transform::spec_min(width as int, len as int),
            forall|t: int|
                0 <= t < f.len() ==> #[trigger] row@[t] == if t < i {
                    table@[f[t] as int]
                } else {
                    f[t]
                },
        decreases n - i,
    {
        let b = row[i];
        row[i] = table[b as usize];
        i += 1;
    }
}

/// `png_do_quantize`: an 8 bit RGB or RGBA row becomes palette indices
/// through the cube, and an 8 bit palette row goes through the index table.
/// Updates `color_type` (palette), `channels`, `pixel_depth` and
/// `rowbytes` for the RGB kinds. Other rows are left alone.
///
/// Verified (verus/theorems/QZ1.md): byte `t` of the first
/// `min(width, len / step)` is the cube's entry for pixel `t`, or the
/// table's for byte `t` of a palette row's first `min(width, len)`, and
/// every other byte is unchanged.
pub fn do_quantize(
    info: &mut RowInfo,
    row: &mut [u8],
    palette_lookup: Option<&[u8]>,
    quantize_lookup: Option<&[u8]>,
)
    ensures
        final(row)@.len() == old(row)@.len(),
        spec_quantize_rgb(*old(info), palette_lookup) ==> *final(info) == (RowInfo {
            color_type: 3,
            channels: 1,
            pixel_depth: 8,
            rowbytes: old(info).width as usize,
            ..*old(info)
        }),
        spec_quantize_rgb(*old(info), palette_lookup) ==> ({
            let step = spec_quantize_step(*old(info));
            let n = crate::transform::spec_min(old(info).width as int, old(row)@.len() as int / step);
            forall|t: int|
                0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < n {
                    palette_lookup.unwrap()@[spec_cube_index(
                        old(row)@[t * step],
                        old(row)@[t * step + 1],
                        old(row)@[t * step + 2],
                    )]
                } else {
                    old(row)@[t]
                }
        }),
        spec_quantize_palette(*old(info), quantize_lookup) ==> *final(info) == *old(info)
            && forall|t: int|
            0 <= t < old(row)@.len() ==> #[trigger] final(row)@[t] == if t < old(info).width {
                quantize_lookup.unwrap()@[old(row)@[t] as int]
            } else {
                old(row)@[t]
            },
        !spec_quantize_rgb(*old(info), palette_lookup) && !spec_quantize_palette(
            *old(info),
            quantize_lookup,
        ) ==> *final(info) == *old(info) && final(row)@ == old(row)@,
{
    if info.bit_depth != 8 {
        return ;
    }
    let width = ux(info.width);
    let step: usize = if info.color_type == 2 {
        3
    } else {
        4
    };
    match palette_lookup {
        Some(cube) if (info.color_type == 2 || info.color_type == 6) && cube.len() >= CUBE_LEN => {
            quantize_rgb(row, width, step, cube);
            info.color_type = 3;
            info.channels = 1;
            info.pixel_depth = 8;
            info.rowbytes = width;
            return ;
        },
        _ => {},
    }
    match quantize_lookup {
        Some(table) if info.color_type == 3 && table.len() >= MAX_PALETTE => {
            quantize_palette(row, width, table);
        },
        _ => {},
    }
}

// ---------------------------------------------------------- the reduction

/// Every index of the first `n` points inside the first `m` entries.
pub open spec fn spec_index_within(index: Seq<u8>, n: int, m: int) -> bool {
    forall|k: int| 0 <= k < n ==> #[trigger] index[k] < m
}

/// The histogram count of entry `i`, 0 past the histogram.
fn count(histogram: &[u16], i: u8) -> u16 {
    if (i as usize) < histogram.len() {
        histogram[i as usize]
    } else {
        0
    }
}

/// The least-used reduction: a bubble sort run until the least used
/// colours are past `maximum`, the used colours moved inside it (swapped,
/// with the index table recording the moves, or copied for
/// `full_quantize`), and each colour left out pointed at its nearest kept
/// one.
#[allow(clippy::cast_possible_truncation)]  // indices below 256
fn by_histogram(
    palette: &mut [Color],
    n: usize,
    maximum: usize,
    histogram: &[u16],
    full_quantize: bool,
    index: &mut [u8; MAX_PALETTE],
)
    requires
        maximum < n,
        n <= MAX_PALETTE,
        n <= old(palette)@.len(),
        spec_index_within(old(index)@, n as int, n as int),
    ensures
        final(palette)@.len() == old(palette)@.len(),
        forall|k: int| n <= k < MAX_PALETTE ==> #[trigger] final(index)@[k] == old(index)@[k],
        !full_quantize ==> spec_index_within(
            final(index)@,
            n as int,
            if maximum > 0 {
                maximum as int
            } else {
                1
            },
        ),
        full_quantize ==> final(index)@ == old(index)@,
{
    let ghost index0 = index@;
    let ghost plen = palette@.len();
    let mut sort = [0u8;MAX_PALETTE];
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            n <= MAX_PALETTE,
        decreases n - k,
    {
        sort[k] = k as u8;
        k += 1;
    }
    // A bubble sort run only until the least used colours are out.
    let mut i = n - 1;
    while i >= maximum
        invariant
            maximum < n <= MAX_PALETTE,
            i < n,
        decreases i + 1,
    {
        let mut done = true;
        let mut j: usize = 0;
        while j < i
            invariant
                i < n <= MAX_PALETTE,
                j <= i,
            decreases i - j,
        {
            if count(histogram, sort[j]) < count(histogram, sort[j + 1]) {
                sort.swap(j, j + 1);
                done = false;
            }
            j += 1;
        }
        if done || i == 0 {
            break ;
        }
        i -= 1;
    }
    // Move the used colours inside the limit. The search for one to move in
    // stops at the start of the list in place of running off it, which it
    // never does: the sort is a permutation of the first `n` indices, so
    // there are as many used colours past the limit as unused ones inside.
    let mut j = n;
    let mut i: usize = 0;
    while i < maximum
        invariant
            maximum < n <= MAX_PALETTE,
            n <= plen,
            palette@.len() == plen,
            j <= n,
            i <= maximum,
            spec_index_within(index@, n as int, n as int),
            forall|k: int| n <= k < MAX_PALETTE ==> #[trigger] index@[k] == index0[k],
            full_quantize ==> index@ == index0,
        decreases maximum - i,
    {
        if sort[i] as usize >= maximum {
            let mut found = false;
            while j > 0 && !found
                invariant
                    j <= n,
                    n <= MAX_PALETTE,
                    found ==> j < n,
                decreases j + if found {
                    0int
                } else {
                    1int
                },
            {
                j -= 1;
                if (sort[j] as usize) < maximum {
                    found = true;
                }
            }
            if !found {
                break ;
            }
            if full_quantize {
                palette[i] = palette[j];
            } else {
                palette.swap(i, j);
                // Indicate where the colour went.
                index[j] = i as u8;
                index[i] = j as u8;
            }
        }
        i += 1;
    }
    if !full_quantize {
        // The nearest kept colour for each one that was not kept.
        let mut k: usize = 0;
        while k < n
            invariant
                maximum < n <= MAX_PALETTE,
                n <= plen,
                palette@.len() == plen,
                k <= n,
                spec_index_within(index@, n as int, n as int),
                forall|q: int|
                    0 <= q < k ==> #[trigger] index@[q] < if maximum > 0 {
                        maximum as int
                    } else {
                        1
                    },
                forall|q: int| n <= q < MAX_PALETTE ==> #[trigger] index@[q] == index0[q],
            decreases n - k,
        {
            if index[k] as usize >= maximum {
                let d_index = index[k] as usize;
                let mut min_d = dist(palette[d_index], palette[0]);
                let mut min_k: usize = 0;
                let mut q: usize = 1;
                while q < maximum
                    invariant
                        maximum < n <= plen,
                        palette@.len() == plen,
                        d_index < n,
                        1 <= q,
                        q <= maximum || maximum == 0,
                        min_k < q,
                        min_k == 0 || min_k < maximum,
                    decreases maximum - q,
                {
                    let d = dist(palette[d_index], palette[q]);
                    if d < min_d {
                        min_d = d;
                        min_k = q;
                    }
                    q += 1;
                }
                index[k] = min_k as u8;
            }
            k += 1;
        }
    }
}

// ------------------------------------------- the closest-pair reduction

/// The lists of the closest-pair reduction, one head per distance.
pub const BUCKETS: usize = 769;
/// The most pairs of 256 colours.
pub const MAX_PAIRS: usize = 32640;
/// The heads, two bytes each, little-endian: the number of the node at the
/// head plus 1, or 0 for an empty list.
pub const HEADS_LEN: usize = 1538;
/// The scratch `reduce` needs without a histogram: the heads, then a node
/// of four bytes per pair of colours (the two colours' indices and the
/// link to the next node, as a head is). The fence serves it.
pub const SCRATCH_LEN: usize = 132098;

/// The two bytes at `at`, little-endian.
pub open spec fn spec_u16_at(s: Seq<u8>, at: int) -> int {
    s[at] as int + 256 * s[at + 1] as int
}

/// Node `t` of the scratch holds two different indices below `n` and a
/// link to a node before it.
pub open spec fn spec_node_ok(s: Seq<u8>, t: int, n: int) -> bool {
    let at = HEADS_LEN + 4 * t;
    &&& s[at] < n
    &&& s[at + 1] < n
    &&& s[at] != s[at + 1]
    &&& spec_u16_at(s, at + 2) <= t
}

/// The lists of `used` nodes: every head and every node's link within them.
pub open spec fn spec_lists_ok(s: Seq<u8>, used: int, n: int) -> bool {
    &&& s.len() >= SCRATCH_LEN
    &&& used <= MAX_PAIRS
    &&& forall|d: int| 0 <= d < BUCKETS ==> #[trigger] spec_u16_at(s, 2 * d) <= used
    &&& forall|t: int| 0 <= t < used ==> #[trigger] spec_node_ok(s, t, n)
}

/// `itp` (upstream's `index_to_palette`) and `pti` (`palette_to_index`)
/// are inverse permutations of the first `n` indices.
pub open spec fn spec_perm(itp: Seq<u8>, pti: Seq<u8>, n: int) -> bool {
    &&& itp.len() == MAX_PALETTE
    &&& pti.len() == MAX_PALETTE
    &&& forall|k: int| 0 <= k < n ==> #[trigger] itp[k] < n
    &&& forall|k: int| 0 <= k < n ==> #[trigger] pti[k] < n
    &&& forall|k: int| 0 <= k < n ==> #[trigger] pti[itp[k] as int] == k
    &&& forall|k: int| 0 <= k < n ==> #[trigger] itp[pti[k] as int] == k
}

/// The pairs before row `i` of a scan of `m` colours, twice over:
/// `i * (2m - i - 1)`.
pub open spec fn spec_pairs2(i: int, m: int) -> int {
    i * (2 * m - i - 1)
}

/// One pass's lists: each pair `i < j < nn` of colours no farther apart
/// than `max_d` becomes a node at the head of the list of its distance,
/// holding the two colours' original indices (`pti`); the scan stops after
/// the first row that leaves every list empty, as upstream's does. Returns
/// the nodes made.
#[allow(clippy::cast_possible_truncation)]  // indices below 256 and the bytes of a link
fn insert_pairs(
    palette: &[Color],
    Ghost(n): Ghost<usize>,
    nn: usize,
    max_d: usize,
    pti: &[u8; MAX_PALETTE],
    scratch: &mut [u8],
) -> (used: usize)
    requires
        1 <= nn <= n <= MAX_PALETTE,
        n <= palette@.len(),
        old(scratch)@.len() >= SCRATCH_LEN,
        forall|k: int| 0 <= k < n ==> #[trigger] pti@[k] < n,
        forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] pti@[a] != #[trigger] pti@[b],
    ensures
        final(scratch)@.len() == old(scratch)@.len(),
        spec_lists_ok(final(scratch)@, used as int, n as int),
{
    let ghost slen = scratch@.len();
    let mut q: usize = 0;
    while q < HEADS_LEN
        invariant
            scratch@.len() == slen,
            slen >= SCRATCH_LEN,
            q <= HEADS_LEN,
            forall|y: int| 0 <= y < q ==> #[trigger] scratch@[y] == 0,
        decreases HEADS_LEN - q,
    {
        scratch[q] = 0;
        q += 1;
    }
    let mut used: usize = 0;
    let mut i: usize = 0;
    while i + 1 < nn
        invariant
            1 <= nn <= n <= MAX_PALETTE,
            n <= palette@.len(),
            scratch@.len() == slen,
            slen >= SCRATCH_LEN,
            forall|k: int| 0 <= k < n ==> #[trigger] pti@[k] < n,
            forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] pti@[a] != #[trigger] pti@[b],
            i < nn,
            2 * used <= spec_pairs2(i as int, nn as int),
            spec_lists_ok(scratch@, used as int, n as int),
        decreases nn - i,
    {
        let mut j = i + 1;
        while j < nn
            invariant
                1 <= nn <= n <= MAX_PALETTE,
                n <= palette@.len(),
                scratch@.len() == slen,
                slen >= SCRATCH_LEN,
                forall|k: int| 0 <= k < n ==> #[trigger] pti@[k] < n,
                forall|a: int, b: int| 0 <= a < b < n ==> #[trigger] pti@[a] != #[trigger] pti@[b],
                i + 1 < nn,
                i + 1 <= j <= nn,
                2 * used <= spec_pairs2(i as int, nn as int) + 2 * (j - i - 1),
                spec_lists_ok(scratch@, used as int, n as int),
            decreases nn - j,
        {
            let d = dist(palette[i], palette[j]) as usize;
            if d <= max_d {
                proof {
                    assert(spec_pairs2(i as int, nn as int) + 2 * (nn - i - 1) <= 65280) by (
                    nonlinear_arith)
                        requires
                            i + 1 < nn,
                            nn <= 256,
                    {
                        assert(65280 >= nn * (nn - 1)) by (nonlinear_arith)
                            requires
                                1 <= nn <= 256,
                        ;
                        assert(nn * (nn - 1) - (spec_pairs2(i as int, nn as int) + 2 * (nn - i
                            - 1)) == (nn - i - 1) * (nn - i - 2)) by (nonlinear_arith);
                        assert((nn - i - 1) * (nn - i - 2) >= 0) by (nonlinear_arith)
                            requires
                                i + 1 < nn,
                        ;
                    }
                }
                let ghost before = scratch@;
                let at = HEADS_LEN + used * 4;
                let h0 = scratch[2 * d];
                let h1 = scratch[2 * d + 1];
                let left = pti[i];
                let right = pti[j];
                scratch[at] = left;
                scratch[at + 1] = right;
                scratch[at + 2] = h0;
                scratch[at + 3] = h1;
                let link = used + 1;
                scratch[2 * d] = (link % 256) as u8;
                scratch[2 * d + 1] = (link / 256) as u8;
                proof {
                    let s1 = scratch@;
                    assert(spec_u16_at(before, 2 * d as int) <= used);
                    assert(spec_node_ok(s1, used as int, n as int));
                    assert forall|t: int| 0 <= t < used + 1 implies #[trigger] spec_node_ok(
                        s1,
                        t,
                        n as int,
                    ) by {
                        if t < used {
                            assert(spec_node_ok(before, t, n as int));
                            assert(s1[HEADS_LEN + 4 * t] == before[HEADS_LEN + 4 * t]);
                            assert(s1[HEADS_LEN + 4 * t + 1] == before[HEADS_LEN + 4 * t + 1]);
                            assert(s1[HEADS_LEN + 4 * t + 2] == before[HEADS_LEN + 4 * t + 2]);
                            assert(s1[HEADS_LEN + 4 * t + 3] == before[HEADS_LEN + 4 * t + 3]);
                        }
                    }
                    assert forall|e: int| 0 <= e < BUCKETS implies #[trigger] spec_u16_at(
                        s1,
                        2 * e,
                    ) <= used + 1 by {
                        if e != d {
                            assert(spec_u16_at(before, 2 * e) <= used);
                        }
                    }
                }
                used += 1;
            }
            j += 1;
        }
        proof {
            assert(spec_pairs2(i as int, nn as int) + 2 * (nn - i - 1) == spec_pairs2(
                i + 1,
                nn as int,
            )) by (nonlinear_arith);
        }
        if used == 0 {
            break ;
        }
        i += 1;
    }
    used
}

/// The link at `at`.
fn u16_at(s: &[u8], at: usize) -> (r: usize)
    requires
        at + 1 < s@.len(),
    ensures
        r == spec_u16_at(s@, at as int),
{
    s[at] as usize + 256 * s[at + 1] as usize
}

/// The state of the closest-pair reduction: the colours it started with
/// (`n`), whether the index table is kept, the table, and the two index
/// maps (upstream's `index_to_palette` and `palette_to_index`).
struct Reduction {
    n: usize,
    full: bool,
    index: [u8; MAX_PALETTE],
    itp: [u8; MAX_PALETTE],
    pti: [u8; MAX_PALETTE],
}

/// The reduction's invariant with `nn` colours left: the maps are inverse
/// permutations of the first `n` indices and, when the table is kept,
/// every index of it points inside the colours left.
pub open spec fn spec_reduction_ok(
    n: int,
    full: bool,
    index: Seq<u8>,
    itp: Seq<u8>,
    pti: Seq<u8>,
    nn: int,
) -> bool {
    &&& n <= MAX_PALETTE
    &&& spec_perm(itp, pti, n)
    &&& !full ==> spec_index_within(index, n, nn)
}

/// One merge: colour `j` goes, the colour at the end of the palette
/// (`nn - 1`) takes its place, the index table points what pointed at `j`
/// at `nj` and what pointed at the end at `j`'s place, and the two index
/// maps swap `j` with the end.
#[allow(clippy::cast_possible_truncation)]  // an index below 256
fn merge_one(palette: &mut [Color], st: &mut Reduction, nn: usize, j: u8, nj: u8)
    requires
        1 <= nn <= old(st).n,
        old(st).n <= old(palette)@.len(),
        j < old(st).n,
        nj < old(st).n,
        j != nj,
        old(st).itp@[j as int] < nn,
        old(st).itp@[nj as int] < nn,
        spec_reduction_ok(
            old(st).n as int,
            old(st).full,
            old(st).index@,
            old(st).itp@,
            old(st).pti@,
            nn as int,
        ),
    ensures
        final(palette)@.len() == old(palette)@.len(),
        final(st).n == old(st).n,
        final(st).full == old(st).full,
        spec_reduction_ok(
            final(st).n as int,
            final(st).full,
            final(st).index@,
            final(st).itp@,
            final(st).pti@,
            nn - 1,
        ),
        final(st).full ==> final(st).index@ == old(st).index@,
        forall|k: int|
            old(st).n <= k < MAX_PALETTE ==> #[trigger] final(st).index@[k] == old(st).index@[k],
{
    let n = st.n;
    let nn1 = nn - 1;
    let a = st.itp[j as usize];
    let b = st.itp[nj as usize];
    assert(a != b) by {
        assert(st.pti@[a as int] == j);
        assert(st.pti@[b as int] == nj);
    }
    palette[a as usize] = palette[nn1];
    if !st.full {
        let ghost index0 = st.index@;
        let mut k: usize = 0;
        while k < n
            invariant
                n == st.n,
                1 <= nn <= n <= MAX_PALETTE,
                nn1 == nn - 1,
                a < nn,
                b < nn,
                a != b,
                k <= n,
                st.index@.len() == MAX_PALETTE,
                spec_index_within(index0, n as int, nn as int),
                forall|q: int| 0 <= q < k ==> #[trigger] st.index@[q] < nn1,
                forall|q: int| k <= q < MAX_PALETTE ==> #[trigger] st.index@[q] == index0[q],
            decreases n - k,
        {
            let mut x = st.index[k];
            if x == a {
                x = b;
            }
            if x as usize == nn1 {
                x = a;
            }
            st.index[k] = x;
            k += 1;
        }
    }
    let ghost itp0 = st.itp@;
    let ghost pti0 = st.pti@;
    let p = st.pti[nn1];
    st.itp[p as usize] = a;
    st.pti[a as usize] = p;
    st.itp[j as usize] = nn1 as u8;
    st.pti[nn1] = j;
    proof {
        let (itp1, pti1) = (st.itp@, st.pti@);
        assert(itp0[p as int] == nn1);
        assert(p == j <==> a == nn1);
        assert forall|k: int| 0 <= k < n implies #[trigger] itp1[k] < n && pti1[itp1[k] as int]
            == k by {
            if k == j {
            } else if k == p {
            } else {
                assert(itp0[k] != a && itp0[k] != nn1) by {
                    assert(pti0[itp0[k] as int] == k);
                }
            }
        }
        assert forall|m: int| 0 <= m < n implies #[trigger] pti1[m] < n && itp1[pti1[m] as int]
            == m by {
            if m == nn1 {
            } else if m == a {
            } else {
                assert(pti0[m] != j && pti0[m] != p) by {
                    assert(itp0[pti0[m] as int] == m);
                }
            }
        }
    }
}

/// The lists of one pass, distance by distance up to `max_d`, newest
/// first: each pair whose two colours are both still in the palette is
/// merged, until `maximum` colours are left. Returns the colours left.
fn merge_lists(
    palette: &mut [Color],
    st: &mut Reduction,
    nn: usize,
    maximum: usize,
    max_d: usize,
    scratch: &[u8],
    Ghost(used): Ghost<usize>,
) -> (r: usize)
    requires
        maximum < nn <= old(st).n,
        old(st).n <= old(palette)@.len(),
        spec_lists_ok(scratch@, used as int, old(st).n as int),
        spec_reduction_ok(
            old(st).n as int,
            old(st).full,
            old(st).index@,
            old(st).itp@,
            old(st).pti@,
            nn as int,
        ),
    ensures
        maximum <= r <= nn,
        final(palette)@.len() == old(palette)@.len(),
        final(st).n == old(st).n,
        final(st).full == old(st).full,
        spec_reduction_ok(
            final(st).n as int,
            final(st).full,
            final(st).index@,
            final(st).itp@,
            final(st).pti@,
            r as int,
        ),
        final(st).full ==> final(st).index@ == old(st).index@,
        forall|k: int|
            old(st).n <= k < MAX_PALETTE ==> #[trigger] final(st).index@[k] == old(st).index@[k],
{
    let ghost plen = palette@.len();
    let ghost index0 = st.index@;
    let ghost n = st.n;
    let ghost full = st.full;
    let top = if max_d < BUCKETS - 1 {
        max_d
    } else {
        BUCKETS - 1
    };
    let ghost nn0 = nn;
    let mut nn = nn;
    let mut d: usize = 0;
    while d <= top && nn > maximum
        invariant
            st.n == n,
            st.full == full,
            maximum <= nn <= n,
            nn <= nn0,
            n <= plen,
            palette@.len() == plen,
            top < BUCKETS,
            spec_lists_ok(scratch@, used as int, n as int),
            spec_reduction_ok(n as int, full, st.index@, st.itp@, st.pti@, nn as int),
            full ==> st.index@ == index0,
            forall|k: int| n <= k < MAX_PALETTE ==> #[trigger] st.index@[k] == index0[k],
        decreases BUCKETS - d,
    {
        let mut link = u16_at(scratch, 2 * d);
        while link != 0 && nn > maximum
            invariant
                st.n == n,
                st.full == full,
                maximum <= nn <= n,
                nn <= nn0,
                n <= plen,
                palette@.len() == plen,
                spec_lists_ok(scratch@, used as int, n as int),
                link <= used,
                spec_reduction_ok(n as int, full, st.index@, st.itp@, st.pti@, nn as int),
                full ==> st.index@ == index0,
                forall|k: int| n <= k < MAX_PALETTE ==> #[trigger] st.index@[k] == index0[k],
            decreases link,
        {
            let t = link - 1;
            proof {
                assert(spec_node_ok(scratch@, t as int, n as int));
            }
            let at = HEADS_LEN + 4 * t;
            let left = scratch[at];
            let right = scratch[at + 1];
            let next = u16_at(scratch, at + 2);
            if (st.itp[left as usize] as usize) < nn && (st.itp[right as usize] as usize) < nn {
                let (j, nj) = if !nn.is_multiple_of(2) {
                    (left, right)
                } else {
                    (right, left)
                };
                merge_one(palette, st, nn, j, nj);
                nn -= 1;
            }
            link = next;
        }
        d += 1;
    }
    nn
}

/// The closest-pair reduction: in passes of growing distance (96, 192, and
/// so on to 768, past which every pair is in the lists), the pairs no
/// farther apart are listed and merged until `maximum` colours are left.
/// Returns the colours left.
#[allow(clippy::cast_possible_truncation)]  // indices below 256
fn by_distance(
    palette: &mut [Color],
    n: usize,
    maximum: usize,
    full_quantize: bool,
    index: &mut [u8; MAX_PALETTE],
    scratch: &mut [u8],
) -> (r: usize)
    requires
        1 <= maximum < n <= MAX_PALETTE,
        n <= old(palette)@.len(),
        old(scratch)@.len() >= SCRATCH_LEN,
        spec_index_within(old(index)@, n as int, n as int),
    ensures
        maximum <= r <= n,
        final(palette)@.len() == old(palette)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        !full_quantize ==> spec_index_within(final(index)@, n as int, r as int),
        full_quantize ==> final(index)@ == old(index)@,
        forall|k: int| n <= k < MAX_PALETTE ==> #[trigger] final(index)@[k] == old(index)@[k],
{
    let ghost index0 = index@;
    let ghost plen = palette@.len();
    let ghost slen = scratch@.len();
    let mut st = Reduction {
        n,
        full: full_quantize,
        index: *index,
        itp: [0u8;MAX_PALETTE],
        pti: [0u8;MAX_PALETTE],
    };
    let mut k: usize = 0;
    while k < n
        invariant
            st.n == n,
            st.full == full_quantize,
            st.index@ == index0,
            n <= MAX_PALETTE,
            k <= n,
            st.itp@.len() == MAX_PALETTE,
            st.pti@.len() == MAX_PALETTE,
            forall|q: int| 0 <= q < k ==> #[trigger] st.itp@[q] == q,
            forall|q: int| 0 <= q < k ==> #[trigger] st.pti@[q] == q,
        decreases n - k,
    {
        st.itp[k] = k as u8;
        st.pti[k] = k as u8;
        k += 1;
    }
    let mut nn = n;
    let mut max_d: usize = 96;
    while nn > maximum && max_d <= 768
        invariant
            st.n == n,
            st.full == full_quantize,
            1 <= maximum <= nn <= n <= MAX_PALETTE,
            n <= plen,
            palette@.len() == plen,
            scratch@.len() == slen,
            slen >= SCRATCH_LEN,
            max_d <= 864,
            spec_reduction_ok(n as int, full_quantize, st.index@, st.itp@, st.pti@, nn as int),
            full_quantize ==> st.index@ == index0,
            forall|q: int| n <= q < MAX_PALETTE ==> #[trigger] st.index@[q] == index0[q],
        decreases 864 - max_d,
    {
        proof {
            assert forall|a: int, b: int| 0 <= a < b < n implies #[trigger] st.pti@[a]
                != #[trigger] st.pti@[b] by {
                assert(st.itp@[st.pti@[a] as int] == a);
                assert(st.itp@[st.pti@[b] as int] == b);
            }
        }
        let used = insert_pairs(palette, Ghost(n), nn, max_d, &st.pti, scratch);
        if used > 0 {
            nn = merge_lists(palette, &mut st, nn, maximum, max_d, scratch, Ghost(used));
        }
        max_d += 96;
    }
    *index = st.index;
    nn
}

/// `reduce`'s premise beyond the palette's length: at most `MAX_PALETTE`
/// entries and, when it reduces without a histogram, at least one colour to
/// keep and a scratch of `SCRATCH_LEN` bytes. `plan` (QS2) ensures it.
pub open spec fn spec_reduce_ready(
    num_palette: int,
    maximum: int,
    has_histogram: bool,
    scratch_len: int,
) -> bool {
    &&& num_palette <= MAX_PALETTE
    &&& num_palette > maximum && !has_histogram ==> maximum >= 1 && scratch_len >= SCRATCH_LEN
}

/// The part of `png_set_quantize` that reduces `palette` (its first
/// `num_palette` entries, modified in place) to `maximum` colours when it
/// has more; returns the number of colours left. `index` becomes the 256
/// entry table of the colour that replaces each one (the identity, then
/// the reduction's moves, unless `full_quantize`). With a `histogram` the
/// least used colours go; without, the closest pairs, in `scratch`.
///
/// Verified (verus/theorems/QZ1.md): no panic, an end, and the result: the
/// number of entries when there are no more than `maximum`; `maximum`
/// with a histogram; at least `maximum` and at most `num_palette` without.
/// Every index of the first `num_palette` points inside the result (inside
/// the first entry when the result is 0), and the rest are the identity.
#[allow(clippy::cast_possible_truncation)]  // indices below 256
pub fn reduce(
    palette: &mut [Color],
    num_palette: usize,
    maximum: usize,
    histogram: Option<&[u16]>,
    full_quantize: bool,
    index: &mut [u8; MAX_PALETTE],
    scratch: &mut [u8],
) -> (r: usize)
    requires
        num_palette <= old(palette)@.len(),
        spec_reduce_ready(
            num_palette as int,
            maximum as int,
            histogram is Some,
            old(scratch)@.len() as int,
        ),
    ensures
        final(palette)@.len() == old(palette)@.len(),
        final(scratch)@.len() == old(scratch)@.len(),
        forall|k: int| num_palette <= k < MAX_PALETTE ==> #[trigger] final(index)@[k] == k,
        num_palette <= maximum ==> r == num_palette && forall|k: int|
            0 <= k < MAX_PALETTE ==> #[trigger] final(index)@[k] == k,
        num_palette > maximum ==> maximum <= r <= num_palette,
        num_palette > maximum && histogram is Some ==> r == maximum,
        !full_quantize ==> spec_index_within(
            final(index)@,
            num_palette as int,
            if r > 0 {
                r as int
            } else {
                1
            },
        ),
{
    let mut k: usize = 0;
    while k < MAX_PALETTE
        invariant
            k <= MAX_PALETTE,
            forall|q: int| 0 <= q < k ==> #[trigger] index@[q] == q,
        decreases MAX_PALETTE - k,
    {
        index[k] = k as u8;
        k += 1;
    }
    if num_palette <= maximum {
        return num_palette;
    }
    match histogram {
        Some(hist) => {
            by_histogram(palette, num_palette, maximum, hist, full_quantize, index);
            maximum
        },
        None => by_distance(palette, num_palette, maximum, full_quantize, index, scratch),
    }
}

/// `png_set_quantize`'s argument checks: the palette's size and the
/// largest number of colours to keep, or `None` for the error
/// "png_set_quantize: invalid palette size".
///
/// `num_palette` must be 0 to 256 and `maximum_colors` not negative; a
/// `maximum_colors` above 256 reduces nothing, so it is clamped, not
/// refused. A `maximum_colors` of 0 for a palette that is not empty and has
/// no histogram is refused: the reduction by distance never ends then.
///
/// Verified (verus/theorems/QS1.md): exactly that.
#[allow(clippy::manual_range_contains)]  // upstream's tests, as Verus specifies them
#[allow(clippy::cast_sign_loss)]  // each cast is of a value tested not negative
pub fn sizes(num_palette: i32, maximum_colors: i32, has_histogram: bool) -> (r: Option<(usize, usize)>)
    ensures
        r is None <==> (num_palette < 0 || num_palette > 256 || maximum_colors < 0 || (
        maximum_colors == 0 && num_palette > 0 && !has_histogram)),
        r matches Some((count, maximum)) ==> count == num_palette && maximum == if maximum_colors
            <= 256 {
            maximum_colors as int
        } else {
            256
        },
{
    if num_palette < 0 || num_palette > 256 || maximum_colors < 0 {
        return None;
    }
    let count = num_palette as usize;
    let maximum = if maximum_colors <= 256 {
        maximum_colors as usize
    } else {
        MAX_PALETTE
    };
    if maximum == 0 && count > 0 && !has_histogram {
        return None;
    }
    Some((count, maximum))
}

/// `png_set_quantize`'s plan: `sizes`, and whether the reduction needs its
/// scratch. Upstream allocates the closest-pair lists exactly when
/// `num_palette > maximum_colors` with no histogram (pngrtran.c); the fence
/// allocates `SCRATCH_LEN` bytes on this flag and passes the three values
/// to `reduce`.
///
/// Verified (verus/theorems/QS2.md): `sizes`' refusals and values, the flag
/// upstream's test, and `reduce`'s premise (`spec_reduce_ready`) met by a
/// scratch of `SCRATCH_LEN` bytes when the flag is set and of any length
/// when it is not.
#[allow(clippy::manual_map)]  // a `match`, whose arms Verus reads without `Option::map`'s spec
pub fn plan(num_palette: i32, maximum_colors: i32, has_histogram: bool) -> (r: Option<
    (usize, usize, bool),
>)
    ensures
        r is None <==> (num_palette < 0 || num_palette > 256 || maximum_colors < 0 || (
        maximum_colors == 0 && num_palette > 0 && !has_histogram)),
        r matches Some((count, maximum, scratch)) ==> {
            &&& count == num_palette
            &&& maximum == if maximum_colors <= 256 {
                maximum_colors as int
            } else {
                256
            }
            &&& scratch == (num_palette > maximum_colors && !has_histogram)
            &&& forall|len: int|
                #![trigger spec_reduce_ready(count as int, maximum as int, has_histogram, len)]
                (scratch ==> len >= SCRATCH_LEN) ==> spec_reduce_ready(
                    count as int,
                    maximum as int,
                    has_histogram,
                    len,
                )
        },
{
    match sizes(num_palette, maximum_colors, has_histogram) {
        None => None,
        Some((count, maximum)) => Some((count, maximum, count > maximum && !has_histogram)),
    }
}

} // verus!
#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn sizes_refuse_and_clamp_as_upstream() {
        assert_eq!(sizes(0, 0, false), Some((0, 0)));
        assert_eq!(sizes(256, 256, false), Some((256, 256)));
        assert_eq!(sizes(256, 257, false), Some((256, 256)));
        assert_eq!(sizes(16, i32::MAX, false), Some((16, 256)));
        assert_eq!(sizes(16, 8, false), Some((16, 8)));
        assert_eq!(sizes(-1, 8, false), None);
        assert_eq!(sizes(257, 8, false), None);
        assert_eq!(sizes(16, -1, true), None);
        // 0 colours to keep: refused without a histogram, for a palette.
        assert_eq!(sizes(16, 0, false), None);
        assert_eq!(sizes(16, 0, true), Some((16, 0)));
        assert_eq!(sizes(1, 0, false), None);
    }

    /// `plan` against upstream's tests written out in `i64`: the scratch
    /// exactly when `num_palette > maximum_colors` with no histogram, and
    /// then at least one colour to keep.
    #[test]
    fn plan_needs_scratch_as_upstream_allocates() {
        let edges = [
            i32::MIN,
            -257,
            -1,
            0,
            1,
            2,
            7,
            8,
            9,
            255,
            256,
            257,
            300,
            i32::MAX,
        ];
        for &n in &edges {
            for &m in &edges {
                for h in [false, true] {
                    let (n64, m64) = (i64::from(n), i64::from(m));
                    let refused =
                        !(0..=256).contains(&n64) || m64 < 0 || (m64 == 0 && n64 > 0 && !h);
                    let got = plan(n, m, h);
                    if refused {
                        assert_eq!(got, None, "{n} {m} {h}");
                        continue;
                    }
                    let (count, maximum, scratch) = got.unwrap();
                    assert_eq!(i64::try_from(count).unwrap(), n64);
                    assert_eq!(i64::try_from(maximum).unwrap(), m64.min(256));
                    assert_eq!(scratch, n64 > m64 && !h, "{n} {m} {h}");
                    if scratch {
                        assert!(maximum >= 1);
                    }
                    assert_eq!(sizes(n, m, h), Some((count, maximum)));
                }
            }
        }
    }

    fn color(r: u8, g: u8, b: u8) -> Color {
        Color {
            red: r,
            green: g,
            blue: b,
        }
    }

    fn identity() -> [u8; MAX_PALETTE] {
        std::array::from_fn(|i| u8::try_from(i).unwrap())
    }

    #[test]
    fn a_palette_within_the_maximum_is_left_alone() {
        let mut p = [color(1, 2, 3), color(4, 5, 6)];
        let mut idx = identity();
        assert_eq!(
            reduce(
                &mut p,
                2,
                2,
                None,
                false,
                &mut idx,
                &mut vec![0u8; SCRATCH_LEN]
            ),
            2
        );
        assert_eq!(p, [color(1, 2, 3), color(4, 5, 6)]);
        assert_eq!(idx, identity());
    }

    #[test]
    fn a_histogram_reduction_permutes_the_palette_and_points_every_index_inside_the_maximum() {
        let original = [
            color(0, 0, 0),
            color(10, 10, 10),
            color(200, 0, 0),
            color(250, 0, 0),
        ];
        let mut p = original;
        let hist = [100u16, 1, 50, 2];
        let mut idx = identity();
        assert_eq!(
            reduce(
                &mut p,
                4,
                2,
                Some(&hist),
                false,
                &mut idx,
                &mut vec![0u8; SCRATCH_LEN]
            ),
            2
        );
        // Upstream swaps palette entries by the rank of the colours (it
        // indexes the palette with the sort's position), so which colours
        // stay is its choice; the comparison with libpng in tests/abi/api.c
        // pins it. What must hold: nothing is lost and every old index maps
        // to one of the kept entries.
        let mut sorted: Vec<_> = p.iter().map(|c| (c.red, c.green, c.blue)).collect();
        sorted.sort_unstable();
        let mut want: Vec<_> = original.iter().map(|c| (c.red, c.green, c.blue)).collect();
        want.sort_unstable();
        assert_eq!(sorted, want);
        for (k, &v) in idx.iter().enumerate().take(4) {
            assert!(usize::from(v) < 2, "index {k} is {v}");
        }
    }

    #[test]
    fn the_closest_pairs_merge_until_the_maximum_is_reached() {
        let mut p = [
            color(0, 0, 0),
            color(2, 0, 0),
            color(100, 100, 100),
            color(104, 100, 100),
            color(255, 255, 255),
        ];
        let mut idx = identity();
        assert_eq!(
            reduce(
                &mut p,
                5,
                3,
                None,
                false,
                &mut idx,
                &mut vec![0u8; SCRATCH_LEN]
            ),
            3
        );
        let left: Vec<Color> = p[..3].to_vec();
        assert!(left.contains(&color(255, 255, 255)));
        for (k, &v) in idx.iter().enumerate().take(5) {
            assert!(usize::from(v) < 3, "index {k} is {v}");
        }
    }

    #[test]
    fn the_cube_picks_the_nearest_entry_and_rows_follow_it() {
        let p = [color(0, 0, 0), color(255, 255, 255), color(255, 0, 0)];
        let mut cube = vec![0u8; CUBE_LEN];
        build_cube(&p, 3, &mut cube, &mut vec![0u8; CUBE_LEN]);
        assert_eq!(cube.len(), CUBE_LEN);
        assert_eq!(cube[0], 0);
        assert_eq!(cube[CUBE_LEN - 1], 1);
        assert_eq!(cube[31 << 10], 2);
        let mut info = RowInfo {
            width: 3,
            rowbytes: 12,
            color_type: 6,
            bit_depth: 8,
            channels: 4,
            pixel_depth: 32,
        };
        let mut row = [255, 10, 5, 77, 3, 3, 3, 0, 250, 250, 250, 255];
        do_quantize(&mut info, &mut row, Some(&cube), None);
        assert_eq!(row[..3], [2, 0, 1]);
        assert_eq!(
            (
                info.color_type,
                info.channels,
                info.pixel_depth,
                info.rowbytes
            ),
            (3, 1, 8, 3)
        );
        let mut pal = RowInfo {
            color_type: 3,
            channels: 1,
            pixel_depth: 8,
            rowbytes: 3,
            ..info
        };
        let table: Vec<u8> = (0..=255u8).map(|v| 255 - v).collect();
        let mut r = [0, 1, 2];
        do_quantize(&mut pal, &mut r, None, Some(&table));
        assert_eq!(r, [255, 254, 253]);
    }

    #[test]
    fn the_cube_holds_the_first_nearest_entry_for_every_cell() {
        let p = [
            color(0, 0, 0),
            color(8, 8, 8),
            color(255, 0, 0),
            color(0, 255, 0),
            color(0, 0, 255),
            color(128, 128, 128),
            color(128, 128, 128),
            color(200, 100, 50),
        ];
        let mut cube = vec![0u8; CUBE_LEN];
        let mut distance = vec![0u8; CUBE_LEN];
        build_cube(&p, p.len(), &mut cube, &mut distance);
        let axis = |x: usize, c: u8| (i32::try_from(x).unwrap() - i32::from(c >> 3)).abs();
        for x in 0..CUBE_LEN {
            let d = |e: &Color| {
                let (dr, dg, db) = (
                    axis(x >> 10, e.red),
                    axis((x >> 5) & 31, e.green),
                    axis(x & 31, e.blue),
                );
                dr.max(dg).max(db) + dr + dg + db
            };
            let best = (0..p.len()).min_by_key(|&i| (d(&p[i]), i)).unwrap();
            assert_eq!(usize::from(cube[x]), best, "cell {x:#x}");
            assert_eq!(i32::from(distance[x]), d(&p[best]), "cell {x:#x}");
        }
        // The two equal entries: the first wins.
        assert!(cube.iter().all(|&c| c != 6));
    }

    #[test]
    fn short_cube_slices_and_rows_without_a_table_are_left_alone() {
        let p = [color(1, 2, 3)];
        let (mut cube, mut distance) = (vec![7u8; CUBE_LEN - 1], vec![9u8; CUBE_LEN]);
        build_cube(&p, 1, &mut cube, &mut distance);
        assert!(cube.iter().all(|&c| c == 7) && distance.iter().all(|&c| c == 9));
        let mut info = RowInfo {
            width: 2,
            rowbytes: 6,
            color_type: 2,
            bit_depth: 8,
            channels: 3,
            pixel_depth: 24,
        };
        let mut row = [1, 2, 3, 4, 5, 6];
        let short = vec![0u8; CUBE_LEN - 1];
        do_quantize(&mut info, &mut row, Some(&short), None);
        assert_eq!((row, info.color_type), ([1, 2, 3, 4, 5, 6], 2));
        info.bit_depth = 16;
        let cube = vec![0u8; CUBE_LEN];
        do_quantize(&mut info, &mut row, Some(&cube), None);
        assert_eq!((row, info.color_type), ([1, 2, 3, 4, 5, 6], 2));
    }

    #[test]
    fn a_histogram_reduction_to_nothing_points_every_index_at_the_first_entry() {
        let mut p = [color(9, 9, 9), color(1, 1, 1), color(5, 5, 5)];
        let mut idx = [0u8; MAX_PALETTE];
        let n = reduce(&mut p, 3, 0, Some(&[3, 2, 1]), false, &mut idx, &mut []);
        assert_eq!(n, 0);
        assert_eq!(idx[..3], [0, 0, 0]);
        assert_eq!(idx[3..], identity()[3..]);
    }

    #[test]
    fn every_closest_pair_reduction_keeps_the_indices_inside_the_palette() {
        let mut seed = 0x2545_f491_u32;
        let mut next = || {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            seed
        };
        let mut scratch = vec![0u8; SCRATCH_LEN];
        for round in 0..60 {
            let n = 2 + (next() % 255) as usize;
            let maximum = 1 + (next() as usize % (n - 1));
            let mut p: Vec<Color> = (0..n)
                .map(|_| {
                    let v = next();
                    let [r, g, b, _] = v.to_le_bytes();
                    color(r, g, b)
                })
                .collect();
            let mut idx = [0u8; MAX_PALETTE];
            let kept = reduce(&mut p, n, maximum, None, false, &mut idx, &mut scratch);
            assert_eq!(kept, maximum, "round {round}: n {n}");
            assert!(
                idx[..n].iter().all(|&v| usize::from(v) < kept),
                "round {round}"
            );
        }
    }

    /// Palettes `png_set_quantize` leaves in Wolfi's libpng 1.6.59 for the
    /// same inputs (both reductions; the cases were run through a C
    /// harness), which pin the order the reductions work in.
    #[test]
    fn the_reductions_leave_libpngs_palettes() {
        type Case<'a> = (
            usize,
            usize,
            Option<&'a [u16]>,
            &'a [[u8; 3]],
            &'a [[u8; 3]],
        );
        let cases: [Case; 6] = [
            (
                10,
                4,
                Some(&[36, 19, 35, 11, 6, 37, 36, 12, 23, 6][..]),
                &[
                    [165, 77, 202],
                    [24, 37, 48],
                    [187, 29, 109],
                    [19, 44, 222],
                    [214, 35, 123],
                    [46, 217, 30],
                    [63, 114, 31],
                    [203, 25, 113],
                    [23, 68, 148],
                    [214, 73, 60],
                ],
                &[
                    [203, 25, 113],
                    [24, 37, 48],
                    [46, 217, 30],
                    [19, 44, 222],
                    [214, 35, 123],
                    [187, 29, 109],
                    [63, 114, 31],
                    [165, 77, 202],
                    [23, 68, 148],
                    [214, 73, 60],
                ],
            ),
            (
                12,
                5,
                Some(&[17, 30, 4, 3, 19, 36, 28, 18, 24, 22, 1, 29][..]),
                &[
                    [8, 7, 26],
                    [63, 54, 40],
                    [59, 58, 46],
                    [38, 31, 23],
                    [31, 10, 38],
                    [63, 43, 57],
                    [36, 9, 15],
                    [53, 21, 43],
                    [19, 62, 53],
                    [5, 9, 40],
                    [43, 44, 63],
                    [58, 8, 11],
                ],
                &[
                    [43, 44, 63],
                    [63, 54, 40],
                    [5, 9, 40],
                    [19, 62, 53],
                    [36, 9, 15],
                    [63, 43, 57],
                    [31, 10, 38],
                    [53, 21, 43],
                    [38, 31, 23],
                    [59, 58, 46],
                    [8, 7, 26],
                    [58, 8, 11],
                ],
            ),
            (
                10,
                3,
                None,
                &[
                    [181, 86, 59],
                    [252, 30, 111],
                    [147, 66, 126],
                    [203, 200, 254],
                    [41, 85, 229],
                    [205, 142, 70],
                    [220, 142, 212],
                    [183, 194, 118],
                    [77, 42, 90],
                    [77, 118, 119],
                ],
                &[
                    [203, 200, 254],
                    [41, 85, 229],
                    [147, 66, 126],
                    [203, 200, 254],
                    [41, 85, 229],
                    [77, 42, 90],
                    [183, 194, 118],
                    [183, 194, 118],
                    [77, 42, 90],
                    [77, 118, 119],
                ],
            ),
            (
                16,
                6,
                None,
                &[
                    [47, 40, 16],
                    [6, 58, 50],
                    [50, 51, 50],
                    [13, 61, 51],
                    [7, 24, 8],
                    [26, 56, 20],
                    [14, 43, 6],
                    [13, 0, 19],
                    [12, 46, 3],
                    [9, 26, 48],
                    [19, 32, 44],
                    [46, 60, 15],
                    [14, 62, 59],
                    [61, 61, 39],
                    [10, 18, 13],
                    [43, 33, 61],
                ],
                &[
                    [19, 32, 44],
                    [6, 58, 50],
                    [46, 60, 15],
                    [13, 0, 19],
                    [7, 24, 8],
                    [43, 33, 61],
                    [46, 60, 15],
                    [13, 0, 19],
                    [43, 33, 61],
                    [46, 60, 15],
                    [19, 32, 44],
                    [46, 60, 15],
                    [14, 62, 59],
                    [61, 61, 39],
                    [10, 18, 13],
                    [43, 33, 61],
                ],
            ),
            (
                9,
                2,
                None,
                &[
                    [22, 14, 21],
                    [14, 12, 15],
                    [25, 14, 12],
                    [31, 22, 1],
                    [1, 17, 30],
                    [16, 12, 22],
                    [28, 22, 23],
                    [5, 14, 6],
                    [14, 30, 12],
                ],
                &[
                    [5, 14, 6],
                    [31, 22, 1],
                    [1, 17, 30],
                    [31, 22, 1],
                    [1, 17, 30],
                    [5, 14, 6],
                    [28, 22, 23],
                    [5, 14, 6],
                    [14, 30, 12],
                ],
            ),
            (
                14,
                7,
                None,
                &[
                    [61, 198, 102],
                    [244, 91, 222],
                    [170, 44, 202],
                    [237, 205, 43],
                    [81, 87, 65],
                    [14, 77, 238],
                    [74, 242, 179],
                    [79, 67, 10],
                    [7, 52, 71],
                    [222, 99, 108],
                    [14, 128, 108],
                    [149, 123, 166],
                    [132, 214, 67],
                    [31, 181, 234],
                ],
                &[
                    [149, 123, 166],
                    [244, 91, 222],
                    [7, 52, 71],
                    [237, 205, 43],
                    [222, 99, 108],
                    [14, 77, 238],
                    [74, 242, 179],
                    [222, 99, 108],
                    [7, 52, 71],
                    [222, 99, 108],
                    [149, 123, 166],
                    [149, 123, 166],
                    [132, 214, 67],
                    [31, 181, 234],
                ],
            ),
        ];
        let mut scratch = vec![0u8; SCRATCH_LEN];
        for (k, (n, maximum, hist, input, want)) in cases.into_iter().enumerate() {
            let mut p: Vec<Color> = input.iter().map(|&[r, g, b]| color(r, g, b)).collect();
            let mut idx = [0u8; MAX_PALETTE];
            assert_eq!(
                reduce(&mut p, n, maximum, hist, false, &mut idx, &mut scratch),
                maximum
            );
            let got: Vec<[u8; 3]> = p.iter().map(|c| [c.red, c.green, c.blue]).collect();
            assert_eq!(got, want, "case {k}");
        }
    }
}
