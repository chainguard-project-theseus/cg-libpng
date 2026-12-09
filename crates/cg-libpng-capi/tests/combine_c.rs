//! The C helper that applies a row combine (`csrc/safe_execute.c`, `pngrs_combine`), run on every plan the core makes for the cases `interlace::tests::the_plan_does_what_combine_row_does` covers, against the verified `interlace::combine_row` (CB1). The core proves every piece is inside the row (CB1 item 6, CB2); this checks that the C writes exactly what `combine_row` writes there and nothing past the row (#78).

// The C helper is called through FFI, as the crate's own code calls it (Zone F, lib.rs).
#![allow(unsafe_code)]
// Test code: a plan without its pieces should stop the test loudly.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]

// The rlib carries the C shims as a static library; naming the crate links it.
extern crate cg_libpng_capi;

use cg_libpng_core::interlace::{Combine, PIECES, Piece, combine_plan, combine_row, rowbytes};

unsafe extern "C" {
    fn pngrs_combine(dst: *mut u8, src: *const u8, pieces: *const Piece, count: usize);
}

/// Bytes after the destination row that the combine must leave alone.
const GUARD: usize = 16;
const GUARD_BYTE: u8 = 0xa5;

/// Every piece of the plan handed to the C helper in batches of `PIECES`, as `rows.rs` `combine` hands them (`Plan::fill`, then one `pngrs_combine` call per batch, until `fill` returns 0). The fence's own function needs a `png_struct`, so this repeats its loop around the same two calls; the loop itself is not run from here. Returns the number of batches, or `None` where the plan refuses.
fn apply_in_c(dst: &mut [u8], src: &[u8], c: &Combine) -> Option<usize> {
    let plan = combine_plan(c, src.len()).ok()?;
    let mut batch = [Piece {
        at: 0,
        len: 0,
        mask: 0,
    }; PIECES];
    let (mut k, mut batches) = (0, 0);
    loop {
        let filled = plan.fill(k, &mut batch);
        if filled == 0 {
            break;
        }
        for p in &batch[..filled] {
            assert!(
                p.at + p.len <= src.len() && p.at + p.len <= dst.len() - GUARD,
                "{c:?}: {p:?}"
            );
        }
        // SAFETY: each piece is inside both rows (asserted above, and proved by CB1 item 6); both slices are live and do not overlap, and the batch array holds `filled` entries.
        unsafe { pngrs_combine(dst.as_mut_ptr(), src.as_ptr(), batch.as_ptr(), filled) };
        k += filled;
        batches += 1;
    }
    assert_eq!(k, plan.count(), "{c:?}");
    Some(batches)
}

#[test]
fn the_c_combine_writes_what_combine_row_writes() {
    let mut seed = 0x6a09_e667_u32;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        u8::try_from(seed & 0xff).unwrap()
    };
    let mut compared = 0;
    for depth in [1u32, 2, 3, 4, 5, 6, 7, 8, 16, 24, 32, 48, 64] {
        for pass in 0..7 {
            for width in 1..=33u32 {
                for flags in 0..8u32 {
                    let c = Combine {
                        pixel_depth: depth,
                        width,
                        pass,
                        display: flags & 1 != 0,
                        interlace_handling: flags & 2 != 0,
                        packswap: flags & 4 != 0,
                        info_rowbytes: 0,
                    };
                    let n = rowbytes(depth, width);
                    let src: Vec<u8> = (0..n).map(|_| next()).collect();
                    let before: Vec<u8> = (0..n).map(|_| next()).collect();
                    for short in [false, true] {
                        let src = if short { &src[..n - 1] } else { &src[..] };
                        let mut want = before.clone();
                        let row = combine_row(&mut want, src, &c);
                        let mut got = before.clone();
                        got.extend([GUARD_BYTE; GUARD]);
                        let planned = apply_in_c(&mut got, src, &c).is_some();
                        assert_eq!(row.is_ok(), planned, "{c:?} short {short}: {row:?}");
                        assert_eq!(&got[..n], &want[..], "{c:?} short {short}");
                        assert!(
                            got[n..].iter().all(|&b| b == GUARD_BYTE),
                            "{c:?} short {short}: wrote past the row"
                        );
                        compared += usize::from(planned);
                    }
                }
            }
        }
    }
    assert!(compared > 10_000, "{compared}");
}

/// The same comparison for rows wider than one batch: a plan of more than `PIECES` pieces takes several `fill` and `pngrs_combine` rounds, and the last round is short. Widths around a multiple of `PIECES` pixels put the batch boundary at, just before and just after a piece boundary of the 8-bit passes.
#[test]
fn the_c_combine_across_batches_writes_what_combine_row_writes() {
    let mut seed = 0xbb67_ae85_u32;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        u8::try_from(seed & 0xff).unwrap()
    };
    // Cases that took more than one batch, and those among them at depth 8.
    let (mut multi, mut multi_8bit) = (0, 0);
    for depth in [1u32, 2, 4, 8, 16, 24, 32, 64] {
        for width in [
            34u32, 63, 64, 65, 127, 128, 129, 130, 255, 256, 257, 500, 1000, 4099,
        ] {
            for pass in 0..7 {
                for flags in 0..8u32 {
                    let c = Combine {
                        pixel_depth: depth,
                        width,
                        pass,
                        display: flags & 1 != 0,
                        interlace_handling: flags & 2 != 0,
                        packswap: flags & 4 != 0,
                        info_rowbytes: 0,
                    };
                    let n = rowbytes(depth, width);
                    let src: Vec<u8> = (0..n).map(|_| next()).collect();
                    let before: Vec<u8> = (0..n).map(|_| next()).collect();
                    let mut want = before.clone();
                    combine_row(&mut want, &src, &c).unwrap();
                    let mut got = before.clone();
                    got.extend([GUARD_BYTE; GUARD]);
                    let batches = apply_in_c(&mut got, &src, &c).unwrap();
                    assert_eq!(&got[..n], &want[..], "{c:?}");
                    assert!(
                        got[n..].iter().all(|&b| b == GUARD_BYTE),
                        "{c:?}: wrote past the row"
                    );
                    if batches > 1 {
                        multi += 1;
                        multi_8bit += usize::from(depth == 8);
                    }
                }
            }
        }
    }
    // The cases that reach the batching loop must exist, at 8 bits too, or the test says nothing about it.
    assert!(multi > 100, "{multi}");
    assert!(multi_8bit > 20, "{multi_8bit}");
}

/// Rows of about a million pixels, the widest this test runs without allocating gigabytes: a row of 2^20 + 7 pixels is 128 KiB at 1 bit, 1 MiB at 8 and 3 MiB at 24. Offsets in the piece array reach past 2^20, and a plan takes thousands of batches.
#[test]
fn the_c_combine_writes_what_combine_row_writes_on_a_row_of_a_million_pixels() {
    let mut seed = 0x3c6e_f372_u32;
    let mut next = move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        u8::try_from(seed & 0xff).unwrap()
    };
    let width = (1u32 << 20) + 7;
    for depth in [1u32, 8, 24] {
        for pass in [0, 3, 6] {
            for flags in [0u32, 1, 2, 3, 7] {
                let c = Combine {
                    pixel_depth: depth,
                    width,
                    pass,
                    display: flags & 1 != 0,
                    interlace_handling: flags & 2 != 0,
                    packswap: flags & 4 != 0,
                    info_rowbytes: 0,
                };
                let n = rowbytes(depth, width);
                let src: Vec<u8> = (0..n).map(|_| next()).collect();
                let before: Vec<u8> = (0..n).map(|_| next()).collect();
                let mut want = before.clone();
                combine_row(&mut want, &src, &c).unwrap();
                let mut got = before.clone();
                got.extend([GUARD_BYTE; GUARD]);
                apply_in_c(&mut got, &src, &c).unwrap();
                assert_eq!(&got[..n], &want[..], "{c:?}");
                assert!(
                    got[n..].iter().all(|&b| b == GUARD_BYTE),
                    "{c:?}: wrote past the row"
                );
            }
        }
    }
}
