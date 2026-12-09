//! Throughput of `filter::unfilter`, the row filters every decoded row goes
//! through: each filter on rows of 64 B, 1 KiB and 12 KiB at 1, 3, 4 and 8
//! bytes per pixel, 128 MiB per case, best of five runs.
//!
//! ```sh
//! cargo run --release -p cg-libpng-core --example unfilter_bench
//! ```
//!
//! Compare two revisions by running it on each, on the same machine, a few
//! times in turn (bench/README.md, "Micro-benchmarks").

// The bench may allocate; the core's own code may not.
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_macros,
    clippy::disallowed_methods
)]

use cg_libpng_core::filter::{AVG, PAETH, SUB, UP, unfilter};
use std::hint::black_box;
use std::time::Instant;

/// The bytes processed per case.
const BYTES_PER_CASE: usize = 128 << 20;

fn main() {
    // xorshift32: fixed, so every run filters the same rows.
    let mut x: u32 = 0x1234_5678;
    let mut next = || {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        x.to_le_bytes()[0]
    };
    for len in [64usize, 1024, 12288] {
        let row0: Vec<u8> = (0..len).map(|_| next()).collect();
        let prev: Vec<u8> = (0..len).map(|_| next()).collect();
        for bpp in [1usize, 3, 4, 8] {
            for (name, filter) in [("sub", SUB), ("up", UP), ("avg", AVG), ("paeth", PAETH)] {
                let reps = BYTES_PER_CASE / len;
                let mut row = row0.clone();
                let mut best = f64::MAX;
                for _ in 0..5 {
                    let start = Instant::now();
                    for _ in 0..reps {
                        unfilter(filter, bpp, black_box(&mut row), black_box(&prev));
                    }
                    best = best.min(start.elapsed().as_secs_f64());
                }
                black_box(&row);
                let mb_per_s = (reps * len) as f64 / best / 1e6;
                println!("len={len} bpp={bpp} {name} {mb_per_s:.0} MB/s");
            }
        }
    }
}
