//! Throughput of `wfilter::find_filter`, the filter selection every written
//! row goes through with all five filters: RGB, RGBA, 16-bit RGB and 8-bit
//! palette (or gray) rows of 64 B, 1 KiB and 12 KiB, 128 MiB per case, best
//! of five runs. The rows are a gradient with noise, so that the filters
//! predict them unequally and the choice varies from row to row.
//!
//! ```sh
//! cargo run --release -p cg-libpng-core --example wfilter_bench
//! ```
//!
//! Compare two revisions by running it on each, on the same machine, a few
//! times in turn (bench/README.md, "Micro-benchmarks"). bench/rows/rw.c
//! times the same path through `png_write_row` against Wolfi's libpng.

// The bench may allocate; the core's own code may not.
#![allow(
    clippy::disallowed_types,
    clippy::disallowed_macros,
    clippy::disallowed_methods
)]

use cg_libpng_core::wfilter::{ALL_FILTERS, find_filter};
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
        for (name, pixel_depth) in [("palette", 8u8), ("rgb", 24), ("rgba", 32), ("rgb16", 48)] {
            let gradient =
                |i: usize, noise: u8| u8::try_from((i / 3 + noise as usize) & 0xff).unwrap_or(0);
            let row: Vec<u8> = (0..len).map(|i| gradient(i, next() & 3)).collect();
            let prev: Vec<u8> = (0..len).map(|i| gradient(i, next() & 3)).collect();
            let mut out = vec![0u8; len];
            let reps = BYTES_PER_CASE / len;
            let mut best = f64::MAX;
            for _ in 0..5 {
                let start = Instant::now();
                for _ in 0..reps {
                    black_box(find_filter(
                        ALL_FILTERS,
                        pixel_depth,
                        black_box(&row),
                        black_box(&prev),
                        black_box(&mut out),
                    ));
                }
                best = best.min(start.elapsed().as_secs_f64());
            }
            black_box(&out);
            let mb_per_s = (reps * len) as f64 / best / 1e6;
            println!("len={len} {name} {mb_per_s:.0} MB/s");
        }
    }
}
