//! Zone S (safe): core logic for cg-libpng.
// Ordinary builds forbid `unsafe`. Verus (`verus_keep_ghost`) only denies
// it, because the contracts it expands `verus!` into include `unsafe`
// items; ordinary builds erase them (ci/lint-unsafe.sh, "the Verus pair").
#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]
#![cfg_attr(verus_keep_ghost, deny(unsafe_code))]

pub mod chunk;
pub mod chunkdata;
pub mod crc;
pub mod dispatch;
pub mod filter;
pub mod fp;
pub mod gamma;
pub mod icc;
pub mod ihdr;
pub mod info;
pub mod interlace;
pub mod palette;
pub mod read;
pub mod report;
pub mod rtran;
pub mod stored;
pub mod time;
pub mod transform;
pub mod wchunk;
pub mod wfilter;
pub mod wtran;
pub mod wzlib;
pub mod zlib;

pub mod alpha;
pub mod cmapbuild;
pub mod compose;
pub mod fixed;
pub mod getval;
pub mod gplan;
pub mod keeplist;
pub mod push;
pub mod quantize;
pub mod rcheck;
pub mod rinit;
pub mod rinit2;
pub mod rsteps;
pub mod simplified;
pub mod srgb;
pub mod wset;
pub mod wsteps;
pub mod xyz;
