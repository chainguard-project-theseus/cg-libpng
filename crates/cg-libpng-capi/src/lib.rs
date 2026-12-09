//! Zone F (fence): C ABI entry points for cg-libpng.
//!
//! This is the only crate where `unsafe` is permitted. Every `unsafe`
//! block carries a `SAFETY:` comment (ci/lint-unsafe.sh).
#![allow(unsafe_code)]

mod alloc;
mod calibration;
mod callbacks;
mod chunks;
mod color;
mod data_chunks;
mod error;
mod guard;
mod handlers;
mod header;
mod io;
mod lifecycle;
#[cfg(test)]
mod null_args;
mod read;
mod rows;
mod settings;
mod state;
#[cfg(test)]
mod testutil;
mod transforms;
mod util;
mod version;
mod wout;
mod write;
mod zlib;

mod arrays;
mod blobs;
mod call_out;
mod chunk_mem;
mod getters;
mod hookmem;
mod info_mem;
mod keep;
#[cfg(test)]
mod mem_family;
#[cfg(test)]
mod mem_hooks;
#[cfg(test)]
mod padding_tests;
mod progressive;
mod quantize;
mod queries;
mod row_mem;
mod rtrans;
mod setters;
mod simplified;
mod simplified_cmap;
mod simplified_read;
mod simplified_write;
mod tables;
mod wbuf_mem;
mod wconfig;
