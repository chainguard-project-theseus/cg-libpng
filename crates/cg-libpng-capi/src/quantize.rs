//! `png_set_quantize`: dithering an image to a palette of at most a given
//! number of colours. Upstream: pngrtran.c. The reduction and the cube are
//! in the core (`quantize.rs`); this module reads the caller's palette and
//! stores the tables in the read struct.

use std::ffi::c_int;

use cg_libpng_core::info::Color;
use cg_libpng_core::quantize::{self, MAX_PALETTE};
use cg_libpng_core::rtran::flag;

use crate::arrays::{RawExt, adopt_working_palette};
use crate::callbacks::rtran_ok;
use crate::error::app_error;
use crate::guard::guard;
use crate::hookmem;
use crate::state::PngStruct;
use cg_libpng_core::stored::Raw;

/// `png_set_quantize`: the palette (`num_palette` entries, reduced in place
/// to `maximum_colors` when it has more, by the least used when `histogram`
/// is given), and with `full_quantize` a cube for RGB images; without it only
/// a palette image's indices are changed.
///
/// # Safety
/// `png_ptr` is NULL or a live read struct; `palette` is NULL or valid for
/// `num_palette` entries, read and written; `histogram` is NULL or readable
/// for `num_palette` entries.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_quantize(
    png_ptr: *mut PngStruct,
    palette: *mut Color,
    num_palette: c_int,
    maximum_colors: c_int,
    histogram: *const u16,
    full_quantize: c_int,
) {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: forwarded from the caller.
    unsafe {
        set_quantize(
            png_ptr,
            palette,
            num_palette,
            maximum_colors,
            histogram,
            full_quantize,
        );
    }
}

/// `png_set_quantize` with a Rust ABI, so that a test can catch its errors.
///
/// # Safety
/// As `png_set_quantize`, and nothing droppable is live.
pub(crate) unsafe fn set_quantize(
    png_ptr: *mut PngStruct,
    palette: *mut Color,
    num_palette: c_int,
    maximum_colors: c_int,
    histogram: *const u16,
    full_quantize: c_int,
) {
    if !rtran_ok(png_ptr, false) || palette.is_null() {
        return;
    }
    // The palette's size, the colours to keep clamped to 256 (QS1), and
    // whether the reduction needs its scratch (QS2).
    let Some((count, maximum, needs_scratch)) =
        guard(|| quantize::plan(num_palette, maximum_colors, !histogram.is_null()))
    else {
        app_error(png_ptr, c"png_set_quantize: invalid palette size");
        return;
    };
    let full = full_quantize != 0;
    // `png_set_quantize` may be called again: the tables of the last call go.
    let (old_index, old_lookup) = guard(|| {
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        let p = unsafe { &mut *png_ptr };
        p.pending.transformations |= flag::QUANTIZE;
        (
            if full {
                Raw::NONE
            } else {
                std::mem::replace(&mut p.read.quantize_index, Raw::NONE)
            },
            if full {
                std::mem::replace(&mut p.read.palette_lookup, Raw::NONE)
            } else {
                Raw::NONE
            },
        )
    });
    // SAFETY: each is empty or from `hookmem`; nothing droppable is live.
    unsafe { hookmem::free(png_ptr, old_index) };
    // SAFETY: as above.
    unsafe { hookmem::free(png_ptr, old_lookup) };
    // The index table of a palette image, and the scratch of a reduction
    // without a histogram (`png_malloc` raises when the hook refuses).
    if !full {
        // SAFETY: the struct is live and nothing droppable is live.
        let mut index_block = unsafe { hookmem::alloc::<u8>(png_ptr, MAX_PALETTE) };
        // The identity first, as upstream fills it right after the allocation (pngrtran.c), so an application that recovers from the next allocation's "Out of memory" reads each index as itself; the struct holds the table before that allocation.
        guard(|| {
            // SAFETY: `index_block` is a live block of `MAX_PALETTE` bytes, just allocated; nothing else borrows its items.
            for (i, slot) in unsafe { index_block.as_mut_slice() }.iter_mut().enumerate() {
                *slot = u8::try_from(i).unwrap_or(0);
            }
            // SAFETY: `png_ptr` is live and nothing else borrows it.
            unsafe { &mut *png_ptr }.read.quantize_index = index_block;
        });
    }
    // `reduce`'s premise holds for this scratch (QS2): `SCRATCH_LEN` bytes
    // when the flag is set; any length, here none, when it is not.
    let scratch = if needs_scratch {
        // SAFETY: as above.
        unsafe { hookmem::alloc::<u8>(png_ptr, quantize::SCRATCH_LEN) }
    } else {
        Raw::NONE
    };
    // The entries the application's palette has now, to copy when the
    // decoder has none.
    let adopt = guard(|| {
        // SAFETY: the caller's contract: `palette` holds `num_palette`
        // entries and `histogram`, when given, as many counts.
        let entries = unsafe { std::slice::from_raw_parts_mut(palette, count) };
        // SAFETY: as above.
        let hist =
            (!histogram.is_null()).then(|| unsafe { std::slice::from_raw_parts(histogram, count) });
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        let p = unsafe { &mut *png_ptr };
        let mut index: [u8; MAX_PALETTE] = std::array::from_fn(|i| u8::try_from(i).unwrap_or(0));
        let mut scratch_block = scratch;
        let kept = quantize::reduce(
            entries,
            count,
            maximum,
            hist,
            full,
            &mut index,
            // SAFETY: `scratch_block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            unsafe { scratch_block.as_mut_slice() },
        );
        if !full {
            // SAFETY: `p.read.quantize_index` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
            unsafe { p.read.quantize_index.as_mut_slice() }.copy_from_slice(&index);
        }
        let mut copy = [Color::default(); MAX_PALETTE];
        let n = kept.min(count);
        copy[..n].copy_from_slice(&entries[..n]);
        // SAFETY: `p.working.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        (
            unsafe { p.working.palette.as_slice() }.is_empty(),
            copy,
            n,
            kept,
        )
    });
    // SAFETY: the scratch is empty or from `hookmem`; nothing droppable is
    // live.
    unsafe { hookmem::free(png_ptr, scratch) };
    // As upstream: the palette is adopted, then its size set, then the cube
    // made, so a refusal leaves no size without a palette.
    if adopt.0 {
        // SAFETY: `png_ptr` is live and nothing droppable is live here.
        unsafe { adopt_working_palette(png_ptr, &adopt.1[..adopt.2]) };
    }
    // SAFETY: `png_ptr` is live; one field.
    guard(|| unsafe { (*png_ptr).working.num_palette = u16::try_from(adopt.3).unwrap_or(0) });
    if full {
        // The cube and, while it is made, the distances (`png_calloc` and
        // `png_malloc`).
        // SAFETY: as above.
        let lookup = unsafe { hookmem::alloc::<u8>(png_ptr, quantize::CUBE_LEN) };
        // The struct holds it before the next allocation, which can raise.
        // SAFETY: `png_ptr` is live and nothing else borrows it.
        guard(|| unsafe { &mut *png_ptr }.read.palette_lookup = lookup);
        // SAFETY: as above.
        let mut distance = unsafe { hookmem::alloc::<u8>(png_ptr, quantize::CUBE_LEN) };
        let mut block = lookup;
        guard(|| {
            // SAFETY: the palette holds `count` entries, as the caller promised.
            let entries = unsafe { std::slice::from_raw_parts(palette, count) };
            quantize::build_cube(
                entries,
                adopt.2,
                // SAFETY: `block` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { block.as_mut_slice() },
                // SAFETY: `distance` is a live block: the fence frees it only outside this call, and nothing else borrows its items.
                unsafe { distance.as_mut_slice() },
            );
        });
        // SAFETY: the distances are from `hookmem`; nothing droppable is live.
        unsafe { hookmem::free(png_ptr, distance) };
    }
}

#[cfg(test)]
mod tests {
    use std::ptr::null;

    use super::*;
    use crate::testutil::{raising, read_struct, warnings};

    /// A read struct holding the index table of a valid quantize call, the
    /// palette it was given, and the outcome of `set_quantize` with
    /// `num_palette` and `maximum_colors` over that palette.
    fn refused(
        num_palette: c_int,
        maximum_colors: c_int,
        app_errors_warn: bool,
    ) -> Result<(), String> {
        let (mut p, _src) = read_struct(Vec::new());
        p.app_errors_warn = app_errors_warn;
        let png: *mut PngStruct = &mut *p;
        // More entries than any size tried, so a size check that regressed
        // reads inside the array, and the test fails rather than the process.
        let mut palette = [Color {
            red: 1,
            green: 2,
            blue: 3,
        }; 512];
        // SAFETY: `png` is live and `palette` holds 512 entries.
        let made = raising(|| unsafe { set_quantize(png, palette.as_mut_ptr(), 4, 4, null(), 0) });
        assert_eq!(made, Ok(()));
        let before = (
            p.read.quantize_index.ptr,
            p.read.palette_lookup.ptr,
            p.pending.transformations,
        );
        // SAFETY: `png` is live; `palette` holds 512 entries, and a refused
        // size reads none of them.
        let outcome = raising(|| unsafe {
            set_quantize(
                png,
                palette.as_mut_ptr(),
                num_palette,
                maximum_colors,
                null(),
                0,
            );
        });
        let after = (
            p.read.quantize_index.ptr,
            p.read.palette_lookup.ptr,
            p.pending.transformations,
        );
        assert_eq!(after, before, "the refusal changed the struct");
        assert_eq!(
            palette,
            [Color {
                red: 1,
                green: 2,
                blue: 3
            }; 512]
        );
        outcome
    }

    #[test]
    fn palette_sizes_outside_0_to_256_are_refused_and_change_nothing() {
        for (num_palette, maximum_colors) in [(300, 8), (257, 8), (-1, 8), (4, -1), (4, 0)] {
            assert_eq!(
                refused(num_palette, maximum_colors, false),
                Err("png_set_quantize: invalid palette size".into()),
                "num_palette {num_palette}, maximum_colors {maximum_colors}"
            );
        }
    }

    #[test]
    fn a_refused_palette_size_warns_when_app_errors_warn() {
        warnings();
        assert_eq!(refused(300, 8, true), Ok(()));
        assert_eq!(warnings(), ["png_set_quantize: invalid palette size"]);
    }
}
