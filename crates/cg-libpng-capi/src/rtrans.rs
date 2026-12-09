//! The transform requests a program makes with `png_set_*`, for reading and
//! for writing, and the other small state calls that go with them.
//! Upstream: pngrtran.c and pngtrans.c.
//!
//! Each function that is only for reading refuses, as `png_rtran_ok` does,
//! once the first row has been asked for. The shared ones (packing, swapping,
//! the byte order, the alpha) read the image from whichever struct they are
//! given; those that widen a read row (packing, the filler) refuse on a read
//! struct too (#768).

use std::ffi::{c_int, c_void};

use cg_libpng_core::info::Color8;
use cg_libpng_core::rcheck;
use cg_libpng_core::rtran::flag;

use crate::callbacks::rtran_ok;
use crate::error::app_error;
use crate::guard::guard;
use crate::rows::read_image;
use crate::state::{PngStruct, UserPtr};
use crate::transforms;

/// Run `f` on the struct under `guard`; None for NULL.
fn with<R>(png_ptr: *mut PngStruct, f: impl FnOnce(&mut PngStruct) -> R) -> Option<R> {
    guard(|| {
        // SAFETY: NULL or live; the borrow ends with the closure.
        unsafe { png_ptr.as_mut() }.map(f)
    })
}

// ------------------------------------------------------- expansion and depth

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_expand(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_expand(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_expand_16(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_expand_16(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_palette_to_rgb(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_expand(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_tRNS_to_alpha(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_expand(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_expand_gray_1_2_4_to_8(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::request(png_ptr, flag::EXPAND);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_gray_to_rgb(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_gray_to_rgb(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_scale_16(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_scale_16(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_strip_16(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_strip_16(png_ptr);
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_strip_alpha(png_ptr: *mut PngStruct) {
    let png_ptr = guard(|| png_ptr);
    transforms::set_strip_alpha(png_ptr);
}

// ------------------------------------------------- shared, read and write

/// `png_set_packing`: pixels of fewer than 8 bits are one to a byte.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_packing(png_ptr: *mut PngStruct) {
    // `set_packing` refuses a read struct once reading has started, and
    // may raise, so outside the guard.
    if with(png_ptr, |_| ()).is_some() {
        transforms::set_packing(png_ptr);
    }
}

/// `png_set_packswap`: the order of the pixels in a byte, for fewer than 8
/// bits.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_packswap(png_ptr: *mut PngStruct) {
    guard(|| with(png_ptr, |_| ()).map_or((), |()| transforms::set_packswap(png_ptr)))
}

/// `png_set_swap`: the byte order of 16-bit samples.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_swap(png_ptr: *mut PngStruct) {
    guard(|| with(png_ptr, |_| ()).map_or((), |()| transforms::set_swap(png_ptr)))
}

/// `png_set_invert_mono`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_invert_mono(png_ptr: *mut PngStruct) {
    // Verified (UT1).
    guard(|| {
        with(png_ptr, |p| {
            p.pending.transformations = rcheck::invert_mono(p.pending.transformations)
        });
    })
}

/// `png_set_bgr`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_bgr(png_ptr: *mut PngStruct) {
    // Verified (UT1).
    guard(|| {
        with(png_ptr, |p| {
            p.pending.transformations = rcheck::bgr(p.pending.transformations)
        });
    })
}

/// `png_set_swap_alpha`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_swap_alpha(png_ptr: *mut PngStruct) {
    // Verified (UT1).
    guard(|| {
        with(png_ptr, |p| {
            p.pending.transformations = rcheck::swap_alpha(p.pending.transformations)
        });
    })
}

/// `png_set_filler`: a filler sample (the low 8 or all 16 bits of `filler`)
/// per pixel on reading; on writing, the application's filler is dropped.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_filler(png_ptr: *mut PngStruct, filler: u32, filler_loc: c_int) {
    if !read_request_ok(png_ptr) {
        return;
    }
    // A read struct adds the filler to its rows; a write struct strips it
    // from the application's, and may raise, so outside the guard.
    let write = with(png_ptr, |p| {
        let read = p.is_read();
        if read {
            // Verified (FL1): the bits, the filler and its place.
            let (bits, value, after) =
                rcheck::read_filler(p.pending.transformations, filler, filler_loc);
            p.pending.transformations = bits;
            p.pending.filler = value;
            p.pending.filler_after = after;
        }
        !read
    });
    if write == Some(true) {
        crate::write::set_filler(png_ptr, filler_loc == rcheck::FILLER_AFTER);
    }
}

/// Whether a setter shared with writing may change a read struct's
/// transforms: always on a write struct (or NULL, which the setter
/// ignores), and on a read struct while `rtran_ok` passes. The row buffers
/// are sized from the transforms at `png_start_read_image`, so a filler or
/// unpacking requested after it would not fit them (#768).
pub(crate) fn read_request_ok(png_ptr: *mut PngStruct) -> bool {
    with(png_ptr, |p| p.is_read()) != Some(true) || rtran_ok(png_ptr, false)
}

/// `png_set_add_alpha`: as `png_set_filler`, and on reading the filler is
/// the alpha channel.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_add_alpha(
    png_ptr: *mut PngStruct,
    filler: u32,
    filler_loc: c_int,
) {
    if !read_request_ok(png_ptr) {
        return;
    }
    // SAFETY: as for `png_set_filler`.
    unsafe { png_set_filler(png_ptr, filler, filler_loc) };
    // Verified (FL1).
    with(png_ptr, |p| {
        p.pending.transformations = rcheck::add_alpha(p.pending.transformations)
    });
}

/// `png_set_invert_alpha`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_invert_alpha(png_ptr: *mut PngStruct) {
    // Verified (UT1).
    guard(|| {
        with(png_ptr, |p| {
            p.pending.transformations = rcheck::invert_alpha(p.pending.transformations)
        });
    })
}

/// `png_set_shift`: the significant bits of each sample.
///
/// # Safety
/// `png_ptr` is NULL or live; `true_bits` is NULL or readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_shift(png_ptr: *mut PngStruct, true_bits: *const Color8) {
    // SAFETY: NULL or readable, per the caller.
    let bits = guard(|| unsafe { true_bits.as_ref() }.copied());
    if let (Some(bits), Some(())) = (bits, with(png_ptr, |_| ())) {
        transforms::set_shift(png_ptr, &bits);
    }
}

// --------------------------------------------------------- user transform

/// `png_set_user_transform_info`: the pointer for the user transform and the
/// depth and channels of the pixels it makes.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_user_transform_info(
    png_ptr: *mut PngStruct,
    user_transform_ptr: *mut c_void,
    user_transform_depth: c_int,
    user_transform_channels: c_int,
) {
    let late = with(png_ptr, |p| p.is_read() && p.pending.row_init);
    match late {
        None => {}
        Some(true) => app_error(
            png_ptr,
            c"info change after png_start_read_image or png_read_update_info",
        ),
        Some(false) => {
            with(png_ptr, |p| {
                p.pending.user_transform_ptr = UserPtr(user_transform_ptr);
                // Verified (UT1): upstream's (png_byte) casts.
                p.pending.user_transform_depth = rcheck::user_transform_byte(user_transform_depth);
                p.pending.user_transform_channels =
                    rcheck::user_transform_byte(user_transform_channels);
            });
        }
    }
}

/// `png_get_user_transform_ptr`.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_user_transform_ptr(png_ptr: *const PngStruct) -> *mut c_void {
    guard(|| {
        with(png_ptr.cast_mut(), |p| p.pending.user_transform_ptr.0).unwrap_or(std::ptr::null_mut())
    })
}

/// `png_get_current_row_number`: the row within the pass, or `u32::MAX` for
/// NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_current_row_number(png_ptr: *const PngStruct) -> u32 {
    guard(|| {
        with(png_ptr.cast_mut(), |p| {
            if p.is_read() {
                p.read.rows.as_ref().map_or(0, |r| r.row_number)
            } else {
                p.write.row_number
            }
        })
        .unwrap_or(u32::MAX)
    })
}

/// `png_get_current_pass_number`: the pass, or 8 for NULL.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_current_pass_number(png_ptr: *const PngStruct) -> u8 {
    guard(|| {
        with(png_ptr.cast_mut(), |p| {
            let pass = if p.is_read() {
                p.read.rows.as_ref().map_or(0, |r| r.pass)
            } else {
                p.write.pass
            };
            u8::try_from(pass).unwrap_or(u8::MAX)
        })
        .unwrap_or(8)
    })
}

/// `png_read_image`: read every row of every pass into `image`.
///
/// # Safety
/// `png_ptr` is NULL or a live read struct; `image` is NULL or an array of a
/// row pointer for each row of the image.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_read_image(png_ptr: *mut PngStruct, image: *mut *mut u8) {
    if with(png_ptr, |_| ()).is_none() || image.is_null() {
        return;
    }
    read_image(png_ptr, image);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::png_set_benign_errors;
    use crate::rows::{png_read_info, png_read_update_info, png_start_read_image};
    use crate::state::PngInfo;
    use crate::testutil::{chunk, jumping, read_struct, warnings, zlib_stored};

    /// A 2 by 1 image of `depth` bits and colour type `ct`, its rows
    /// `raw` (each with its filter byte).
    fn image(depth: u8, ct: u8, raw: &[u8]) -> Vec<u8> {
        let mut file = b"\x89PNG\r\n\x1a\n".to_vec();
        file.extend(chunk(
            b"IHDR",
            &[0, 0, 0, 2, 0, 0, 0, 1, depth, ct, 0, 0, 0],
        ));
        file.extend(chunk(b"IDAT", &zlib_stored(raw)));
        file.extend(chunk(b"IEND", &[]));
        file
    }

    /// A setter, the image it is tried on (bit depth, colour type, raw
    /// rows) and the bit it sets.
    struct Setter {
        name: &'static str,
        depth: u8,
        ct: u8,
        raw: &'static [u8],
        bit: u32,
        set: fn(*mut PngStruct),
    }

    /// Each setter that widens a read row is refused once reading has
    /// started, and leaves the transforms as they were (#768); before
    /// that it is taken.
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn setters_that_widen_a_read_row_are_refused_once_reading_has_started() {
        let setters = [
            Setter {
                name: "png_set_filler",
                depth: 8,
                ct: 2,
                raw: &[0, 1, 2, 3, 4, 5, 6],
                bit: flag::FILLER,
                // SAFETY: `png` is a live read struct.
                set: |png| unsafe { png_set_filler(png, 0xff, rcheck::FILLER_AFTER) },
            },
            Setter {
                name: "png_set_add_alpha",
                depth: 8,
                ct: 2,
                raw: &[0, 1, 2, 3, 4, 5, 6],
                bit: flag::FILLER,
                // SAFETY: as above.
                set: |png| unsafe { png_set_add_alpha(png, 0xff, rcheck::FILLER_AFTER) },
            },
            Setter {
                name: "png_set_packing",
                depth: 2,
                ct: 0,
                raw: &[0, 0x90],
                bit: flag::PACK,
                // SAFETY: as above.
                set: |png| unsafe { png_set_packing(png) },
            },
            // `png_read_png` and the simplified API ask through it.
            Setter {
                name: "transforms::set_packing",
                depth: 2,
                ct: 0,
                raw: &[0, 0x90],
                bit: flag::PACK,
                set: transforms::set_packing,
            },
        ];
        const LATE: &str = "invalid after png_start_read_image or png_read_update_info";
        // None: the call before reading starts. Some((start, benign)): after
        // png_start_read_image (start) or png_read_update_info, with app
        // errors raised, or warned once png_set_benign_errors asks (benign).
        let whens = [
            None,
            Some((true, false)),
            Some((false, false)),
            Some((true, true)),
            Some((false, true)),
        ];
        for Setter {
            name,
            depth,
            ct,
            raw,
            bit,
            set,
        } in setters
        {
            for when in whens {
                let (mut p, _src) = read_struct(image(depth, ct, raw));
                let mut info = Box::new(PngInfo::default());
                let png: *mut PngStruct = &mut *p;
                // SAFETY: both are live and `png` is a read struct.
                let read = jumping(png, || unsafe { png_read_info(png, &mut *info) });
                assert_eq!(read, Ok(()), "{name}");
                let Some((start, benign)) = when else {
                    set(png);
                    assert_ne!(
                        p.pending.transformations & bit,
                        0,
                        "{name}: refused before the start"
                    );
                    continue;
                };
                let begun = if start {
                    // SAFETY: `png` is a live read struct.
                    jumping(png, || unsafe { png_start_read_image(png) })
                } else {
                    // SAFETY: both are live and `png` is a read struct.
                    jumping(png, || unsafe { png_read_update_info(png, &mut *info) })
                };
                assert_eq!(begun, Ok(()), "{name}");
                if benign {
                    // SAFETY: `png` is live.
                    unsafe { png_set_benign_errors(png, 1) };
                }
                warnings();
                let before = p.pending.transformations;
                let png: *mut PngStruct = &mut *p;
                let late = jumping(png, || set(png));
                if benign {
                    assert_eq!(late, Ok(()), "{name}, {when:?}");
                    assert_eq!(warnings(), [LATE], "{name}, {when:?}");
                } else {
                    assert_eq!(late, Err(LATE.into()), "{name}, {when:?}");
                }
                assert_eq!(
                    p.pending.transformations, before,
                    "{name}, {when:?}: a late call changed the transforms"
                );
            }
        }
    }

    /// With the filler set before the start, a late `png_set_add_alpha`
    /// whose app errors warn still adds no `ADD_ALPHA`: its own check, not
    /// the inner `png_set_filler`'s, is what refuses it (`rcheck::add_alpha`
    /// would add the bit, since `FILLER` is set).
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn a_late_add_alpha_after_an_early_filler_changes_nothing() {
        let (mut p, _src) = read_struct(image(8, 2, &[0, 1, 2, 3, 4, 5, 6]));
        let mut info = Box::new(PngInfo::default());
        let png: *mut PngStruct = &mut *p;
        // SAFETY: both are live and `png` is a read struct.
        let read = jumping(png, || unsafe { png_read_info(png, &mut *info) });
        assert_eq!(read, Ok(()));
        // SAFETY: `png` is a live read struct.
        unsafe { png_set_filler(png, 0xff, rcheck::FILLER_AFTER) };
        // SAFETY: both are live and `png` is a read struct.
        let begun = jumping(png, || unsafe { png_read_update_info(png, &mut *info) });
        assert_eq!(begun, Ok(()));
        // SAFETY: `png` is live.
        unsafe { png_set_benign_errors(png, 1) };
        warnings();
        let before = p.pending.transformations;
        assert_ne!(before & flag::FILLER, 0);
        assert_eq!(before & flag::ADD_ALPHA, 0);
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        let late = jumping(png, || unsafe {
            png_set_add_alpha(png, 0xff, rcheck::FILLER_AFTER)
        });
        assert_eq!(late, Ok(()));
        assert_eq!(
            warnings(),
            ["invalid after png_start_read_image or png_read_update_info"]
        );
        assert_eq!(
            p.pending.transformations, before,
            "a late add alpha changed the transforms"
        );
    }

    /// A late `png_set_packing` on an 8-bit image is taken, as upstream's
    /// is: its depth test sets nothing, so the rows do not widen (#768).
    #[test]
    #[cfg_attr(miri, ignore = "the C setjmp")]
    fn a_late_packing_on_eight_bits_is_taken_and_sets_nothing() {
        let (mut p, _src) = read_struct(image(8, 0, &[0, 1, 2]));
        let mut info = Box::new(PngInfo::default());
        let png: *mut PngStruct = &mut *p;
        // SAFETY: both are live and `png` is a read struct.
        let read = jumping(png, || unsafe { png_read_info(png, &mut *info) });
        assert_eq!(read, Ok(()));
        // SAFETY: both are live and `png` is a read struct.
        let begun = jumping(png, || unsafe { png_read_update_info(png, &mut *info) });
        assert_eq!(begun, Ok(()));
        warnings();
        let before = p.pending.transformations;
        let png: *mut PngStruct = &mut *p;
        // SAFETY: `png` is a live read struct.
        let late = jumping(png, || unsafe { png_set_packing(png) });
        assert_eq!(late, Ok(()));
        assert!(warnings().is_empty());
        assert_eq!(p.pending.transformations, before);
    }
}
