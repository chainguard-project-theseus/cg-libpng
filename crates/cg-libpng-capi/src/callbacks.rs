//! Settings and hooks the application registers before reading or writing:
//! the row status and user transform callbacks, interlace handling, the
//! gamma, and the text compression strategy. Upstream: pngrtran.c,
//! pngtrans.c, pngread.c, pngwrite.c.

use std::ffi::c_int;

use cg_libpng_core::gamma;

use cg_libpng_core::alpha;
use cg_libpng_core::info::Color16;
use cg_libpng_core::rcheck::{self, RtranRefusal};

use crate::call_out::App;
use crate::error::{app_error, app_warning, fail, fixed, fixed_error, raise_warning};
use crate::guard::guard;
use crate::state::{PngStruct, RowStatusFn, UserTransformFn, transform};

/// `png_rtran_ok`: whether a transform may still be requested. A request
/// after row processing has started is an application error; once it
/// returns, the call does nothing.
pub(crate) fn rtran_ok(png_ptr: *mut PngStruct, need_ihdr: bool) -> bool {
    let verdict = guard(|| {
        // SAFETY: `png_ptr` is NULL or a live png_struct, with no other borrow.
        let p = unsafe { png_ptr.as_mut() }?;
        let have_ihdr = p.mode & crate::state::mode::HAVE_IHDR != 0;
        // The order of the tests: verified (RO1).
        Some(
            match rcheck::rtran_verdict(p.pending.row_init, need_ihdr, have_ihdr) {
                Err(RtranRefusal::AfterStart) => {
                    Err(c"invalid after png_start_read_image or png_read_update_info")
                }
                Err(RtranRefusal::BeforeHeader) => {
                    Err(c"invalid before the PNG header has been read")
                }
                Ok(()) => {
                    p.pending.detect_uninitialized = true;
                    Ok(())
                }
            },
        )
    });
    match verdict {
        None => false,
        Some(Err(message)) => {
            app_error(png_ptr, message);
            false
        }
        Some(Ok(())) => true,
    }
}

/// `png_set_gamma_fixed`: the gamma of the screen and of the file, as fixed
/// point (100000 is 1.0). Values of 128 and over are taken as given, and
/// the negative names of colour spaces are translated.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_gamma_fixed(png_ptr: *mut PngStruct, screen: i32, file: i32) {
    if !rtran_ok(png_ptr, false) {
        return;
    }
    // The translations, and which errors, warning and store apply:
    // verified (GF1).
    let checks = guard(|| gamma::gamma_fixed(screen, file));
    // An error here returns only when the application asked for benign
    // errors, and the checks go on, as upstream's do.
    if checks.file_invalid {
        app_error(png_ptr, c"invalid file gamma in png_set_gamma");
    }
    if checks.screen_invalid {
        app_error(png_ptr, c"invalid screen gamma in png_set_gamma");
    }
    if checks.unsupported {
        app_warning(png_ptr, c"gamma out of supported range");
        return;
    }
    guard(|| {
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.file_gamma = checks.file;
            p.pending.screen_gamma = checks.screen;
        }
    });
}

/// Set the gamma of the screen and of the file. Values 128 and over, and
/// the negative names of colour spaces, are taken as already fixed point.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_gamma(png_ptr: *mut PngStruct, scrn_gamma: f64, file_gamma: f64) {
    // Both are converted before either overflow is raised; the screen's goes
    // first, as upstream's does.
    let (screen, file) = guard(|| {
        (
            gamma::convert_value(scrn_gamma),
            gamma::convert_value(file_gamma),
        )
    });
    let Some(screen) = screen else {
        fixed_error(png_ptr, c"gamma value")
    };
    let Some(file) = file else {
        fixed_error(png_ptr, c"gamma value")
    };
    // SAFETY: as for this function.
    unsafe { png_set_gamma_fixed(png_ptr, screen, file) };
}

/// How many passes the application must make over the image: 7 for an
/// interlaced image, whose rows libpng then combines, else 1.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_interlace_handling(png_ptr: *mut PngStruct) -> c_int {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        match unsafe { png_ptr.as_mut() } {
            Some(p) => {
                // The bits and the passes: verified (IP1).
                let (t, passes) =
                    rcheck::interlace_handling(p.pending.interlaced, p.pending.transformations);
                p.pending.transformations = t;
                passes
            }
            None => 1,
        }
    })
}

/// Call `read_row_fn` after each row is read.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_read_status_fn(
    png_ptr: *mut PngStruct,
    read_row_fn: Option<RowStatusFn>,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.read_row_fn = read_row_fn.map(App::new);
        }
    })
}

/// Call `write_row_fn` after each row is written.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_write_status_fn(
    png_ptr: *mut PngStruct,
    write_row_fn: Option<RowStatusFn>,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.write_row_fn = write_row_fn.map(App::new);
        }
    })
}

/// Run the application's transform on each row it reads.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_read_user_transform_fn(
    png_ptr: *mut PngStruct,
    read_user_transform_fn: Option<UserTransformFn>,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.transformations |= transform::USER_TRANSFORM;
            p.pending.read_user_transform_fn = read_user_transform_fn.map(App::new);
        }
    })
}

/// Run the application's transform on each row it writes.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_write_user_transform_fn(
    png_ptr: *mut PngStruct,
    write_user_transform_fn: Option<UserTransformFn>,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.transformations |= transform::USER_TRANSFORM;
            p.pending.write_user_transform_fn = write_user_transform_fn.map(App::new);
        }
    })
}

/// The zlib strategy for compressed text chunks.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_text_compression_strategy(
    png_ptr: *mut PngStruct,
    strategy: c_int,
) {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.zlib_text_strategy = strategy;
        }
    })
}

/// `PNG_BACKGROUND_GAMMA_UNKNOWN`.
const BACKGROUND_GAMMA_UNKNOWN: c_int = 0;

/// `png_set_background_fixed`: compose images with alpha or tRNS over
/// `background_color`, whose gamma `background_gamma_code` names (the screen,
/// the file, or `background_gamma` when unique); `need_expand` says the
/// colour is in the file's format.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct; `background_color` is NULL or
/// readable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_background_fixed(
    png_ptr: *mut PngStruct,
    background_color: *const Color16,
    background_gamma_code: c_int,
    need_expand: c_int,
    background_gamma: i32,
) {
    let png_ptr = guard(|| png_ptr);
    // SAFETY: forwarded from the caller.
    unsafe {
        set_background_fixed(
            png_ptr,
            background_color,
            background_gamma_code,
            need_expand,
            background_gamma,
        );
    }
}

/// `png_set_background_fixed` for the simplified API, whose errors jump over Rust frames only.
///
/// # Safety
/// As `png_set_background_fixed`.
pub(crate) unsafe fn set_background_fixed(
    png_ptr: *mut PngStruct,
    background_color: *const Color16,
    background_gamma_code: c_int,
    need_expand: c_int,
    background_gamma: i32,
) {
    if !rtran_ok(png_ptr, false) {
        return;
    }
    // SAFETY: the caller passes NULL or a readable colour.
    let Some(color) = guard(|| unsafe { background_color.as_ref() }.copied()) else {
        return;
    };
    if background_gamma_code == BACKGROUND_GAMMA_UNKNOWN {
        raise_warning(png_ptr, c"Application must supply a known background gamma");
        return;
    }
    guard(|| {
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        if let Some(p) = unsafe { png_ptr.as_mut() } {
            p.pending.optimize_alpha = false;
            p.pending.background = color;
            p.pending.background_gamma = background_gamma;
            p.pending.background_gamma_type =
                u8::try_from(background_gamma_code & 0xff).unwrap_or(0);
            // The bits: verified (TF1).
            p.pending.transformations =
                alpha::background_flags(p.pending.transformations, need_expand != 0);
        }
    });
}

/// `png_set_background`: as `png_set_background_fixed`, with the gamma as a
/// floating point number.
///
/// # Safety
/// As for `png_set_background_fixed`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_background(
    png_ptr: *mut PngStruct,
    background_color: *const Color16,
    background_gamma_code: c_int,
    need_expand: c_int,
    background_gamma: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let fixed_gamma = fixed(png_ptr, background_gamma, c"png_set_background");
    // SAFETY: as for this function.
    unsafe {
        png_set_background_fixed(
            png_ptr,
            background_color,
            background_gamma_code,
            need_expand,
            fixed_gamma,
        );
    }
}

/// `png_set_alpha_mode_fixed`: how the alpha channel is composed (the
/// `PNG_ALPHA_*` modes) and the gamma of the output.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_alpha_mode_fixed(
    png_ptr: *mut PngStruct,
    mode: c_int,
    output_gamma: i32,
) {
    let png_ptr = guard(|| png_ptr);
    set_alpha_mode_fixed(png_ptr, mode, output_gamma);
}

/// `png_set_alpha_mode_fixed` for the simplified API, whose errors jump
/// over Rust frames only, to the setjmp of `csrc/safe_execute.c`.
pub(crate) fn set_alpha_mode_fixed(png_ptr: *mut PngStruct, mode: c_int, output_gamma: i32) {
    if !rtran_ok(png_ptr, false) {
        return;
    }
    let output_gamma = guard(|| gamma::translate_flags(output_gamma, true));
    if !guard(|| gamma::is_supported(output_gamma)) {
        app_error(png_ptr, c"gamma out of supported range");
        return;
    }
    // The default file gamma is the reciprocal of the output gamma, taken
    // before the output gamma changes below; a value already set stays.
    let mut conflict = false;
    let mut invalid = false;
    guard(|| {
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        let Some(p) = (unsafe { png_ptr.as_mut() }) else {
            return;
        };
        let mut file_gamma = p.pending.default_gamma;
        if file_gamma == 0 {
            file_gamma = gamma::reciprocal(output_gamma);
            p.pending.default_gamma = file_gamma;
        }
        let Some(m) = alpha::alpha_mode(mode, p.pending.transformations, output_gamma) else {
            invalid = true;
            return;
        };
        p.pending.transformations = m.transformations;
        p.pending.optimize_alpha = m.optimize_alpha;
        p.pending.screen_gamma = m.screen_gamma;
        if m.compose {
            // Composing on black premultiplies the colour channels.
            p.pending.background = Color16::default();
            p.pending.background_gamma = file_gamma;
            p.pending.background_gamma_type = 2;
            // `PNG_BACKGROUND_EXPAND` cleared, `PNG_COMPOSE` set, and the
            // conflict test: verified (AC1). `png_error` for the conflict
            // leaves the other settings as they are.
            let (t, had) = alpha::compose_flags(p.pending.transformations);
            p.pending.transformations = t;
            conflict = had;
        }
    });
    if invalid {
        fail(png_ptr, c"invalid alpha mode");
    }
    if conflict {
        fail(
            png_ptr,
            c"conflicting calls to set alpha mode and background",
        );
    }
}

/// `png_set_alpha_mode`: as `png_set_alpha_mode_fixed`, with the output
/// gamma as a floating point number.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_alpha_mode(
    png_ptr: *mut PngStruct,
    mode: c_int,
    output_gamma: f64,
) {
    let converted = guard(|| gamma::convert_value(output_gamma));
    let Some(g) = converted else {
        fixed_error(png_ptr, c"gamma value")
    };
    // SAFETY: as for this function.
    unsafe { png_set_alpha_mode_fixed(png_ptr, mode, g) };
}

/// `png_set_rgb_to_gray_fixed`: RGB rows become gray ones. `error_action` says
/// what finding a pixel that is not gray does; `red` and `green` are the
/// coefficients (fixed point, the blue one is the rest), or negative for the
/// ones the colour space chunks imply.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_rgb_to_gray_fixed(
    png_ptr: *mut PngStruct,
    error_action: c_int,
    red: i32,
    green: i32,
) {
    let png_ptr = guard(|| png_ptr);
    set_rgb_to_gray_fixed(png_ptr, error_action, red, green);
}

/// `png_set_rgb_to_gray_fixed` for the simplified API, whose errors jump over Rust frames only.
pub(crate) fn set_rgb_to_gray_fixed(
    png_ptr: *mut PngStruct,
    error_action: c_int,
    red: i32,
    green: i32,
) {
    if !rtran_ok(png_ptr, true) {
        return;
    }
    let mut invalid = false;
    let mut out_of_range = false;
    guard(|| {
        // SAFETY: `rtran_ok` found `png_ptr` non-null and live.
        let Some(p) = (unsafe { png_ptr.as_mut() }) else {
            return;
        };
        // The switch on the action and the palette's expansion: verified
        // (TF1).
        let palette = p.read.image.is_some_and(|i| i.color_type == 3);
        let Some(t) = alpha::rgb_to_gray_flags(error_action, p.pending.transformations, palette)
        else {
            invalid = true;
            return;
        };
        p.pending.transformations = t;
        // The scaling, unrounded as upstream's, and the range test: verified
        // (UC1).
        if let Some((rc, gc)) = cg_libpng_core::compose::user_coefficients(red, green) {
            p.pending.rgb_to_gray_red = rc;
            p.pending.rgb_to_gray_green = gc;
            p.pending.rgb_to_gray_set = true;
        } else if red >= 0 && green >= 0 {
            out_of_range = true;
        }
    });
    if invalid {
        fail(png_ptr, c"invalid error action to rgb_to_gray");
    }
    if out_of_range {
        app_warning(png_ptr, c"ignoring out of range rgb_to_gray coefficients");
    }
}

/// `png_set_rgb_to_gray`: as `png_set_rgb_to_gray_fixed`, with floating
/// point coefficients.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_set_rgb_to_gray(
    png_ptr: *mut PngStruct,
    error_action: c_int,
    red: f64,
    green: f64,
) {
    let png_ptr = guard(|| png_ptr);
    let r = fixed(png_ptr, red, c"rgb to gray red coefficient");
    let g = fixed(png_ptr, green, c"rgb to gray green coefficient");
    // SAFETY: as for this function.
    unsafe { png_set_rgb_to_gray_fixed(png_ptr, error_action, r, g) };
}

/// `png_get_rgb_to_gray_status`: 1 once a pixel that was not gray was seen.
///
/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_get_rgb_to_gray_status(png_ptr: *const PngStruct) -> u8 {
    guard(|| {
        // SAFETY: the caller passes NULL or a live png_struct.
        unsafe { png_ptr.as_ref() }.map_or(0, |p| p.read.rgb_to_gray_status)
    })
}
