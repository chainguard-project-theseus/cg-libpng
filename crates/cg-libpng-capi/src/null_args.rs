//! The calls libpng 1.6.59 crashes on and cg-libpng tolerates (ABI-003).
//!
//! `tests/abi/smoke.c` cannot hold these: it must pass on libpng 1.6.59,
//! which crashes on each of them.

use std::ffi::{c_char, c_int};
use std::ptr::{null, null_mut};

use cg_libpng_core::info::{Color, INFO_EXIF, INFO_PLTE, INFO_SCAL, Time};

use crate::calibration::{png_get_sCAL, png_set_sCAL};
use crate::callbacks::png_set_read_user_transform_fn;
use crate::chunks::{png_get_PLTE, png_set_PLTE};
use crate::data_chunks::{png_get_eXIf_1, png_set_eXIf_1};
use crate::error::png_set_benign_errors;
use crate::header::png_set_IHDR;
use crate::lifecycle::{
    png_create_info_struct, png_create_read_struct, png_create_write_struct,
    png_destroy_read_struct, png_destroy_write_struct,
};
use crate::progressive::{
    png_process_data, png_process_data_skip, png_progressive_combine_row,
    png_set_progressive_read_fn,
};
use crate::rows::png_start_read_image;
use crate::setters::png_set_check_for_invalid_index;
use crate::state::{PngInfo, PngStruct};
use crate::testutil::{chunk, jumping, zlib_stored};
use crate::util::{
    Tm, png_convert_from_struct_tm, png_convert_from_time_t, png_convert_to_rfc1123,
    png_convert_to_rfc1123_buffer, png_get_uint_31, png_save_uint_32,
};
use crate::version::VER;
use crate::wconfig::png_write_chunk_start;
use crate::write::png_write_chunk;

/// A read struct and an info made for it, with no handlers installed.
fn read_pair() -> (*mut PngStruct, *mut PngInfo) {
    // SAFETY: `VER` is NUL-terminated and there are no handlers.
    let png = unsafe { png_create_read_struct(VER.as_ptr(), null_mut(), None, None) };
    assert!(!png.is_null());
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    assert!(!info.is_null());
    (png, info)
}

fn free_read_pair(mut png: *mut PngStruct, mut info: *mut PngInfo) {
    // SAFETY: both were made by `read_pair` and are freed once.
    unsafe { png_destroy_read_struct(&mut png, &mut info, null_mut()) };
}

#[test]
fn a_null_png_ptr_is_a_no_op() {
    // SAFETY: a NULL png_ptr is accepted.
    unsafe { png_set_benign_errors(null_mut(), 1) };
    // SAFETY: a NULL png_ptr is accepted.
    unsafe { png_set_read_user_transform_fn(null_mut(), None) };
    // SAFETY: a NULL png_ptr is accepted.
    unsafe { png_set_check_for_invalid_index(null_mut(), 1) };
}

#[test]
fn progressive_combine_row_accepts_a_null_old_row() {
    let (png, info) = read_pair();
    let row = [0u8; 4];
    // SAFETY: `png` is live; a NULL `old_row` is accepted and `row` is only
    // tested for NULL.
    unsafe { png_progressive_combine_row(png, null_mut(), row.as_ptr()) };
    free_read_pair(png, info);
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn progressive_data_refuses_a_null_buffer_with_a_length() {
    let (png, info) = read_pair();
    // SAFETY: both are live; a NULL buffer with a length is refused before any byte of it is read.
    let outcome = jumping(png, || unsafe {
        png_process_data(png, info, null_mut(), 8)
    });
    assert_eq!(outcome, Err("png_process_data: NULL buffer".into()));
    free_read_pair(png, info);
}

/// Starts the rows, as an application's info callback does.
///
/// # Safety
/// `png` is the live struct reading progressively.
unsafe extern "C-unwind" fn start_rows(png: *mut PngStruct, _info: *mut PngInfo) {
    // SAFETY: the library gives the callback its live struct.
    unsafe { png_start_read_image(png) };
}

/// A read pair fed `fed` bytes of a 1x1 gray image whose zlib stream is
/// split over two IDAT chunks, the first holding 3 bytes, then
/// `png_process_data` with a NULL buffer of `length` bytes.
fn null_buffer_after(fed: usize, length: usize) -> Result<(), String> {
    let stream = zlib_stored(&[0, 0x80]);
    let (first, second) = stream.split_at(3);
    let mut file = b"\x89PNG\r\n\x1a\n".to_vec();
    file.extend(chunk(b"IHDR", &[0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0]));
    file.extend(chunk(b"IDAT", first));
    file.extend(chunk(b"IDAT", second));
    file.extend(chunk(b"IEND", &[]));
    let (png, info) = read_pair();
    // SAFETY: `png` is live and the callback is ours.
    unsafe { png_set_progressive_read_fn(png, null_mut(), Some(start_rows), None, None) };
    // SAFETY: both are live; `file` outlives the call.
    unsafe { png_process_data(png, info, file.as_mut_ptr(), fed) };
    // SAFETY: both are live; the NULL buffer is refused before a byte of it is read.
    let outcome = jumping(png, || unsafe {
        png_process_data(png, info, null_mut(), length)
    });
    free_read_pair(png, info);
    outcome
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn progressive_data_refuses_a_null_buffer_between_idat_chunks() {
    // The signature, IHDR and the first IDAT with its CRC: the reader is in
    // IDAT mode and wants the next chunk's header.
    let outcome = null_buffer_after(8 + 25 + 12 + 3, 8);
    assert_eq!(outcome, Err("png_process_data: NULL buffer".into()));
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn progressive_data_refuses_a_null_buffer_for_an_idat_crc() {
    // The first IDAT's data is used up and only its CRC is left.
    let outcome = null_buffer_after(8 + 25 + 8 + 3, 4);
    assert_eq!(outcome, Err("png_process_data: NULL buffer".into()));
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn progressive_data_refuses_a_short_null_buffer_it_would_save() {
    // Fewer than the 8 bytes of a chunk header: the reader would save them.
    let outcome = null_buffer_after(8 + 25 + 12 + 3, 5);
    assert_eq!(outcome, Err("png_process_data: NULL buffer".into()));
}

#[test]
fn the_byte_helpers_accept_a_null_buffer() {
    let (png, info) = read_pair();
    // SAFETY: a NULL buffer is accepted and `png` is live.
    let value = unsafe { png_get_uint_31(png, null()) };
    assert_eq!(value, 0);
    // SAFETY: a NULL buffer is accepted.
    unsafe { png_save_uint_32(null_mut(), 1) };
    free_read_pair(png, info);
}

#[test]
fn the_date_format_accepts_a_null_time() {
    let mut out = [0 as c_char; 29];
    // SAFETY: `out` holds the 29 bytes the function writes; a NULL time
    // is accepted.
    let n = unsafe { png_convert_to_rfc1123_buffer(out.as_mut_ptr(), null()) };
    assert_eq!(n, 0);
}

#[test]
fn the_time_conversions_accept_a_null_time() {
    // A zeroed `struct tm`, longer than the fields read.
    let tm = [0 as c_int; 16];
    let mut time = Time {
        pad: 0,
        year: 1,
        month: 2,
        day: 3,
        hour: 4,
        minute: 5,
        second: 6,
    };
    let before = time;
    // SAFETY: a NULL `ttime` is accepted and `time` is writable.
    unsafe { png_convert_from_struct_tm(&mut time, null()) };
    assert_eq!(time, before, "a NULL struct tm changed the time");
    // SAFETY: a NULL `ptime` is accepted and `tm` holds the fields read.
    unsafe { png_convert_from_struct_tm(null_mut(), tm.as_ptr().cast::<Tm>()) };
    // SAFETY: a NULL `ptime` is accepted.
    unsafe { png_convert_from_time_t(null_mut(), 0) };
    let (png, info) = read_pair();
    // SAFETY: `png` is live; a NULL `ptime` is accepted.
    let text = unsafe { png_convert_to_rfc1123(png, null()) };
    assert!(text.is_null());
    free_read_pair(png, info);
}

#[test]
fn process_data_skip_accepts_a_null_png_ptr() {
    // SAFETY: a NULL png_ptr is accepted.
    assert_eq!(unsafe { png_process_data_skip(null_mut()) }, 0);
}

#[test]
fn a_chunk_without_a_name_is_not_written() {
    // SAFETY: `VER` is NUL-terminated and there are no handlers.
    let mut png = unsafe { png_create_write_struct(VER.as_ptr(), null_mut(), None, None) };
    assert!(!png.is_null());
    // SAFETY: `png` is live; a NULL name is accepted.
    unsafe { png_write_chunk(png, null(), null(), 0) };
    // SAFETY: as above; nothing is written, so no write function is needed.
    unsafe { png_write_chunk_start(png, null(), 4) };
    let mut info = null_mut();
    // SAFETY: `png` was made by `png_create_write_struct` and is freed once.
    unsafe { png_destroy_write_struct(&mut png, &mut info) };
}

/// The M2 byte helpers with a NULL buffer: the getters return 0 and the savers write nothing (ABI-003).
#[test]
fn the_m2_byte_helpers_accept_a_null_buffer() {
    use crate::getters::{
        png_get_int_32, png_get_uint_16, png_get_uint_32, png_save_int_32, png_save_uint_16,
        png_sig_cmp,
    };
    // SAFETY: a NULL buffer is accepted.
    assert_eq!(unsafe { png_get_uint_16(null()) }, 0);
    // SAFETY: as above.
    assert_eq!(unsafe { png_get_uint_32(null()) }, 0);
    // SAFETY: as above.
    assert_eq!(unsafe { png_get_int_32(null()) }, 0);
    // SAFETY: as above.
    unsafe { png_save_uint_16(null_mut(), 1) };
    // SAFETY: as above.
    unsafe { png_save_int_32(null_mut(), 1) };
    // SAFETY: a NULL signature is accepted.
    assert_eq!(unsafe { png_sig_cmp(null(), 0, 8) }, -1);
}

/// `png_info_init_3` with a NULL `ptr_ptr`, and the queries and `png_write_sig` with a NULL `png_ptr`, do nothing (ABI-003).
#[test]
fn the_m2_calls_accept_a_null_struct() {
    use crate::queries::{png_get_io_chunk_type, png_get_io_state};
    use crate::setters::png_info_init_3;
    use crate::wconfig::png_write_sig;
    // SAFETY: a NULL `ptr_ptr` is accepted.
    unsafe { png_info_init_3(null_mut(), std::mem::size_of::<PngInfo>()) };
    // SAFETY: a NULL `png_ptr` is accepted.
    unsafe { png_write_sig(null_mut()) };
    // SAFETY: as above.
    assert_eq!(unsafe { png_get_io_state(null()) }, 0);
    // SAFETY: as above.
    assert_eq!(unsafe { png_get_io_chunk_type(null()) }, 0);
}

/// `png_get_sCAL_s` and `png_get_sCAL_fixed` report the chunk and write only the outputs that are not NULL (ABI-003).
#[test]
fn the_scal_getters_write_only_the_outputs_they_are_given() {
    use crate::getters::{png_get_sCAL_fixed, png_get_sCAL_s};
    let (png, info) = read_pair();
    // SAFETY: `png` and `info` are live.
    unsafe { png_set_sCAL(png, info, 1, 2.5, 0.125) };
    let mut unit: c_int = 0;
    let mut width: *mut c_char = null_mut();
    // SAFETY: `png` and `info` are live; each output that is not NULL is valid for a write.
    let flag = unsafe { png_get_sCAL_s(png, info, null_mut(), null_mut(), null_mut()) };
    assert_eq!(flag, INFO_SCAL);
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL_s(png, info, &mut unit, &mut width, null_mut()) };
    assert_eq!((flag, unit), (INFO_SCAL, 1));
    assert!(!width.is_null());
    let mut fixed_height = 0;
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL_fixed(png, info, null_mut(), null_mut(), null_mut()) };
    assert_eq!(flag, INFO_SCAL);
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL_fixed(png, info, null_mut(), null_mut(), &mut fixed_height) };
    assert_eq!((flag, fixed_height), (INFO_SCAL, 12_500));
    free_read_pair(png, info);
}

thread_local! {
    static WRITTEN: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// A write callback that keeps the bytes.
///
/// # Safety
/// `data` is readable for `len` bytes.
unsafe extern "C-unwind" fn keep_written(_png: *mut PngStruct, data: *mut u8, len: usize) {
    // SAFETY: the caller's contract.
    let bytes = unsafe { std::slice::from_raw_parts(data, len) };
    WRITTEN.with(|w| w.borrow_mut().extend_from_slice(bytes));
}

thread_local! {
    static READ_AT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A read callback over the bytes `keep_written` kept.
///
/// # Safety
/// `data` is writable for `len` bytes.
unsafe extern "C-unwind" fn read_written(_png: *mut PngStruct, data: *mut u8, len: usize) {
    let at = READ_AT.with(std::cell::Cell::get);
    WRITTEN.with(|w| {
        let w = w.borrow();
        let n = len.min(w.len().saturating_sub(at));
        // The block may be uninitialised, so it is written through the pointer, not as a slice.
        let from = w[at..at + n].as_ptr();
        // SAFETY: `data` is writable for `len` bytes, of which these are the first `n`; `from` holds `n` bytes of `w`.
        unsafe { std::ptr::copy_nonoverlapping(from, data, n) };
        // SAFETY: `n <= len`, so the offset stays inside the `len` bytes.
        let rest = unsafe { data.add(n) };
        // SAFETY: the rest of the `len` bytes.
        unsafe { std::ptr::write_bytes(rest, 0, len - n) };
    });
    READ_AT.with(|r| r.set(at + len));
}

/// `png_write_image` and `png_read_image` with a NULL `image` do nothing, and `png_write_row` with a NULL `row` writes the row buffer as it stands: zeros for the first row (ABI-003).
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn the_image_calls_accept_null_rows() {
    use crate::io::png_set_write_fn;
    use crate::rows::{png_read_info, png_read_row};
    use crate::rtrans::png_read_image;
    use crate::wconfig::png_write_image;
    use crate::write::{png_write_end, png_write_info, png_write_row};
    // SAFETY: `VER` is NUL-terminated and there are no handlers.
    let mut png = unsafe { png_create_write_struct(VER.as_ptr(), null_mut(), None, None) };
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    WRITTEN.with(|w| w.borrow_mut().clear());
    let outcome = jumping(png, || {
        // SAFETY: `png` and `info` are live; the callback keeps the bytes.
        unsafe { png_set_write_fn(png, null_mut(), Some(keep_written), None) };
        // SAFETY: as above.
        unsafe { png_set_IHDR(png, info, 2, 1, 8, 0, 0, 0, 0) };
        // SAFETY: as above.
        unsafe { png_write_info(png, info) };
        // SAFETY: a NULL image is accepted.
        unsafe { png_write_image(png, null_mut()) };
        // SAFETY: a NULL row is accepted.
        unsafe { png_write_row(png, null()) };
        // SAFETY: as above.
        unsafe { png_write_end(png, info) };
    });
    assert_eq!(outcome, Ok(()));
    // SAFETY: both were made above and are freed once.
    unsafe { png_destroy_write_struct(&mut png, &mut info) };
    READ_AT.with(|r| r.set(0));
    let (src, rinfo) = read_pair();
    let mut row = [0xa5u8; 2];
    let read = jumping(src, || {
        // SAFETY: `src` is live; the callback reads the bytes written above.
        unsafe { crate::io::png_set_read_fn(src, null_mut(), Some(read_written)) };
        // SAFETY: `src` and `rinfo` are a live read struct and its info.
        unsafe { png_read_info(src, rinfo) };
        // SAFETY: a NULL image is accepted.
        unsafe { png_read_image(src, null_mut()) };
        // SAFETY: `row` holds the row's 2 bytes.
        unsafe { png_read_row(src, row.as_mut_ptr(), null_mut()) };
    });
    assert_eq!(read, Ok(()));
    assert_eq!(row, [0, 0]);
    free_read_pair(src, rinfo);
}

#[test]
fn the_getters_write_only_the_outputs_they_are_given() {
    let (png, info) = read_pair();
    let palette = [Color::default(); 2];
    let exif = [b'M', b'M', 0, 42, 0, 0, 0, 8];
    // SAFETY: `png` and `info` are live; the arrays outlive the calls.
    unsafe { png_set_IHDR(png, info, 1, 1, 8, 3, 0, 0, 0) };
    // SAFETY: as above.
    unsafe { png_set_PLTE(png, info, palette.as_ptr(), 2) };
    // SAFETY: as above.
    unsafe { png_set_eXIf_1(png, info, 8, exif.as_ptr()) };
    // SAFETY: as above.
    unsafe { png_set_sCAL(png, info, 1, 2.5, 0.125) };

    let mut got = null_mut();
    // SAFETY: `png` and `info` are live; a NULL output is accepted.
    let flag = unsafe { png_get_PLTE(png, info, &mut got, null_mut()) };
    assert_eq!(flag, INFO_PLTE);
    assert!(!got.is_null());

    let mut got_exif = null_mut();
    // SAFETY: as above.
    let flag = unsafe { png_get_eXIf_1(png, info, null_mut(), &mut got_exif) };
    assert_eq!(flag, INFO_EXIF);
    assert!(!got_exif.is_null());

    let (mut unit, mut width, mut height): (c_int, f64, f64) = (0, 0.0, 0.0);
    // SAFETY: as above; each output that is not NULL is valid for a write.
    let flag = unsafe { png_get_sCAL(png, info, null_mut(), null_mut(), null_mut()) };
    assert_eq!(flag, INFO_SCAL);
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL(png, info, null_mut(), &mut width, &mut height) };
    assert_eq!(flag, INFO_SCAL);
    assert_eq!((width, height), (2.5, 0.125));
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL(png, info, &mut unit, null_mut(), &mut height) };
    assert_eq!(flag, INFO_SCAL);
    assert_eq!(unit, 1);
    // SAFETY: as above.
    let flag = unsafe { png_get_sCAL(png, info, &mut unit, &mut width, null_mut()) };
    assert_eq!(flag, INFO_SCAL);
    free_read_pair(png, info);
}
