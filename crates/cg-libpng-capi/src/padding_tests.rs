//! The structs the library hands to C, byte for byte: the padding in `png_color_16`, `png_time`, `png_unknown_chunk`, `png_row_info`, `png_image`, `png_text` and `png_sPLT_t` is 0 in the values the library builds, whatever the dead stack or heap held when they were made (docs/design.md 3.3).

// The tests call the C entry points and read the structs as bytes.
#![allow(unsafe_code)]

use std::cell::RefCell;
use std::ffi::{c_int, c_void};

use cg_libpng_core::chunk::SIGNATURE;
use cg_libpng_core::info::{Color16, Time};
use cg_libpng_core::stored::{Splt, SpltEntry, Text, UnknownChunk};

use crate::callbacks::png_set_read_user_transform_fn;
use crate::chunks::{png_get_bKGD, png_get_tIME, png_get_tRNS};
use crate::data_chunks::{png_get_sPLT, png_get_text, png_set_read_user_chunk_fn};
use crate::rows::{CRowInfo, png_read_info, png_read_row, png_read_update_info};
use crate::state::{PngInfo, PngStruct};
use crate::testutil::{chunk, read_struct, zlib_stored};

/// The byte the dead stack is filled with.
const STALE: u8 = 0xee;

/// Fill the stack below the caller with `STALE`, as the reproducer's `mark` does: what the next calls leave unwritten in their frames reads back as this.
#[inline(never)]
fn poison_stack() {
    let mut dead = [STALE; 65536];
    std::hint::black_box(&mut dead);
}

/// A 4x2 RGB image with tRNS (1, 2, 3), bKGD (4, 5, 6), tIME and an unknown chunk before its data.
fn stream() -> Vec<u8> {
    let mut ihdr = Vec::new();
    ihdr.extend_from_slice(&4u32.to_be_bytes());
    ihdr.extend_from_slice(&2u32.to_be_bytes());
    ihdr.extend_from_slice(&[8, 2, 0, 0, 0]);
    let be = |v: [u16; 3]| v.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>();
    let raw: Vec<u8> = (0..2)
        .flat_map(|_| std::iter::once(0).chain(0..12))
        .collect();
    let mut out = SIGNATURE.to_vec();
    for c in [
        chunk(b"IHDR", &ihdr),
        chunk(b"tRNS", &be([1, 2, 3])),
        chunk(b"bKGD", &be([4, 5, 6])),
        chunk(b"tIME", &[0x07, 0xe9, 12, 31, 23, 59, 58]),
        chunk(b"vpAg", &[1, 2, 3]),
        chunk(b"IDAT", &zlib_stored(&raw)),
        chunk(b"IEND", &[]),
    ] {
        out.extend(c);
    }
    out
}

thread_local! {
    /// The bytes of the last struct each callback was given.
    static ROW_INFO: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    static UNKNOWN: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
}

/// The `size` bytes at `at`, as a callback sees them.
///
/// # Safety
/// `at` is valid for `size` bytes of reads.
unsafe fn bytes(at: *const u8, size: usize) -> Vec<u8> {
    // SAFETY: the caller's contract.
    unsafe { std::slice::from_raw_parts(at, size) }.to_vec()
}

/// # Safety
/// `info` is the live `png_row_info` the reader passes.
unsafe extern "C-unwind" fn see_row_info(_png: *mut PngStruct, info: *mut c_void, _row: *mut u8) {
    // SAFETY: the library passes a live `png_row_info`.
    let seen = unsafe { bytes(info.cast(), std::mem::size_of::<CRowInfo>()) };
    ROW_INFO.with(|r| r.borrow_mut().push(seen));
}

/// # Safety
/// `chunk` is the live unknown chunk the reader passes.
unsafe extern "C-unwind" fn see_unknown(_png: *mut PngStruct, chunk: *mut UnknownChunk) -> c_int {
    // SAFETY: the library passes a live chunk.
    let seen = unsafe { bytes(chunk.cast(), std::mem::size_of::<UnknownChunk>()) };
    UNKNOWN.with(|u| u.borrow_mut().push(seen));
    1
}

/// The struct `png_get_tRNS`, `png_get_bKGD` or `png_get_tIME` gave, as bytes.
///
/// # Safety
/// `at` points at a live `T` of the info.
unsafe fn as_bytes<T>(at: *const T) -> Vec<u8> {
    // SAFETY: the caller's contract.
    unsafe { bytes(at.cast(), std::mem::size_of::<T>()) }
}

const TRNS: [u8; 10] = [0, 0, 1, 0, 2, 0, 3, 0, 0, 0];
const BKGD: [u8; 10] = [0, 0, 4, 0, 5, 0, 6, 0, 0, 0];
const TIME: [u8; 8] = [0xe9, 0x07, 12, 31, 23, 59, 58, 0];

/// The info of `png` through the getters, as bytes: tRNS, bKGD, tIME.
fn handed_out(png: *mut PngStruct, info: *mut PngInfo) -> [Vec<u8>; 3] {
    let (mut alpha, mut num) = (std::ptr::null_mut(), 0);
    let (mut trns, mut bkgd, mut time) = (
        std::ptr::null_mut(),
        std::ptr::null_mut(),
        std::ptr::null_mut(),
    );
    // SAFETY: both are live; the outputs are ours.
    unsafe { png_get_tRNS(png, info, &mut alpha, &mut num, &mut trns) };
    // SAFETY: as above.
    unsafe { png_get_bKGD(png, info, &mut bkgd) };
    // SAFETY: as above.
    unsafe { png_get_tIME(png, info, &mut time) };
    assert!(!trns.is_null() && !bkgd.is_null() && !time.is_null());
    // SAFETY: each points into the live info.
    let trns = unsafe { as_bytes::<Color16>(trns) };
    // SAFETY: as above.
    let bkgd = unsafe { as_bytes::<Color16>(bkgd) };
    // SAFETY: as above.
    let time = unsafe { as_bytes::<Time>(time) };
    [trns, bkgd, time]
}

#[test]
fn the_structs_a_read_hands_out_have_zero_padding() {
    poison_stack();
    let (mut p, _src) = read_struct(stream());
    let png: *mut PngStruct = &mut *p;
    let mut info = Box::new(PngInfo::default());
    let info: *mut PngInfo = &mut *info;
    // SAFETY: `png` is live; the callbacks are ours.
    unsafe { png_set_read_user_chunk_fn(png, std::ptr::null_mut(), Some(see_unknown)) };
    // SAFETY: as above.
    unsafe { png_set_read_user_transform_fn(png, Some(see_row_info)) };
    UNKNOWN.with(|u| u.borrow_mut().clear());
    ROW_INFO.with(|r| r.borrow_mut().clear());
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    // SAFETY: as above.
    unsafe { png_read_update_info(png, info) };
    // Every struct is compared before the test fails, so that one run names each that holds a stale byte.
    let mut wrong = Vec::new();
    let mut check = |name: &str, got: &[u8], want: &[u8]| {
        if got != want {
            wrong.push(format!("{name}: got {got:02x?}, want {want:02x?}"));
        }
    };
    let [trns, bkgd, time] = handed_out(png, info);
    check("png_get_tRNS", &trns, &TRNS);
    check("png_get_bKGD", &bkgd, &BKGD);
    check("png_get_tIME", &time, &TIME);
    // The row callback: each row's description, 24 bytes.
    let mut row = [0u8; 12];
    for _ in 0..2 {
        poison_stack();
        // SAFETY: both are live; a row of the image holds 12 bytes.
        unsafe { png_read_row(png, row.as_mut_ptr(), std::ptr::null_mut()) };
    }
    let rows = ROW_INFO.with(|r| r.borrow().clone());
    let mut expect = Vec::new();
    expect.extend_from_slice(&4u32.to_ne_bytes());
    expect.extend_from_slice(&[0; 4]);
    expect.extend_from_slice(&12usize.to_ne_bytes());
    expect.extend_from_slice(&[2, 8, 3, 24]);
    expect.extend_from_slice(&[0; 4]);
    assert_eq!(rows.len(), 2);
    for row in &rows {
        check("png_row_info", row, &expect);
    }
    // The user chunk callback: the 32 bytes of the chunk, the data pointer apart.
    let seen = UNKNOWN.with(|u| u.borrow().clone());
    assert_eq!(seen.len(), 1);
    let seen = &seen[0];
    let mut expect = Vec::new();
    expect.extend_from_slice(b"vpAg\0");
    expect.extend_from_slice(&[0; 3]);
    expect.extend_from_slice(&seen[8..16]);
    expect.extend_from_slice(&3usize.to_ne_bytes());
    expect.push(1);
    expect.extend_from_slice(&[0; 7]);
    check("png_unknown_chunk", seen, &expect);
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn a_png_image_begun_for_reading_has_zero_padding() {
    use crate::simplified::{Image, png_image_begin_read_from_memory, png_image_free};
    // A `png_image` whose every byte is stale, but for the version and a NULL `opaque`, as `png_image_begin_read_*` requires.
    let mut words = [u64::from_ne_bytes([STALE; 8]); std::mem::size_of::<Image>() / 8];
    words[0] = 0;
    let mut version = [STALE; 8];
    version[..4].copy_from_slice(&1u32.to_ne_bytes());
    words[1] = u64::from_ne_bytes(version);
    let image: *mut Image = words.as_mut_ptr().cast();
    let stream = stream();
    // SAFETY: `image` is 104 live bytes, the size of a `png_image`; the stream outlives the call.
    let begun =
        unsafe { png_image_begin_read_from_memory(image, stream.as_ptr().cast(), stream.len()) };
    assert_eq!(begun, 1);
    // SAFETY: `image` is live for its size.
    let bytes = unsafe { bytes(image.cast(), std::mem::size_of::<Image>()) };
    // SAFETY: `image` was begun above and is freed once.
    unsafe { png_image_free(image) };
    assert_eq!(
        &bytes[100..],
        &[0; 4],
        "the padding after png_image.message"
    );
}

/// Fill the heap with `STALE` and free it again, so that the blocks the reader allocates next are recycled from it: what `malloc` leaves unwritten in them reads back as this.
fn dirty_heap() {
    let mut keep: Vec<Vec<u8>> = Vec::new();
    for size in (8..=512).step_by(8) {
        for _ in 0..8 {
            keep.push(vec![STALE; size]);
        }
    }
    drop(keep);
}

/// A 4x2 RGB image with two tEXt chunks and one sPLT chunk (depth 8, two entries) before its data.
fn text_splt_stream() -> Vec<u8> {
    let mut ihdr = Vec::new();
    ihdr.extend_from_slice(&4u32.to_be_bytes());
    ihdr.extend_from_slice(&2u32.to_be_bytes());
    ihdr.extend_from_slice(&[8, 2, 0, 0, 0]);
    let raw: Vec<u8> = (0..2)
        .flat_map(|_| std::iter::once(0).chain(0..12))
        .collect();
    let mut splt = b"pal\0".to_vec();
    splt.push(8);
    splt.extend_from_slice(&[1, 2, 3, 4, 0, 5]);
    splt.extend_from_slice(&[6, 7, 8, 9, 0, 10]);
    let mut out = SIGNATURE.to_vec();
    for c in [
        chunk(b"IHDR", &ihdr),
        chunk(b"tEXt", b"Key\0value"),
        chunk(b"tEXt", b"Other\0more"),
        chunk(b"sPLT", &splt),
        chunk(b"IDAT", &zlib_stored(&raw)),
        chunk(b"IEND", &[]),
    ] {
        out.extend(c);
    }
    out
}

#[test]
fn the_text_and_splt_entries_a_read_hands_out_have_zero_padding() {
    dirty_heap();
    poison_stack();
    let (mut p, _src) = read_struct(text_splt_stream());
    let png: *mut PngStruct = &mut *p;
    let mut info = Box::new(PngInfo::default());
    let info: *mut PngInfo = &mut *info;
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    let mut text: *mut Text = std::ptr::null_mut();
    let mut num_text: c_int = 0;
    // SAFETY: both are live; the outputs are ours.
    unsafe { png_get_text(png, info, &mut text, &mut num_text) };
    let mut splt: *mut Splt = std::ptr::null_mut();
    // SAFETY: as above.
    let num_splt = unsafe { png_get_sPLT(png, info, &mut splt) };
    assert_eq!((num_text, num_splt), (2, 1));
    // Every struct is compared before the test fails, so that one run names each that holds a stale byte.
    let mut wrong = Vec::new();
    let mut check = |name: String, got: &[u8], want: &[u8]| {
        if got != want {
            wrong.push(format!("{name}: got {got:02x?}, want {want:02x?}"));
        }
    };
    // `png_text`, 56 bytes: the compression, 4 padding bytes, the key and text pointers, `text_length`, `itxt_length`, and the two language pointers (NULL for tEXt). The pointers are the library's own.
    for (i, (key_len, text_len)) in [(3usize, 5usize), (5, 4)].into_iter().enumerate() {
        // SAFETY: `text` has `num_text` entries.
        let at = unsafe { text.add(i) };
        // SAFETY: `at` is one of them.
        let got = unsafe { as_bytes::<Text>(at) };
        assert_eq!(got.len(), 56);
        let mut want = Vec::new();
        want.extend_from_slice(&(-1i32).to_ne_bytes());
        want.extend_from_slice(&[0; 4]);
        want.extend_from_slice(&got[8..16]);
        want.extend_from_slice(&got[16..24]);
        want.extend_from_slice(&text_len.to_ne_bytes());
        want.extend_from_slice(&0usize.to_ne_bytes());
        want.extend_from_slice(&[0; 16]);
        check(
            format!("png_text[{i}] (key of {key_len} bytes)"),
            &got,
            &want,
        );
    }
    // `png_sPLT_t`, 32 bytes: the name pointer, the depth, 7 padding bytes, the entries pointer, `nentries`, 4 padding bytes.
    // SAFETY: `splt` has one entry.
    let got = unsafe { as_bytes::<Splt>(splt) };
    assert_eq!(got.len(), 32);
    let mut want = Vec::new();
    want.extend_from_slice(&got[0..8]);
    want.push(8);
    want.extend_from_slice(&[0; 7]);
    want.extend_from_slice(&got[16..24]);
    want.extend_from_slice(&2i32.to_ne_bytes());
    want.extend_from_slice(&[0; 4]);
    check("png_sPLT_t".to_string(), &got, &want);
    // SAFETY: the entry's `entries` points at its two live `png_sPLT_entry`.
    let entries = unsafe { (*splt).entries };
    for (i, want) in [[1u16, 2, 3, 4, 5], [6, 7, 8, 9, 10]].iter().enumerate() {
        // SAFETY: as above.
        let at = unsafe { entries.add(i) };
        // SAFETY: as above.
        let got = unsafe { as_bytes::<SpltEntry>(at) };
        let want: Vec<u8> = want.iter().flat_map(|v| v.to_ne_bytes()).collect();
        check(format!("png_sPLT_entry[{i}]"), &got, &want);
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
