//! The creators and `png_set_mem_fn` keep `mem_ptr` and the hooks (design
//! 5.5). `tests/abi/hooks.c` compares them with upstream's through the C
//! interface; these tests cover the cases it cannot print.

use std::cell::RefCell;
use std::ffi::{CStr, c_char, c_void};
use std::ptr::{null, null_mut};

use crate::alloc::{png_get_mem_ptr, png_set_mem_fn};
use crate::lifecycle::{
    png_create_read_struct, png_create_read_struct_2, png_create_write_struct_2,
    png_destroy_read_struct, png_destroy_write_struct,
};
use crate::state::{FreeFn, MallocFn, MessageFn, PngStruct};
use crate::version::VER;

thread_local! {
    static WARNINGS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

/// # Safety
/// `message` is NULL or NUL-terminated.
unsafe extern "C-unwind" fn record(_png_ptr: *mut PngStruct, message: *const c_char) {
    // SAFETY: the library passes a NUL-terminated message.
    let text = unsafe { CStr::from_ptr(message) }
        .to_string_lossy()
        .into_owned();
    WARNINGS.with(|w| w.borrow_mut().push(text));
}

fn warnings() -> Vec<String> {
    WARNINGS.with(|w| std::mem::take(&mut *w.borrow_mut()))
}

extern "C-unwind" fn hook_malloc(_png_ptr: *mut PngStruct, _size: usize) -> *mut c_void {
    null_mut()
}

extern "C-unwind" fn hook_free(_png_ptr: *mut PngStruct, _ptr: *mut c_void) {}

const RECORD: Option<MessageFn> = Some(record);
const HOOK_MALLOC: Option<MallocFn> = Some(hook_malloc);
const HOOK_FREE: Option<FreeFn> = Some(hook_free);

fn create_read(mem: *mut c_void, m: Option<MallocFn>, f: Option<FreeFn>) -> *mut PngStruct {
    // SAFETY: `VER` is NUL-terminated; the handlers and hooks are ours.
    unsafe { png_create_read_struct_2(VER.as_ptr(), null_mut(), None, RECORD, mem, m, f) }
}

fn create_write(mem: *mut c_void, m: Option<MallocFn>, f: Option<FreeFn>) -> *mut PngStruct {
    // SAFETY: as `create_read`.
    unsafe { png_create_write_struct_2(VER.as_ptr(), null_mut(), None, RECORD, mem, m, f) }
}

fn free_read(mut png: *mut PngStruct) {
    // SAFETY: `png` was made by a read creator and is freed once.
    unsafe { png_destroy_read_struct(&mut png, null_mut(), null_mut()) };
}

fn free_write(mut png: *mut PngStruct) {
    // SAFETY: `png` was made by a write creator and is freed once.
    unsafe { png_destroy_write_struct(&mut png, null_mut()) };
}

fn mem_ptr_of(png: *const PngStruct) -> *mut c_void {
    // SAFETY: `png` is live or NULL.
    unsafe { png_get_mem_ptr(png) }
}

fn marker(byte: &u8) -> *mut c_void {
    std::ptr::from_ref(byte).cast_mut().cast()
}

#[test]
fn the_creators_keep_mem_ptr_when_there_are_no_hooks() {
    let one = 1u8;
    let read = create_read(marker(&one), None, None);
    assert!(!read.is_null());
    assert_eq!(mem_ptr_of(read), marker(&one));
    free_read(read);
    let write = create_write(marker(&one), None, None);
    assert!(!write.is_null());
    assert_eq!(mem_ptr_of(write), marker(&one));
    free_write(write);
    assert!(warnings().is_empty());
}

#[test]
fn the_plain_creator_has_no_mem_ptr() {
    // SAFETY: `VER` is NUL-terminated and there are no handlers.
    let png = unsafe { png_create_read_struct(VER.as_ptr(), null_mut(), None, None) };
    assert!(!png.is_null());
    assert!(mem_ptr_of(png).is_null());
    assert!(mem_ptr_of(null()).is_null());
    free_read(png);
}

#[test]
fn a_hook_that_refuses_memory_fails_both_creators_with_a_warning() {
    let one = 1u8;
    for (m, f) in [(HOOK_MALLOC, HOOK_FREE), (HOOK_MALLOC, None)] {
        assert!(create_read(marker(&one), m, f).is_null());
        assert!(create_write(marker(&one), m, f).is_null());
        assert_eq!(warnings(), ["Out of memory", "Out of memory"]);
    }
}

#[test]
fn a_version_mismatch_is_reported_before_a_hook() {
    // SAFETY: the version is NUL-terminated; the handler and hooks are ours.
    let png = unsafe {
        png_create_read_struct_2(
            c"2.0.0".as_ptr(),
            null_mut(),
            None,
            RECORD,
            null_mut(),
            HOOK_MALLOC,
            HOOK_FREE,
        )
    };
    assert!(png.is_null());
    let seen = warnings();
    assert_eq!(seen.len(), 1);
    assert!(
        seen[0].starts_with("Application built with libpng-2.0.0"),
        "{seen:?}"
    );
}

#[test]
fn png_set_mem_fn_keeps_mem_ptr_and_ignores_no_struct() {
    let (one, two) = (1u8, 2u8);
    let png = create_read(marker(&one), None, None);
    // SAFETY: `png` is live.
    unsafe { png_set_mem_fn(png, marker(&two), None, None) };
    assert_eq!(mem_ptr_of(png), marker(&two));
    // SAFETY: a NULL png_ptr is accepted, and the hooks are ours.
    unsafe { png_set_mem_fn(null_mut(), marker(&one), HOOK_MALLOC, HOOK_FREE) };
    free_read(png);
}
