//! The `png_malloc` family and the struct and info shells served by hooks
//! (design 5.5, stage 1).
//!
//! These tests build the struct with `create_with_hooks`, or set the hooks
//! on a plain struct. The
//! hooks keep a pool: every block they hand out is recorded, and every free
//! must name one of them (R1). They also record what the `png_struct` they
//! are given can say (R4).

use std::cell::RefCell;
use std::ffi::{CStr, c_char, c_int, c_void};
use std::mem::size_of;
use std::ptr::{null, null_mut};

use crate::alloc::{
    alloc_base, calloc_or_fail, malloc_or_fail, png_calloc, png_free, png_free_default,
    png_get_mem_ptr, png_malloc, png_malloc_default, png_malloc_warn, png_set_mem_fn,
};
use crate::arrays::RawExt;
use crate::calibration::{png_get_pCAL, png_set_pCAL, png_set_sCAL};
use crate::call_out::App;
use crate::callbacks::{png_set_gamma, png_set_interlace_handling, png_set_rgb_to_gray};
use crate::chunk_mem::{Slot, fresh_slot};
use crate::chunks::png_free_data;
use crate::chunks::{png_get_PLTE, png_get_tRNS, png_set_PLTE, png_set_hIST, png_set_tRNS};
use crate::color::{png_get_iCCP, png_set_iCCP};
use crate::data_chunks::{png_get_eXIf_1, png_set_eXIf_1};
use crate::data_chunks::{
    png_get_sPLT, png_get_text, png_get_unknown_chunks, png_set_keep_unknown_chunks, png_set_sPLT,
    png_set_text, png_set_unknown_chunks,
};
use crate::error::{
    png_get_error_ptr, png_set_benign_errors, png_set_error_fn, png_set_longjmp_fn,
};
use crate::header::png_set_IHDR;
use crate::io::{png_get_io_ptr, png_set_write_fn};
use crate::lifecycle::{
    MemArgs, create_with_hooks, png_create_info_struct, png_create_read_struct,
    png_create_read_struct_2, png_destroy_info_struct, png_destroy_read_struct,
    png_destroy_write_struct,
};
use crate::progressive::{
    pin_save, png_get_progressive_ptr, png_process_data, png_process_data_pause,
    png_set_progressive_read_fn, save_buffer, unpin_save,
};
use crate::quantize::{png_set_quantize, set_quantize};
use crate::read::claim_idat_stream;
use crate::row_mem::alloc_read_bufs;
use crate::rows::{png_read_info, png_read_png, png_read_update_info};
use crate::rtrans::png_read_image;
use crate::setters::{png_data_freer, png_set_rows, png_set_sCAL_s};
use crate::settings::png_set_crc_action;
use crate::state::{FreeFn, Hook, MallocFn, MessageFn, PngInfo, PngStruct};
use crate::testutil::{Source, chunk, from_source, jumping, raising, zlib_stored};
use crate::util::png_get_rows;
use crate::version::VER;
use crate::wbuf_mem::{HEADER, push_piece};
use crate::wconfig::png_set_compression_buffer_size;
use crate::wout::deflate_claim;
use crate::write::{png_write_end, png_write_info, png_write_row};
use crate::zlib::{Inflater, end_streams};
use cg_libpng_core::info::{FREE_ROWS, FREE_TRNS};
use cg_libpng_core::stored::{Splt, SpltEntry, Text, UnknownChunk};
use cg_libpng_core::zlib::{Z_MEM_ERROR, Z_OK};

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}

#[derive(Default)]
struct Pool {
    live: Vec<(usize, usize)>,
    mallocs: usize,
    frees: usize,
    bad_frees: usize,
    refuse: bool,
    /// Allocations asked for since `arm_refusal`, and the one to refuse.
    calls: usize,
    fail_nth: Option<usize>,
    /// Every allocation of this size is refused.
    fail_size: Option<usize>,
    /// The allocation of this size, the nth of that size, is refused.
    fail_size_nth: Option<(usize, usize)>,
    size_seen: usize,
    /// The sizes of the blocks live when each warning was raised.
    live_at_warning: Vec<Vec<usize>>,
    /// Frees since `arm_raising_free`, and the one that raises instead of
    /// freeing its block, as `tests/abi/hooks.c`'s raising free hook does.
    free_calls: usize,
    raise_free_nth: Option<usize>,
    /// The block the raising free was handed, which stays the hook's.
    raised_block: Option<usize>,
    /// The malloc hook raises instead of allocating.
    raise_malloc: bool,
    warnings: Vec<String>,
    /// What `png_get_mem_ptr` said of the struct each hook was given.
    malloc_mem_ptrs: Vec<usize>,
    free_mem_ptrs: Vec<usize>,
    /// The struct each hook was given.
    malloc_structs: Vec<usize>,
    free_structs: Vec<usize>,
    /// The address of the jump buffer the struct given to a free hook held.
    free_jmp_bufs: Vec<usize>,
    /// The first byte of that jump buffer.
    free_jmp_bytes: Vec<u8>,
    /// The size of every block a hook served, in order.
    sizes: Vec<usize>,
}

thread_local! {
    static POOL: RefCell<Pool> = RefCell::new(Pool::default());
    /// The malloc hook also calls the exports an error, warning or I/O
    /// function may call: what each returned, for the test to check.
    static PROBE: RefCell<Option<Vec<usize>>> = const { RefCell::new(None) };
}

fn reset() {
    POOL.with(|p| *p.borrow_mut() = Pool::default());
}

fn pool<R>(f: impl FnOnce(&Pool) -> R) -> R {
    POOL.with(|p| f(&p.borrow()))
}

static MARKER: u8 = 7;

fn marker() -> *mut c_void {
    (&raw const MARKER).cast_mut().cast()
}

/// # Safety
/// `png_ptr` is NULL or the live struct the library gives the hook.
unsafe extern "C-unwind" fn pool_malloc(png_ptr: *mut PngStruct, size: usize) -> *mut c_void {
    // SAFETY: `png_ptr` is the struct the library gave the hook.
    let seen = unsafe { png_get_mem_ptr(png_ptr) } as usize;
    if PROBE.with(|p| p.borrow().is_some()) {
        // SAFETY: as above.
        unsafe { png_set_error_fn(png_ptr, marker(), None, None) };
        let probed = [
            // SAFETY: as above.
            unsafe { png_get_error_ptr(png_ptr) } as usize,
            // SAFETY: as above; the jump buffer fits the struct's own, so
            // nothing is allocated from inside this hook.
            unsafe { png_set_longjmp_fn(png_ptr, None, crate::state::JMP_BUF_LOCAL) } as usize,
            // SAFETY: as above.
            unsafe { png_get_io_ptr(png_ptr) } as usize,
            // SAFETY: as above.
            unsafe { png_get_progressive_ptr(png_ptr) } as usize,
        ];
        PROBE.with(|p| p.borrow_mut().replace(probed.to_vec()));
    }
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.malloc_mem_ptrs.push(seen);
        p.malloc_structs.push(png_ptr as usize);
    });
    let refuse_nth = POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.calls += 1;
        let nth = match p.fail_size_nth {
            Some((s, n)) if s == size => {
                p.size_seen += 1;
                p.size_seen == n
            }
            _ => false,
        };
        p.fail_nth == Some(p.calls) || p.fail_size == Some(size) || nth
    });
    if refuse_nth || POOL.with(|p| p.borrow().refuse) {
        return null_mut();
    }
    if POOL.with(|p| p.borrow().raise_malloc) {
        // SAFETY: `png_ptr` is the struct the library gave the hook.
        unsafe { crate::error::png_error(png_ptr, c"malloc hook gives up".as_ptr()) };
    }
    // SAFETY: `malloc` has no preconditions.
    let block = unsafe { malloc(size.max(1)) };
    if !block.is_null() {
        // SAFETY: `block` is valid for `size` bytes; the fill is dirt that
        // `png_calloc` must clear.
        unsafe { std::ptr::write_bytes(block.cast::<u8>(), 0xaa, size) };
        POOL.with(|p| {
            let mut p = p.borrow_mut();
            p.mallocs += 1;
            p.sizes.push(size);
            p.live.push((block as usize, size));
        });
    }
    block
}

/// # Safety
/// `png_ptr` is NULL or the live struct the library gives the hook, and `ptr`
/// is NULL or a block `pool_malloc` returned. The frames above hold nothing
/// that needs a drop when it raises.
unsafe extern "C-unwind" fn pool_free(png_ptr: *mut PngStruct, ptr: *mut c_void) {
    let raise_now = POOL.with(|p| {
        let mut p = p.borrow_mut();
        if p.raise_free_nth.is_none() {
            return false;
        }
        p.free_calls += 1;
        let now = p.raise_free_nth == Some(p.free_calls);
        if now {
            p.raise_free_nth = None;
            p.raised_block = Some(ptr as usize);
        }
        now
    });
    if raise_now {
        // The hook gives up and raises, as `tests/abi/hooks.c`'s does: through
        // png_error to the error function `jumping` installs, which longjmps.
        // The block stays the hook's.
        // SAFETY: `png_ptr` is the struct the library gave the hook.
        unsafe { crate::error::png_error(png_ptr, c"free hook gives up".as_ptr()) };
    }
    // SAFETY: `png_ptr` is the struct the library gave the hook.
    let seen = unsafe { png_get_mem_ptr(png_ptr) } as usize;
    // The jump buffer is found from its fields, read through the pointer: a
    // free hook runs while the library may hold a borrow of another field.
    let jmp = if png_ptr.is_null() {
        0
    } else {
        // SAFETY: as above; one field.
        let set = unsafe { (*png_ptr).jmp_buf_set };
        // SAFETY: as above; one field.
        let big = unsafe { (*png_ptr).jmp_buf_big };
        if !set {
            0
        } else if big.is_null() {
            // SAFETY: as above; the address of one field.
            unsafe { (&raw const (*png_ptr).jmp_buf_local).cast::<u8>() as usize }
        } else {
            big.ptr as usize
        }
    };
    let jmp_byte = if jmp == 0 {
        0
    } else {
        // SAFETY: the jump buffer is at least 16 bytes, whole in the struct or in a block.
        unsafe { (jmp as *const u8).read() }
    };
    let known = POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.frees += 1;
        p.free_mem_ptrs.push(seen);
        p.free_structs.push(png_ptr as usize);
        p.free_jmp_bufs.push(jmp);
        p.free_jmp_bytes.push(jmp_byte);
        match p.live.iter().position(|&(at, _)| at == ptr as usize) {
            Some(i) => {
                let (_, size) = p.live.remove(i);
                // A block read after its free reads as 0xdd, not as it was.
                // SAFETY: `ptr` is a live pool block of `size` bytes.
                unsafe { std::ptr::write_bytes(ptr.cast::<u8>(), 0xdd, size) };
                true
            }
            None => {
                p.bad_frees += 1;
                false
            }
        }
    });
    if known {
        // SAFETY: `ptr` came from `pool_malloc`, which used `malloc`.
        unsafe { free(ptr) };
    }
}

/// # Safety
/// `message` is NULL or NUL-terminated.
unsafe extern "C-unwind" fn record(_png_ptr: *mut PngStruct, message: *const c_char) {
    // SAFETY: the library passes a NUL-terminated message.
    let text = unsafe { CStr::from_ptr(message) }
        .to_string_lossy()
        .into_owned();
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.warnings.push(text);
        let live = p.live.iter().map(|&(_, n)| n).collect();
        p.live_at_warning.push(live);
    });
}

extern "C-unwind" fn never_jumps(_buf: *mut c_void, _val: c_int) -> ! {
    std::process::abort()
}

const RECORD: Option<MessageFn> = Some(record);
const POOL_MALLOC: Option<MallocFn> = Some(pool_malloc);
const POOL_FREE: Option<FreeFn> = Some(pool_free);

fn hooks() -> MemArgs {
    MemArgs {
        mem_ptr: marker(),
        malloc_fn: POOL_MALLOC,
        free_fn: POOL_FREE,
    }
}

/// A struct the hooks serve, with the counters cleared, so that a test
/// counts only what follows. The struct's own block stays in `live`.
fn served(read: bool) -> *mut PngStruct {
    reset();
    // SAFETY: `VER` is NUL-terminated; the handler and hooks are ours.
    let png = unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, RECORD, hooks(), read) };
    assert!(!png.is_null());
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.mallocs = 0;
        p.frees = 0;
        p.malloc_mem_ptrs.clear();
        p.malloc_structs.clear();
        p.sizes.clear();
    });
    png
}

/// Free a struct made by `served`, through the hooks it holds; the pool must then be empty, with no bad free.
fn destroy(mut png: *mut PngStruct) {
    // SAFETY: `png` came from a helper above and is freed once.
    unsafe { png_destroy_read_struct(&mut png, null_mut(), null_mut()) };
    assert_pool_empty("destroy");
}

/// The blocks in the pool other than `png`'s own.
fn others(png: *mut PngStruct) -> Vec<(usize, usize)> {
    pool(|p| {
        p.live
            .iter()
            .copied()
            .filter(|&(at, _)| at != png as usize)
            .collect()
    })
}

// ---------------------------------------------------------- the family

#[test]
fn png_malloc_and_png_free_go_through_the_hooks() {
    let png = served(true);
    // SAFETY: `png` is live.
    let block = unsafe { png_malloc(png, 40) };
    assert!(!block.is_null());
    assert_eq!(others(png), [(block as usize, 40)]);
    // SAFETY: `block` came from `png_malloc` for `png`.
    unsafe { png_free(png, block) };
    assert!(others(png).is_empty());
    pool(|p| assert_eq!((p.mallocs, p.frees, p.bad_frees), (1, 1, 0)));
    destroy(png);
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn png_calloc_clears_what_the_hook_filled() {
    let png = served(true);
    // SAFETY: `png` is live.
    let block = unsafe { png_calloc(png, 16) };
    assert!(!block.is_null());
    // SAFETY: `block` is valid for 16 bytes.
    let bytes = unsafe { std::slice::from_raw_parts(block.cast::<u8>(), 16) };
    assert!(bytes.iter().all(|&b| b == 0));
    // SAFETY: `block` came from `png_calloc` for `png`.
    unsafe { png_free(png, block) };
    destroy(png);
    assert_pool_empty("png_calloc");
}

#[test]
fn png_malloc_warn_warns_and_returns_null_when_the_hook_refuses() {
    let png = served(true);
    POOL.with(|p| p.borrow_mut().refuse = true);
    // SAFETY: `png` is live.
    let block = unsafe { png_malloc_warn(png, 8) };
    assert!(block.is_null());
    assert_eq!(pool(|p| p.warnings.clone()), ["Out of memory"]);
    POOL.with(|p| p.borrow_mut().refuse = false);
    // SAFETY: `png` is live.
    let block = unsafe { png_malloc_warn(png, 8) };
    assert!(!block.is_null());
    // SAFETY: `block` came from `png_malloc_warn` for `png`.
    unsafe { png_free(png, block) };
    destroy(png);
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn alloc_base_returns_null_when_the_hook_refuses_and_raises_nothing() {
    let png = served(true);
    POOL.with(|p| p.borrow_mut().refuse = true);
    // SAFETY: `png` is live and nothing droppable is live here.
    assert!(unsafe { alloc_base(png, 8) }.is_null());
    // SAFETY: a NULL png_ptr means `malloc`; the block is freed below.
    let block = unsafe { alloc_base(null(), 8) };
    assert!(!block.is_null());
    // SAFETY: `block` came from `malloc`.
    unsafe { free(block) };
    assert!(pool(|p| p.warnings.is_empty()));
    POOL.with(|p| p.borrow_mut().refuse = false);
    destroy(png);
}

#[test]
fn png_set_progressive_read_fn_warns_when_it_drops_a_write_function() {
    let png = served(false);
    // SAFETY: `png` is live; the callbacks are NULL.
    unsafe { crate::progressive::png_set_progressive_read_fn(png, null_mut(), None, None, None) };
    assert_eq!(
        pool(|p| p.warnings.clone()),
        ["Can't set both read_data_fn and write_data_fn in the same structure"]
    );
    // SAFETY: `png` is a live write struct, freed once.
    unsafe { png_destroy_write_struct(&mut { png }, null_mut()) };
    assert_pool_empty("progressive read fn on a write struct");
}

#[test]
fn png_malloc_and_png_calloc_raise_when_the_hook_refuses() {
    let png = served(true);
    POOL.with(|p| p.borrow_mut().refuse = true);
    // SAFETY: `png` is live and nothing droppable is live here.
    let malloc = raising(|| unsafe { malloc_or_fail(png, 8) }.is_null());
    assert_eq!(malloc, Err(String::from("Out of memory")));
    // SAFETY: as above.
    let calloc = raising(|| unsafe { calloc_or_fail(png, 8) }.is_null());
    assert_eq!(calloc, Err(String::from("Out of memory")));
    POOL.with(|p| p.borrow_mut().refuse = false);
    assert!(others(png).is_empty());
    destroy(png);
    assert_pool_empty("refused png_malloc and png_calloc");
}

#[test]
fn png_set_mem_fn_sends_later_allocations_through_the_new_hooks() {
    reset();
    // SAFETY: `VER` is NUL-terminated and there are no handlers.
    let png = unsafe { png_create_read_struct(VER.as_ptr(), null_mut(), None, None) };
    assert!(!png.is_null());
    // SAFETY: `png` is live; the hooks are ours.
    unsafe { png_set_mem_fn(png, marker(), POOL_MALLOC, POOL_FREE) };
    // SAFETY: `png` is live.
    let block = unsafe { png_malloc(png, 24) };
    assert_eq!(pool(|p| p.live.clone()), [(block as usize, 24)]);
    assert_eq!(pool(|p| p.malloc_mem_ptrs.clone()), [marker() as usize]);
    // SAFETY: `block` came from `png_malloc` for `png`.
    unsafe { png_free(png, block) };
    pool(|p| assert_eq!((p.mallocs, p.frees, p.bad_frees), (1, 1, 0)));
    assert!(pool(|p| p.live.is_empty()));
    // The struct came from the C library, so it goes back through it.
    // SAFETY: `png` is live.
    unsafe { png_set_mem_fn(png, null_mut(), None, None) };
    destroy(png);
    assert_eq!(pool(|p| p.frees), 1);
}

#[test]
fn the_default_forms_ignore_the_hooks() {
    let png = served(true);
    // SAFETY: `png` is live.
    let block = unsafe { png_malloc_default(png, 8) };
    assert!(!block.is_null());
    // SAFETY: `block` came from `png_malloc_default`, which used `malloc`.
    unsafe { png_free_default(png, block) };
    assert_eq!(pool(|p| (p.mallocs, p.frees)), (0, 0));
    destroy(png);
}

#[test]
fn png_free_ignores_null_and_does_not_call_the_hook() {
    let png = served(true);
    // SAFETY: a NULL block is accepted.
    unsafe { png_free(png, null_mut()) };
    let mut local = 0u8;
    // SAFETY: a NULL png_ptr is accepted; the block is never touched.
    unsafe { png_free(null(), (&raw mut local).cast()) };
    // SAFETY: a NULL block is accepted.
    unsafe { png_free_default(png, null_mut()) };
    assert_eq!(pool(|p| p.frees), 0);
    destroy(png);
}

#[test]
fn without_hooks_the_family_uses_the_c_library() {
    reset();
    // SAFETY: `VER` is NUL-terminated and the handler is ours.
    let png = unsafe {
        png_create_read_struct_2(
            VER.as_ptr(),
            null_mut(),
            None,
            RECORD,
            null_mut(),
            None,
            None,
        )
    };
    // Dirty a block and give it back, so that the next one of its size is likely the same memory.
    // SAFETY: `malloc` has no preconditions.
    let dirty = unsafe { malloc(64) };
    // SAFETY: `dirty` is valid for 64 bytes.
    unsafe { std::ptr::write_bytes(dirty.cast::<u8>(), 0xaa, 64) };
    // SAFETY: `dirty` came from `malloc` and is freed once.
    unsafe { free(dirty) };
    // SAFETY: `png` is live.
    let block = unsafe { png_calloc(png, 64) };
    assert!(!block.is_null());
    // SAFETY: `block` is valid for 64 bytes.
    let bytes = unsafe { std::slice::from_raw_parts(block.cast::<u8>(), 64) };
    assert!(bytes.iter().all(|&b| b == 0));
    // The C library's block, so its `free` takes it.
    // SAFETY: `block` came from `png_calloc` for a struct with no hooks, which used `malloc`.
    unsafe { free(block) };
    // SAFETY: a NULL png_ptr gives NULL.
    assert!(unsafe { png_malloc(null(), 8) }.is_null());
    destroy(png);
}

// ------------------------------------------------------------ the shells

#[test]
fn creation_has_the_hook_allocate_the_struct_through_a_temporary_struct() {
    reset();
    // SAFETY: `VER` is NUL-terminated; the handler and hooks are ours.
    let png = unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, RECORD, hooks(), true) };
    assert!(!png.is_null());
    pool(|p| {
        assert_eq!(p.live, [(png as usize, size_of::<PngStruct>())]);
        assert_eq!(p.malloc_mem_ptrs, [marker() as usize]);
        // The hook was given a struct that is not the one it returned.
        assert_ne!(p.malloc_structs, [png as usize]);
    });
    destroy(png);
}

#[test]
fn destruction_frees_the_block_through_a_temporary_struct() {
    let png = served(true);
    destroy(png);
    pool(|p| {
        assert!(p.live.is_empty());
        assert_eq!((p.frees, p.bad_frees), (1, 0));
        assert_eq!(p.free_mem_ptrs, [marker() as usize]);
        assert_ne!(p.free_structs, [png as usize]);
    });
}

#[test]
fn the_jump_buffer_moves_to_the_struct_a_free_hook_is_given() {
    let png = served(true);
    // Larger than the struct's own buffer on every supported target, so the
    // hooks serve it.
    let size = crate::state::JMP_BUF_LOCAL * 2;
    // SAFETY: `png` is live; the function is never called.
    let own = unsafe { png_set_longjmp_fn(png, Some(never_jumps), size) };
    assert!(!own.is_null());
    assert_eq!(pool(|p| p.live.len()), 2, "the struct and the jump buffer");
    destroy(png);
    // The struct's free sees the buffer where it was; the buffer's own free
    // sees the `jmp_buf` of the `setjmp` it runs under (`catch_raise`).
    let seen = pool(|p| p.free_jmp_bufs.clone());
    assert_eq!(seen.len(), 2);
    assert_eq!(seen[0], own as usize);
    // Miri cannot run the C `setjmp`, and there the free runs with no
    // target at all.
    if cfg!(miri) {
        assert_eq!(seen[1], 0);
    } else {
        assert!(seen[1] != 0 && seen[1] != own as usize, "{seen:?}");
    }
    pool(|p| {
        assert!(p.live.is_empty());
        assert_eq!(p.bad_frees, 0);
    });
}

/// An error in the free hook that releases a large jump buffer comes back to
/// the destroy and is ignored, as upstream's `png_free_jmpbuf` ignores it:
/// the destroy returns, and the block stays the hook's.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_error_in_the_free_of_a_large_jump_buffer_is_ignored() {
    let png = served(true);
    let size = crate::state::JMP_BUF_LOCAL * 2;
    // SAFETY: `png` is live; the function is never called.
    let own = unsafe { png_set_longjmp_fn(png, Some(never_jumps), size) };
    assert!(!own.is_null());
    // The struct's free is the first, the jump buffer's the second.
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.free_calls = 0;
        p.raise_free_nth = Some(2);
    });
    // Not `destroy`: a block stays, the one the raising free kept.
    // SAFETY: `png` came from `served` and is freed once.
    unsafe { png_destroy_read_struct(&mut { png }, null_mut(), null_mut()) };
    let (left, bad) = pool(|p| (p.live.clone(), p.bad_frees));
    assert_eq!(bad, 0);
    assert_eq!(left.len(), 1, "the jump buffer, kept by the hook: {left:?}");
    assert_eq!(left[0].0, own as usize);
    // SAFETY: the block the raising free kept, from `malloc`.
    unsafe { free(own) };
}

/// An error raised by the hook while a creator allocates the struct comes
/// back to the creator, which returns NULL, as upstream's
/// `png_create_png_struct` does.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_error_in_the_creators_allocation_returns_null() {
    reset();
    POOL.with(|p| p.borrow_mut().raise_malloc = true);
    // SAFETY: `VER` is NUL-terminated; the handler and hooks are ours.
    let png = unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, RECORD, hooks(), true) };
    POOL.with(|p| p.borrow_mut().raise_malloc = false);
    assert!(png.is_null());
    pool(|p| assert!(p.live.is_empty()));
}

#[test]
fn a_small_jump_buffer_lives_in_the_struct_and_moves_with_its_contents() {
    let png = served(true);
    // SAFETY: `png` is live; the function is never called.
    let own = unsafe { png_set_longjmp_fn(png, Some(never_jumps), 100) };
    assert!(!own.is_null());
    // SAFETY: `own` is the struct's buffer, at least 16 bytes.
    unsafe { own.cast::<u8>().write(0x5a) };
    assert_eq!(pool(|p| p.live.len()), 1, "only the struct");
    destroy(png);
    let seen = pool(|p| p.free_jmp_bufs.clone());
    assert_eq!(seen.len(), 1);
    assert_ne!(seen[0], 0, "a free hook that raises has a target");
    assert_eq!(
        pool(|p| p.free_jmp_bytes.clone()),
        [0x5a],
        "the buffer moved with its contents"
    );
}

#[test]
fn every_block_a_struct_and_its_infos_took_is_freed_with_its_own_pointer() {
    for read in [true, false] {
        let mut png = served(read);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        // SAFETY: `png` is live.
        let mut end = unsafe { png_create_info_struct(png) };
        assert!(!info.is_null() && !end.is_null());
        pool(|p| assert_eq!(p.live.len(), 3));
        assert_eq!(
            others(png),
            [
                (info as usize, size_of::<PngInfo>()),
                (end as usize, size_of::<PngInfo>())
            ]
        );
        if read {
            // SAFETY: the pointers were made for `png` and are freed once.
            unsafe { png_destroy_read_struct(&mut png, &mut info, &mut end) };
        } else {
            // SAFETY: `end` is freed on its own, then the struct and `info`.
            unsafe { png_destroy_info_struct(png, &mut end) };
            // SAFETY: as above.
            unsafe { png_destroy_write_struct(&mut png, &mut info) };
        }
        pool(|p| {
            assert!(p.live.is_empty(), "a block was left");
            assert_eq!(p.bad_frees, 0, "a free named an unknown pointer");
            assert_eq!(p.frees, 3);
        });
        assert!(png.is_null() && info.is_null() && end.is_null());
    }
}

#[test]
fn a_refusing_hook_fails_creation_with_a_warning() {
    reset();
    POOL.with(|p| p.borrow_mut().refuse = true);
    // SAFETY: `VER` is NUL-terminated; the handler and hooks are ours.
    let png = unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, RECORD, hooks(), true) };
    assert!(png.is_null());
    assert_eq!(pool(|p| p.warnings.clone()), ["Out of memory"]);
    assert_eq!(pool(|p| p.calls), 1, "the hook was asked once and refused");
    assert!(pool(|p| p.live.is_empty()));
}

#[test]
fn a_refusing_hook_fails_the_info_without_a_warning() {
    let png = served(true);
    POOL.with(|p| p.borrow_mut().refuse = true);
    // SAFETY: `png` is live.
    assert!(unsafe { png_create_info_struct(png) }.is_null());
    assert!(pool(|p| p.warnings.is_empty()));
    POOL.with(|p| p.borrow_mut().refuse = false);
    destroy(png);
}

#[test]
fn a_version_mismatch_calls_no_hook() {
    reset();
    // SAFETY: the version is NUL-terminated; the handler and hooks are ours.
    let png =
        unsafe { create_with_hooks(c"2.0.0".as_ptr(), null_mut(), None, RECORD, hooks(), true) };
    assert!(png.is_null());
    pool(|p| {
        assert!(p.malloc_structs.is_empty());
        assert_eq!(p.warnings.len(), 1);
    });
}

#[test]
fn a_write_struct_is_served_too() {
    reset();
    // SAFETY: `VER` is NUL-terminated; the handler and hooks are ours.
    let mut png =
        unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, RECORD, hooks(), false) };
    assert!(!png.is_null());
    assert_eq!(pool(|p| p.live.len()), 1);
    // SAFETY: `png` is live and is freed once.
    unsafe { png_destroy_write_struct(&mut png, null_mut()) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

// ------------------------------------------------------------------ zlib

#[test]
fn the_read_stream_takes_zlib_memory_from_the_hooks() {
    let png = served(true);
    // SAFETY: `png` is a live read struct.
    unsafe { claim_idat_stream(png) };
    pool(|p| {
        assert!(p.mallocs >= 1, "zlib allocated nothing through the hook");
        assert_eq!(p.bad_frees, 0);
        // Every call named the struct, and the struct knew `mem_ptr`.
        assert!(p.malloc_structs.iter().all(|&s| s == png as usize));
        assert!(p.malloc_mem_ptrs.iter().all(|&m| m == marker() as usize));
    });
    destroy(png);
    pool(|p| {
        assert!(p.live.is_empty(), "zlib's memory was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn the_write_stream_takes_zlib_memory_from_the_hooks_and_frees_it_on_a_new_claim() {
    let mut png = served(false);
    let idat = u32::from_be_bytes(*b"IDAT");
    // SAFETY: `png` is a live write struct.
    assert_eq!(unsafe { deflate_claim(png, idat, 1000) }, Z_OK);
    let first = pool(|p| p.mallocs);
    assert!(first >= 1, "zlib allocated nothing through the hook");
    assert_eq!(pool(|p| p.frees), 0);
    // The chunk is done with the stream, as the write path records; a second
    // claim ends it and makes another.
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { &mut *png }.write.zowner = 0;
    // SAFETY: as above.
    assert_eq!(unsafe { deflate_claim(png, idat, 1000) }, Z_OK);
    pool(|p| {
        assert!(
            p.frees >= 1,
            "ending the stream freed nothing through the hook"
        );
        assert_eq!(p.bad_frees, 0);
    });
    // SAFETY: `png` is live and freed once.
    unsafe { png_destroy_write_struct(&mut png, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "zlib's memory was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn a_refusing_hook_reaches_zlib_as_a_memory_error_with_a_note() {
    let png = served(true);
    POOL.with(|p| p.borrow_mut().refuse = true);
    let mut z = Inflater::new(png);
    assert_eq!(z.claim(), Z_MEM_ERROR);
    assert_eq!(z.take_note(), Some(c"Out of memory"));
    assert_eq!(z.take_note(), None);
    POOL.with(|p| p.borrow_mut().refuse = false);
    drop(z);
    destroy(png);
}

#[test]
fn ending_a_stream_frees_through_the_hook_and_drop_frees_nothing_more() {
    let png = served(true);
    let mut z = Inflater::new(png);
    assert_eq!(z.claim(), Z_OK);
    assert!(!others(png).is_empty());
    z.end();
    assert!(others(png).is_empty(), "zlib's memory was left after end");
    let frees = pool(|p| p.frees);
    drop(z);
    assert_eq!(pool(|p| p.frees), frees, "drop freed again");
    assert_eq!(pool(|p| p.bad_frees), 0);
    destroy(png);
}

#[test]
fn a_stream_without_a_struct_uses_the_c_library() {
    reset();
    let mut z = Inflater::new(null());
    assert_eq!(z.claim(), Z_OK);
    z.end();
    assert_eq!(pool(|p| (p.mallocs, p.frees)), (0, 0));
}

#[test]
fn end_streams_frees_zlib_memory_through_the_hooks_while_the_struct_lives() {
    let png = served(true);
    // SAFETY: `png` is a live read struct.
    unsafe { claim_idat_stream(png) };
    assert!(!others(png).is_empty(), "zlib took nothing");
    // SAFETY: `png` is live, nothing borrows it, and nothing droppable is
    // live here.
    unsafe { end_streams(png) };
    assert!(others(png).is_empty(), "zlib's memory outlived end_streams");
    assert_eq!(pool(|p| p.bad_frees), 0);
    // The struct is still whole, and a second end has nothing to do.
    let frees = pool(|p| p.frees);
    // SAFETY: as above.
    unsafe { end_streams(png) };
    assert_eq!(pool(|p| p.frees), frees);
    destroy(png);
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

// ------------------------------------------------------------------ rows

/// A 2 by 3, 8-bit gray image, every row unfiltered.
fn gray_2x3() -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &[0, 0, 0, 2, 0, 0, 0, 3, 8, 0, 0, 0, 0]));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    png.extend(chunk(b"IDAT", &zlib_stored(&raw)));
    png.extend(chunk(b"IEND", &[]));
    png
}

/// `png_read_png` on a served struct, with the pool counters cleared first.
fn read_gray(src: &mut Source) -> (*mut PngStruct, *mut PngInfo) {
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    assert!(!info.is_null());
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    (png, info)
}

/// The sizes of the blocks in the pool other than the struct's and info's.
fn row_blocks(png: *mut PngStruct, info: *mut PngInfo) -> Vec<usize> {
    let mut sizes: Vec<usize> = others(png)
        .into_iter()
        .filter(|&(at, _)| at != info as usize)
        .map(|(_, size)| size)
        .collect();
    sizes.sort_unstable();
    sizes
}

#[test]
fn png_read_png_takes_the_rows_and_their_table_from_the_hooks() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let (png, mut info) = read_gray(&mut src);
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    assert!(!table.is_null());
    for (y, want) in [[1u8, 2], [3, 4], [5, 6]].iter().enumerate() {
        // SAFETY: the table holds 3 entries.
        let slot = unsafe { table.add(y) };
        // SAFETY: `slot` is a live entry.
        let at = unsafe { slot.read() };
        // SAFETY: the entry points at a row of 2 bytes.
        let row = unsafe { std::slice::from_raw_parts(at, 2) };
        assert_eq!(row, want);
    }
    pool(|p| assert_eq!(p.bad_frees, 0));
    // The table (3 pointers) and three rows are pool blocks, which the pool
    // knows by the pointers `png_get_rows` handed out.
    let live = pool(|p| p.live.clone());
    let known = |ptr: usize, size: usize| live.contains(&(ptr, size));
    // SAFETY: the table holds 3 entries.
    assert!(known(table as usize, 3 * size_of::<*mut u8>()));
    for y in 0..3 {
        // SAFETY: as above.
        let slot = unsafe { table.add(y) };
        // SAFETY: `slot` is a live entry.
        assert!(known(unsafe { slot.read() } as usize, 2));
    }
    // SAFETY: both are live, and `info` is freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "rows or their table were left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn the_gamma_table_is_a_pool_block_and_goes_back_at_destroy() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    // A screen gamma that is not the file's reciprocal needs a table.
    // SAFETY: `png` is live.
    unsafe { png_set_gamma(png, 2.2, 1.0) };
    let before = others(png).len();
    // SAFETY: both are live.
    unsafe { png_read_update_info(png, info) };
    let sizes: Vec<usize> = others(png).iter().map(|&(_, size)| size).collect();
    assert!(sizes.len() > before, "no table was made");
    assert!(
        sizes.contains(&256),
        "no 256-entry gamma table in {sizes:?}"
    );
    // SAFETY: both are live, and `info` is freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "a table was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn png_free_data_frees_the_rows_through_the_hooks_and_forgets_them() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let (png, info) = read_gray(&mut src);
    let before = row_blocks(png, info).len();
    assert!(before >= 4, "{before} blocks");
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, FREE_ROWS, 0) };
    // SAFETY: both are live.
    assert!(unsafe { png_get_rows(png, info) }.is_null());
    assert_eq!(row_blocks(png, info).len(), before - 4);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // A second free has nothing to free.
    let frees = pool(|p| p.frees);
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, FREE_ROWS, 0) };
    assert_eq!(pool(|p| p.frees), frees);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut { info }, null_mut()) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn rows_the_application_attached_are_not_freed() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let mut row = [0u8; 2];
    let mut table = [row.as_mut_ptr()];
    // SAFETY: `info` is live and nothing else borrows it.
    unsafe { (*info).row_pointers.0 = table.as_mut_ptr() };
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, u32::MAX, -1) };
    // SAFETY: both are live.
    assert_eq!(unsafe { png_get_rows(png, info) }, table.as_mut_ptr());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn the_read_row_buffers_are_pool_blocks_freed_on_destroy() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    // SAFETY: as above.
    unsafe { png_read_update_info(png, info) };
    // SAFETY: `png` is live and nothing else borrows it.
    let (row, prev, len) = unsafe { (*png).read.bufs.parts() };
    // 2 pixels round up to 8, plus the filter byte and one pixel.
    assert_eq!(len, 8 + 1 + 1);
    let live = pool(|p| p.live.clone());
    assert!(live.contains(&(row, len + 48)) && live.contains(&(prev, len + 48)));
    // A second start frees the first pair and takes another.
    let (blocks, frees) = pool(|p| (p.live.len(), p.frees));
    // SAFETY: `png` is a live read struct; nothing droppable is live.
    unsafe { alloc_read_bufs(png, 12) };
    // The allocator may hand the freed addresses out again, so count.
    assert_eq!(pool(|p| (p.live.len(), p.frees)), (blocks, frees + 2));
    let live = pool(|p| p.live.clone());
    assert_eq!(live.iter().filter(|&&(_, size)| size == 12 + 48).count(), 2);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "a row buffer was left");
        assert_eq!(p.bad_frees, 0);
    });
}

// ----------------------------------------------------------- chunk buffer

/// The 2 by 3 gray image with a zTXt chunk "Key" = "hello world" before the
/// image data, so the chunk buffer is made, filled and replaced.
fn gray_with_ztxt() -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &[0, 0, 0, 2, 0, 0, 0, 3, 8, 0, 0, 0, 0]));
    let mut ztxt = b"Key\0\0".to_vec();
    ztxt.extend(zlib_stored(b"hello world"));
    png.extend(chunk(b"zTXt", &ztxt));
    png.extend(chunk(b"IDAT", &zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6])));
    png.extend(chunk(b"IEND", &[]));
    png
}

#[test]
fn the_chunk_buffer_is_a_pool_block_replaced_by_text_and_freed_on_destroy() {
    let mut src = Source {
        data: gray_with_ztxt(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    // SAFETY: `png` is live and nothing else borrows it.
    let (at, len) = unsafe { (*png).read.chunk_buf.parts() };
    // "Key\0\0" is the prefix, then 11 bytes of text and a NUL.
    assert_eq!(len, 5 + 11 + 1);
    assert!(pool(|p| p.live.contains(&(at, len))));
    let mut text = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut text, &mut count) }, 1);
    // SAFETY: one entry was stored.
    let at = unsafe { (*text).text };
    // SAFETY: the text is NUL-terminated.
    let got = unsafe { CStr::from_ptr(at) };
    assert_eq!(got.to_bytes(), b"hello world");
    // The row buffers replace the chunk buffer when the rows start.
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_update_info(png, info) };
    // SAFETY: `png` is live and nothing else borrows it.
    assert_eq!(unsafe { (*png).read.chunk_buf.parts() }, (0, 0));
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "the chunk buffer was left");
        assert_eq!(p.bad_frees, 0);
    });
}

/// The 2 by 3 gray image with an sPLT chunk of one entry and an unknown
/// ancillary chunk "prVt" of "abcde" before the image data.
fn gray_with_splt_and_unknown() -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &[0, 0, 0, 2, 0, 0, 0, 3, 8, 0, 0, 0, 0]));
    png.extend(chunk(b"sPLT", &[b'p', b'a', b'l', 0, 8, 1, 2, 3, 4, 0, 5]));
    png.extend(chunk(b"prVt", b"abcde"));
    png.extend(chunk(b"IDAT", &zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6])));
    png.extend(chunk(b"IEND", &[]));
    png
}

#[test]
fn the_splt_entries_and_unknown_data_are_pool_blocks_freed_after_use() {
    let mut src = Source {
        data: gray_with_splt_and_unknown(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: `png` is live; no list, so this sets the default.
    unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
    let before = pool(|p| p.sizes.len());
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    // The scratch slot and the info each hold the one sPLT entry, and the unknown slot and the info each hold the five bytes.
    let sizes = pool(|p| p.sizes[before..].to_vec());
    let asked = |n: usize| sizes.iter().filter(|&&s| s == n).count();
    assert!(asked(size_of::<SpltEntry>()) >= 2, "{sizes:?}");
    assert!(asked(5) >= 2, "{sizes:?}");
    // SAFETY: `png` is live and nothing else borrows it.
    assert_eq!(unsafe { (*png).read.scratch.parts() }, (0, 0));
    // SAFETY: as above.
    assert_eq!(unsafe { (*png).read.unknown_buf.parts() }, (0, 0));
    let mut palettes = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_sPLT(png, info, &mut palettes) }, 1);
    // SAFETY: one palette was stored.
    let entries = unsafe { (*palettes).entries };
    // SAFETY: the palette has one entry.
    let entry = unsafe { entries.read() };
    assert_eq!(
        (
            entry.red,
            entry.green,
            entry.blue,
            entry.alpha,
            entry.frequency
        ),
        (1, 2, 3, 4, 5)
    );
    let mut unknown = null_mut();
    // SAFETY: both are live; the output is ours.
    let found = unsafe { png_get_unknown_chunks(png, info, &mut unknown) };
    assert_eq!(found, 1);
    // SAFETY: one chunk was stored, with five bytes.
    let data = unsafe { (*unknown).data };
    // SAFETY: as above.
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 5) }, b"abcde");
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

/// The 1 by 1 gray image with `n` unknown ancillary chunks "vpAg" before the image data. Chunk `i` has `unknown_len(i)` bytes, some of them none.
fn gray_with_unknown_chunks(n: usize) -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &[0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0]));
    for i in 0..n {
        png.extend(chunk(b"vpAg", &unknown_data(i)));
    }
    png.extend(chunk(b"IDAT", &zlib_stored(&[0, 7])));
    png.extend(chunk(b"IEND", &[]));
    png
}

fn unknown_data(i: usize) -> Vec<u8> {
    (0..(i * 5) % 11)
        .map(|j| u8::try_from((i * 31 + j * 7) % 251).unwrap())
        .collect()
}

#[test]
fn reading_n_unknown_chunks_takes_o_n_table_bytes_and_stores_them_as_read() {
    let esz = size_of::<UnknownChunk>();
    for n in [0, 1, 2, 8, 9, 300] {
        let mut src = Source {
            data: gray_with_unknown_chunks(n),
            pos: 0,
        };
        let png = served(true);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        // SAFETY: `png` is live and nothing else borrows it.
        unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
        // SAFETY: as above; `src` outlives the struct.
        unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
        // SAFETY: `png` is live; no list, so this sets the default.
        unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
        let before = pool(|p| p.sizes.len());
        // SAFETY: both are live and `png` is a read struct.
        unsafe { png_read_info(png, info) };
        // A table array is a block of whole entries; the data blocks are under 11 bytes, and nothing else is served between the signature and the image data.
        let arrays: usize = pool(|p| p.sizes[before..].to_vec())
            .into_iter()
            .filter(|&s| s >= esz && s % esz == 0)
            .sum();
        assert!(
            arrays <= 4 * n * esz,
            "{n} chunks: the table arrays took {arrays} bytes, {} entries",
            arrays / esz
        );
        let mut got = null_mut();
        // SAFETY: both are live; the output is ours.
        let found = unsafe { png_get_unknown_chunks(png, info, &mut got) };
        assert_eq!(usize::try_from(found).unwrap(), n);
        for i in 0..n {
            // SAFETY: the table holds `n` entries.
            let at = unsafe { got.add(i) };
            // SAFETY: as above.
            let c = unsafe { at.read() };
            assert_eq!((c.name, c.location), (*b"vpAg\0", 1), "chunk {i}");
            assert_eq!((c.pad_name, c.pad_end), ([0; 3], [0; 7]), "chunk {i}");
            let want = unknown_data(i);
            assert_eq!(c.size, want.len(), "chunk {i}");
            if want.is_empty() {
                assert!(c.data.is_null(), "chunk {i}");
            } else {
                // SAFETY: the entry has `size` bytes of data.
                let data = unsafe { std::slice::from_raw_parts(c.data, c.size) };
                assert_eq!(data, want, "chunk {i}");
            }
        }
        // Every byte of the array is the library's: the entries past the count, which the hook filled with dirt, read as zero.
        // SAFETY: both are live and nothing else borrows the info.
        let table = unsafe { &(*info).unknown };
        let (at, len, cap) = (table.ptr(), table.len(), table.cap());
        assert_eq!(len, n);
        if cap > 0 {
            // SAFETY: the live array has room for `cap` entries, each of which is initialized.
            let bytes = unsafe { std::slice::from_raw_parts(at.cast::<u8>(), cap * esz) };
            assert!(
                bytes[len * esz..].iter().all(|&b| b == 0),
                "{n} chunks: the unused entries"
            );
        }
        assert_eq!(pool(|p| p.bad_frees), 0);
        // SAFETY: both are live and freed once.
        unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
        pool(|p| {
            assert!(p.live.is_empty(), "{n} chunks: a block was left");
            assert_eq!(p.bad_frees, 0);
        });
    }
}

/// The third chunk asks for room for 4 entries (the first two asked for 1 and 2), which the hook refuses; the table then asks for exactly 3.
#[test]
fn a_refused_doubled_table_falls_back_to_the_exact_total() {
    let esz = size_of::<UnknownChunk>();
    let mut src = Source {
        data: gray_with_unknown_chunks(3),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: `png` is live; no list, so this sets the default.
    unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
    POOL.with(|p| p.borrow_mut().fail_size = Some(4 * esz));
    let before = pool(|p| p.sizes.len());
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    POOL.with(|p| p.borrow_mut().fail_size = None);
    let arrays: Vec<usize> = pool(|p| p.sizes[before..].to_vec())
        .into_iter()
        .filter(|&s| s >= esz && s % esz == 0)
        .collect();
    assert_eq!(arrays, [esz, 2 * esz, 3 * esz], "the table arrays served");
    let mut got = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_unknown_chunks(png, info, &mut got) }, 3);
    for i in 0..3 {
        // SAFETY: the table holds 3 entries.
        let at = unsafe { got.add(i) };
        // SAFETY: as above.
        let c = unsafe { at.read() };
        let want = unknown_data(i);
        assert_eq!((c.name, c.location, c.size), (*b"vpAg\0", 1, want.len()));
        if !want.is_empty() {
            // SAFETY: the entry has `size` bytes of data.
            let data = unsafe { std::slice::from_raw_parts(c.data, c.size) };
            assert_eq!(data, want, "chunk {i}");
        }
    }
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn destroy_frees_slot_blocks_a_raise_left_behind() {
    let png = served(true);
    // A handler that raised between making a block and freeing it.
    // SAFETY: `png` is live and nothing droppable is live.
    assert!(!unsafe { fresh_slot(png, Slot::Scratch, 10) }.is_null());
    // SAFETY: as above.
    assert!(!unsafe { fresh_slot(png, Slot::Unknown, 10) }.is_null());
    assert_eq!(others(png).len(), 2);
    destroy(png);
    pool(|p| {
        assert!(p.live.is_empty(), "a slot block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

// ---------------------------------------------------------- write buffers

thread_local! {
    static WRITTEN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// # Safety
/// `data` is valid for `len` bytes of reads.
unsafe extern "C-unwind" fn collect(_png_ptr: *mut PngStruct, data: *mut u8, len: usize) {
    // SAFETY: the library gives `len` readable bytes.
    let bytes = unsafe { std::slice::from_raw_parts(data, len) };
    WRITTEN.with(|w| w.borrow_mut().extend_from_slice(bytes));
}

extern "C-unwind" fn no_flush(_png_ptr: *mut PngStruct) {}

/// ABI-016: the data of a chunk the core assembles (here a tEXt chunk,
/// `Title\0hello`) is one block from the hooks while it is written, freed
/// once the chunk is out, and a refusal raises "Out of memory"; a chunk
/// whose bytes are built in place (IHDR) takes no block.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_assembled_chunk_is_one_block_from_the_hooks_and_a_refusal_raises() {
    let data_len = "Title".len() + 1 + "hello".len();
    for refuse in [false, true] {
        WRITTEN.with(|w| w.borrow_mut().clear());
        let png = served(false);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        // SAFETY: both are live; the callbacks are ours.
        unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
        // SAFETY: both are live.
        unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
        let entry = Text {
            compression: -1,
            pad: [0; 4],
            key: c"Title".as_ptr().cast_mut(),
            text: c"hello".as_ptr().cast_mut(),
            text_length: 5,
            itxt_length: 0,
            lang: null_mut(),
            lang_key: null_mut(),
        };
        // SAFETY: both are live; the entry and its strings outlive the call.
        unsafe { png_set_text(png, info, &entry, 1) };
        if refuse {
            POOL.with(|p| p.borrow_mut().fail_size = Some(HEADER + data_len));
        }
        let before = pool(|p| (p.calls, p.mallocs));
        // SAFETY: both are live.
        let outcome = raise_caught(png, || unsafe { png_write_info(png, info) });
        POOL.with(|p| p.borrow_mut().fail_size = None);
        let sizes = pool(|p| p.sizes.clone());
        // A refused block is not recorded: the refusal is the one call the
        // pool did not serve while the info was written.
        let after = pool(|p| (p.calls, p.mallocs));
        if refuse {
            assert_eq!(after.0 - before.0, after.1 - before.1 + 1, "{sizes:?}");
            assert!(!sizes.contains(&(HEADER + data_len)), "{sizes:?}");
        } else {
            assert!(sizes.contains(&(HEADER + data_len)), "{sizes:?}");
        }
        assert!(
            !sizes.contains(&(HEADER + 13)),
            "IHDR took a block: {sizes:?}"
        );
        if refuse {
            assert_eq!(outcome, Err("Out of memory".to_owned()));
        } else {
            assert_eq!(outcome, Ok(()));
            assert!(pool(|p| p
                .live
                .iter()
                .all(|&(_, n)| n != HEADER + data_len)));
        }
        // SAFETY: both are live and freed once.
        unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
        pool(|p| {
            assert!(p.live.is_empty(), "a block was left: {:?}", p.live);
            assert_eq!(p.bad_frees, 0);
        });
    }
}

/// ABI-016, the compressed chunks: a compressed iTXt chunk's prefix (the
/// keyword and its NUL, the compression flag and method, the language tag
/// and the translated keyword, each with its NUL) is one block from the
/// hooks while the chunk is written, freed once it is out.
#[test]
fn a_compressed_itxt_prefix_is_one_block_freed_once_the_chunk_is_out() {
    let prefix_len = "Title".len() + 1 + 2 + "en".len() + 1 + 1;
    WRITTEN.with(|w| w.borrow_mut().clear());
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    let entry = Text {
        compression: 2,
        pad: [0; 4],
        key: c"Title".as_ptr().cast_mut(),
        text: c"hello, hello, hello".as_ptr().cast_mut(),
        text_length: 0,
        itxt_length: 19,
        lang: c"en".as_ptr().cast_mut(),
        lang_key: c"".as_ptr().cast_mut(),
    };
    // SAFETY: both are live; the entry and its strings outlive the call.
    unsafe { png_set_text(png, info, &entry, 1) };
    // SAFETY: both are live.
    unsafe { png_write_info(png, info) };
    let (sizes, live) = pool(|p| (p.sizes.clone(), p.live.clone()));
    assert!(sizes.contains(&(HEADER + prefix_len)), "{sizes:?}");
    assert!(
        live.iter().all(|&(_, n)| n != HEADER + prefix_len),
        "the prefix block is still live: {live:?}"
    );
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left: {:?}", p.live);
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn the_write_buffers_are_pool_blocks_and_a_written_image_reads_back() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    // SAFETY: both are live.
    unsafe { png_write_info(png, info) };
    let rows = [[1u8, 2], [3, 4], [5, 6]];
    // SAFETY: `png` is a live write struct; each row holds 2 bytes.
    unsafe { png_write_row(png, rows[0].as_ptr()) };
    // The row, previous row and filtered row (3 bytes each), and one IDAT
    // chunk of output (the default 8192), are pool blocks.
    let live = pool(|p| p.live.clone());
    let sizes = |n: usize| live.iter().filter(|&&(_, size)| size == n).count();
    assert_eq!(sizes(3), 3, "row, previous row and filtered row");
    assert_eq!(sizes(8192), 1, "the IDAT buffer");
    // SAFETY: `png` is live and nothing else borrows it.
    let (row, row_len) = unsafe { (*png).write.row_buf.parts() };
    assert!(live.contains(&(row, row_len)));
    for r in &rows[1..] {
        // SAFETY: as above.
        unsafe { png_write_row(png, r.as_ptr()) };
    }
    // SAFETY: both are live.
    unsafe { png_write_end(png, info) };
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    pool(|p| {
        assert!(p.live.is_empty(), "a write buffer was left");
        assert_eq!(p.bad_frees, 0);
    });
    // What was written reads back as the image.
    let data = WRITTEN.with(|w| w.borrow().clone());
    let mut src = Source { data, pos: 0 };
    let (png, mut info) = read_gray(&mut src);
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    for (y, want) in rows.iter().enumerate() {
        // SAFETY: the table holds 3 entries.
        let slot = unsafe { table.add(y) };
        // SAFETY: `slot` is a live entry.
        let at = unsafe { slot.read() };
        // SAFETY: the entry points at a row of 2 bytes.
        assert_eq!(unsafe { std::slice::from_raw_parts(at, 2) }, want);
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert!(pool(|p| p.live.is_empty()));
}

thread_local! {
    /// How many pieces of compressed text (8192 bytes and a header) were live at each write callback.
    static PIECES_SEEN: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) };
}

/// # Safety
/// `png_ptr` is the live struct writing; `data` is valid for `len` bytes of
/// reads.
unsafe extern "C-unwind" fn collect_and_count(png_ptr: *mut PngStruct, data: *mut u8, len: usize) {
    let live = pool(|p| {
        p.live
            .iter()
            .filter(|&&(_, size)| size == 8192 + HEADER)
            .count()
    });
    PIECES_SEEN.with(|s| s.borrow_mut().push(live));
    // SAFETY: the library gives the callback what it was given.
    unsafe { collect(png_ptr, data, len) };
}

#[test]
fn compressed_text_is_held_in_pool_pieces_until_the_chunk_is_written() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    PIECES_SEEN.with(|s| s.borrow_mut().clear());
    // Text that deflate cannot shrink, so the output is several pieces.
    let mut seed = 12345u32;
    let mut text: Vec<u8> = (0..30000)
        .map(|_| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            u8::try_from((seed >> 16) % 255).unwrap() + 1
        })
        .collect();
    text.push(0);
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect_and_count), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    let entry = Text {
        compression: 0,
        pad: [0; 4],
        key: c"Key".as_ptr().cast_mut(),
        text: text.as_ptr().cast::<c_char>().cast_mut(),
        text_length: text.len() - 1,
        itxt_length: 0,
        lang: null_mut(),
        lang_key: null_mut(),
    };
    // SAFETY: both are live; the entry and the text outlive the call.
    unsafe { png_set_text(png, info, &entry, 1) };
    // SAFETY: both are live.
    unsafe { png_write_info(png, info) };
    let most = PIECES_SEEN.with(|s| s.borrow().iter().copied().max().unwrap_or(0));
    assert!(
        most >= 2,
        "{most} pieces were live while the chunk was written"
    );
    // Every piece is freed once the chunk is out.
    assert_eq!(
        pool(|p| p.live.iter().filter(|&&(_, n)| n == 8192 + HEADER).count()),
        0
    );
    assert_eq!(pool(|p| p.bad_frees), 0);
    let rows = [[1u8, 2], [3, 4], [5, 6]];
    for r in &rows {
        // SAFETY: `png` is a live write struct; each row holds 2 bytes.
        unsafe { png_write_row(png, r.as_ptr()) };
    }
    // SAFETY: both are live.
    unsafe { png_write_end(png, info) };
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    pool(|p| {
        assert!(p.live.is_empty(), "a piece was left");
        assert_eq!(p.bad_frees, 0);
    });
    // The text reads back whole.
    let data = WRITTEN.with(|w| w.borrow().clone());
    let mut src = Source { data, pos: 0 };
    let (png, mut info) = read_gray(&mut src);
    let mut got = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 1);
    // SAFETY: one entry was stored.
    let at = unsafe { (*got).text };
    // SAFETY: the text is NUL-terminated.
    let back = unsafe { CStr::from_ptr(at) };
    assert_eq!(back.to_bytes(), &text[..text.len() - 1]);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
}

thread_local! {
    /// The write call `raise_on_call` raises at, and the calls so far.
    static RAISE_AT: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

/// A write callback that raises on the call `RAISE_AT` names.
///
/// # Safety
/// `png_ptr` is the live struct writing, in a `jumping` call.
unsafe extern "C-unwind" fn raise_on_call(png_ptr: *mut PngStruct, _data: *mut u8, _len: usize) {
    let (at, seen) = RAISE_AT.with(std::cell::Cell::get);
    RAISE_AT.with(|c| c.set((at, seen + 1)));
    if seen + 1 == at {
        // SAFETY: as the contract says.
        unsafe { crate::error::png_error(png_ptr, c"write callback gives up".as_ptr()) };
    }
}

/// A write callback that raises while a compressed chunk's pieces are being
/// written leaves them detached from the struct (`wbuf_mem::detach_pieces`);
/// the destroy frees them, at every call the raise can come on.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raise_while_compressed_pieces_are_written_leaves_them_for_the_destroy() {
    let mut seed = 99u32;
    let mut text: Vec<u8> = (0..3000)
        .map(|_| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            u8::try_from((seed >> 16) % 90).unwrap() + 33
        })
        .collect();
    text.push(0);
    let mut raised = 0;
    for at in 1..200 {
        let png = served(false);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        // SAFETY: both are live; the callbacks are ours.
        unsafe { png_set_write_fn(png, null_mut(), Some(raise_on_call), Some(no_flush)) };
        // SAFETY: `png` is live.
        unsafe { png_set_compression_buffer_size(png, 64) };
        // SAFETY: both are live.
        unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
        let entry = Text {
            compression: 0,
            pad: [0; 4],
            key: c"Key".as_ptr().cast_mut(),
            text: text.as_ptr().cast::<c_char>().cast_mut(),
            text_length: text.len() - 1,
            itxt_length: 0,
            lang: null_mut(),
            lang_key: null_mut(),
        };
        // SAFETY: both are live; the entry and the text outlive the call.
        unsafe { png_set_text(png, info, &entry, 1) };
        RAISE_AT.with(|c| c.set((at, 0)));
        let outcome = jumping(png, || {
            // SAFETY: both are live.
            unsafe { png_write_info(png, info) };
        });
        RAISE_AT.with(|c| c.set((0, 0)));
        // SAFETY: both are live and freed once.
        unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
        assert_pool_empty("a raise in the write callback");
        if outcome.is_ok() {
            break;
        }
        raised += 1;
    }
    assert!(raised > 10, "only {raised} write calls");
}

/// Compressed text that fits upstream's first block, 1024 bytes on the
/// stack, takes no piece from the hooks: a hook that refuses every piece
/// still gets the chunk written, as libpng writes it.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn short_compressed_text_takes_no_piece_from_the_hooks() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    let text = b"squeezed squeezed squeezed squeezed\0";
    let png = served(false);
    POOL.with(|p| p.borrow_mut().fail_size = Some(8192 + HEADER));
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    let entry = Text {
        compression: 0,
        pad: [0; 4],
        key: c"Key".as_ptr().cast_mut(),
        text: text.as_ptr().cast::<c_char>().cast_mut(),
        text_length: text.len() - 1,
        itxt_length: 0,
        lang: null_mut(),
        lang_key: null_mut(),
    };
    // SAFETY: both are live; the entry and the text outlive the call.
    unsafe { png_set_text(png, info, &entry, 1) };
    let outcome = jumping(png, || {
        // SAFETY: both are live.
        unsafe { png_write_info(png, info) };
        for r in &[[1u8, 2], [3, 4], [5, 6]] {
            // SAFETY: `png` is a live write struct; each row holds 2 bytes.
            unsafe { png_write_row(png, r.as_ptr()) };
        }
        // SAFETY: both are live.
        unsafe { png_write_end(png, info) };
    });
    POOL.with(|p| p.borrow_mut().fail_size = None);
    assert_eq!(outcome, Ok(()));
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("short compressed text");
    let data = WRITTEN.with(|w| w.borrow().clone());
    let mut src = Source { data, pos: 0 };
    let (png, mut info) = read_gray(&mut src);
    let mut got = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 1);
    // SAFETY: one entry was stored.
    let at = unsafe { (*got).text };
    // SAFETY: the text is NUL-terminated.
    let back = unsafe { CStr::from_ptr(at) };
    assert_eq!(back.to_bytes(), &text[..text.len() - 1]);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
}

/// Make `bytes` the application's buffer, as `png_process_data` does, and
/// save it.
fn push_and_save(png: *mut PngStruct, bytes: &[u8]) {
    // SAFETY: `png` is live and nothing else borrows it.
    let p = unsafe { &mut *png };
    p.push.current = bytes.as_ptr();
    p.push.current_len = bytes.len();
    p.push.buffer_size = bytes.len();
    save_buffer(png);
}

#[test]
fn a_pinned_save_buffer_stays_put_and_is_freed_after_the_unpin() {
    let png = served(true);
    push_and_save(png, &[1u8; 10]);
    // SAFETY: `png` is live and nothing else borrows it.
    let first = unsafe { &*png }.push.save;
    assert!(!first.is_null());
    // Zlib is reading the block, and a row callback pauses with `save` and
    // more bytes than the block has room for.
    pin_save(png);
    let big = vec![2u8; first.len + 50];
    push_and_save(png, &big);
    // SAFETY: as above.
    let now = unsafe { &*png }.push.save;
    assert_ne!(now.ptr, first.ptr, "the block grew into a new one");
    assert!(
        others(png).iter().any(|&(at, _)| at == first.ptr as usize),
        "the block zlib reads was freed under it"
    );
    // SAFETY: the pool still holds `first`, so its ten bytes are readable.
    let kept = unsafe { std::slice::from_raw_parts(first.ptr, 10) };
    assert_eq!(kept, [1u8; 10], "the pinned bytes moved");
    // SAFETY: `png` is live and nothing droppable is live.
    unsafe { unpin_save(png) };
    assert!(
        !others(png).iter().any(|&(at, _)| at == first.ptr as usize),
        "the old block was not freed at the unpin"
    );
    // SAFETY: as above.
    let p = unsafe { &*png };
    // SAFETY: `p.push.save` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
    let saved = unsafe { p.push.save.as_slice() }
        .get(..10 + big.len())
        .unwrap_or(&[]);
    assert_eq!(&saved[..10], [1u8; 10]);
    assert!(saved[10..].iter().all(|&b| b == 2));
    destroy(png);
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn an_unpinned_save_buffer_compacts_in_place_and_frees_what_it_replaces() {
    let png = served(true);
    push_and_save(png, &[3u8; 10]);
    // SAFETY: `png` is live and nothing else borrows it.
    let first = unsafe { &*png }.push.save;
    let big = vec![4u8; first.len + 50];
    push_and_save(png, &big);
    assert!(
        !others(png).iter().any(|&(at, _)| at == first.ptr as usize),
        "the replaced block was not freed"
    );
    destroy(png);
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

#[test]
fn destroy_frees_pieces_a_raise_left_behind() {
    let mut png = served(false);
    // A text chunk that raised after compressing, before it freed the pieces.
    // SAFETY: `png` is live and nothing droppable is live.
    let piece = unsafe { push_piece(png, 100) };
    assert!(piece.is_some());
    assert_eq!(others(png).len(), 1);
    // SAFETY: `png` is a live write struct, freed once.
    unsafe { png_destroy_write_struct(&mut png, null_mut()) };
    pool(|p| {
        assert!(p.live.is_empty(), "a piece was left");
        assert_eq!(p.bad_frees, 0);
    });
}

// ------------------------------------------------------- the info tables

/// The pool's blocks other than the struct's and the info's, by size.
fn table_blocks(png: *mut PngStruct, info: *mut PngInfo) -> Vec<usize> {
    row_blocks(png, info)
}

fn texts(n: usize, tag: &str) -> (Vec<std::ffi::CString>, Vec<Text>) {
    let strings: Vec<std::ffi::CString> = (0..n)
        .flat_map(|i| {
            [
                std::ffi::CString::new(format!("k{tag}{i}")).unwrap(),
                std::ffi::CString::new(format!("t{tag}{i}")).unwrap(),
            ]
        })
        .collect();
    let entries = (0..n)
        .map(|i| Text {
            compression: -1,
            pad: [0; 4],
            key: strings[2 * i].as_ptr().cast_mut(),
            text: strings[2 * i + 1].as_ptr().cast_mut(),
            text_length: strings[2 * i + 1].as_bytes().len(),
            itxt_length: 0,
            lang: null_mut(),
            lang_key: null_mut(),
        })
        .collect();
    (strings, entries)
}

#[test]
fn text_entries_are_pool_blocks_and_the_array_is_replaced_by_eights() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let (_keep_a, a) = texts(3, "a");
    // SAFETY: both are live; the entries and strings outlive the call.
    unsafe { png_set_text(png, info, a.as_ptr(), 3) };
    let sizes = table_blocks(png, info);
    // One array of 8 entries and a block per entry.
    assert_eq!(
        sizes
            .iter()
            .filter(|&&n| n == 8 * size_of::<Text>())
            .count(),
        1
    );
    assert_eq!(sizes.len(), 1 + 3);
    let (_keep_b, b) = texts(8, "b");
    // SAFETY: as above.
    unsafe { png_set_text(png, info, b.as_ptr(), 8) };
    let sizes = table_blocks(png, info);
    // The array grew to 16 and the retired one of 8 is gone.
    assert_eq!(
        sizes
            .iter()
            .filter(|&&n| n == 16 * size_of::<Text>())
            .count(),
        1
    );
    assert_eq!(
        sizes
            .iter()
            .filter(|&&n| n == 8 * size_of::<Text>())
            .count(),
        0
    );
    assert_eq!(sizes.len(), 1 + 11);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // The getter's array goes back into the setter, which reallocates it.
    let mut got = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 11);
    // SAFETY: both are live; `got` is the info's own array.
    unsafe { png_set_text(png, info, got, count) };
    let sizes = table_blocks(png, info);
    assert_eq!(sizes.len(), 1 + 22);
    let mut got = null_mut();
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 22);
    for i in [0usize, 11] {
        // SAFETY: the table holds 22 entries.
        let slot = unsafe { got.add(i) };
        // SAFETY: `slot` is a live entry.
        let key_at = unsafe { (*slot).key };
        // SAFETY: the key is NUL-terminated.
        let key = unsafe { CStr::from_ptr(key_at) };
        assert_eq!(key.to_bytes(), b"ka0");
    }
    assert_eq!(pool(|p| p.bad_frees), 0);
    // One entry freed: its block goes and its fields clear.
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x4000, 3) };
    assert_eq!(table_blocks(png, info).len(), 1 + 21);
    // SAFETY: the table holds 22 entries.
    let slot = unsafe { got.add(3) };
    // SAFETY: `slot` is a live entry.
    let freed = unsafe { slot.read() };
    assert!(freed.key.is_null() && freed.text.is_null());
    assert_eq!(freed.compression, -1);
    // All of it freed.
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x4000, -1) };
    assert!(table_blocks(png, info).is_empty());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn text_language_fields_are_not_read_for_text_and_ztxt() {
    // libpng never loads `lang` or `lang_key` of a tEXt or zTXt entry, so a
    // caller may leave them uninitialised: a dangling pointer stands in.
    let wild = std::ptr::dangling_mut::<c_char>();
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let entries = [-1, 0].map(|compression| Text {
        compression,
        pad: [0; 4],
        key: c"k".as_ptr().cast_mut(),
        text: c"t".as_ptr().cast_mut(),
        text_length: 1,
        itxt_length: 0,
        lang: wild,
        lang_key: wild,
    });
    // SAFETY: both are live; the key and text are NUL-terminated.
    unsafe { png_set_text(png, info, entries.as_ptr(), 2) };
    let mut got = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 2);
    for i in 0..2 {
        // SAFETY: the table holds 2 entries.
        let slot = unsafe { got.add(i) };
        // SAFETY: `slot` is a live entry.
        let t = unsafe { slot.read() };
        assert!(t.lang.is_null() && t.lang_key.is_null());
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn splt_palettes_are_pool_blocks_freed_by_entry_and_all() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let entries = [cg_libpng_core::stored::SpltEntry::default(); 3];
    let palettes = [c"one", c"two"].map(|name| Splt {
        name: name.as_ptr().cast_mut(),
        depth: 8,
        pad_depth: [0; 7],
        entries: entries.as_ptr().cast_mut(),
        nentries: 3,
        pad_end: [0; 4],
    });
    // SAFETY: both are live; the palettes and entries outlive the call.
    unsafe { png_set_sPLT(png, info, palettes.as_ptr(), 2) };
    // The array, then a name and a table for each.
    let sizes = table_blocks(png, info);
    assert_eq!(sizes.len(), 1 + 2 * 2);
    assert_eq!(
        sizes
            .iter()
            .filter(|&&n| n == 2 * size_of::<Splt>())
            .count(),
        1
    );
    assert_eq!(
        sizes
            .iter()
            .filter(|&&n| n == 3 * size_of_val(&entries[0]))
            .count(),
        2
    );
    let mut got = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_sPLT(png, info, &mut got) }, 2);
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x20, 0) };
    assert_eq!(table_blocks(png, info).len(), 1 + 2);
    // SAFETY: the table holds 2 entries.
    let freed = unsafe { got.read() };
    assert!(freed.name.is_null() && freed.entries.is_null());
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x20, -1) };
    assert!(table_blocks(png, info).is_empty());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

#[test]
fn unknown_chunks_are_pool_blocks_freed_by_entry_and_all() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let data = *b"abc";
    let chunks = [
        UnknownChunk {
            pad_end: [0; 7],
            pad_name: [0; 3],
            name: *b"prVt\0",
            data: data.as_ptr().cast_mut(),
            size: 3,
            location: 1,
        },
        UnknownChunk {
            pad_end: [0; 7],
            pad_name: [0; 3],
            name: *b"prVu\0",
            data: null_mut(),
            size: 0,
            location: 1,
        },
    ];
    // SAFETY: both are live; the chunks and data outlive the call.
    unsafe { png_set_unknown_chunks(png, info, chunks.as_ptr(), 2) };
    // The array and the data of the first; none for the empty one.
    let sizes = table_blocks(png, info);
    assert_eq!(sizes.len(), 2);
    assert!(sizes.contains(&(2 * size_of::<UnknownChunk>())) && sizes.contains(&3));
    let mut got = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_unknown_chunks(png, info, &mut got) }, 2);
    // SAFETY: the table holds 2 entries.
    let first = unsafe { got.read() };
    // SAFETY: the data is 3 bytes.
    assert_eq!(unsafe { std::slice::from_raw_parts(first.data, 3) }, b"abc");
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x200, 0) };
    assert_eq!(table_blocks(png, info).len(), 1);
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x200, -1) };
    assert!(table_blocks(png, info).is_empty());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

// ------------------------------------------------- palette, hIST and tRNS

fn count(png: *mut PngStruct, info: *mut PngInfo, size: usize) -> usize {
    table_blocks(png, info)
        .iter()
        .filter(|&&n| n == size)
        .count()
}

#[test]
fn palette_hist_and_trns_are_pool_blocks_and_the_decoders_copies_outlive_the_info_s() {
    use cg_libpng_core::info::Color;
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 3, 0, 0, 0) };
    let pal = [
        Color {
            red: 1,
            green: 2,
            blue: 3,
        },
        Color {
            red: 4,
            green: 5,
            blue: 6,
        },
    ];
    // SAFETY: both are live; the palette outlives the call.
    unsafe { png_set_PLTE(png, info, pal.as_ptr(), 2) };
    // 256 entries of 3 bytes for the info and one for the decoder.
    assert_eq!(count(png, info, 768), 2);
    // A second palette replaces both: the info's through png_free_data's
    // path and the decoder's by the install.
    // SAFETY: as above.
    unsafe { png_set_PLTE(png, info, pal.as_ptr(), 2) };
    assert_eq!(count(png, info, 768), 2);
    let mut got = null_mut();
    let mut n = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_ne!(unsafe { png_get_PLTE(png, info, &mut got, &mut n) }, 0);
    assert_eq!(n, 2);
    // SAFETY: `got` is the info's block of 256 entries.
    let first = unsafe { got.read() };
    // SAFETY: as above.
    let end = unsafe { got.add(255) };
    // SAFETY: `end` is the last entry.
    let last = unsafe { end.read() };
    assert_eq!((first.red, first.blue, last.red), (1, 3, 0));
    let hist = [7u16, 8];
    // SAFETY: both are live; the histogram outlives the call.
    unsafe { png_set_hIST(png, info, hist.as_ptr()) };
    assert_eq!(count(png, info, 512), 1);
    let alpha = [0u8, 10];
    // SAFETY: both are live; the alpha array outlives the call.
    unsafe { png_set_tRNS(png, info, alpha.as_ptr(), 2, null()) };
    assert_eq!(count(png, info, 256), 2);
    let mut a = null_mut();
    // SAFETY: both are live; the output is ours.
    let got_trns = unsafe { png_get_tRNS(png, info, &mut a, null_mut(), null_mut()) };
    assert_ne!(got_trns, 0);
    // SAFETY: the block holds 256 bytes.
    let head = unsafe { std::slice::from_raw_parts(a, 3) };
    assert_eq!(head, [0, 10, 0xff]);
    // A second alpha array replaces the first in the info.
    // SAFETY: as above.
    unsafe { png_set_tRNS(png, info, alpha.as_ptr(), 2, null()) };
    assert_eq!(count(png, info, 256), 2);
    // png_free_data frees the info's alpha, not the decoder's.
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, FREE_TRNS, 0) };
    assert_eq!(count(png, info, 256), 1);
    // A count of no use frees the decoder's.
    // SAFETY: both are live.
    unsafe { png_set_tRNS(png, info, alpha.as_ptr(), 0, null()) };
    assert_eq!(count(png, info, 256), 0);
    // png_free_data frees the info's palette and histogram, not the decoder's.
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x1000 | 0x0008, 0) };
    assert_eq!(count(png, info, 768), 1);
    assert_eq!(count(png, info, 512), 0);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    pool(|p| {
        assert!(p.live.is_empty(), "a block was left");
        assert_eq!(p.bad_frees, 0);
    });
}

// ------------------------------------------------ eXIf, iCCP, pCAL, sCAL

#[test]
fn the_single_chunk_stores_are_pool_blocks_replaced_and_freed_whole() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let exif = [b'M', b'M', 0, 42, 0, 0, 0, 8];
    // SAFETY: both are live; the data outlives the call.
    unsafe { png_set_eXIf_1(png, info, 8, exif.as_ptr()) };
    // SAFETY: both are live; the strings and profile outlive the call.
    unsafe {
        png_set_iCCP(
            png,
            info,
            c"prof".as_ptr(),
            0,
            [1u8, 2, 3, 4, 5].as_ptr(),
            5,
        )
    };
    let mut params = [c"1".as_ptr().cast_mut(), c"2.5".as_ptr().cast_mut()];
    // SAFETY: both are live; the strings outlive the call.
    unsafe {
        png_set_pCAL(
            png,
            info,
            c"purpose".as_ptr(),
            -5,
            7,
            2,
            2,
            c"mm".as_ptr(),
            params.as_mut_ptr(),
        );
    };
    // SAFETY: both are live.
    unsafe { png_set_sCAL(png, info, 1, 1.5, 2.0) };
    // eXIf 1; iCCP name and profile 2; pCAL purpose, units, table and two
    // parameters 5; sCAL width and height 2.
    assert_eq!(table_blocks(png, info).len(), 1 + 2 + 5 + 2);
    // Each getter's result goes back into its setter, which copies before it
    // frees the old chunk.
    let mut got_exif = null_mut();
    let mut n = 0u32;
    // SAFETY: both are live; the outputs are ours.
    let found = unsafe { png_get_eXIf_1(png, info, &mut n, &mut got_exif) };
    assert_ne!(found, 0);
    // SAFETY: both are live; `got_exif` is the info's block.
    unsafe { png_set_eXIf_1(png, info, n, got_exif) };
    let (mut name, mut comp, mut prof, mut plen) = (null_mut(), 0, null_mut(), 0u32);
    // SAFETY: both are live; the outputs are ours.
    let got = unsafe { png_get_iCCP(png, info, &mut name, &mut comp, &mut prof, &mut plen) };
    assert_ne!(got, 0);
    // SAFETY: both are live; the pointers are the info's blocks.
    unsafe { png_set_iCCP(png, info, name, comp, prof, 5) };
    let (mut purpose, mut x0, mut x1, mut kind, mut np) = (null_mut(), 0, 0, 0, 0);
    let (mut units, mut table) = (null_mut(), null_mut());
    // SAFETY: both are live; the outputs are ours.
    let got = unsafe {
        png_get_pCAL(
            png,
            info,
            &mut purpose,
            &mut x0,
            &mut x1,
            &mut kind,
            &mut np,
            &mut units,
            &mut table,
        )
    };
    assert_ne!(got, 0);
    // SAFETY: both are live; the pointers are the info's blocks.
    unsafe { png_set_pCAL(png, info, purpose, x0, x1, kind, np, units, table) };
    assert_eq!(table_blocks(png, info).len(), 1 + 2 + 5 + 2);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // The values survived the replacement.
    let mut after = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_ne!(unsafe { png_get_eXIf_1(png, info, &mut n, &mut after) }, 0);
    // SAFETY: the block holds 8 bytes.
    assert_eq!(unsafe { std::slice::from_raw_parts(after, 8) }, exif);
    // SAFETY: both are live; the outputs are ours.
    let got = unsafe {
        png_get_pCAL(
            png,
            info,
            &mut purpose,
            &mut x0,
            &mut x1,
            &mut kind,
            &mut np,
            &mut units,
            &mut table,
        )
    };
    assert_ne!(got, 0);
    // SAFETY: the purpose is NUL-terminated.
    assert_eq!(unsafe { CStr::from_ptr(purpose) }.to_bytes(), b"purpose");
    assert_eq!((x0, x1, kind, np), (-5, 7, 2, 2));
    // SAFETY: the table holds 2 entries and a NULL.
    let slot = unsafe { table.add(1) };
    // SAFETY: `slot` is a live entry.
    let second = unsafe { slot.read() };
    // SAFETY: the entry is NUL-terminated.
    assert_eq!(unsafe { CStr::from_ptr(second) }.to_bytes(), b"2.5");
    // Each chunk freed on its own.
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x10, 0) };
    assert_eq!(table_blocks(png, info).len(), 1 + 5 + 2);
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x80, 0) };
    assert_eq!(table_blocks(png, info).len(), 1 + 2);
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, 0x8000 | 0x100, 0) };
    assert!(table_blocks(png, info).is_empty());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

// ------------------------------------------------------------ keep list

#[test]
fn the_keep_list_is_a_pool_block_replaced_on_each_call_and_freed_at_destroy() {
    use crate::data_chunks::png_set_keep_unknown_chunks;
    let png = served(true);
    // Records of five bytes: a name and a setting byte the call ignores.
    let names = [*b"vpAgx", *b"sTERx"];
    // SAFETY: `png` is live; the list is two records of five bytes.
    unsafe { png_set_keep_unknown_chunks(png, 1, names.as_ptr().cast(), 2) };
    assert_eq!(others(png).len(), 1);
    let first = others(png)[0];
    assert_eq!(first.1, 2 * 5, "room for the old and the new records");
    // A second call makes a new block and frees the old one.
    let frees = pool(|p| p.frees);
    // SAFETY: as above.
    unsafe { png_set_keep_unknown_chunks(png, 2, names.as_ptr().cast(), 1) };
    assert_eq!(others(png).len(), 1);
    assert_eq!(others(png)[0].1, (2 + 1) * 5);
    assert_eq!(pool(|p| p.frees), frees + 1);
    // Only the default: no new list.
    // SAFETY: a NULL list with a count of 0 sets the default.
    unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
    assert_eq!(others(png).len(), 1);
    assert_eq!(pool(|p| p.bad_frees), 0);
    destroy(png);
    assert!(pool(|p| p.live.is_empty() && p.bad_frees == 0));
}

// ------------------------------------------------- replacing and growing
//
// A block the library replaces, or grows out of, must go back through the
// hooks at that moment, not wait for the destroy: after the replacement the
// pointer is gone, so a free left out leaks it. Each test makes the
// replacement and asserts that the old block is not in the pool, or that the
// pool is empty at the end.

fn assert_pool_empty(what: &str) {
    pool(|p| {
        assert!(p.live.is_empty(), "{what}: a block was left: {:?}", p.live);
        assert_eq!(p.bad_frees, 0, "{what}");
        // A free given no struct is the test's own, as the application's.
        assert!(
            p.free_structs
                .iter()
                .zip(&p.free_mem_ptrs)
                .all(|(&s, &m)| s == 0 || m == marker() as usize),
            "{what}: a free hook was given another mem_ptr: {:?}",
            p.free_mem_ptrs
        );
    });
}

fn is_live(at: usize) -> bool {
    pool(|p| p.live.iter().any(|&(a, _)| a == at))
}

/// The IHDR data of an image of `w` by `h`, `depth` bits, of `color` type.
fn ihdr(w: u8, h: u8, depth: u8, color: u8) -> [u8; 13] {
    [0, 0, 0, w, 0, 0, 0, h, depth, color, 0, 0, 0]
}

/// A PNG from its IHDR data, the chunks after it and its IDAT chunks.
fn png_of(header: [u8; 13], middle: &[Vec<u8>], idats: &[Vec<u8>]) -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &header));
    for c in middle {
        png.extend_from_slice(c);
    }
    for d in idats {
        png.extend(chunk(b"IDAT", d));
    }
    png.extend(chunk(b"IEND", &[]));
    png
}

/// `read_gray`, with `setup` run on the struct before the image is read.
fn read_with(
    src: &mut Source,
    setup: impl FnOnce(*mut PngStruct),
) -> (*mut PngStruct, *mut PngInfo) {
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(src).cast() };
    setup(png);
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    (png, info)
}

fn destroy_read(png: *mut PngStruct, mut info: *mut PngInfo, what: &str) {
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert_pool_empty(what);
}

#[test]
fn setting_hist_and_scal_twice_frees_the_first() {
    use cg_libpng_core::info::Color;
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 1, 8, 3, 0, 0, 0) };
    let pal = [Color {
        red: 1,
        green: 2,
        blue: 3,
    }; 4];
    // SAFETY: both are live; `pal` holds 4 entries.
    unsafe { png_set_PLTE(png, info, pal.as_ptr(), 4) };
    let hist = [1u16, 2, 3, 4];
    for _ in 0..2 {
        // SAFETY: both are live; `hist` holds 4 entries.
        unsafe { png_set_hIST(png, info, hist.as_ptr()) };
    }
    for _ in 0..2 {
        // SAFETY: both are live.
        unsafe { png_set_sCAL(png, info, 1, 1.5, 2.5) };
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("hIST and sCAL set twice");
}

#[test]
fn the_structs_copy_of_the_alpha_goes_back_at_destroy() {
    let data = png_of(
        ihdr(2, 1, 8, 3),
        &[
            chunk(b"PLTE", &[0, 0, 0, 255, 0, 0, 0, 255, 0]),
            chunk(b"tRNS", &[255, 128]),
        ],
        &[zlib_stored(&[0, 0, 1])],
    );
    let mut src = Source { data, pos: 0 };
    let (png, info) = read_with(&mut src, |_| ());
    destroy_read(png, info, "palette and alpha read");
}

#[test]
fn chunk_buffers_grow_and_the_slots_are_replaced_chunk_after_chunk() {
    let splt = |name: &[u8]| {
        let mut d = name.to_vec();
        d.extend_from_slice(&[0, 8, 1, 2, 3, 4, 0, 5]);
        chunk(b"sPLT", &d)
    };
    let mut big = b"big\0".to_vec();
    big.extend(std::iter::repeat_n(b'x', 3000));
    let data = png_of(
        ihdr(2, 3, 8, 0),
        &[
            chunk(b"tEXt", b"k\0v"),
            splt(b"p1"),
            splt(b"p2"),
            chunk(b"teSt", &[7; 20]),
            chunk(b"teSt", &[8; 600]),
            chunk(b"tEXt", &big),
        ],
        &[zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6])],
    );
    let mut src = Source { data, pos: 0 };
    let (png, info) = read_with(&mut src, |png| {
        // SAFETY: `png` is live.
        unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
    });
    destroy_read(png, info, "chunks of growing sizes");
}

#[test]
fn quantizing_twice_frees_the_first_tables_and_the_temporaries() {
    use cg_libpng_core::info::Color;
    // Once with the full cube, which has the distances and the lookup, and
    // once without, which has the index table.
    for full in [1, 0] {
        let data = png_of(
            ihdr(2, 1, 8, 2),
            &[],
            &[zlib_stored(&[0, 255, 0, 0, 0, 255, 0])],
        );
        let mut src = Source { data, pos: 0 };
        let (png, info) = read_with(&mut src, |png| {
            for _ in 0..2 {
                let mut pal = [Color::default(); 6];
                for (i, c) in pal.iter_mut().enumerate() {
                    c.red = u8::try_from(i * 40).unwrap();
                }
                // More colours than allowed, so the reduction needs its
                // scratch and the full cube its distances.
                // SAFETY: `png` is live; `pal` holds 6 entries.
                unsafe { png_set_quantize(png, pal.as_mut_ptr(), 6, 3, null(), full) };
            }
        });
        destroy_read(png, info, "png_set_quantize twice");
    }
}

#[test]
fn rows_the_application_gave_the_library_to_free_are_replaced_by_a_read_and_by_set_rows() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // The application's blocks are of sizes the read does not ask for, so a
    // freed one is not handed out again at the same address.
    // SAFETY: `png` is live.
    let table = unsafe { png_malloc(png, 200) }.cast::<*mut u8>();
    for y in 0..3 {
        // SAFETY: `png` is live.
        let row = unsafe { png_malloc(png, 100) }.cast::<u8>();
        // SAFETY: the table holds 3 entries.
        let slot = unsafe { table.add(y) };
        // SAFETY: `slot` is in the table.
        unsafe { slot.write(row) };
    }
    // SAFETY: both are live; the table and its rows are pool blocks.
    unsafe { png_set_rows(png, info, table) };
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 1, FREE_ROWS) };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    assert!(
        !is_live(table as usize),
        "the table the application gave was kept, not replaced"
    );
    // SAFETY: both are live.
    let read_table = unsafe { png_get_rows(png, info) };
    assert!(is_live(read_table as usize));
    let mut mine = [[0u8; 2]; 3];
    let mut ptrs: Vec<*mut u8> = mine.iter_mut().map(|r| r.as_mut_ptr()).collect();
    // SAFETY: both are live; `ptrs` outlives the struct.
    unsafe { png_set_rows(png, info, ptrs.as_mut_ptr()) };
    assert!(
        !is_live(read_table as usize),
        "the rows of the read were not freed when set_rows replaced them"
    );
    destroy_read(png, info, "rows replaced");
}

#[test]
fn rows_attached_after_a_read_are_freed_by_their_own_count() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    // SAFETY: `info` is live.
    assert_eq!(unsafe { (*info).owned_rows }, 3);
    // The application takes the rows of the read, and frees them itself.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 2, FREE_ROWS) };
    // SAFETY: both are live.
    let read_table = unsafe { png_get_rows(png, info) };
    for y in 0..3 {
        // SAFETY: the table holds 3 rows.
        let slot = unsafe { read_table.add(y) };
        // SAFETY: `slot` is in the table.
        let row = unsafe { slot.read() };
        // SAFETY: the row is a block from `png_malloc` for `png`.
        unsafe { png_free(png, row.cast()) };
    }
    // SAFETY: the table is a block from `png_malloc` for `png`.
    unsafe { png_free(png, read_table.cast()) };
    // A table of one row, for an image of one row. Its size is one the read
    // does not ask for, so it is not handed the address just freed.
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 1, 8, 0, 0, 0, 0) };
    // SAFETY: `png` is live.
    let table = unsafe { png_malloc(png, 200) }.cast::<*mut u8>();
    // SAFETY: `png` is live.
    let row = unsafe { png_malloc(png, 100) }.cast::<u8>();
    // SAFETY: the table holds one entry.
    unsafe { table.write(row) };
    // SAFETY: both are live; the table and its row are pool blocks.
    unsafe { png_set_rows(png, info, table) };
    // SAFETY: `info` is live.
    let owned_rows = unsafe { (*info).owned_rows };
    assert_eq!(
        owned_rows, 0,
        "the count of the table that was replaced was kept"
    );
    // The library frees the table and its row, one, not three.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 1, FREE_ROWS) };
    destroy_read(png, info, "rows attached after a read");
}

#[test]
fn rows_given_back_after_the_application_freed_some_are_freed_by_height() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let (png, info) = read_gray(&mut src);
    // The application takes the rows, frees the last one, makes the image
    // two rows high and hands the rows back to the library.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 2, FREE_ROWS) };
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    // SAFETY: the table holds 3 rows.
    let slot = unsafe { table.add(2) };
    // SAFETY: `slot` is in the table.
    let last = unsafe { slot.read() };
    // SAFETY: the row is a block for `png`.
    unsafe { png_free(png, last.cast()) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 2, 8, 0, 0, 0, 0) };
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 1, FREE_ROWS) };
    // Two rows and the table are freed, and the freed row is not freed again.
    destroy_read(png, info, "rows given back");
}

#[test]
fn the_read_table_set_back_keeps_its_count_when_the_height_grows() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let (png, info) = read_gray(&mut src);
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    // SAFETY: both are live; the table is the info's own.
    unsafe { png_set_rows(png, info, table) };
    // A taller image than the three rows the read allocated.
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 5, 8, 0, 0, 0, 0) };
    // Three rows and the table are freed, nothing past the table.
    destroy_read(png, info, "read table set back, taller");
}

#[test]
fn a_new_table_at_the_old_address_is_freed_by_height() {
    let mut src = Source {
        data: gray_2x3(),
        pos: 0,
    };
    let (png, info) = read_gray(&mut src);
    // The application frees the read's rows itself, makes the image one row
    // high and attaches a one-row table at the old table's address. It keeps
    // the old block for that, which is what the library sees when an
    // allocator hands a freed table's address back: the same pointer.
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    for y in 0..3 {
        // SAFETY: the table holds 3 rows.
        let slot = unsafe { table.add(y) };
        // SAFETY: `slot` is in the table.
        let row = unsafe { slot.read() };
        // SAFETY: the row is a block for `png`.
        unsafe { png_free(png, row.cast()) };
    }
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 1, 8, 0, 0, 0, 0) };
    // SAFETY: `png` is live.
    let row = unsafe { png_malloc(png, 100) }.cast::<u8>();
    // SAFETY: the table holds one entry.
    unsafe { table.write(row) };
    // SAFETY: both are live; the table and its row are pool blocks.
    unsafe { png_set_rows(png, info, table) };
    // One row and the table are freed, not three entries of a one-entry table.
    destroy_read(png, info, "new table at the old address");
}

/// A valid profile read in full: the name gets a block of its own, the
/// chunk buffer becomes the profile, and both go back at the destroy.
#[test]
fn a_read_iccp_profile_is_the_infos_and_freed_with_it() {
    let mut profile = vec![0u8; 600];
    for (k, b) in profile.iter_mut().enumerate().skip(132) {
        *b = u8::try_from(k % 251).unwrap();
    }
    profile[..4].copy_from_slice(&600u32.to_be_bytes());
    profile[12..16].copy_from_slice(b"mntr");
    profile[16..20].copy_from_slice(b"GRAY");
    profile[20..24].copy_from_slice(b"XYZ ");
    profile[36..40].copy_from_slice(b"acsp");
    let mut data = b"prof\0\0".to_vec();
    data.extend(zlib_stored(&profile));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"iCCP", &data)],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    let (png, info) = read_with(&mut src, |_| {});
    let mut name = null_mut();
    let mut comp = 0;
    let mut prof = null_mut();
    let mut len = 0u32;
    // SAFETY: both are live; the outputs are ours.
    let got = unsafe { png_get_iCCP(png, info, &mut name, &mut comp, &mut prof, &mut len) };
    assert_ne!(got, 0, "warnings: {:?}", pool(|p| p.warnings.clone()));
    assert_eq!(len, 600);
    // SAFETY: the name is NUL-terminated.
    assert_eq!(unsafe { CStr::from_ptr(name) }.to_bytes(), b"prof");
    destroy_read(png, info, "a stored iCCP profile");
}

#[test]
fn the_iccp_reader_takes_no_input_block_from_the_hooks() {
    // A stored zlib stream of 300 bytes: more than the first read of the
    // chunk holds, so the reader reads more of it, into a buffer on its
    // stack as libpng's `local_buffer`: a hook refusing 1024-byte blocks
    // changes nothing, and the profile's own check speaks (its header says
    // 0 bytes).
    let mut data = b"prof\0\0".to_vec();
    data.extend(zlib_stored(&[0u8; 300]));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"iCCP", &data)],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    let outcome = raising(|| {
        read_with(&mut src, |_| {
            POOL.with(|p| p.borrow_mut().fail_size = Some(1024));
        })
    });
    POOL.with(|p| p.borrow_mut().fail_size = None);
    let (png, info) = outcome.expect("the read reaches the end");
    assert_eq!(
        pool(|p| p.warnings.clone()),
        ["iCCP: profile 'prof': 0h: too short"]
    );
    // SAFETY: both are live.
    let rows = unsafe { png_get_rows(png, info) };
    for y in 0..3u8 {
        // SAFETY: the table holds 3 rows.
        let slot = unsafe { rows.add(usize::from(y)) };
        // SAFETY: `slot` is in the table.
        let at = unsafe { slot.read() };
        // SAFETY: each row holds 2 bytes.
        let row = unsafe { std::slice::from_raw_parts(at, 2) };
        assert_eq!(row, [2 * y + 1, 2 * y + 2]);
    }
    destroy_read(png, info, "iCCP read past a refusing hook");
}

/// The zlib allocator's note from decompression's second pass is raised
/// as soon as zlib returns (ABI-013), before the text block is handed back
/// through the free hook: the second pass allocates zlib's window again,
/// and a hook refusing that allocation sees the warning while the block is
/// still live.
#[test]
fn a_second_pass_zlib_note_comes_before_the_text_block_is_freed() {
    let text: Vec<u8> = (0..3000u32)
        .map(|i| u8::try_from(i % 7).unwrap() + 65)
        .collect();
    let mut data = b"k\0\0".to_vec();
    data.extend(zlib_stored(&text));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"zTXt", &data)],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    // The text block: the keyword, its NUL, the method, the text and a NUL.
    let block = 3 + text.len() + 1;
    let (png, info) = read_with(&mut src, |_| {
        POOL.with(|p| p.borrow_mut().fail_size_nth = Some((32768, 2)));
    });
    POOL.with(|p| p.borrow_mut().fail_size_nth = None);
    let (warnings, live) = pool(|p| (p.warnings.clone(), p.live_at_warning.clone()));
    let at = warnings
        .iter()
        .position(|w| w == "Out of memory")
        .unwrap_or_else(|| panic!("no allocator note: {warnings:?}"));
    assert!(
        live[at].contains(&block),
        "the text block was freed before the note: {warnings:?} {live:?}"
    );
    destroy_read(png, info, "a second-pass zlib note");
}

#[test]
fn extra_ztxt_data_is_raised_only_for_a_stored_text() {
    // A zTXt of 300 bytes with one byte after its zlib stream. The text
    // block is the keyword, its NUL, the method, the text and a NUL.
    let mut data = b"k\0\0".to_vec();
    data.extend(zlib_stored(&[b'a'; 300]));
    data.push(0);
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let png = png_of(
        ihdr(2, 3, 8, 0),
        &[chunk(b"zTXt", &data)],
        &[zlib_stored(&raw)],
    );
    for (refused, expected) in [
        (None, "zTXt: extra compressed data"),
        (Some(3 + 300 + 1), "zTXt: insufficient memory"),
    ] {
        let mut src = Source {
            data: png.clone(),
            pos: 0,
        };
        let (png, info) = read_with(&mut src, |_| {
            POOL.with(|p| p.borrow_mut().fail_size = refused);
        });
        POOL.with(|p| p.borrow_mut().fail_size = None);
        assert_eq!(
            pool(|p| p.warnings.clone()),
            [expected],
            "refused {refused:?}"
        );
        destroy_read(png, info, "extra zTXt data");
    }
}

thread_local! {
    static TAKEN: std::cell::Cell<*mut u8> = const { std::cell::Cell::new(null_mut()) };
}

/// A user chunk callback that takes the chunk's buffer over.
///
/// # Safety
/// `chunk` is the live unknown chunk the reader passes.
unsafe extern "C-unwind" fn take_chunk_data(
    _png_ptr: *mut PngStruct,
    chunk: *mut UnknownChunk,
) -> c_int {
    // SAFETY: the library passes its own chunk, which the callback may use.
    let data = unsafe { std::mem::replace(&mut (*chunk).data, null_mut()) };
    TAKEN.with(|t| t.set(data));
    1
}

/// As `take_chunk_data`, then the callback raises.
///
/// # Safety
/// As `take_chunk_data`; `png_ptr` is the live struct reading, and the
/// frames above hold nothing that needs a drop.
unsafe extern "C-unwind" fn take_chunk_data_and_raise(
    png_ptr: *mut PngStruct,
    chunk: *mut UnknownChunk,
) -> c_int {
    // SAFETY: as `take_chunk_data`.
    unsafe { take_chunk_data(png_ptr, chunk) };
    // SAFETY: `png_ptr` is the struct reading; `jumping` installed the error function.
    unsafe { crate::error::png_error(png_ptr, c"bad chunk".as_ptr()) }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_chunk_buffer_taken_before_the_callback_raises_is_not_freed_at_destroy() {
    use crate::data_chunks::png_set_read_user_chunk_fn;
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"teSt", b"mine")],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    TAKEN.with(|t| t.set(null_mut()));
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: `png` is live; the callback is ours.
    unsafe { png_set_read_user_chunk_fn(png, null_mut(), Some(take_chunk_data_and_raise)) };
    // SAFETY: both are live and `png` is a read struct; the raise is caught.
    let outcome = jumping(png, || unsafe { png_read_info(png, info) });
    assert_eq!(outcome.err().as_deref(), Some("bad chunk"));
    let taken = TAKEN.with(std::cell::Cell::get);
    assert!(!taken.is_null());
    let mut info = info;
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert!(
        is_live(taken as usize),
        "destroy freed the block the callback took"
    );
    // The application frees what it took, once.
    // SAFETY: the block came from the pool's malloc.
    unsafe { pool_free(null_mut(), taken.cast()) };
    assert_pool_empty("chunk buffer taken, then a raise");
}

/// As `take_chunk_data`, but the chunk is left unhandled.
///
/// # Safety
/// As `take_chunk_data`; `png_ptr` is the live struct reading.
unsafe extern "C-unwind" fn take_chunk_data_unhandled(
    png_ptr: *mut PngStruct,
    chunk: *mut UnknownChunk,
) -> c_int {
    // SAFETY: as `take_chunk_data`.
    unsafe { take_chunk_data(png_ptr, chunk) };
    0
}

#[test]
fn an_unknown_chunk_with_null_data_is_skipped() {
    use crate::data_chunks::png_set_read_user_chunk_fn;
    // Directly: an entry with NULL data and 4 bytes is not stored.
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let entry = UnknownChunk {
        pad_end: [0; 7],
        pad_name: [0; 3],
        name: *b"abCd\0",
        data: null_mut(),
        size: 4,
        location: 1,
    };
    // SAFETY: both are live; the entry outlives the call.
    unsafe { png_set_unknown_chunks(png, info, &entry, 1) };
    let mut got = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_unknown_chunks(png, info, &mut got) }, 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("NULL unknown data");
    // Through a user chunk callback that takes the data and leaves the chunk
    // unhandled, with chunks kept.
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"teSt", b"mine")],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    TAKEN.with(|t| t.set(null_mut()));
    let (png, info) = read_with(&mut src, |png| {
        // SAFETY: `png` is live; the list is empty (all chunks).
        unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
        // SAFETY: `png` is live; the callback is ours.
        unsafe { png_set_read_user_chunk_fn(png, null_mut(), Some(take_chunk_data_unhandled)) };
    });
    let taken = TAKEN.with(std::cell::Cell::get);
    // SAFETY: the block is the application's now, from the struct's hooks.
    unsafe { png_free(png, taken.cast()) };
    destroy_read(png, info, "unknown data taken, chunk unhandled");
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn strings_libpng_does_not_reach_are_not_read() {
    // A dangling pointer stands in for an uninitialised one: reading it
    // crashes the test.
    let wild = std::ptr::dangling_mut::<c_char>();
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // pCAL: libpng stops at the first parameter that is not a number.
    for first in [c"abc".as_ptr().cast_mut(), null_mut()] {
        let mut params = [first, wild];
        let outcome = jumping(png, || {
            // SAFETY: both are live; the strings read are NUL-terminated.
            unsafe {
                png_set_pCAL(
                    png,
                    info,
                    c"p".as_ptr(),
                    0,
                    1,
                    0,
                    2,
                    c"u".as_ptr(),
                    params.as_mut_ptr(),
                )
            }
        });
        assert_eq!(
            outcome.err().as_deref(),
            Some("Invalid format for pCAL parameter")
        );
    }
    // sCAL: the unit before either string, the width before the height.
    let cases: [(c_int, *const c_char, &str); 3] = [
        (0, wild, "Invalid sCAL unit"),
        (1, c"-1".as_ptr(), "Invalid sCAL width"),
        (1, null(), "Invalid sCAL width"),
    ];
    for (unit, width, message) in cases {
        // SAFETY: both are live; only the strings libpng reads are valid.
        let outcome = jumping(png, || unsafe {
            png_set_sCAL_s(png, info, unit, width, wild)
        });
        assert_eq!(outcome.err().as_deref(), Some(message));
    }
    // A NULL struct reads nothing.
    // SAFETY: nothing is read.
    unsafe { png_set_sCAL_s(null_mut(), info, 1, wild, wild) };
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("strings not read");
}

extern "C-unwind" fn noop_transform(_: *mut PngStruct, _: *mut c_void, _: *mut u8) {}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_interlaced_read_at_a_user_depth_of_5_raises() {
    use crate::callbacks::png_set_interlace_handling;
    use crate::callbacks::png_set_read_user_transform_fn;
    use crate::rows::png_read_row;
    use crate::rtrans::png_set_user_transform_info;
    let mut src = Source {
        data: adam7_gray_3x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    let mut rows = [[0u8; 64]; 3];
    let outcome = jumping(png, || {
        // SAFETY: both are live and `png` is a read struct.
        unsafe { png_read_info(png, info) };
        // SAFETY: `png` is live; the transform is ours and does nothing.
        unsafe { png_set_read_user_transform_fn(png, Some(noop_transform)) };
        // SAFETY: `png` is live.
        unsafe { png_set_user_transform_info(png, null_mut(), 5, 1) };
        // SAFETY: as above.
        unsafe { png_set_interlace_handling(png) };
        // SAFETY: both are live.
        unsafe { png_read_update_info(png, info) };
        for _ in 0..7 {
            for row in &mut rows {
                // SAFETY: `png` is live; each row holds 64 bytes, more than
                // a row of the image.
                unsafe { png_read_row(png, row.as_mut_ptr(), null_mut()) };
            }
        }
    });
    assert_eq!(
        outcome.err().as_deref(),
        Some("invalid user transform pixel depth")
    );
    destroy_read(png, info, "user depth 5");
}

/// # Safety
/// `png` is the live struct reading progressively.
unsafe extern "C-unwind" fn depth_5_info(png: *mut PngStruct, info: *mut PngInfo) {
    use crate::callbacks::png_set_read_user_transform_fn;
    use crate::rtrans::png_set_user_transform_info;
    // SAFETY: the library gives the callback its live struct and info; the
    // transform is ours and does nothing.
    unsafe { png_set_read_user_transform_fn(png, Some(noop_transform)) };
    // SAFETY: as above.
    unsafe { png_set_user_transform_info(png, null_mut(), 5, 1) };
    // SAFETY: as above.
    unsafe { png_set_interlace_handling(png) };
    // SAFETY: as above.
    unsafe { png_read_update_info(png, info) };
}

/// Hands the row the library gave back as the application's row, which
/// `combine` never copies.
///
/// # Safety
/// `png` is the live struct reading progressively.
unsafe extern "C-unwind" fn hand_back_row(
    png: *mut PngStruct,
    row: *mut u8,
    _n: u32,
    _pass: c_int,
) {
    use crate::progressive::png_progressive_combine_row;
    // SAFETY: the library gives the callback its live struct and row.
    unsafe { png_progressive_combine_row(png, row, row) };
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_handed_back_row_at_a_user_depth_of_5_raises() {
    let mut file = adam7_gray_3x3();
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live; the callbacks are ours.
    unsafe {
        png_set_progressive_read_fn(
            png,
            null_mut(),
            Some(depth_5_info),
            Some(hand_back_row),
            Some(pause_end),
        );
    }
    // Display rows spread on odd passes only; pass 3 is the first odd pass
    // with a pixel in a 3-pixel row.
    // SAFETY: both are live; `file` outlives the call.
    let outcome = jumping(png, || unsafe {
        png_process_data(png, info, file.as_mut_ptr(), file.len())
    });
    assert_eq!(
        outcome.err().as_deref(),
        Some("invalid user transform pixel depth")
    );
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert_pool_empty("a handed-back row at user depth 5");
}

#[test]
fn a_getter_value_set_back_is_read_before_the_info_is_borrowed() {
    use crate::chunks::{
        png_get_bKGD, png_get_sBIT, png_get_tIME, png_set_bKGD, png_set_sBIT, png_set_tIME,
    };
    use cg_libpng_core::info::{Color8, Color16, Time};
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let bg = Color16 {
        pad: 0,
        index: 1,
        red: 2,
        green: 3,
        blue: 4,
        gray: 5,
    };
    let sb = Color8 {
        red: 1,
        green: 2,
        blue: 3,
        gray: 4,
        alpha: 5,
    };
    let t = Time {
        pad: 0,
        year: 2026,
        month: 11,
        day: 13,
        hour: 12,
        minute: 0,
        second: 0,
    };
    // SAFETY: both are live; the values outlive the calls.
    unsafe { png_set_bKGD(png, info, &bg) };
    // SAFETY: as above.
    unsafe { png_set_sBIT(png, info, &sb) };
    // SAFETY: as above.
    unsafe { png_set_tIME(png, info, &t) };
    let (mut a, mut b, mut c) = (null_mut(), null_mut(), null_mut());
    // The getters hand out pointers into the info, which go straight back.
    // SAFETY: both are live; the outputs are ours.
    unsafe { png_get_bKGD(png, info, &mut a) };
    // SAFETY: as above.
    unsafe { png_set_bKGD(png, info, a) };
    // SAFETY: as above.
    unsafe { png_get_sBIT(png, info, &mut b) };
    // SAFETY: as above.
    unsafe { png_set_sBIT(png, info, b) };
    // SAFETY: as above.
    unsafe { png_get_tIME(png, info, &mut c) };
    // SAFETY: as above.
    unsafe { png_set_tIME(png, info, c) };
    // SAFETY: `a` points into the live info.
    assert_eq!(unsafe { a.read() }.gray, 5);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("getter value set back");
}

#[test]
fn the_pcal_table_terminator_is_not_freed() {
    use crate::calibration::png_get_pCAL;
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    set_pcal_with(&[b"1", b"2"])(png, info);
    let (mut purpose, mut units, mut params) = (null_mut(), null_mut(), null_mut());
    let (mut x0, mut x1, mut kind, mut n) = (0, 0, 0, 0);
    // SAFETY: both are live; the outputs are ours.
    unsafe {
        png_get_pCAL(
            png,
            info,
            &mut purpose,
            &mut x0,
            &mut x1,
            &mut kind,
            &mut n,
            &mut units,
            &mut params,
        )
    };
    assert_eq!(n, 2);
    // The application puts its own pointer in the terminator slot, inside
    // the table's allocation.
    let mut mine = 0 as c_char;
    // SAFETY: the table has `n + 1` entries.
    let end = unsafe { params.add(2) };
    // SAFETY: `end` is the table's last entry.
    unsafe { end.write(&raw mut mine) };
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("pCAL terminator");
}

#[test]
fn a_chunk_buffer_the_user_callback_takes_is_not_freed_under_it() {
    use crate::data_chunks::png_set_read_user_chunk_fn;
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"teSt", b"mine")],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    TAKEN.with(|t| t.set(null_mut()));
    let (png, info) = read_with(&mut src, |png| {
        // SAFETY: `png` is live; the callback is ours.
        unsafe { png_set_read_user_chunk_fn(png, null_mut(), Some(take_chunk_data)) };
    });
    let taken = TAKEN.with(std::cell::Cell::get);
    assert!(
        is_live(taken as usize),
        "the block was freed after the callback"
    );
    // SAFETY: the block holds the 4 bytes of the chunk, and is the application's now.
    assert_eq!(unsafe { std::slice::from_raw_parts(taken, 4) }, b"mine");
    // SAFETY: the block is from the struct's hooks.
    unsafe { png_free(png, taken.cast()) };
    destroy_read(png, info, "chunk buffer taken by the callback");
}

// ------------------------------------------------- free hooks that raise

/// The raising free hook's error, caught as an application catches it (a `longjmp`, `jumping`). Miri cannot run the C `setjmp`, so the tests that use it are ignored there: an unwind cannot cross the `extern "C"` exports.
fn raise_caught(png: *mut PngStruct, f: impl FnOnce()) -> Result<(), String> {
    jumping(png, f)
}

/// Run `setup`, then `scenario` with its nth free raising, for every n the
/// scenario reaches, then `scenario` again. A destroy with well-behaved hooks
/// then leaves one block, the one the raising free was given, and frees
/// nothing twice (R2, R5).
fn sweep_raising_frees(
    what: &str,
    read: bool,
    setup: impl Fn(*mut PngStruct, *mut PngInfo),
    scenario: impl Fn(*mut PngStruct, *mut PngInfo),
) {
    let mut raised = 0;
    for n in 1..=128 {
        let png = served(read);
        // SAFETY: `png` is live.
        let info = unsafe { png_create_info_struct(png) };
        setup(png, info);
        POOL.with(|p| {
            let mut p = p.borrow_mut();
            p.free_calls = 0;
            p.raise_free_nth = Some(n);
        });
        let outcome = raise_caught(png, || scenario(png, info));
        POOL.with(|p| p.borrow_mut().raise_free_nth = None);
        // Once more with the hook well-behaved: a setter frees what the raise
        // left in its spare before it builds the next chunk there.
        if outcome.is_err() {
            scenario(png, info);
        }
        let mut info = info;
        if read {
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
        } else {
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
        }
        let (left, bad) = pool(|p| (p.live.clone(), p.bad_frees));
        assert_eq!(bad, 0, "{what}, free {n} raised: a bad free");
        if outcome.is_ok() {
            assert!(left.is_empty(), "{what}: {left:?} left without a raise");
            break;
        }
        let kept = pool(|p| p.raised_block);
        assert_eq!(left.len(), 1, "{what}, free {n} raised: {left:?} left");
        assert_eq!(
            Some(left[0].0),
            kept,
            "{what}, free {n} raised: the block left is not the one it kept"
        );
        // SAFETY: the block the raising free kept, from `malloc`.
        unsafe { free(left[0].0 as *mut c_void) };
        raised += 1;
        assert!(n < 128, "{what}: more than 127 frees");
    }
    assert!(
        raised > 1,
        "{what}: the scenario freed fewer than two blocks"
    );
}

/// As `sweep_raising_frees`, without the second run (a read runs once), and
/// with zlib's inflate stream (its state and window, at the sizes this zlib
/// allocates) allowed as further blocks left.
fn sweep_raising_frees_once(
    what: &str,
    read: bool,
    setup: impl Fn(*mut PngStruct, *mut PngInfo),
    scenario: impl Fn(*mut PngStruct, *mut PngInfo),
) {
    let zlib_sizes = crate::zlib::test_support::inflate_block_sizes();
    let mut raised = 0;
    for n in 1..=128 {
        let png = served(read);
        // SAFETY: `png` is live.
        let info = unsafe { png_create_info_struct(png) };
        setup(png, info);
        POOL.with(|p| {
            let mut p = p.borrow_mut();
            p.free_calls = 0;
            p.raise_free_nth = Some(n);
        });
        let outcome = raise_caught(png, || scenario(png, info));
        POOL.with(|p| p.borrow_mut().raise_free_nth = None);
        // Once more with the hook well-behaved: a setter frees what the raise
        // left in its spare before it builds the next chunk there.
        let mut info = info;
        if read {
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
        } else {
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
        }
        let (left, bad) = pool(|p| (p.live.clone(), p.bad_frees));
        assert_eq!(bad, 0, "{what}, free {n} raised: a bad free");
        if outcome.is_ok() {
            assert!(left.is_empty(), "{what}: {left:?} left without a raise");
            break;
        }
        // The block the raising free kept, and zlib's blocks when the raise
        // came inside a stream reset, which leaks them rather than end the
        // stream twice: every other block is of a size zlib allocates.
        let kept = pool(|p| p.raised_block);
        assert!(
            kept.is_some_and(|k| left.iter().any(|&(at, _)| at == k)),
            "{what}, free {n} raised: the block it kept ({kept:?}) is not in {left:?}"
        );
        assert!(
            left.len() <= 1 + zlib_sizes.len()
                && left
                    .iter()
                    .all(|&(at, n)| Some(at) == kept || zlib_sizes.contains(&n)),
            "{what}, free {n} raised: {left:?} left (zlib allocates {zlib_sizes:?})"
        );
        for &(at, _) in &left {
            // SAFETY: blocks the pool made with `malloc` and nothing freed.
            unsafe { free(at as *mut c_void) };
        }
        raised += 1;
        assert!(n < 128, "{what}: more than 127 frees");
    }
    assert!(
        raised > 1,
        "{what}: the scenario freed fewer than two blocks"
    );
}

fn set_pcal_with(params: &'static [&'static [u8]]) -> impl Fn(*mut PngStruct, *mut PngInfo) {
    use crate::blobs::{Bytes, set_pcal};
    move |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe {
            set_pcal(
                png,
                info,
                Bytes::of(b"purpose"),
                0,
                10,
                0,
                Bytes::of(b"units"),
                params,
            )
        };
    }
}

fn set_iccp_with(profile: &'static [u8]) -> impl Fn(*mut PngStruct, *mut PngInfo) {
    use crate::blobs::{Bytes, set_iccp};
    move |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe { set_iccp(png, info, Bytes::of(b"prof"), Bytes::of(profile)) };
    }
}

fn set_scal_with(w: &'static [u8], h: &'static [u8]) -> impl Fn(*mut PngStruct, *mut PngInfo) {
    use crate::blobs::{Bytes, set_scal};
    move |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe { set_scal(png, info, 1, Bytes::of(w), Bytes::of(h)) };
    }
}

fn set_exif_with(data: &'static [u8]) -> impl Fn(*mut PngStruct, *mut PngInfo) {
    use crate::blobs::{Bytes, set_exif};
    move |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe { set_exif(png, info, Bytes::of(data)) };
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_strands_one_block_of_a_replaced_chunk() {
    sweep_raising_frees(
        "pCAL replaced",
        false,
        set_pcal_with(&[b"1", b"22", b"333"]),
        set_pcal_with(&[b"4", b"55", b"666"]),
    );
    sweep_raising_frees(
        "iCCP replaced",
        false,
        set_iccp_with(&[1; 40]),
        set_iccp_with(&[2; 60]),
    );
    sweep_raising_frees(
        "sCAL replaced",
        false,
        set_scal_with(b"1.5", b"2.5"),
        set_scal_with(b"3.25", b"4.75"),
    );
    // eXIf is one block: the second free the sweep needs is the new one's.
    sweep_raising_frees(
        "eXIf replaced, then all freed",
        false,
        set_exif_with(&[7; 20]),
        |png, info| {
            set_exif_with(&[8; 30])(png, info);
            // SAFETY: both are live.
            unsafe { png_free_data(png, info, 0xffff, -1) };
        },
    );
}

/// A raise from the free of a replaced chunk's first block leaves the rest of
/// it in the spare slot. Without a second set to clear the spare first, the
/// destroy must free it (`free_blobs`, the spare loop). eXIf is one block, so
/// it leaves no spare.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_destroy_frees_the_spare_a_raising_free_left() {
    sweep_raising_frees_once(
        "pCAL replaced, then destroyed",
        false,
        set_pcal_with(&[b"1", b"22", b"333"]),
        set_pcal_with(&[b"4", b"55", b"666"]),
    );
    sweep_raising_frees_once(
        "iCCP replaced, then destroyed",
        false,
        set_iccp_with(&[1; 40]),
        set_iccp_with(&[2; 60]),
    );
    sweep_raising_frees_once(
        "sCAL replaced, then destroyed",
        false,
        set_scal_with(b"1.5", b"2.5"),
        set_scal_with(b"3.25", b"4.75"),
    );
}

#[test]
fn a_refused_replacement_frees_what_it_made_at_once() {
    type Setter = Box<dyn Fn(*mut PngStruct, *mut PngInfo)>;
    let cases: [(&str, Setter, Setter); 3] = [
        (
            "pCAL",
            Box::new(set_pcal_with(&[b"1", b"22"])),
            Box::new(set_pcal_with(&[b"4", b"55", b"666"])),
        ),
        (
            "iCCP",
            Box::new(set_iccp_with(&[1; 40])),
            Box::new(set_iccp_with(&[2; 60])),
        ),
        (
            "sCAL",
            Box::new(set_scal_with(b"1.5", b"2.5")),
            Box::new(set_scal_with(b"3.25", b"4.75")),
        ),
    ];
    for (what, first, second) in &cases {
        let mut refused = 0;
        for n in 1..=16 {
            let png = served(false);
            // SAFETY: `png` is live.
            let info = unsafe { png_create_info_struct(png) };
            first(png, info);
            let before = pool(|p| p.live.len());
            arm_refusal(n);
            second(png, info);
            let calls = disarm_refusal();
            let after = pool(|p| p.live.len());
            let mut info = info;
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
            assert_pool_empty(what);
            if calls < n {
                break;
            }
            // The old chunk stays; what the refused call made is gone now,
            // not at the destroy.
            assert_eq!(after, before, "{what}, allocation {n} refused: blocks held");
            refused += 1;
        }
        assert!(refused > 1, "{what}: fewer than two allocations");
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_strands_one_block_of_the_info() {
    use cg_libpng_core::info::Color;
    let setup = |png: *mut PngStruct, info: *mut PngInfo| {
        let palette = [Color::default(); 4];
        let alpha = [1u8, 2, 3];
        let hist = [1u16, 2, 3, 4];
        // SAFETY: both are live and distinct; nothing droppable is live.
        unsafe {
            png_set_IHDR(png, info, 1, 1, 8, 3, 0, 0, 0);
        }
        // SAFETY: as above; the arrays outlive the calls.
        unsafe { png_set_PLTE(png, info, palette.as_ptr(), 4) };
        // SAFETY: as above.
        unsafe { png_set_tRNS(png, info, alpha.as_ptr(), 3, null()) };
        // SAFETY: as above.
        unsafe { png_set_hIST(png, info, hist.as_ptr()) };
        set_exif_with(&[9; 10])(png, info);
        set_iccp_with(&[3; 20])(png, info);
        set_pcal_with(&[b"1", b"2"])(png, info);
        set_scal_with(b"1", b"2")(png, info);
    };
    sweep_raising_frees("everything freed", false, setup, |png, info| {
        // SAFETY: both are live.
        unsafe { png_free_data(png, info, 0xffff, -1) };
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_strands_one_block_of_the_tables() {
    let setup = |png: *mut PngStruct, info: *mut PngInfo| {
        let (keep, entries) = texts(2, "t");
        // SAFETY: both are live; the strings outlive the call.
        unsafe { png_set_text(png, info, entries.as_ptr(), 2) };
        drop(keep);
        let mut palette = [SpltEntry::default(); 3];
        palette[1].red = 7;
        let names = [*b"one\0", *b"two\0"];
        // One pointer for both entries: a second as_mut_ptr would retag.
        let shared = palette.as_mut_ptr();
        let splt = [0, 1].map(|i| Splt {
            name: names[i].as_ptr().cast::<c_char>().cast_mut(),
            depth: 8,
            pad_depth: [0; 7],
            entries: shared,
            nentries: 3,
            pad_end: [0; 4],
        });
        // SAFETY: both are live; the palettes outlive the call.
        unsafe { png_set_sPLT(png, info, splt.as_ptr(), 2) };
        let data = [1u8, 2, 3];
        let unknown = [*b"abCd\0", *b"efGh\0"].map(|name| UnknownChunk {
            pad_end: [0; 7],
            pad_name: [0; 3],
            name,
            data: data.as_ptr().cast_mut(),
            size: 3,
            location: 1,
        });
        // SAFETY: both are live; the data outlives the call.
        unsafe { png_set_unknown_chunks(png, info, unknown.as_ptr(), 2) };
    };
    sweep_raising_frees(
        "text, sPLT and unknown chunks freed",
        false,
        setup,
        |png, info| {
            // SAFETY: both are live.
            unsafe { png_free_data(png, info, 0xffff, -1) };
        },
    );
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_in_a_stream_reset_frees_nothing_twice() {
    // A zTXt of 3000 bytes makes zlib allocate its window; the IDAT stream
    // after it resets the stream with a window size of its own, which frees
    // that window. Every free of the read raises in turn.
    let mut ztxt = b"k\0\0".to_vec();
    let text: Vec<u8> = (0..3000u32)
        .map(|i| b'a' + u8::try_from(i % 26).unwrap())
        .collect();
    ztxt.extend(zlib_stored(&text));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let png = png_of(
        ihdr(2, 3, 8, 0),
        &[chunk(b"zTXt", &ztxt)],
        &[zlib_stored(&raw)],
    );
    let read = move |png_ptr: *mut PngStruct, info: *mut PngInfo| {
        let src = Box::leak(Box::new(Source {
            data: png.clone(),
            pos: 0,
        }));
        // SAFETY: `png_ptr` is live and nothing else borrows it.
        unsafe { (*png_ptr).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
        // SAFETY: as above; the source is leaked, so it outlives the struct.
        unsafe { (*png_ptr).io_ptr = std::ptr::from_mut(src).cast() };
        // SAFETY: both are live and `png_ptr` is a read struct.
        unsafe { png_read_png(png_ptr, info, 0, null_mut()) };
    };
    sweep_raising_frees_once("read with a zTXt", true, |_, _| {}, read);
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_strands_one_row() {
    let read = |png: *mut PngStruct, info: *mut PngInfo| {
        let src = Box::leak(Box::new(Source {
            data: gray_2x3(),
            pos: 0,
        }));
        // SAFETY: `png` is live and nothing else borrows it.
        unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
        // SAFETY: as above; the source is leaked, so it outlives the struct.
        unsafe { (*png).io_ptr = std::ptr::from_mut(src).cast() };
        // SAFETY: both are live and `png` is a read struct.
        unsafe { png_read_png(png, info, 0, null_mut()) };
    };
    sweep_raising_frees("rows freed", true, read, |png, info| {
        // SAFETY: both are live.
        unsafe { png_free_data(png, info, FREE_ROWS, -1) };
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_getter_table_passed_back_after_a_raise_is_read_before_it_is_freed() {
    // Three unknown chunks; the getter's table is then passed back to the
    // setter twice. The first time, the 4-byte data blocks are refused, so
    // the setter raises with the getter's table retired. The second call
    // reads its entries from that same table.
    let names = [*b"abCd\0", *b"efGh\0", *b"ijKl\0"];
    let data = [[1u8, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]];
    let first: Vec<UnknownChunk> = (0..3)
        .map(|i| UnknownChunk {
            pad_end: [0; 7],
            pad_name: [0; 3],
            name: names[i],
            data: data[i].as_ptr().cast_mut(),
            size: 4,
            location: 1,
        })
        .collect();
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the entries outlive the call.
    unsafe { png_set_unknown_chunks(png, info, first.as_ptr(), 3) };
    let mut got = null_mut();
    // SAFETY: both are live; the output is ours.
    assert_eq!(unsafe { png_get_unknown_chunks(png, info, &mut got) }, 3);
    POOL.with(|p| p.borrow_mut().fail_size = Some(4));
    // SAFETY: both are live; `got` is the info's own table.
    let outcome = jumping(png, || unsafe { png_set_unknown_chunks(png, info, got, 3) });
    POOL.with(|p| p.borrow_mut().fail_size = None);
    assert!(outcome.is_err(), "the refused data block raised");
    // SAFETY: as above.
    unsafe { png_set_unknown_chunks(png, info, got, 3) };
    let mut now = null_mut();
    // SAFETY: both are live; the output is ours.
    let count = unsafe { png_get_unknown_chunks(png, info, &mut now) };
    for i in 0..usize::try_from(count).unwrap() {
        // SAFETY: the table holds `count` entries.
        let at = unsafe { now.add(i) };
        // SAFETY: `at` is a live entry.
        let c = unsafe { at.read() };
        if c.data.is_null() {
            continue;
        }
        // SAFETY: each stored entry has `size` bytes of data.
        let bytes = unsafe { std::slice::from_raw_parts(c.data, c.size) };
        assert_eq!(
            c.name,
            names[i % 3],
            "entry {i} was read from a freed table"
        );
        assert_eq!(bytes, data[i % 3], "entry {i} was read from a freed table");
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("getter table passed back");
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn three_raises_in_a_row_leave_no_table_behind() {
    // Each call's 4-byte data blocks are refused, so it raises between grow
    // and finish. By the third, an array two raises old is in `stale` and
    // the next must free it.
    let data = [1u8, 2, 3, 4];
    let entry = UnknownChunk {
        pad_end: [0; 7],
        pad_name: [0; 3],
        name: *b"abCd\0",
        data: data.as_ptr().cast_mut(),
        size: 4,
        location: 1,
    };
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the entry outlives the call.
    unsafe { png_set_unknown_chunks(png, info, &entry, 1) };
    POOL.with(|p| p.borrow_mut().fail_size = Some(4));
    for _ in 0..3 {
        // SAFETY: as above.
        let outcome = jumping(png, || unsafe {
            png_set_unknown_chunks(png, info, &entry, 1)
        });
        assert!(outcome.is_err());
    }
    POOL.with(|p| p.borrow_mut().fail_size = None);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("three raises in a row");
}

/// A 3 by 3 gray Adam7 image of the pixels `10 * y + x + 1`, its passes in
/// order: 0, 3, 4, 5 and 6 have pixels, 1 and 2 have none.
fn adam7_gray_3x3() -> Vec<u8> {
    let mut png = b"\x89PNG\r\n\x1a\n".to_vec();
    png.extend(chunk(b"IHDR", &[0, 0, 0, 3, 0, 0, 0, 3, 8, 0, 0, 0, 1]));
    let raw = [0, 1, 0, 3, 0, 21, 23, 0, 2, 0, 22, 0, 11, 12, 13];
    png.extend(chunk(b"IDAT", &zlib_stored(&raw)));
    png.extend(chunk(b"IEND", &[]));
    png
}

/// Read the image with `png_read_image`, with interlace handling asked for
/// before the rows start, or not at all.
fn read_adam7(asked: bool) -> ([[u8; 3]; 3], Vec<String>) {
    let mut src = Source {
        data: adam7_gray_3x3(),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    if asked {
        // SAFETY: `png` is live.
        assert_eq!(unsafe { png_set_interlace_handling(png) }, 7);
    }
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_update_info(png, info) };
    let mut rows = [[0u8; 3]; 3];
    let mut ptrs: Vec<*mut u8> = rows.iter_mut().map(|r| r.as_mut_ptr()).collect();
    // SAFETY: `png` is live; the table holds a row of 3 bytes per entry.
    unsafe { png_read_image(png, ptrs.as_mut_ptr()) };
    let warnings = pool(|p| p.warnings.clone());
    destroy_read(png, info, "png_read_image of an interlaced image");
    (rows, warnings)
}

#[test]
fn png_read_image_reads_an_interlaced_image_whether_or_not_handling_was_asked_for() {
    let expected = [[1, 2, 3], [11, 12, 13], [21, 22, 23]];
    let (rows, warnings) = read_adam7(true);
    assert_eq!(rows, expected);
    assert!(warnings.is_empty(), "{warnings:?}");
    // Upstream warns and reads the same image.
    let (rows, warnings) = read_adam7(false);
    assert_eq!(rows, expected);
    assert_eq!(
        warnings,
        ["Interlace handling should be turned on when using png_read_image"]
    );
}

#[test]
fn a_text_table_that_grew_and_its_retired_array_go_back_together() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let (_keep, entries) = texts(20, "grow");
    for entry in &entries {
        // SAFETY: both are live; the entry outlives the call.
        unsafe { png_set_text(png, info, entry, 1) };
        // The array a grow retired goes back before the setter returns, not
        // at the next grow or the destroy.
        // SAFETY: `info` is live and nothing else borrows it.
        let retired = unsafe { (*info).text.retired() };
        assert!(retired.is_null(), "the retired array outlived the setter");
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("a text table grown past its first size");
}

#[test]
fn gamma_tables_of_both_sizes_are_replaced_when_rebuilt_and_go_back_at_destroy() {
    for depth in [8u8, 16] {
        let raw: Vec<u8> = if depth == 8 {
            vec![0, 10, 20]
        } else {
            vec![0, 0, 10, 0, 20]
        };
        let data = png_of(ihdr(2, 1, depth, 0), &[], &[zlib_stored(&raw)]);
        let mut src = Source { data, pos: 0 };
        let (png, info) = read_with(&mut src, |png| {
            // SAFETY: `png` is live.
            unsafe { png_set_gamma(png, 2.2, 1.0) };
        });
        let before = others(png).len();
        assert!(before > 0, "depth {depth}: no gamma table was made");
        crate::transforms::init_read_transformations(png);
        assert_eq!(
            others(png).len(),
            before,
            "depth {depth}: the rebuild left the old tables in the pool"
        );
        destroy_read(png, info, "gamma tables");
    }
}

#[test]
fn changing_the_compression_buffer_size_frees_the_old_buffer() {
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    // SAFETY: both are live.
    unsafe { png_write_info(png, info) };
    let rows = [[1u8, 2], [3, 4], [5, 6]];
    for r in &rows {
        // SAFETY: `png` is a live write struct; each row holds 2 bytes.
        unsafe { png_write_row(png, r.as_ptr()) };
    }
    // The image is written, so the stream is free to be reconfigured, and
    // the buffer made for the old size is still there until it is.
    // SAFETY: `png` is live and nothing else borrows it.
    let (old, _) = unsafe { (*png).write.zbuffer.parts() };
    assert!(is_live(old), "no IDAT buffer to replace");
    // SAFETY: `png` is a live write struct.
    unsafe { png_set_compression_buffer_size(png, 100) };
    assert!(!is_live(old), "the old IDAT buffer was not freed");
    // SAFETY: both are live.
    unsafe { png_write_end(png, info) };
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("compression buffer resized");
}

#[test]
fn a_longer_idat_chunk_grows_the_zlib_input_block() {
    let z = zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6]);
    let (first, rest) = z.split_at(8);
    let data = png_of(ihdr(2, 3, 8, 0), &[], &[first.to_vec(), rest.to_vec()]);
    let mut src = Source { data, pos: 0 };
    let (png, info) = read_with(&mut src, |_| ());
    destroy_read(png, info, "an input block that grew");
}

// ------------------------------------------------- refused allocations
//
// An allocation the hook refuses is cleaned up after by the code that made
// the blocks before it, or raised as an error that leaves the struct for
// `png_destroy_*` to clean up. Either way nothing may stay in the pool. Each
// scenario runs with the 1st, the 2nd, the 3rd allocation and so on refused,
// until it makes fewer allocations than that, and after each run the struct
// is destroyed and the pool must be empty.

/// Refuse the `n`th allocation from now on.
fn arm_refusal(n: usize) {
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.calls = 0;
        p.fail_nth = Some(n);
    });
}

/// Refuse nothing more; how many allocations were asked for.
fn disarm_refusal() -> usize {
    POOL.with(|p| {
        let mut p = p.borrow_mut();
        p.fail_nth = None;
        p.calls
    })
}

/// What a scenario of `sweep_refusals` returns: whether it saw a refusal come back as a value (an internal function's `Err` or false) rather than as a raise or a warning.
trait Refused {
    fn refused(&self) -> bool;
}

impl Refused for () {
    fn refused(&self) -> bool {
        false
    }
}

impl Refused for bool {
    /// The scenario returns whether everything it asked for was made.
    fn refused(&self) -> bool {
        !*self
    }
}

impl<T, E> Refused for Result<T, E> {
    fn refused(&self) -> bool {
        self.is_err()
    }
}

fn sweep_refusals<R: Refused>(what: &str, scenario: impl Fn(*mut PngStruct, *mut PngInfo) -> R) {
    sweep_refusals_of(what, true, scenario);
}

/// `sweep_refusals` for a read struct (`read`) or a write struct. A refusal must also be seen: raised, reported to the warning function, or returned by the scenario (`Refused`).
fn sweep_refusals_of<R: Refused>(
    what: &str,
    read: bool,
    scenario: impl Fn(*mut PngStruct, *mut PngInfo) -> R,
) {
    let mut refused = 0;
    for n in 1..=64 {
        let png = served(read);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        POOL.with(|p| p.borrow_mut().warnings.clear());
        arm_refusal(n);
        let returned = std::cell::Cell::new(false);
        let outcome = raise_caught(png, || returned.set(scenario(png, info).refused()));
        let calls = disarm_refusal();
        let warned = pool(|p| !p.warnings.is_empty()) || returned.get();
        let what_n = format!("{what}, allocation {n} refused, outcome {outcome:?}");
        if read {
            destroy_read(png, info, &what_n);
        } else {
            // SAFETY: both are live and freed once.
            unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
            assert_pool_empty(&what_n);
        }
        if calls < n {
            break;
        }
        assert!(
            outcome.is_err() || warned,
            "{what_n}: the refusal was neither raised nor reported"
        );
        refused += 1;
        assert!(n < 64, "{what}: more than 63 allocations");
    }
    assert!(refused > 0, "{what}: the scenario allocated nothing");
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_blob_setters() {
    use crate::blobs::{Bytes, set_exif, set_iccp, set_pcal, set_scal};
    sweep_refusals("eXIf", |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe { set_exif(png, info, Bytes::of(&[1u8; 50])) };
    });
    sweep_refusals("iCCP", |png, info| {
        // SAFETY: as above.
        let _ = unsafe { set_iccp(png, info, Bytes::of(b"prof"), Bytes::of(&[0u8; 200])) };
    });
    sweep_refusals("sCAL", |png, info| {
        // SAFETY: as above.
        let _ = unsafe { set_scal(png, info, 1, Bytes::of(b"1.5"), Bytes::of(b"2.5")) };
    });
    let params: [&[u8]; 3] = [b"a", b"bb", b"ccc"];
    sweep_refusals("pCAL", |png, info| {
        // SAFETY: as above.
        let _ = unsafe {
            set_pcal(
                png,
                info,
                Bytes::of(b"purpose"),
                0,
                10,
                0,
                Bytes::of(b"units"),
                &params,
            )
        };
    });
    // The second call replaces the first, and is the one that is refused
    // part way.
    sweep_refusals("pCAL replaced", |png, info| {
        for _ in 0..2 {
            // SAFETY: as above.
            let _ = unsafe {
                set_pcal(
                    png,
                    info,
                    Bytes::of(b"purpose"),
                    0,
                    10,
                    0,
                    Bytes::of(b"units"),
                    &params,
                )
            };
        }
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_table_and_array_setters() {
    use crate::arrays::{set_hist, set_plte};
    use crate::tables::{splt_push, splt_reserve};
    use cg_libpng_core::info::Color;
    use cg_libpng_core::stored::SpltEntry;
    let pal = [Color::default(); 4];
    sweep_refusals("PLTE", |png, info| {
        // SAFETY: both are live; nothing droppable is live.
        unsafe { set_plte(png, info, &pal) };
    });
    sweep_refusals("hIST", |png, info| {
        // SAFETY: as above.
        unsafe { set_hist(png, info, &[1, 2, 3]) };
    });
    let entries = [SpltEntry::default(); 2];
    sweep_refusals("sPLT", |png, info| {
        // SAFETY: as above.
        unsafe { splt_reserve(png, info, 1) }.is_ok()
            // SAFETY: as above.
            && unsafe { splt_push(png, info, b"name\0", 8, &entries) }
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_quantize_tables() {
    use cg_libpng_core::info::Color;
    for (what, full) in [("quantize index table", 0), ("quantize cube", 1)] {
        sweep_refusals(what, |png, _| {
            let mut pal = [Color::default(); 6];
            for (i, c) in pal.iter_mut().enumerate() {
                c.red = u8::try_from(i * 40).unwrap();
            }
            // More colours than allowed, so the reduction needs its scratch
            // and the full cube its distances.
            // SAFETY: `png` is live; `pal` holds 6 entries; nothing
            // droppable is live.
            unsafe { set_quantize(png, pal.as_mut_ptr(), 6, 3, null(), full) };
        });
    }
}

/// The index table of a palette quantize holds the identity before the scratch is allocated, as upstream fills it right after its allocation (pngrtran.c): an application that recovers from the scratch's "Out of memory" reads each index as itself.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn the_index_table_is_the_identity_when_the_scratch_is_refused() {
    use cg_libpng_core::info::Color;
    let png = served(true);
    let mut pal = [Color::default(); 6];
    for (i, c) in pal.iter_mut().enumerate() {
        c.red = u8::try_from(i * 40).unwrap();
    }
    POOL.with(|p| p.borrow_mut().fail_size = Some(cg_libpng_core::quantize::SCRATCH_LEN));
    let pal_ptr = pal.as_mut_ptr();
    // SAFETY: `png` is live; `pal` holds 6 entries; nothing droppable is live.
    let outcome = jumping(png, || unsafe {
        set_quantize(png, pal_ptr, 6, 3, null(), 0)
    });
    POOL.with(|p| p.borrow_mut().fail_size = None);
    assert_eq!(outcome, Err("Out of memory".into()));
    // SAFETY: `png` is live; one field.
    let block = unsafe { (*png).read.quantize_index };
    // SAFETY: the table is a live block nothing else borrows.
    let table = unsafe { block.as_slice() };
    assert_eq!(table.len(), 256);
    assert!(
        table.iter().enumerate().all(|(i, &v)| usize::from(v) == i),
        "{table:?}"
    );
    destroy(png);
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_row_tables_and_buffers() {
    use crate::info_mem::alloc_rows;
    sweep_refusals("read rows", |png, info| {
        // SAFETY: both are live and distinct; nothing droppable is live.
        let _ = unsafe { alloc_rows(png, info, 3, 8) };
    });
    sweep_refusals("row buffers", |png, _| {
        // SAFETY: `png` is live; nothing droppable is live.
        unsafe { alloc_read_bufs(png, 40) };
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_trns_blocks() {
    use crate::arrays::set_trns;
    sweep_refusals("tRNS", |png, info| {
        // SAFETY: both are live; nothing droppable is live.
        let _ = unsafe { set_trns(png, info, Some(Some(&[0, 10])), 2, None) };
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_refused_allocation_for_the_save_buffer_leaves_nothing() {
    sweep_refusals("save buffer", |png, _| {
        push_and_save(png, &[1u8; 10]);
        push_and_save(png, &vec![2u8; 5000]);
    });
}

/// The class of CVE-2011-3048 (an entry left pointing at memory a failed
/// growth of the text array freed): every allocation refused in turn, the
/// refusal reported, and nothing left in the pool or freed twice.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_text_table() {
    use crate::data_chunks::set_text_2;
    // Enough entries to grow the table more than once, so a refusal can fall
    // on the allocation of a larger array while a smaller one is retired.
    let (_keep, entries) = texts(20, "refused");
    sweep_refusals("text", |png, info| {
        for entry in &entries {
            // SAFETY: both are live; the entry outlives the call.
            let _ = unsafe { set_text_2(png, info, entry, 1) };
        }
    });
}

/// Set three unknown chunks once, or twice (the second call grows a table that holds three, so a refusal can fall on the larger array while the smaller one is retired), as `png_set_unknown_chunks` is called.
fn set_unknown_chunks_for_sweep(png: *mut PngStruct, info: *mut PngInfo, twice: bool) {
    let data = [7u8; 5];
    // Built from zeroes, setting the fields the setter reads, so that the test does not name every field of the struct.
    let one = |name: &[u8; 5], size: usize| {
        // SAFETY: the struct is a byte array, a raw pointer and integers (and any padding arrays), for which all zeroes is a valid value.
        let mut chunk: UnknownChunk = unsafe { std::mem::zeroed() };
        chunk.name = *name;
        chunk.data = if size == 0 {
            null_mut()
        } else {
            data.as_ptr().cast_mut()
        };
        chunk.size = size;
        chunk.location = 1;
        chunk
    };
    let chunks = [one(b"prVt\0", 3), one(b"prVu\0", 0), one(b"prVv\0", 5)];
    for _ in 0..if twice { 2 } else { 1 } {
        // SAFETY: both are live; the chunks and data outlive the call.
        unsafe { png_set_unknown_chunks(png, info, chunks.as_ptr(), 3) };
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_unknown_chunk_table() {
    // Unrefused, the scenario stores every chunk and warns of nothing, so a
    // warning in the sweeps below is a refusal.
    for (twice, want) in [(false, 3), (true, 6)] {
        let png = served(true);
        // SAFETY: `png` is live.
        let info = unsafe { png_create_info_struct(png) };
        set_unknown_chunks_for_sweep(png, info, twice);
        assert!(pool(|p| p.warnings.is_empty()), "an unrefused set warned");
        // SAFETY: both are live; the table is the setter's.
        assert_eq!(unsafe { &*info }.unknown.len(), want);
        destroy_read(png, info, "unknown chunks unrefused");
    }
    // A read struct warns of the refusal; a write struct raises it.
    sweep_refusals("unknown chunks", |png, info| {
        set_unknown_chunks_for_sweep(png, info, false);
    });
    sweep_refusals("unknown chunks, set twice", |png, info| {
        set_unknown_chunks_for_sweep(png, info, true);
    });
    sweep_refusals_of("unknown chunks, write struct", false, |png, info| {
        set_unknown_chunks_for_sweep(png, info, false);
    });
    sweep_refusals_of(
        "unknown chunks, set twice, write struct",
        false,
        |png, info| {
            set_unknown_chunks_for_sweep(png, info, true);
        },
    );
}

#[test]
fn a_slot_asked_for_again_frees_what_it_held() {
    let png = served(true);
    // SAFETY: `png` is live and nothing droppable is live.
    let first = unsafe { fresh_slot(png, Slot::Scratch, 100) };
    assert!(!first.is_null());
    assert!(is_live(first as usize));
    // SAFETY: as above.
    let second = unsafe { fresh_slot(png, Slot::Scratch, 3000) };
    assert!(!second.is_null());
    assert!(
        !is_live(first as usize),
        "the block the slot held was not freed when it was asked for again"
    );
    destroy(png);
    assert_pool_empty("a slot asked for twice");
}

#[test]
fn destroying_while_the_save_buffer_is_pinned_frees_the_retired_block_too() {
    let png = served(true);
    push_and_save(png, &[1u8; 10]);
    // SAFETY: `png` is live and nothing else borrows it.
    let first = unsafe { &*png }.push.save;
    pin_save(png);
    // A callback saves more than the block holds, and the reading never
    // finishes (an error left it); the retired block is still the struct's.
    push_and_save(png, &vec![2u8; first.len + 50]);
    assert!(is_live(first.ptr as usize), "the pinned block was freed");
    destroy(png);
    assert_pool_empty("destroyed while pinned");
}

#[test]
fn a_text_table_that_grew_before_an_error_goes_back_with_its_retired_array() {
    use crate::data_chunks::set_text_2;
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let (_first_keep, first) = texts(1, "a");
    // SAFETY: both are live; the entries outlive the call.
    assert_eq!(unsafe { set_text_2(png, info, first.as_ptr(), 1) }, 0);
    // The second call needs more room than the table has, which grows it and
    // retires the first array, then raises on an entry with a compression
    // mode out of range, before the retired array is freed.
    let (_second_keep, mut second) = texts(9, "b");
    second[8].compression = 99;
    let outcome = raising(|| {
        // SAFETY: as above.
        unsafe { set_text_2(png, info, second.as_ptr(), 9) }
    });
    assert!(outcome.is_err(), "no error was raised: {outcome:?}");
    let (len, cap, retired) = {
        // SAFETY: `info` is live and nothing else borrows it.
        let t = &unsafe { &*info }.text;
        (t.len(), t.cap(), t.retired())
    };
    assert!(
        !retired.is_null(),
        "the table was not left with a retired array (len {len}, cap {cap}, outcome {outcome:?})"
    );
    // A call that grows the table again finds that retired array, which the
    // first entries were copied out of long ago, and frees it before it
    // retires the current one.
    let (_third_keep, third) = texts(20, "c");
    // SAFETY: as above.
    assert_eq!(unsafe { set_text_2(png, info, third.as_ptr(), 20) }, 0);
    // That call's finish frees both old arrays, the one it retired and the
    // one the raise left (moved to `stale`), before it returns.
    let left = pool(|p| p.live.clone());
    assert!(
        !left.iter().any(|&(at, _)| at == retired as usize),
        "the array the raise left outlived the next setter"
    );
    // SAFETY: `info` is live and nothing else borrows it.
    assert!(unsafe { &*info }.text.retired().is_null());
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("a text table that grew before an error");
}

/// The retired array of a table the application has taken over
/// (`png_data_freer`) is still the library's, and the destroy frees it.
#[test]
fn a_taken_tables_retired_array_is_freed_by_the_destroy() {
    use crate::data_chunks::set_text_2;
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    let (_first_keep, first) = texts(1, "a");
    // SAFETY: both are live; the entries outlive the call.
    assert_eq!(unsafe { set_text_2(png, info, first.as_ptr(), 1) }, 0);
    let (_second_keep, mut second) = texts(9, "b");
    second[8].compression = 99;
    let outcome = raising(|| {
        // SAFETY: as above.
        unsafe { set_text_2(png, info, second.as_ptr(), 9) }
    });
    assert!(outcome.is_err());
    // SAFETY: `info` is live and nothing else borrows it.
    let retired = unsafe { &*info }.text.retired() as usize;
    assert_ne!(retired, 0, "no retired array");
    // `PNG_USER_WILL_FREE_DATA`: the table is the application's now.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 2, cg_libpng_core::info::FREE_TEXT) };
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    let left = pool(|p| p.live.clone());
    assert!(
        !left.iter().any(|&(at, _)| at == retired),
        "the retired array was not freed: {left:?}"
    );
    // What is left is the application's now: the live table and its keys.
    for &(at, _) in &left {
        // SAFETY: blocks the pool made with `malloc` and nothing freed.
        unsafe { free(at as *mut c_void) };
    }
}

/// Write one field of a struct at `$at`, leaving the others as they are.
macro_rules! write_field {
    ($at:expr, $f:ident, $v:expr) => {{
        // SAFETY: `$at` points at a struct the test owns; the address of one
        // field is formed.
        let field = unsafe { &raw mut (*$at).$f };
        // SAFETY: as above; that field alone is written.
        unsafe { field.write($v) };
    }};
}

/// libpng reads only the key, compression and text of a tEXt entry, so an
/// application may leave the rest uninitialised; so may it the depth and
/// count of an sPLT palette without a name, and the data of an empty
/// unknown chunk. Under Miri a read of the whole struct is an error.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn the_setters_read_only_the_fields_libpng_reads() {
    use std::mem::MaybeUninit;
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    let mut entry = MaybeUninit::<Text>::uninit();
    let at = entry.as_mut_ptr();
    write_field!(at, key, c"Title".as_ptr().cast_mut());
    write_field!(at, compression, -1);
    write_field!(at, text, c"plain".as_ptr().cast_mut());
    // SAFETY: both are live; the entry's key, compression and text are set.
    unsafe { png_set_text(png, info, at, 1) };
    let mut splt = MaybeUninit::<Splt>::uninit();
    let sp = splt.as_mut_ptr();
    write_field!(sp, name, null_mut());
    write_field!(sp, entries, null_mut());
    let skipped = jumping(png, || {
        // SAFETY: both are live; a palette without a name is skipped.
        unsafe { png_set_sPLT(png, info, sp, 1) }
    });
    // A read struct does not turn application errors into warnings.
    assert_eq!(skipped, Err("png_set_sPLT: invalid sPLT".into()));
    let mut unknown = MaybeUninit::<UnknownChunk>::uninit();
    let up = unknown.as_mut_ptr();
    write_field!(up, name, *b"unKn\0");
    write_field!(up, size, 0);
    write_field!(up, location, 1);
    // SAFETY: both are live; the chunk is empty, so its data is not read.
    unsafe { png_set_unknown_chunks(png, info, up, 1) };
    let mut got = null_mut();
    let mut count = 0;
    // SAFETY: both are live; the outputs are ours.
    assert_eq!(unsafe { png_get_text(png, info, &mut got, &mut count) }, 1);
    destroy_read(png, info, "uninitialised fields left unread");
}

#[test]
fn a_write_buffer_asked_for_again_frees_what_it_held() {
    use crate::wbuf_mem::{Slot as WSlot, fresh_block};
    let png = served(false);
    // SAFETY: `png` is a live write struct and nothing droppable is live.
    unsafe { fresh_block(png, WSlot::Row, 10) };
    // SAFETY: `png` is live and nothing else borrows it.
    let (first, _) = unsafe { (*png).write.row_buf.parts() };
    assert!(is_live(first), "no buffer to replace");
    // SAFETY: as above.
    unsafe { fresh_block(png, WSlot::Row, 7000) };
    assert!(
        !is_live(first),
        "the buffer the slot held was not freed when it was asked for again"
    );
    // SAFETY: `png` is a live write struct, freed once.
    unsafe { png_destroy_write_struct(&mut { png }, null_mut()) };
    assert_pool_empty("a write buffer asked for twice");
}

#[test]
fn the_linear_gamma_tables_are_pool_blocks_and_go_back_at_destroy() {
    for depth in [8u8, 16] {
        // Two RGB pixels. Converting to gray under a gamma works in linear
        // light, which needs the tables to and from it besides the one for
        // the screen.
        let raw: Vec<u8> = if depth == 8 {
            vec![0, 10, 20, 30, 40, 50, 60]
        } else {
            vec![0, 0, 10, 0, 20, 0, 30, 0, 40, 0, 50, 0, 60]
        };
        let data = png_of(ihdr(2, 1, depth, 2), &[], &[zlib_stored(&raw)]);
        let mut src = Source { data, pos: 0 };
        let png = served(true);
        // SAFETY: `png` is live.
        let mut info = unsafe { png_create_info_struct(png) };
        // SAFETY: `png` is live and nothing else borrows it.
        unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
        // SAFETY: as above; `src` outlives the struct.
        unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
        // SAFETY: both are live and `png` is a read struct.
        unsafe { png_read_info(png, info) };
        // SAFETY: `png` is live.
        unsafe { png_set_gamma(png, 2.2, 1.0) };
        // SAFETY: as above.
        unsafe { png_set_rgb_to_gray(png, 1, -1.0, -1.0) };
        // SAFETY: both are live.
        unsafe { png_read_update_info(png, info) };
        let tables = others(png).len();
        assert!(
            tables >= 3,
            "depth {depth}: {tables} blocks, not the three gamma tables"
        );
        // SAFETY: both are live, and `info` is freed once.
        unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
        assert_pool_empty("linear gamma tables");
    }
}

// --------------------------------------------- a pause with save, end to end

thread_local! {
    /// Row callbacks run, and of those the ones that found a block pinned and
    /// a block retired.
    static PAUSES: RefCell<(usize, usize, usize)> = const { RefCell::new((0, 0, 0)) };
}

/// # Safety
/// `png` is the live struct reading progressively.
unsafe extern "C-unwind" fn pause_info(png: *mut PngStruct, info: *mut PngInfo) {
    // SAFETY: the library gives the callback its live struct and info.
    unsafe { png_read_update_info(png, info) };
}

/// Every row pauses with `save`, and what zlib may be reading must be live.
///
/// # Safety
/// `png` is the live struct reading progressively.
unsafe extern "C-unwind" fn pause_row(png: *mut PngStruct, _row: *mut u8, _n: u32, _pass: c_int) {
    // SAFETY: the library gives the callback its live struct.
    unsafe { png_process_data_pause(png, 1) };
    // SAFETY: as above; a read of one field.
    let pinned = unsafe { (*png).push.pinned } as usize;
    // SAFETY: as above; a read of one field.
    let retired = unsafe { (*png).push.retired.ptr } as usize;
    PAUSES.with(|p| {
        let mut p = p.borrow_mut();
        p.0 += 1;
        p.1 += usize::from(pinned != 0);
        p.2 += usize::from(retired != 0);
    });
    assert!(
        pinned == 0 || is_live(pinned),
        "the block zlib reads was freed"
    );
    assert!(
        retired == 0 || is_live(retired),
        "the retired block was freed early"
    );
}

extern "C-unwind" fn pause_end(_png: *mut PngStruct, _info: *mut PngInfo) {}

#[test]
fn a_row_callback_that_pauses_with_save_never_frees_what_zlib_reads() {
    // 6 rows of 300 bytes, in one stored zlib block, so the IDAT data is
    // long enough that a pause has more to save than the block holds.
    let mut raw = Vec::new();
    for y in 0..6u8 {
        raw.push(0);
        raw.extend((0..300u16).map(|x| u8::try_from(x % 251).unwrap_or(0).wrapping_add(y)));
    }
    let mut file = png_of(
        [0, 0, 1, 0x2c, 0, 0, 0, 6, 8, 0, 0, 0, 0],
        &[],
        &[zlib_stored(&raw)],
    );
    let png = served(true);
    PAUSES.with(|p| *p.borrow_mut() = (0, 0, 0));
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: `png` is live; the callbacks are ours. Pausing with `save`
    // replays bytes, which ABI-009 documents as a CRC error and bad rows, so
    // the CRC action and benign errors keep this test to the memory.
    unsafe { png_set_benign_errors(png, 1) };
    // SAFETY: as above.
    unsafe { png_set_crc_action(png, 4, 4) };
    // SAFETY: as above.
    unsafe {
        png_set_progressive_read_fn(
            png,
            null_mut(),
            Some(pause_info),
            Some(pause_row),
            Some(pause_end),
        );
    }
    let (head, rest) = file.split_at_mut(100);
    let (middle, tail) = rest.split_at_mut(900);
    for piece in [head, middle, tail] {
        // SAFETY: both are live; `piece` outlives the call.
        unsafe { png_process_data(png, info, piece.as_mut_ptr(), piece.len()) };
    }
    // The saved bytes are fed again, so zlib reads the saved copy, and the
    // pauses in it must find that block pinned and, once more is saved than
    // it holds, the replaced one retired.
    for _ in 0..4 {
        // SAFETY: both are live; there is no new data.
        unsafe { png_process_data(png, info, null_mut(), 0) };
    }
    let (rows, pinned, retired) = PAUSES.with(|p| *p.borrow());
    assert!(rows > 0, "no row reached the callback");
    assert!(pinned > 0, "no pause found the save block pinned");
    assert!(retired > 0, "no pause retired a pinned block");
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert_pool_empty("a pause with save, end to end");
}

// ------------------------------------- a borrow of the read stream and a hook

/// zlib calls the allocator inside `inflate` while the read stream, a field of
/// the png_struct, is borrowed (design 5.5). The hook path reads its own
/// fields through the pointer, and so do the exports a hook, or an error or
/// I/O function it calls, may use: the jump buffer, the error functions and
/// the I/O pointer. So that borrow stays valid: the test holds it across an
/// allocation through `png_zalloc` from inside a method of the stream, the
/// hook's calls, and a use afterwards. A reference to the whole struct on
/// any of those paths makes Miri reject it; outside Miri the test checks
/// what each call returned.
#[test]
fn the_hook_path_leaves_a_live_borrow_of_the_read_stream_valid() {
    let png = served(true);
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read.inflater = Some(Inflater::new(png)) };
    // SAFETY: `png` is live; one field.
    unsafe { (*png).io_ptr = marker() };
    PROBE.with(|p| p.borrow_mut().replace(Vec::new()));
    // SAFETY: as above; the borrow is of the stream alone, as the inflate
    // calls hold it.
    let stream = unsafe { (*png).read.inflater.as_mut() }.expect("the stream was just set");
    let before = stream.unconsumed();
    let block = stream.zalloc_in_stream(16);
    assert!(!block.is_null());
    assert_eq!(
        stream.unconsumed(),
        before,
        "the stream moved under the hook"
    );
    let probed = PROBE.with(|p| p.borrow_mut().take()).unwrap_or_default();
    // SAFETY: `png` is live; the address of one field.
    let local = unsafe { (&raw const (*png).jmp_buf_local).cast::<u8>() } as usize;
    let m = marker() as usize;
    assert_eq!(
        probed,
        vec![m, local, m, m],
        "error ptr, jmp_buf, io ptr, progressive ptr"
    );
    assert_eq!(
        pool(|p| p.malloc_mem_ptrs.last().copied()),
        Some(marker() as usize)
    );
    // SAFETY: `block` came from the hooks for `png`.
    unsafe { png_free(png, block) };
    destroy(png);
    assert_pool_empty("a hook under a borrow of the read stream");
}

/// A full quantize refused its cube leaves the struct with the palette it
/// adopted and that palette's size, or with neither, as upstream (which
/// adopts the palette, sets its size, then makes the cube): never a size
/// without a palette.
#[test]
fn a_refused_quantize_cube_leaves_no_size_without_a_palette() {
    use cg_libpng_core::info::Color;
    use cg_libpng_core::quantize::CUBE_LEN;
    let mut pal = [Color::default(); 8];
    for (i, c) in pal.iter_mut().enumerate() {
        c.red = u8::try_from(i * 30).unwrap_or(0);
    }
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    POOL.with(|p| p.borrow_mut().fail_size = Some(CUBE_LEN));
    let outcome = raising(|| {
        // SAFETY: `png` is live; `pal` holds 8 entries; full quantize.
        unsafe { set_quantize(png, pal.as_mut_ptr(), 8, 8, null(), 1) }
    });
    POOL.with(|p| p.borrow_mut().fail_size = None);
    assert_eq!(outcome, Err("Out of memory".to_string()));
    let (num, empty) = {
        // SAFETY: `png` is live and nothing else borrows it.
        let p = unsafe { &*png };
        // SAFETY: the working palette is a live block, not borrowed mutably.
        (
            p.working.num_palette,
            unsafe { p.working.palette.as_slice() }.is_empty(),
        )
    };
    assert!(!(num > 0 && empty), "num_palette {num} with no palette");
    destroy_read(png, info, "a refused quantize cube");
}

#[test]
fn the_quantize_reduction_takes_one_scratch_block_from_the_hooks_and_a_refusal_raises() {
    use cg_libpng_core::info::Color;
    use cg_libpng_core::quantize::SCRATCH_LEN;
    let mut pal = [Color::default(); 6];
    for (i, c) in pal.iter_mut().enumerate() {
        c.red = u8::try_from(i * 40).unwrap_or(0);
    }
    // More colours than allowed and no histogram, so the reduction needs its
    // scratch, one block of `SCRATCH_LEN`.
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    let before = pool(|p| p.sizes.len());
    // SAFETY: `png` is live; `pal` holds 6 entries; nothing droppable is live.
    unsafe { set_quantize(png, pal.as_mut_ptr(), 6, 3, null(), 1) };
    let sizes = pool(|p| p.sizes[before..].to_vec());
    let scratch = sizes.iter().position(|&s| s == SCRATCH_LEN);
    assert_eq!(
        sizes.iter().filter(|&&s| s == SCRATCH_LEN).count(),
        1,
        "sizes asked of the hooks: {sizes:?}"
    );
    destroy_read(png, info, "a quantize reduction");
    // A hook that refuses that block makes `png_malloc`'s error, not
    // upstream's warning and a search cut short.
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    arm_refusal(scratch.map_or(1, |at| at + 1));
    let outcome = raising(|| {
        // SAFETY: as above.
        unsafe { set_quantize(png, pal.as_mut_ptr(), 6, 3, null(), 1) }
    });
    disarm_refusal();
    assert_eq!(outcome, Err("Out of memory".to_string()));
    destroy_read(png, info, "a refused quantize scratch");
}

// ------------------------------------------------- review round (PR #199)

/// A written image's rows, and the setup and calls that write it.
const ROWS: [[u8; 2]; 3] = [[1, 2], [3, 4], [5, 6]];

/// # Safety
/// `png` and `info` are a live write struct and its info.
unsafe fn write_gray_2x3(png: *mut PngStruct, info: *mut PngInfo) {
    // SAFETY: the caller's contract; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: as above.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    // SAFETY: as above.
    unsafe { png_write_info(png, info) };
    for r in &ROWS {
        // SAFETY: as above; each row holds 2 bytes.
        unsafe { png_write_row(png, r.as_ptr()) };
    }
    // SAFETY: as above.
    unsafe { png_write_end(png, info) };
}

#[test]
fn end_streams_frees_a_write_struct_s_zlib_memory_through_the_hooks() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    let png = served(false);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    // SAFETY: both are live; the callbacks are ours.
    unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
    // SAFETY: both are live.
    unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
    // SAFETY: both are live.
    unsafe { png_write_info(png, info) };
    // SAFETY: `png` is a live write struct; the row holds 2 bytes.
    unsafe { png_write_row(png, ROWS[0].as_ptr()) };
    let before = pool(|p| p.live.clone());
    let frees = pool(|p| p.frees);
    // SAFETY: `png` is live, nothing borrows it, and nothing droppable is live here.
    unsafe { end_streams(png) };
    let after = pool(|p| p.live.clone());
    assert!(
        pool(|p| p.frees) > frees,
        "end_streams freed none of deflate's memory"
    );
    assert!(after.iter().all(|b| before.contains(b)));
    // The row buffers and the IDAT buffer are not zlib's: they stay.
    assert_eq!(after.iter().filter(|&&(_, n)| n == 3).count(), 3);
    assert_eq!(after.iter().filter(|&&(_, n)| n == 8192).count(), 1);
    assert_eq!(pool(|p| p.bad_frees), 0);
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_write_struct(&mut { png }, &mut info) };
    assert_pool_empty("a write struct after end_streams");
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_when_an_image_is_written() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    sweep_refusals_of("write an image", false, |png, info| {
        // SAFETY: both are live.
        unsafe { write_gray_2x3(png, info) };
    });
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn refused_allocations_leave_nothing_in_the_gamma_tables() {
    for depth in [8u8, 16] {
        let raw: &[u8] = if depth == 8 {
            &[0, 1, 2, 0, 3, 4, 0, 5, 6]
        } else {
            &[0, 0, 1, 0, 2, 0, 0, 3, 0, 4, 0, 0, 5, 0, 6]
        };
        let mut src = Source {
            data: png_of(ihdr(2, 3, depth, 0), &[], &[zlib_stored(raw)]),
            pos: 0,
        };
        let at = std::ptr::from_mut(&mut src);
        sweep_refusals(&format!("gamma tables, {depth}-bit"), move |png, info| {
            // SAFETY: `at` outlives the sweep, and no reference to it is live.
            unsafe { (*at).pos = 0 };
            // SAFETY: `png` is live and nothing else borrows it.
            unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
            // SAFETY: as above.
            unsafe { (*png).io_ptr = at.cast() };
            // SAFETY: both are live and `png` is a read struct.
            unsafe { png_read_info(png, info) };
            // A screen gamma that is not the file's reciprocal needs tables.
            // SAFETY: `png` is live.
            unsafe { png_set_gamma(png, 2.2, 1.0) };
            // SAFETY: both are live.
            unsafe { png_read_update_info(png, info) };
        });
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_while_compressed_text_is_written_strands_one_block() {
    WRITTEN.with(|w| w.borrow_mut().clear());
    // Text that deflate cannot shrink, so the output is several pieces.
    let mut seed = 12345u32;
    let mut text: Vec<u8> = (0..30000)
        .map(|_| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            u8::try_from((seed >> 16) % 255).unwrap() + 1
        })
        .collect();
    text.push(0);
    let entry = Text {
        compression: 0,
        pad: [0; 4],
        key: c"Key".as_ptr().cast_mut(),
        text: text.as_ptr().cast::<c_char>().cast_mut(),
        text_length: text.len() - 1,
        itxt_length: 0,
        lang: null_mut(),
        lang_key: null_mut(),
    };
    let entry = &entry;
    sweep_raising_frees_once(
        "write a zTXt",
        false,
        |png, info| {
            // SAFETY: both are live; the callbacks are ours.
            unsafe { png_set_write_fn(png, null_mut(), Some(collect), Some(no_flush)) };
            // SAFETY: both are live.
            unsafe { png_set_IHDR(png, info, 2, 3, 8, 0, 0, 0, 0) };
            // SAFETY: both are live; the entry and the text outlive the call.
            unsafe { png_set_text(png, info, entry, 1) };
        },
        |png, info| {
            // SAFETY: both are live.
            unsafe { png_write_info(png, info) };
        },
    );
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn a_raising_free_in_the_progressive_reader_strands_one_block() {
    // A tEXt chunk longer than the save buffer's first block, fed in small pieces, so the save buffer is replaced and freed as it grows.
    let text = [b'x'; 2000];
    let mut body = b"Key\0".to_vec();
    body.extend_from_slice(&text);
    let file = png_of(
        ihdr(2, 3, 8, 0),
        &[chunk(b"tEXt", &body)],
        &[zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6])],
    );
    let file = file.as_slice();
    sweep_raising_frees_once(
        "progressive read",
        true,
        |png, _| {
            // SAFETY: `png` is live; no callbacks.
            unsafe { png_set_progressive_read_fn(png, null_mut(), None, None, None) };
        },
        |png, info| {
            for at in (0..file.len()).step_by(100) {
                let n = (file.len() - at).min(100);
                // SAFETY: both are live; the piece is valid for `n` bytes and is only read.
                unsafe { png_process_data(png, info, file[at..].as_ptr().cast_mut(), n) };
            }
        },
    );
}

/// A profile the application set is replaced by the one read: the read frees the application's name and profile blocks before it stores its own.
#[test]
fn a_read_iccp_profile_frees_the_one_the_application_set() {
    let mut profile = vec![0u8; 600];
    for (k, b) in profile.iter_mut().enumerate().skip(132) {
        *b = u8::try_from(k % 251).unwrap();
    }
    profile[..4].copy_from_slice(&600u32.to_be_bytes());
    profile[12..16].copy_from_slice(b"mntr");
    profile[16..20].copy_from_slice(b"GRAY");
    profile[20..24].copy_from_slice(b"XYZ ");
    profile[36..40].copy_from_slice(b"acsp");
    let mut data = b"prof\0\0".to_vec();
    data.extend(zlib_stored(&profile));
    let raw = [0, 1, 2, 0, 3, 4, 0, 5, 6];
    let mut src = Source {
        data: png_of(
            ihdr(2, 3, 8, 0),
            &[chunk(b"iCCP", &data)],
            &[zlib_stored(&raw)],
        ),
        pos: 0,
    };
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    // Sizes no block of the read has (a name of 12 bytes with its NUL, a profile of 17), so the check below cannot meet a block the read made at an address the application's had.
    // SAFETY: both are live; the strings and profile outlive the call.
    unsafe {
        png_set_iCCP(
            png,
            info,
            c"application".as_ptr(),
            0,
            [7u8; 17].as_ptr(),
            17,
        )
    };
    let app_sizes = [12usize, 17];
    assert!(
        app_sizes
            .iter()
            .all(|n| others(png).iter().any(|&(_, m)| m == *n))
    );
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(&mut src).cast() };
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_info(png, info) };
    let mut name = null_mut();
    let mut comp = 0;
    let mut prof = null_mut();
    let mut len = 0u32;
    // SAFETY: both are live; the outputs are ours.
    let got = unsafe { png_get_iCCP(png, info, &mut name, &mut comp, &mut prof, &mut len) };
    assert_ne!(got, 0, "warnings: {:?}", pool(|p| p.warnings.clone()));
    assert_eq!(
        // SAFETY: the name is NUL-terminated.
        unsafe { CStr::from_ptr(name) }.to_bytes(),
        b"prof",
        "the read did not replace the profile"
    );
    // The application's name and profile went back when the read's were stored, not at the destroy.
    assert!(
        others(png).iter().all(|&(_, n)| !app_sizes.contains(&n)),
        "the application's blocks outlived the read: {:?}",
        others(png)
    );
    destroy_read(png, info, "an iCCP profile read over the application's");
}

/// An sPLT table that grew before a setter raised keeps its retired array, and the destroy frees it.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_splt_table_that_grew_before_an_error_goes_back_with_its_retired_array() {
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    let entries = [SpltEntry::default(); 3];
    let palette = |name: *const c_char| Splt {
        name: name.cast_mut(),
        depth: 8,
        pad_depth: [0; 7],
        entries: entries.as_ptr().cast_mut(),
        nentries: 3,
        pad_end: [0; 4],
    };
    let first = [palette(c"one".as_ptr())];
    // SAFETY: both are live; the palettes and entries outlive the call.
    unsafe { png_set_sPLT(png, info, first.as_ptr(), 1) };
    // The second call grows the table, retiring the first array, then raises on the palette without a name: a read struct does not turn application errors into warnings.
    let second = [palette(c"two".as_ptr()), palette(null())];
    let outcome = jumping(png, || {
        // SAFETY: as above.
        unsafe { png_set_sPLT(png, info, second.as_ptr(), 2) }
    });
    assert_eq!(outcome, Err("png_set_sPLT: invalid sPLT".into()));
    // SAFETY: `info` is live and nothing else borrows it.
    let retired = unsafe { &*info }.splt.retired() as usize;
    assert_ne!(retired, 0, "no retired array");
    // `PNG_USER_WILL_FREE_DATA`: the table is the application's now, but the retired array is still the library's, and freeing the whole table frees it then, not at the destroy. Nothing is allocated in between, so the address is not reused.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 2, cg_libpng_core::info::FREE_SPLT) };
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, cg_libpng_core::info::FREE_SPLT, -1) };
    assert!(
        !is_live(retired),
        "the retired array outlived png_free_data"
    );
    let mut info = info;
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    // What is left is the application's: the live table and its entries.
    for (at, _) in pool(|p| p.live.clone()) {
        // SAFETY: a block the pool made, freed once, as the application.
        unsafe { pool_free(null_mut(), at as *mut c_void) };
    }
    assert_pool_empty("an sPLT table that grew before an error");
}

/// The same for the unknown chunks, whose setter raises on an invalid location in a read struct.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_unknown_chunk_table_that_grew_before_an_error_goes_back_with_its_retired_array() {
    let png = served(true);
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    let data = [1u8, 2, 3];
    let unknown = |name: [u8; 5], location: u8| UnknownChunk {
        pad_end: [0; 7],
        pad_name: [0; 3],
        name,
        data: data.as_ptr().cast_mut(),
        size: 3,
        location,
    };
    let first = [unknown(*b"prVt\0", 1)];
    // SAFETY: both are live; the chunks and data outlive the call.
    unsafe { png_set_unknown_chunks(png, info, first.as_ptr(), 1) };
    let second = [unknown(*b"prVu\0", 1), unknown(*b"prVv\0", 0)];
    let outcome = jumping(png, || {
        // SAFETY: as above.
        unsafe { png_set_unknown_chunks(png, info, second.as_ptr(), 2) }
    });
    assert_eq!(
        outcome,
        Err("invalid location in png_set_unknown_chunks".into())
    );
    // SAFETY: `info` is live and nothing else borrows it.
    let retired = unsafe { &*info }.unknown.retired() as usize;
    assert_ne!(retired, 0, "no retired array");
    // `PNG_USER_WILL_FREE_DATA`: the table is the application's now, but the retired array is still the library's, and freeing the whole table frees it then, not at the destroy. Nothing is allocated in between, so the address is not reused.
    // SAFETY: both are live.
    unsafe { png_data_freer(png, info, 2, cg_libpng_core::info::FREE_UNKN) };
    // SAFETY: both are live.
    unsafe { png_free_data(png, info, cg_libpng_core::info::FREE_UNKN, -1) };
    assert!(
        !is_live(retired),
        "the retired array outlived png_free_data"
    );
    let mut info = info;
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    // What is left is the application's: the live table and its entries.
    for (at, _) in pool(|p| p.live.clone()) {
        // SAFETY: a block the pool made, freed once, as the application.
        unsafe { pool_free(null_mut(), at as *mut c_void) };
    }
    assert_pool_empty("an unknown chunk table that grew before an error");
}

// ------------------------------- an unknown chunk is read in bounded pieces

/// The stream the spy serves, and what it saw of the block the library made
/// for the unknown chunk.
#[derive(Default)]
struct Spy {
    data: Vec<u8>,
    pos: usize,
    /// The declared length of the unknown chunk, which names its block in
    /// the pool.
    declared: usize,
    /// The most bytes of that block that were no longer the pool's fill
    /// (0xaa) at the start of a read.
    peak: usize,
    reads: usize,
    /// Leave the bytes of a read into the unknown chunk's block unwritten, as
    /// a read function that returns short of `len` bytes does.
    lazy: bool,
}

thread_local! {
    static SPY: RefCell<Spy> = RefCell::new(Spy::default());
    /// What the user chunk callback was given.
    static SEEN: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// A read function that records, at each call, how much of the unknown
/// chunk's block the library has written, and raises "Read Error" when the
/// stream is short, as the default reader does.
///
/// # Safety
/// `png_ptr` is the live struct reading, and `buf` holds `len` bytes. The
/// frames above hold nothing that needs a drop when it raises.
unsafe extern "C-unwind" fn spy_read(png_ptr: *mut PngStruct, buf: *mut u8, len: usize) {
    let block = SPY.with(|s| {
        let declared = s.borrow().declared;
        pool(|p| p.live.iter().copied().find(|&(_, n)| n == declared))
    });
    if let Some((at, n)) = block {
        // SAFETY: a live pool block of `n` bytes, all written by the hook's fill.
        let bytes = unsafe { std::slice::from_raw_parts(at as *const u8, n) };
        let touched = bytes.iter().filter(|&&b| b != 0xaa).count();
        SPY.with(|s| {
            let mut s = s.borrow_mut();
            s.peak = s.peak.max(touched);
        });
    }
    let (have, pos) = SPY.with(|s| {
        let mut s = s.borrow_mut();
        s.reads += 1;
        (s.data.len() - s.pos, s.pos)
    });
    if len > have {
        // SAFETY: `png_ptr` is the struct reading; `jumping` installed the error function.
        unsafe { crate::error::png_error(png_ptr, c"Read Error".as_ptr()) };
    }
    let in_chunk_block = block.is_some_and(|(at, n)| (at..at + n).contains(&(buf as usize)));
    if !(in_chunk_block && SPY.with(|s| s.borrow().lazy)) {
        SPY.with(|s| {
            let s = s.borrow();
            // SAFETY: `buf` holds `len` bytes, and `pos + len <= data.len()`.
            unsafe { std::ptr::copy_nonoverlapping(s.data[pos..pos + len].as_ptr(), buf, len) };
        });
    }
    SPY.with(|s| s.borrow_mut().pos += len);
}

/// A user chunk callback that keeps a copy of the chunk's data and handles it.
///
/// # Safety
/// `chunk` is the live unknown chunk the reader passes.
unsafe extern "C-unwind" fn copy_chunk_data(
    _png_ptr: *mut PngStruct,
    chunk: *mut UnknownChunk,
) -> c_int {
    // SAFETY: the library passes its own chunk.
    let at = unsafe { (*chunk).data };
    // SAFETY: as above.
    let size = unsafe { (*chunk).size };
    // SAFETY: the chunk's data holds `size` bytes.
    let data = unsafe { std::slice::from_raw_parts(at, size) };
    SEEN.with(|s| *s.borrow_mut() = data.to_vec());
    1
}

/// The bytes of an unknown chunk "prVt", `n` of them, with a pattern that never
/// equals the pool's fill.
fn pattern(n: usize) -> Vec<u8> {
    (0..n).map(|i| u8::try_from(i % 251).unwrap()).collect()
}

/// Read the image whose unknown chunk "prVt" is `chunk_bytes` long on the
/// wire but whose stream holds only `sent` of its bytes, with the limit on
/// chunk memory lifted and the chunk kept (`user` false) or handed to a user
/// callback (`user` true). Returns the spy's peak, its read count, and how the
/// read ended.
fn read_unknown(declared: usize, sent: &[u8], user: bool) -> (usize, usize, Result<(), String>) {
    read_unknown_with(declared, sent, user, false)
}

/// `read_unknown`, with `lazy` set when the read function is to leave the
/// chunk's data buffer unwritten. The CRC of the chunk is not checked then,
/// since the library never sees the bytes the stream holds.
fn read_unknown_with(
    declared: usize,
    sent: &[u8],
    user: bool,
    lazy: bool,
) -> (usize, usize, Result<(), String>) {
    use crate::data_chunks::png_set_read_user_chunk_fn;
    use crate::setters::png_set_chunk_malloc_max;
    let mut stream = b"\x89PNG\r\n\x1a\n".to_vec();
    stream.extend(chunk(b"IHDR", &ihdr(2, 3, 8, 0)));
    stream.extend_from_slice(&u32::try_from(declared).unwrap().to_be_bytes());
    stream.extend_from_slice(b"prVt");
    stream.extend_from_slice(sent);
    if sent.len() == declared {
        // The whole chunk: its CRC, then a stream that ends in a valid image.
        let crc = cg_libpng_core::chunk::crc32_update(
            cg_libpng_core::chunk::crc32_update(0, b"prVt"),
            sent,
        );
        stream.extend_from_slice(&crc.to_be_bytes());
        stream.extend(chunk(b"IDAT", &zlib_stored(&[0, 1, 2, 0, 3, 4, 0, 5, 6])));
        stream.extend(chunk(b"IEND", &[]));
    }
    let png = served(true);
    // SAFETY: `png` is live.
    let mut info = unsafe { png_create_info_struct(png) };
    SPY.with(|s| {
        *s.borrow_mut() = Spy {
            data: stream[8..].to_vec(),
            declared,
            lazy,
            ..Spy::default()
        }
    });
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(spy_read)) };
    // SAFETY: `png` is live; the signature was not read, so skip it.
    unsafe { (*png).read.sig_bytes = 8 };
    // SAFETY: `png` is live.
    unsafe { png_set_chunk_malloc_max(png, 0) };
    if lazy {
        // PNG_CRC_QUIET_USE for critical and ancillary chunks.
        // SAFETY: `png` is live.
        unsafe { png_set_crc_action(png, 4, 4) };
    }
    if user {
        // SAFETY: `png` is live; the callback is ours.
        unsafe { png_set_read_user_chunk_fn(png, null_mut(), Some(copy_chunk_data)) };
    } else {
        // SAFETY: `png` is live; no list, so this sets the default.
        unsafe { png_set_keep_unknown_chunks(png, 3, null(), 0) };
    }
    // SAFETY: both are live and `png` is a read struct; a raise is caught.
    let outcome = jumping(png, || unsafe { png_read_info(png, info) });
    let (peak, reads) = SPY.with(|s| (s.borrow().peak, s.borrow().reads));
    if outcome.is_ok() && !user {
        let mut got = null_mut();
        // SAFETY: both are live; the output is ours.
        assert_eq!(unsafe { png_get_unknown_chunks(png, info, &mut got) }, 1);
        // SAFETY: one chunk was stored, with `declared` bytes.
        let at = unsafe { (*got).data };
        // SAFETY: as above.
        let size = unsafe { (*got).size };
        // SAFETY: the chunk's data holds `size` bytes.
        let data = unsafe { std::slice::from_raw_parts(at, size) };
        SEEN.with(|s| *s.borrow_mut() = data.to_vec());
    }
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert_pool_empty("an unknown chunk read with the limit lifted");
    (peak, reads, outcome)
}

/// What a read has to cost, in bytes of the unknown chunk's block written,
/// when the stream holds `sent` bytes of a longer chunk: the pieces that
/// arrived, and the piece that was cleared for the read that found the end.
const PIECE: usize = 64 * 1024;

#[test]
#[cfg_attr(miri, ignore = "the C setjmp, and 32 MiB of fill")]
fn a_truncated_unknown_chunk_costs_what_arrived_not_what_it_declared() {
    // 32 MiB declared, 100 KiB sent: two pieces are cleared (the second is
    // the one the stream ends in), not the 32 MiB.
    const DECLARED: usize = 32 << 20;
    let sent = pattern(100 * 1024);
    for user in [false, true] {
        let (peak, _, outcome) = read_unknown(DECLARED, &sent, user);
        assert_eq!(outcome, Err("Read Error".into()), "user callback: {user}");
        assert!(
            peak <= sent.len().div_ceil(PIECE) * PIECE,
            "user callback: {user}: {peak} bytes of the {DECLARED} byte block were written before the stream ended"
        );
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp, and 32 MiB of fill")]
fn a_stream_that_ends_at_once_costs_one_piece_at_most() {
    const DECLARED: usize = 32 << 20;
    for user in [false, true] {
        let (peak, _, outcome) = read_unknown(DECLARED, &[], user);
        assert_eq!(outcome, Err("Read Error".into()));
        assert!(peak <= PIECE, "user callback: {user}: {peak} bytes");
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_unknown_chunk_reads_back_as_sent_whether_one_piece_or_several() {
    // Five bytes, exactly one piece, one byte over it, and three pieces and
    // a part; the CRC runs over all of them, so no warning is raised.
    for n in [5, PIECE, PIECE + 1, 3 * PIECE + 17] {
        let sent = pattern(n);
        for user in [false, true] {
            SEEN.with(|s| s.borrow_mut().clear());
            let (_, reads, outcome) = read_unknown(n, &sent, user);
            assert_eq!(outcome, Ok(()), "{n} bytes, user callback: {user}");
            assert!(
                SEEN.with(|s| *s.borrow() == sent),
                "{n} bytes, user callback: {user}: the data read back differs"
            );
            assert_eq!(pool(|p| p.warnings.clone()), Vec::<String>::new());
            // The chunk reads in ceil(n / PIECE) reads; the rest of the
            // stream (header, chunk header, CRC, IDAT) is the same either way.
            let other = {
                let (_, r, _) = read_unknown(5, &pattern(5), user);
                r - 1
            };
            assert_eq!(reads, other + n.div_ceil(PIECE), "{n} bytes");
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn an_unknown_chunk_a_short_read_leaves_unwritten_is_zeros_not_the_allocators_bytes() {
    // The pool hook fills every block with 0xaa. A read function that
    // returns without writing the bytes it was asked for leaves the block as
    // it was; the clear before each read makes that zeros, as the zeroed
    // block was before the chunk was read in pieces.
    for n in [5, PIECE, PIECE + 1, 3 * PIECE + 17] {
        for user in [false, true] {
            SEEN.with(|s| s.borrow_mut().clear());
            let (_, _, outcome) = read_unknown_with(n, &pattern(n), user, true);
            assert_eq!(outcome, Ok(()), "{n} bytes, user callback: {user}");
            let seen = SEEN.with(|s| s.borrow().clone());
            assert_eq!(seen.len(), n, "{n} bytes, user callback: {user}");
            let dirt = seen.iter().filter(|&&b| b == 0xaa).count();
            let nonzero = seen.iter().filter(|&&b| b != 0).count();
            assert_eq!(
                (dirt, nonzero),
                (0, 0),
                "{n} bytes, user callback: {user}: the chunk holds bytes the library did not clear"
            );
        }
    }
}

// ------------------------------------------------- rows made by png_read_png

/// The file of the issue, 65 bytes: an IHDR of 1,000,000 by 2,200, 8-bit gray, an empty zlib stream for the image data, and IEND.
fn short_file_declaring_a_large_image() -> Vec<u8> {
    let mut header = ihdr(0, 0, 8, 0);
    header[1..4].copy_from_slice(&1_000_000u32.to_be_bytes()[1..]);
    header[4..8].copy_from_slice(&2_200u32.to_be_bytes());
    let png = png_of(
        header,
        &[],
        &[vec![0x78, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01]],
    );
    assert_eq!(png.len(), 65);
    png
}

/// The peak of the process's resident set (`VmHWM`), in KiB. Linux only: a missing figure fails the test.
fn peak_resident_kb() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

/// A read struct and info on the default allocator (no hooks), reading from `src`.
fn default_read_struct(src: &mut Source) -> (*mut PngStruct, *mut PngInfo) {
    // SAFETY: `VER` is NUL-terminated; there are no handlers and no hooks.
    let png =
        unsafe { create_with_hooks(VER.as_ptr(), null_mut(), None, None, MemArgs::NONE, true) };
    assert!(!png.is_null());
    // SAFETY: `png` is live.
    let info = unsafe { png_create_info_struct(png) };
    assert!(!info.is_null());
    // SAFETY: `png` is live and nothing else borrows it.
    unsafe { (*png).read_fn = Hook::User(App::<crate::state::RwFn>::new(from_source)) };
    // SAFETY: as above; `src` outlives the struct.
    unsafe { (*png).io_ptr = std::ptr::from_mut(src).cast() };
    (png, info)
}

/// The variable that makes `short_file_read_peak_in_a_child_process` measure.
const PEAK_CHILD: &str = "CG_LIBPNG_PEAK_CHILD";

/// The peak resident memory of `png_read_png` on the 65-byte file, on the default allocator, stays far below the 2.2 GB the rows would take if every page were touched. The read fails with "Not enough image data" and the rows stay made until the destroy, so the peak is the cost of making them. `VmHWM` belongs to the whole process, so the measurement runs alone in a child process, started by `png_read_png_does_not_make_the_rows_of_a_short_file_resident`, which sets `PEAK_CHILD`; without it this test returns at once.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn short_file_read_peak_in_a_child_process() {
    // Only the child process the parent test starts measures; a plain run of the crate's tests has nothing to do here.
    if std::env::var_os(PEAK_CHILD).is_none() {
        return;
    }
    const BOUND_KB: u64 = 256 * 1024;
    let mut src = Source {
        data: short_file_declaring_a_large_image(),
        pos: 0,
    };
    let (png, mut info) = default_read_struct(&mut src);
    let before = peak_resident_kb().expect("VmHWM");
    let outcome = jumping(png, || {
        // SAFETY: both are live and `png` is a read struct.
        unsafe { png_read_png(png, info, 0, null_mut()) }
    });
    let after = peak_resident_kb().expect("VmHWM");
    assert_eq!(outcome, Err("Not enough image data".into()));
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    let grew = after.saturating_sub(before);
    // The parent reads this line, so a run that did not measure fails there.
    println!("peak_kb={after} grew_kb={grew}");
    assert!(
        grew < BOUND_KB,
        "the peak resident set grew by {grew} KiB (bound {BOUND_KB} KiB; the rows are 2,200,000 KB)"
    );
}

/// Runs `short_file_read_peak_in_a_child_process` alone in a child process: the unit tests of the crate are threads of one process, and another test's memory would count in the peak a thread reads.
#[test]
#[cfg_attr(miri, ignore = "starts the test binary")]
fn png_read_png_does_not_make_the_rows_of_a_short_file_resident() {
    let (_, module) = module_path!().split_once("::").unwrap();
    let name = format!("{module}::short_file_read_peak_in_a_child_process");
    let out = std::process::Command::new(std::env::current_exe().unwrap())
        .env(PEAK_CHILD, "1")
        .args(["--exact", &name, "--nocapture", "--test-threads=1"])
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "the child failed:\n{stdout}\n{stderr}"
    );
    assert!(
        stdout.contains("1 passed"),
        "the child ran no test named {name}:\n{stdout}"
    );
    // The child's measurement: a peak above zero says `VmHWM` was read.
    let peak: u64 = stdout
        .split_once("peak_kb=")
        .and_then(|(_, rest)| rest.split_whitespace().next()?.parse().ok())
        .unwrap_or_else(|| panic!("the child printed no peak_kb figure:\n{stdout}"));
    assert!(peak > 0, "the child read a peak of 0:\n{stdout}");
}

/// An interlaced 1-bit gray image 5 pixels wide and one row high: four passes, each a filter byte and one data byte, and a final row whose last three bits no pass writes.
fn interlaced_one_bit_row() -> Vec<u8> {
    let mut header = ihdr(5, 1, 1, 0);
    header[12] = 1;
    let raw = [0, 0x80, 0, 0x80, 0, 0x80, 0, 0xc0];
    png_of(header, &[], &[zlib_stored(&raw)])
}

/// The one row `png_read_png` made for `interlaced_one_bit_row`.
fn the_row_of(png: *mut PngStruct, info: *mut PngInfo) -> u8 {
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    assert!(!table.is_null());
    // SAFETY: the table holds one entry.
    let at = unsafe { table.read() };
    // SAFETY: the entry points at a row of one byte.
    unsafe { at.read() }
}

/// The bits of a row's last byte that no pass writes are defined, on the default allocator and with memory hooks, whose blocks come back full of 0xaa: they read as 0, and `png_get_rows` and `png_write_png` pass the byte on whole.
#[test]
#[cfg_attr(miri, ignore = "the C setjmp")]
fn the_bits_past_the_end_of_a_row_are_zero_when_it_is_made() {
    let mut src = Source {
        data: interlaced_one_bit_row(),
        pos: 0,
    };
    let (png, mut info) = default_read_struct(&mut src);
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    assert_eq!(the_row_of(png, info), 0xf8, "default allocator");
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };

    let mut src = Source {
        data: interlaced_one_bit_row(),
        pos: 0,
    };
    let (png, mut info) = read_gray(&mut src);
    assert_eq!(the_row_of(png, info), 0xf8, "memory hooks");
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
    assert_pool_empty("a one-bit row");
}

/// A 1-bit interlaced image of `width` pixels and one row, every pixel 0: four passes, so no pass writes the bits past the end of the row.
fn interlaced_zero_row(width: u32) -> Vec<u8> {
    let mut header = ihdr(0, 1, 1, 0);
    header[0..4].copy_from_slice(&width.to_be_bytes());
    header[12] = 1;
    let mut raw = Vec::new();
    // Passes 1, 2, 4 and 6: the pixels from column 0 every 8, from 4 every 8, from 2 every 4 and from 1 every 2.
    for (start, step) in [(0, 8), (4, 8), (2, 4), (1, 2)] {
        let pixels = (width - start).div_ceil(step);
        raw.push(0);
        raw.extend(std::iter::repeat_n(0, pixels.div_ceil(8) as usize));
    }
    png_of(header, &[], &[zlib_stored(&raw)])
}

/// On the default allocator the row's last byte is zero even when the allocator hands out a block that held other data. The row is 501 bytes (4001 pixels, 1 bit): the free-list words of a freed block sit in its first 16 bytes, so the last byte keeps the 0xaa the test wrote, and a `malloc` in place of the `calloc` returns it with its padding bits set.
#[test]
fn the_bits_past_the_end_of_a_row_are_zero_on_a_block_the_allocator_reuses() {
    const WIDTH: u32 = 4001;
    const ROWBYTES: usize = 501;
    let mut src = Source {
        data: interlaced_zero_row(WIDTH),
        pos: 0,
    };
    let (png, mut info) = default_read_struct(&mut src);
    // Dirty blocks of the row's size, back on the allocator's free lists.
    let dirty: Vec<*mut c_void> = (0..16)
        .map(|_| {
            // SAFETY: `malloc` has no preconditions.
            let block = unsafe { malloc(ROWBYTES) };
            assert!(!block.is_null());
            // SAFETY: `block` is valid for `ROWBYTES` bytes.
            unsafe { std::ptr::write_bytes(block.cast::<u8>(), 0xaa, ROWBYTES) };
            block
        })
        .collect();
    for block in dirty {
        // SAFETY: `block` came from `malloc` and is freed once.
        unsafe { free(block) };
    }
    // SAFETY: both are live and `png` is a read struct.
    unsafe { png_read_png(png, info, 0, null_mut()) };
    // SAFETY: both are live.
    let table = unsafe { png_get_rows(png, info) };
    assert!(!table.is_null());
    // SAFETY: the table holds one entry.
    let at = unsafe { table.read() };
    // SAFETY: the entry is a row of `ROWBYTES` bytes.
    let row = unsafe { std::slice::from_raw_parts(at, ROWBYTES) };
    assert!(
        row.iter().all(|&b| b == 0),
        "the last byte is {:#04x}, the row {:?}",
        row[ROWBYTES - 1],
        row.iter().position(|&b| b != 0)
    );
    // SAFETY: both are live and freed once.
    unsafe { png_destroy_read_struct(&mut { png }, &mut info, null_mut()) };
}
