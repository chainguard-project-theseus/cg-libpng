//! Creating and destroying `png_struct` and `png_info`.
//!
//! Upstream: png.c (png_create_png_struct, png_user_version_check,
//! png_create_info_struct, png_destroy_info_struct), pngread.c and
//! pngwrite.c.

use std::ffi::{CStr, c_char, c_void};
use std::mem::{ManuallyDrop, size_of};

use cg_libpng_core::fixed::Fixed;
// `png_user_version_check`'s per-byte decision (verified, VC1), and its
// warning's text (verified, MM1).
use cg_libpng_core::info::{self, USER_VERSION_ROOM, VersionStep, version_step};

use crate::alloc::{alloc_base, free_base};
use crate::call_out::App;
use crate::error::{catch_raise, raise_warning};
use crate::guard::guard;
use crate::state::{FreeFn, Hook, MallocFn, MessageFn, PngInfo, PngStruct, mode};
use crate::version::VER;

// The hooks return memory aligned for any C object, which is no more than
// 8 bytes for what is kept in it here.
const _: () = assert!(std::mem::align_of::<PngStruct>() <= 8);
const _: () = assert!(std::mem::align_of::<PngInfo>() <= 8);

/// Binary compatibility holds when the application's version string
/// matches ours through the second '.', so the check stops there
/// (png_user_version_check). A mismatch is a warning, and creation fails.
///
/// # Safety
/// `user_ver` is NULL or NUL-terminated.
unsafe fn version_matches(user_ver: *const c_char) -> bool {
    if user_ver.is_null() {
        return false;
    }
    let ours = VER.to_bytes_with_nul();
    let mut dots = 0;
    let mut i = 0;
    loop {
        // SAFETY: the walk ends at the first NUL of `user_ver`, below, so
        // the offset stays inside the string.
        let at = unsafe { user_ver.add(i) };
        // SAFETY: `at` points into the string, as above.
        let theirs = unsafe { at.cast::<u8>().read() };
        // Verified (VC1): a NUL of either string ends the walk, so `i`
        // never passes the NUL of `ours`. `dots` is 0 or a `Next`'s count,
        // at most 1 (seam S-vc1).
        match version_step(theirs, ours[i], dots) {
            VersionStep::Mismatch => return false,
            VersionStep::Match => return true,
            VersionStep::Next(d) => dots = d,
        }
        i += 1;
    }
}

/// The warning for a version mismatch, at most 127 bytes and a NUL like
/// upstream's, in a fixed buffer so it can be held across a warning handler
/// that jumps. The fence reads the application's string; the core builds
/// the text (verified, MM1).
fn mismatch_message(user_ver: *const c_char) -> Fixed<128> {
    // As png_safecat: the version is read a byte at a time, and no further
    // than the message has room for, so a string without a NUL is not read
    // past that.
    let mut user = Fixed::<USER_VERSION_ROOM>::new();
    if !user_ver.is_null() {
        while user.len() < USER_VERSION_ROOM {
            // SAFETY: the caller's string, read no further than its NUL.
            let b = unsafe { user_ver.wrapping_add(user.len()).read() }.to_le_bytes()[0];
            if b == 0 {
                break;
            }
            user.push(b);
        }
    }
    info::mismatch_message(&user, VER.to_bytes())
}

// The state is moved once, to the block the hooks serve; it is not boxed.
#[allow(clippy::large_enum_variant)]
enum Created {
    /// The new state, with no heap of its own yet (every buffer is empty), so
    /// it is not dropped: a hook that raises must not skip a destructor.
    State(ManuallyDrop<PngStruct>),
    /// The message, and the hooks the struct the handlers see holds.
    Mismatch(Fixed<128>, MemArgs),
}

/// What the creators were given for memory: `mem_ptr`, and the
/// application's hooks, which every allocation of the struct goes through.
#[derive(Clone, Copy)]
pub(crate) struct MemArgs {
    pub(crate) mem_ptr: *mut c_void,
    pub(crate) malloc_fn: Option<MallocFn>,
    pub(crate) free_fn: Option<FreeFn>,
}

impl MemArgs {
    /// No hooks and no `mem_ptr`: `png_create_read_struct` and
    /// `png_create_write_struct`.
    pub(crate) const NONE: MemArgs = MemArgs {
        mem_ptr: std::ptr::null_mut(),
        malloc_fn: None,
        free_fn: None,
    };
}

/// `png_create_png_struct`, then the read or write specifics: the state, or
/// the refusal of a version mismatch. It allocates and
/// raises nothing; the exports run it under `guard` and hand the result to
/// `finish`, which has the hooks allocate the struct.
///
/// # Safety
/// `user_ver` is NULL or NUL-terminated.
unsafe fn build(
    user_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warning_fn: Option<MessageFn>,
    mem: MemArgs,
    read: bool,
) -> Created {
    // SAFETY: the caller passes NULL or a NUL-terminated string.
    if !unsafe { version_matches(user_ver) } {
        return Created::Mismatch(mismatch_message(user_ver), mem);
    }
    let mut state = ManuallyDrop::new(PngStruct::new(
        error_ptr,
        error_fn.map(App::new),
        warning_fn.map(App::new),
    ));
    state.mem_ptr = mem.mem_ptr;
    state.malloc_fn = mem.malloc_fn.map(App::new);
    state.free_fn = mem.free_fn.map(App::new);
    if read {
        state.mode |= mode::IS_READ;
        // PNG_BENIGN_READ_ERRORS_SUPPORTED in a release build.
        state.benign_errors_warn = true;
        state.app_warnings_warn = true;
        // Upstream finishes with png_set_read_fn(png_ptr, NULL, NULL).
        state.read_fn = Hook::Default;
    } else {
        // And with png_set_write_fn(png_ptr, NULL, NULL, NULL).
        state.write_fn = Hook::Default;
        state.flush_fn = Hook::Default;
        // PNG_RELEASE_BUILD makes application warnings warnings; benign
        // write errors are not compiled in, so those stay errors.
        state.app_warnings_warn = true;
    }
    Created::State(state)
}

/// Have the hooks allocate the struct `build` made and move the state into
/// it, or tell the application's handlers about the version mismatch. The state is the temporary `png_struct` the hook
/// sees while it allocates, as upstream's `create_struct` is (design 5.5,
/// R4). Runs outside `guard`, with nothing droppable live.
///
/// # Safety
/// The handlers are the application's or NULL.
unsafe fn finish(
    made: Created,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warning_fn: Option<MessageFn>,
) -> *mut PngStruct {
    let message;
    let mem;
    let text = match made {
        Created::State(mut state) => {
            let temp: *mut PngStruct = &raw mut *state;
            // The allocation and its warning run under a `setjmp`, as
            // upstream's run under `png_create_png_struct`'s: an error in the
            // hook or the warning function comes back, and the creator
            // returns NULL.
            let mut block: *mut c_void = std::ptr::null_mut();
            let step = || {
                // SAFETY: `temp` is live, and nothing droppable is live.
                let made = unsafe { alloc_base(temp, size_of::<PngStruct>()) };
                block = made;
                if block.is_null() {
                    raise_warning(temp, c"Out of memory");
                }
            };
            // SAFETY: `temp` is live and nothing borrows it; the step and
            // `state` hold nothing to drop.
            let finished = unsafe { catch_raise(temp, step) };
            if !finished || block.is_null() {
                return std::ptr::null_mut();
            }
            let block = block.cast::<PngStruct>();
            // SAFETY: `block` is valid for a `PngStruct`, which is aligned
            // for it (the assertions above).
            guard(|| unsafe { block.write(ManuallyDrop::into_inner(state)) });
            return block;
        }
        Created::Mismatch(m, hooks) => {
            message = m;
            mem = hooks;
            CStr::from_bytes_until_nul(&message).ok()
        }
    };
    // Upstream hands the handlers its stack `create_struct`, which holds the user limits' defaults, the memory hooks and the handlers when it checks the version (png.c, `png_create_png_struct`); so does this one. It owns no heap (every buffer in it is empty), so it is not dropped: a handler that jumps away must not skip a destructor.
    let mut scratch = ManuallyDrop::new(PngStruct::new(
        error_ptr,
        error_fn.map(App::new),
        warning_fn.map(App::new),
    ));
    scratch.mem_ptr = mem.mem_ptr;
    scratch.malloc_fn = mem.malloc_fn.map(App::new);
    scratch.free_fn = mem.free_fn.map(App::new);
    if let Some(text) = text {
        let scratch: *mut PngStruct = &raw mut *scratch;
        // Under a `setjmp` too, as upstream's version check: a warning
        // function that raises comes back here.
        // SAFETY: `scratch` is live and nothing borrows it; nothing to drop.
        unsafe { catch_raise(scratch, || raise_warning(scratch, text)) };
    }
    std::ptr::null_mut()
}

/// A struct that serves the hooks in `mem`, with the one set of handlers a
/// test gives it; the `_2` creators do the same through the C interface.
///
/// # Safety
/// `user_ver` is NULL or NUL-terminated; the handlers and hooks are the
/// caller's or NULL.
#[cfg(test)]
pub(crate) unsafe fn create_with_hooks(
    user_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warning_fn: Option<MessageFn>,
    mem: MemArgs,
    read: bool,
) -> *mut PngStruct {
    // SAFETY: forwarded from the caller.
    let made = guard(|| unsafe { build(user_ver, error_ptr, error_fn, warning_fn, mem, read) });
    // SAFETY: forwarded from the caller.
    unsafe { finish(made, error_ptr, error_fn, warning_fn) }
}

/// # Safety
/// `user_png_ver` is NULL or NUL-terminated; the handlers are the
/// application's or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_create_read_struct(
    user_png_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warn_fn: Option<MessageFn>,
) -> *mut PngStruct {
    // SAFETY: forwarded from the caller.
    let made = guard(|| unsafe {
        build(
            user_png_ver,
            error_ptr,
            error_fn,
            warn_fn,
            MemArgs::NONE,
            true,
        )
    });
    // SAFETY: forwarded from the caller.
    unsafe { finish(made, error_ptr, error_fn, warn_fn) }
}

/// # Safety
/// `user_png_ver` is NULL or NUL-terminated; the handlers are the
/// application's or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_create_write_struct(
    user_png_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warn_fn: Option<MessageFn>,
) -> *mut PngStruct {
    // SAFETY: forwarded from the caller.
    let made = guard(|| unsafe {
        build(
            user_png_ver,
            error_ptr,
            error_fn,
            warn_fn,
            MemArgs::NONE,
            false,
        )
    });
    // SAFETY: forwarded from the caller.
    unsafe { finish(made, error_ptr, error_fn, warn_fn) }
}

/// As `png_create_read_struct`, with the application's memory hooks, which
/// serve every allocation the struct and its infos make (design 5.5).
///
/// # Safety
/// `user_png_ver` is NULL or NUL-terminated; the handlers and hooks are the
/// application's or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_create_read_struct_2(
    user_png_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warn_fn: Option<MessageFn>,
    mem_ptr: *mut c_void,
    malloc_fn: Option<MallocFn>,
    free_fn: Option<FreeFn>,
) -> *mut PngStruct {
    let mem = MemArgs {
        mem_ptr,
        malloc_fn,
        free_fn,
    };
    // SAFETY: forwarded from the caller.
    let made = guard(|| unsafe { build(user_png_ver, error_ptr, error_fn, warn_fn, mem, true) });
    // SAFETY: forwarded from the caller.
    unsafe { finish(made, error_ptr, error_fn, warn_fn) }
}

/// As `png_create_write_struct`, with the application's memory hooks; see
/// `png_create_read_struct_2`.
///
/// # Safety
/// `user_png_ver` is NULL or NUL-terminated; the handlers and hooks are the
/// application's or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_create_write_struct_2(
    user_png_ver: *const c_char,
    error_ptr: *mut c_void,
    error_fn: Option<MessageFn>,
    warn_fn: Option<MessageFn>,
    mem_ptr: *mut c_void,
    malloc_fn: Option<MallocFn>,
    free_fn: Option<FreeFn>,
) -> *mut PngStruct {
    let mem = MemArgs {
        mem_ptr,
        malloc_fn,
        free_fn,
    };
    // SAFETY: forwarded from the caller.
    let made = guard(|| unsafe { build(user_png_ver, error_ptr, error_fn, warn_fn, mem, false) });
    // SAFETY: forwarded from the caller.
    unsafe { finish(made, error_ptr, error_fn, warn_fn) }
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_create_info_struct(png_ptr: *const PngStruct) -> *mut PngInfo {
    if guard(|| png_ptr.is_null()) {
        return std::ptr::null_mut();
    }
    // `png_malloc_base`: a refusal gives NULL, with no error and no warning.
    // SAFETY: `png_ptr` is live, and nothing droppable is live here.
    let block = unsafe { alloc_base(png_ptr, size_of::<PngInfo>()) };
    if block.is_null() {
        return std::ptr::null_mut();
    }
    let info = block.cast::<PngInfo>();
    // SAFETY: `info` is valid for a `PngInfo`, which is aligned for it.
    guard(|| unsafe { info.write(PngInfo::default()) });
    info
}

/// # Safety
/// `png_ptr` is NULL or a live png_struct; `info_ptr_ptr` is NULL or points
/// to NULL or to a live png_info made for it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_destroy_info_struct(
    png_ptr: *const PngStruct,
    info_ptr_ptr: *mut *mut PngInfo,
) {
    if png_ptr.is_null() || info_ptr_ptr.is_null() {
        return;
    }
    // SAFETY: `info_ptr_ptr` is non-null and valid per the contract.
    let info = unsafe { info_ptr_ptr.read() };
    if info.is_null() {
        return;
    }
    // Cleared first, as upstream does, so a handler that jumps out of the
    // release cannot see the pointer freed twice.
    // SAFETY: `info_ptr_ptr` is non-null and valid per the contract.
    unsafe { info_ptr_ptr.write(std::ptr::null_mut()) };
    // Release what the info holds, then the block, through the hook, which
    // may raise: nothing droppable is live at that point.
    // The info's rows are hook-served, so they are freed first, as upstream's
    // `png_free_data(PNG_FREE_ALL)` does.
    // SAFETY: `png_ptr` and `info` are live; nothing droppable is live.
    unsafe { crate::info_mem::free_info_data(png_ptr, info, u32::MAX, -1) };
    // SAFETY: `info` came from png_create_info_struct and is freed once.
    guard(|| unsafe { info.drop_in_place() });
    // SAFETY: `info` is valid for a `PngInfo`'s size; the value is dropped.
    guard(|| unsafe { std::ptr::write_bytes(info.cast::<u8>(), 0, size_of::<PngInfo>()) });
    // SAFETY: `png_ptr` is live, and `info` is the block the hook returned.
    unsafe { free_base(png_ptr, info.cast()) };
}

/// `png_destroy_png_struct`: release the struct, and give a raising
/// `free_fn` a temporary copy to raise through, as upstream's `dummy_struct`
/// does (design 5.5, R2 and R4). The jump buffer moves to the copy, so a
/// jump still has its target; if the hook raises the buffer is lost, as it
/// is upstream.
///
/// # Safety
/// `png_ptr` came from a creator and is freed once; the infos made for it
/// are gone.
unsafe fn destroy_struct(png_ptr: *mut PngStruct) {
    // Ending a zlib stream calls the free hook for what zlib holds, so it
    // happens here, outside `guard`, while the struct can still raise.
    // SAFETY: `png_ptr` is live, nothing borrows it, and nothing droppable
    // is live here.
    unsafe { crate::zlib::end_streams(png_ptr) };
    // The row buffers are hook-served too, and freed the same way.
    // SAFETY: as above.
    unsafe { crate::row_mem::free_read_bufs(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::transforms::free_read_tables(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::progressive::free_save(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::keep::free_list(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::arrays::free_working(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::chunk_mem::free_chunk_buf(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::wbuf_mem::free_write_bufs(png_ptr) };
    // SAFETY: as above.
    unsafe { crate::chunk_mem::free_slot(png_ptr, crate::chunk_mem::Slot::Scratch) };
    // SAFETY: as above.
    unsafe { crate::chunk_mem::free_slot(png_ptr, crate::chunk_mem::Slot::Unknown) };
    // Upstream's `dummy_struct` is a full copy of the struct (pngmem.c, `png_destroy_png_struct`), so a free hook that reads it (`png_get_io_ptr`, a user limit) gets what the struct held. This copy is bitwise too: `PngStruct` holds no reference, `Box`, `NonNull` or `Vec` (its blocks are `Raw` and `hookmem` blocks, its zlib streams C structs), so the copy duplicates plain data, and it is never dropped. The large jump buffer moves to it, freed last through it.
    let mut copy = guard(|| {
        // SAFETY: `png_ptr` is live and nothing else borrows it; the copy is `ManuallyDrop`, so nothing it duplicates is dropped twice.
        let c = ManuallyDrop::new(unsafe { std::ptr::read(png_ptr) });
        // SAFETY: as above; one field.
        unsafe { (*png_ptr).jmp_buf_big = cg_libpng_core::stored::Raw::NONE };
        c
    });
    // SAFETY: `png_ptr` holds a live `PngStruct`, dropped once here.
    guard(|| unsafe { png_ptr.drop_in_place() });
    // SAFETY: `png_ptr` is valid for a `PngStruct`'s size; the value is dropped.
    guard(|| unsafe { std::ptr::write_bytes(png_ptr.cast::<u8>(), 0, size_of::<PngStruct>()) });
    let temp: *mut PngStruct = &raw mut *copy;
    // SAFETY: `temp` is live; `copy` is `ManuallyDrop` and never dropped, so nothing droppable is live when the hook raises.
    unsafe { free_base(temp, png_ptr.cast()) };
    // The application's jump buffer, if it came from the hooks, goes last, as
    // upstream's `png_free_jmpbuf`: the copy gives up the buffer, and its
    // free runs under a `setjmp` of its own, so an error in the free hook
    // comes back and is ignored, as upstream's local `jmp_buf` does.
    let big = guard(|| {
        // SAFETY: `temp` points at `copy`, live; nothing else names it.
        let c = unsafe { &mut *temp };
        let big = std::mem::take(&mut c.jmp_buf_big);
        c.jmp_buf_set = false;
        big
    });
    // SAFETY: `big` is NONE or the block `png_set_longjmp_fn` made for this
    // struct; `temp` is live and nothing borrows it; nothing droppable is
    // live.
    let step = || {
        // SAFETY: as above.
        unsafe { crate::hookmem::free(temp, big) };
    };
    // SAFETY: `temp` is live and nothing borrows it; nothing to drop.
    let _ = unsafe { catch_raise(temp, step) };
    // `copy` is not dropped: it duplicates the struct the drop above ended, zlib streams included.
}

/// # Safety
/// Each pointer is NULL or points to NULL or to a live object of its kind;
/// the infos were made for `*png_ptr_ptr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_destroy_read_struct(
    png_ptr_ptr: *mut *mut PngStruct,
    info_ptr_ptr: *mut *mut PngInfo,
    end_info_ptr_ptr: *mut *mut PngInfo,
) {
    if guard(|| png_ptr_ptr.is_null()) {
        return;
    }
    // SAFETY: `png_ptr_ptr` is non-null and valid per the contract.
    let png_ptr = unsafe { png_ptr_ptr.read() };
    if png_ptr.is_null() {
        return;
    }
    // SAFETY: forwarded from the caller; the end info goes first, as upstream.
    unsafe { png_destroy_info_struct(png_ptr, end_info_ptr_ptr) };
    // SAFETY: forwarded from the caller.
    unsafe { png_destroy_info_struct(png_ptr, info_ptr_ptr) };
    // SAFETY: `png_ptr_ptr` is non-null and valid per the contract.
    unsafe { png_ptr_ptr.write(std::ptr::null_mut()) };
    // SAFETY: `png_ptr` came from png_create_read_struct and is freed once.
    unsafe { destroy_struct(png_ptr) };
}

/// # Safety
/// Each pointer is NULL or points to NULL or to a live object of its kind;
/// the info was made for `*png_ptr_ptr`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn png_destroy_write_struct(
    png_ptr_ptr: *mut *mut PngStruct,
    info_ptr_ptr: *mut *mut PngInfo,
) {
    if guard(|| png_ptr_ptr.is_null()) {
        return;
    }
    // SAFETY: `png_ptr_ptr` is non-null and valid per the contract.
    let png_ptr = unsafe { png_ptr_ptr.read() };
    if png_ptr.is_null() {
        return;
    }
    // SAFETY: forwarded from the caller.
    unsafe { png_destroy_info_struct(png_ptr, info_ptr_ptr) };
    // SAFETY: `png_ptr_ptr` is non-null and valid per the contract.
    unsafe { png_ptr_ptr.write(std::ptr::null_mut()) };
    // SAFETY: `png_ptr` came from png_create_write_struct and is freed once.
    unsafe { destroy_struct(png_ptr) };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_mismatch_warning_is_upstreams_text() {
        let text = |v: *const c_char| mismatch_message(v).to_vec();
        assert_eq!(
            text(c"2.0.0".as_ptr()),
            b"Application built with libpng-2.0.0 but running with 1.6.59\0"
        );
        assert_eq!(
            text(std::ptr::null()),
            b"Application built with libpng- but running with 1.6.59\0"
        );
        // A long version is cut at 127 bytes, and read no further than the
        // 97 the message has room for: the 98th byte here is not a NUL.
        let mut long = [b'7'; 200];
        long[199] = 0;
        let mut want = b"Application built with libpng-".to_vec();
        want.extend_from_slice(&[b'7'; 97]);
        want.push(0);
        assert_eq!(text(long.as_ptr().cast()), want);
        let mut fits = [b'7'; 80];
        fits[79] = 0;
        let mut want = b"Application built with libpng-".to_vec();
        want.extend_from_slice(&[b'7'; 79]);
        want.extend_from_slice(b" but running with 1.6.59");
        want.truncate(127);
        want.push(0);
        assert_eq!(text(fits.as_ptr().cast()), want);
    }
}
