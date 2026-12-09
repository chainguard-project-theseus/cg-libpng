//! The calls into zlib (design.md 5.4). The library links `libz.so.1`
//! dynamically and declares the few functions it uses here; there is no
//! zlib crate and no static copy.
//!
//! zlib calls back into the library for its memory: the trampolines below
//! serve it from the struct's hooks, as `png_zalloc` and `png_zfree` do
//! (design 5.5, R7). An allocation never raises; a free may, because a free
//! hook may. zlib frees only in `inflateEnd`, `deflateEnd`, a failed
//! initialisation and `inflateReset2`, so those run outside `guard` and
//! `util::with`: `claim` and `end` are called with nothing droppable live.

use std::ffi::{CStr, c_char, c_int, c_uint, c_ulong, c_void};

use cg_libpng_core::zlib::{self as codes, Z_DATA_ERROR};

use crate::alloc::{alloc_base, free_any, free_base};
use crate::error::raise_warning;
use crate::guard::guard;
use crate::state::PngStruct;
use crate::util::with;

/// `z_stream`.
#[repr(C)]
struct ZStream {
    next_in: *const u8,
    avail_in: c_uint,
    total_in: c_ulong,
    next_out: *mut u8,
    avail_out: c_uint,
    total_out: c_ulong,
    msg: *const c_char,
    state: *mut c_void,
    zalloc: Option<unsafe extern "C" fn(*mut c_void, c_uint, c_uint) -> *mut c_void>,
    zfree: Option<unsafe extern "C" fn(*mut c_void, *mut c_void)>,
    opaque: *mut c_void,
    data_type: c_int,
    adler: c_ulong,
    reserved: c_ulong,
}

/// What a stream's allocator trampolines know: the struct to allocate for,
/// and the warnings `png_malloc_warn` would have raised, for the caller to
/// raise once zlib has returned (a warning handler may jump, and zlib's
/// frames are not the place for that).
struct ZCtx {
    png: *const PngStruct,
    notes: Notes,
}

/// The warnings of the refused blocks, one each, in order, as upstream's `png_zalloc` raises one for each (pngmem.c, `png_malloc_warn`): bit `k` of `overflow` is set when block `k`'s was "Potential overflow in png_zalloc()", else it was "Out of memory". zlib asks for at most five blocks in one call (`deflateInit2`: the state, checked at once, then the window, `prev`, `head` and the pending buffer, checked together after all four, deflate.c), so 64 leave room; a note past them is dropped.
#[derive(Clone, Copy, Default)]
struct Notes {
    overflow: u64,
    len: u8,
}

impl Notes {
    fn push(&mut self, overflow: bool) {
        if self.len < 64 {
            if overflow {
                self.overflow |= 1 << self.len;
            }
            self.len += 1;
        }
    }

    fn take_first(&mut self) -> Option<&'static CStr> {
        if self.len == 0 {
            return None;
        }
        let overflow = self.overflow & 1 != 0;
        self.overflow >>= 1;
        self.len -= 1;
        Some(if overflow {
            c"Potential overflow in png_zalloc()"
        } else {
            c"Out of memory"
        })
    }
}

/// `png_zalloc`.
///
/// # Safety
/// `opaque` is NULL or the `ZCtx` of the stream zlib is running, live for the
/// call, and the frames above hold nothing that needs a drop: the hook may
/// raise.
unsafe extern "C" fn png_zalloc(opaque: *mut c_void, items: c_uint, size: c_uint) -> *mut c_void {
    let ctx = opaque.cast::<ZCtx>();
    if ctx.is_null() {
        return std::ptr::null_mut();
    }
    let (items, size) = (items as usize, size as usize);
    if size != 0 && items >= usize::MAX / size {
        // SAFETY: `ctx` is the stream's own context, live while zlib runs.
        unsafe { (*ctx).notes.push(true) };
        return std::ptr::null_mut();
    }
    // SAFETY: as above.
    let png = unsafe { (*ctx).png };
    // SAFETY: `png` is NULL or live, and no value that needs a drop is live
    // in these frames.
    let block = unsafe { alloc_base(png, items * size) };
    if block.is_null() {
        // SAFETY: as above.
        unsafe { (*ctx).notes.push(false) };
    }
    block
}

/// `png_zfree`. A free hook may raise; see the module comment.
///
/// # Safety
/// As `png_zalloc`; `ptr` is NULL or a block `png_zalloc` returned for the
/// same struct.
unsafe extern "C" fn png_zfree(opaque: *mut c_void, ptr: *mut c_void) {
    let ctx = opaque.cast::<ZCtx>();
    if ctx.is_null() {
        return;
    }
    // SAFETY: `ctx` is the stream's own context, live while zlib runs.
    let png = unsafe { (*ctx).png };
    // SAFETY: `ptr` came from `png_zalloc` for `png`.
    unsafe { free_any(png, ptr) };
}

/// A zeroed `z_stream`. Its allocator context is set by `arm`, just before
/// each call into zlib.
fn stream() -> ZStream {
    ZStream {
        next_in: std::ptr::null(),
        avail_in: 0,
        total_in: 0,
        next_out: std::ptr::null_mut(),
        avail_out: 0,
        total_out: 0,
        msg: std::ptr::null(),
        state: std::ptr::null_mut(),
        zalloc: Some(png_zalloc),
        zfree: Some(png_zfree),
        opaque: std::ptr::null_mut(),
        data_type: 0,
        adler: 0,
        reserved: 0,
    }
}

/// Point the stream's allocator context at `ctx`, and say whether the stream
/// may be used: zlib keeps its own pointer to the `z_stream` once
/// initialized, so a stream that has moved since (`home` is where it was
/// initialized) must not be handed back to zlib.
fn arm(strm: &mut ZStream, ctx: &mut ZCtx, home: *const ZStream, initialized: bool) -> bool {
    strm.opaque = std::ptr::from_mut(ctx).cast();
    !initialized || std::ptr::eq(home, strm)
}

/// Raise the warnings zlib's allocator left for the read stream, one for each refused block, in order. They are taken from the stream first: a warning function that jumps out of one drops the rest, as upstream's zlib call ends at that warning (`png_zalloc` warns inside it), and none is raised by a later call.
///
/// # Safety
/// `png_ptr` is a live struct that nothing borrows, and the caller holds
/// nothing that needs a drop.
pub(crate) unsafe fn raise_inflater_note(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract; the reference ends at the semicolon.
    let notes = unsafe { (*png_ptr).read.inflater.as_mut() }.map(Inflater::take_notes);
    raise_notes(png_ptr, notes.unwrap_or_default());
}

/// Raise each of `notes` in order.
fn raise_notes(png_ptr: *mut PngStruct, mut notes: Notes) {
    while let Some(note) = notes.take_first() {
        raise_warning(png_ptr, note);
    }
}

/// As `raise_inflater_note`, for the write stream.
///
/// # Safety
/// As `raise_inflater_note`.
pub(crate) unsafe fn raise_deflater_note(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract; the reference ends at the semicolon.
    let notes = unsafe { (*png_ptr).write.deflater.as_mut() }.map(Deflater::take_notes);
    raise_notes(png_ptr, notes.unwrap_or_default());
}

/// End the read and write streams of `png_ptr`, which calls the free hook
/// for what zlib holds. Outside `guard`, with nothing droppable live.
///
/// # Safety
/// `png_ptr` is a live struct that nothing borrows.
pub(crate) unsafe fn end_streams(png_ptr: *mut PngStruct) {
    // SAFETY: the caller's contract; the reference ends at the semicolon.
    let input = unsafe { (*png_ptr).read.inflater.as_mut() }.map(|z| {
        z.end();
        z.take_input()
    });
    if let Some(input) = input {
        // SAFETY: `input` is NULL or a block `read_input_space` made.
        unsafe { free_base(png_ptr, input.cast()) };
    }
    // SAFETY: as above.
    if let Some(d) = unsafe { (*png_ptr).write.deflater.as_mut() } {
        d.end();
    }
}

/// The read stream of `png_ptr`, for a caller that has made it: derived
/// from the pointer at each use, through the one field, because a pointer
/// kept across another borrow of the struct or the stream is invalidated.
pub(crate) fn inflater_ptr(png_ptr: *mut PngStruct) -> *mut Inflater {
    // SAFETY: `png_ptr` is live; the borrow of the one field ends here.
    unsafe { (*png_ptr).read.inflater.as_mut() }.map_or(std::ptr::null_mut(), std::ptr::from_mut)
}

/// Room for `n` bytes of the read stream's input, from the hooks, which the
/// caller fills and hands to zlib with `Inflater::input_ready`. The block
/// stays until the next call asks for more than it holds, or the streams
/// end. NULL when the allocator refuses, or there is no stream.
///
/// # Safety
/// `png_ptr` is a live struct that nothing borrows, and the caller holds
/// nothing that needs a drop. The stream has used all its input.
pub(crate) unsafe fn read_input_space(png_ptr: *mut PngStruct, n: usize) -> *mut u8 {
    let n = n.max(1);
    // SAFETY: the caller's contract; the borrow ends with the closure.
    let have = unsafe {
        with(png_ptr, |p| {
            p.read.inflater.as_ref().map(Inflater::input_block)
        })
    };
    let Some((ptr, cap)) = have else {
        return std::ptr::null_mut();
    };
    if !ptr.is_null() && cap >= n {
        return ptr;
    }
    // The old block is forgotten before it is freed, so a free hook that
    // raises leaves the stream without a dangling pointer.
    // SAFETY: as above.
    let old = unsafe {
        with(png_ptr, |p| {
            p.read.inflater.as_mut().map(Inflater::take_input)
        })
    };
    if let Some(old) = old {
        // SAFETY: `old` is NULL or an earlier block of this function.
        unsafe { free_base(png_ptr, old.cast()) };
    }
    // SAFETY: the caller's contract.
    let block = unsafe { alloc_base(png_ptr, n) }.cast::<u8>();
    if block.is_null() {
        return block;
    }
    // Zeroed, as the row and write buffers are: the read functions, `push_fill_buffer` among them, make a slice of it to fill, and a slice of uninitialised bytes is undefined (review of PR #199, notes on 610871a, point 9).
    // SAFETY: `block` is valid for `n` bytes.
    guard(|| unsafe { std::ptr::write_bytes(block, 0, n) });
    // SAFETY: as above.
    unsafe {
        with(png_ptr, |p| {
            if let Some(z) = p.read.inflater.as_mut() {
                z.set_input(block, n);
            }
        });
    }
    block
}

#[link(name = "z")]
unsafe extern "C" {
    fn zlibVersion() -> *const c_char;
    fn inflateInit2_(
        strm: *mut ZStream,
        window_bits: c_int,
        version: *const c_char,
        stream_size: c_int,
    ) -> c_int;
    fn inflateReset(strm: *mut ZStream) -> c_int;
    fn inflateReset2(strm: *mut ZStream, window_bits: c_int) -> c_int;
    fn inflate(strm: *mut ZStream, flush: c_int) -> c_int;
    fn inflateEnd(strm: *mut ZStream) -> c_int;
    fn deflateInit2_(
        strm: *mut ZStream,
        level: c_int,
        method: c_int,
        window_bits: c_int,
        mem_level: c_int,
        strategy: c_int,
        version: *const c_char,
        stream_size: c_int,
    ) -> c_int;
    fn deflate(strm: *mut ZStream, flush: c_int) -> c_int;
    fn deflateEnd(strm: *mut ZStream) -> c_int;
}

/// `png_set_option`'s option number for the window, and the value for on.
pub(crate) const OPTION_MAXIMUM_INFLATE_WINDOW: u32 = 2;
pub(crate) const OPTION_ON: u32 = 3;

pub(crate) use cg_libpng_core::zlib::{Z_FINISH, Z_NO_FLUSH, Z_SYNC_FLUSH};

/// An inflate stream and the buffer its input is read into.
///
/// zlib keeps a pointer to the `z_stream`, so the stream stays where it was
/// initialized: inside the png_struct, which the application holds by
/// pointer, never moves. `arm` refuses a stream that has. The input is a
/// block from the hooks (`read_input_space`), which is not resized while
/// zlib still has some of it.
pub(crate) struct Inflater {
    strm: ZStream,
    /// What the trampolines in `strm` know.
    ctx: ZCtx,
    /// Where `strm` was when `inflateInit2` ran.
    home: *const ZStream,
    input_ptr: *mut u8,
    input_cap: usize,
    initialized: bool,
    /// `zstream_start`: the first byte of the stream is yet to be checked
    /// for a window size zlib would accept.
    start_check: bool,
}

impl Inflater {
    /// A stream that allocates for `png`, which is NULL only in the tests.
    pub(crate) fn new(png: *const PngStruct) -> Inflater {
        Inflater {
            strm: stream(),
            ctx: ZCtx {
                png,
                notes: Notes::default(),
            },
            home: std::ptr::null(),
            input_ptr: std::ptr::null_mut(),
            input_cap: 0,
            initialized: false,
            start_check: false,
        }
    }

    fn armed(&mut self) -> bool {
        arm(&mut self.strm, &mut self.ctx, self.home, self.initialized)
    }

    /// Give up the input block, for the caller to free through the hooks.
    pub(crate) fn take_input(&mut self) -> *mut u8 {
        self.input_cap = 0;
        self.strm.next_in = std::ptr::null();
        self.strm.avail_in = 0;
        std::mem::replace(&mut self.input_ptr, std::ptr::null_mut())
    }

    /// The first warning the allocator left, for the caller to raise.
    #[cfg(test)]
    pub(crate) fn take_note(&mut self) -> Option<&'static CStr> {
        self.ctx.notes.take_first()
    }

    /// Every warning the allocator left, in order, for the caller to raise; none is left behind.
    fn take_notes(&mut self) -> Notes {
        std::mem::take(&mut self.ctx.notes)
    }

    /// End the stream, which calls the free hook for what zlib holds. The
    /// caller holds nothing that needs a drop.
    pub(crate) fn end(&mut self) {
        if self.initialized {
            let usable = self.armed();
            self.initialized = false;
            if usable {
                // SAFETY: the stream was initialized where it still is, and
                // is not used again until it is claimed afresh.
                unsafe { inflateEnd(&raw mut self.strm) };
            }
        }
    }

    /// Allocate through the stream's own trampoline from inside a method of
    /// the borrowed stream, as zlib does inside `inflate`.
    #[cfg(test)]
    pub(crate) fn zalloc_in_stream(&mut self, size: c_uint) -> *mut c_void {
        self.armed();
        // SAFETY: `opaque` is this stream's context, live for the call.
        unsafe { png_zalloc(self.strm.opaque, 1, size) }
    }

    /// Whether zlib has started the stream (`inflateInit2` has run).
    pub(crate) fn is_started(&self) -> bool {
        self.initialized
    }

    /// `png_reset_zstream`: zlib's `inflateReset` on the started stream, and nothing else, as upstream's (png.c): the window size, the input and the first-byte check stay as they are. `inflateReset` frees nothing. `Z_STREAM_ERROR` for a stream zlib has not started.
    pub(crate) fn reset(&mut self) -> c_int {
        if !self.initialized || !self.armed() {
            return codes::Z_STREAM_ERROR;
        }
        let strm: *mut ZStream = &raw mut self.strm;
        // SAFETY: `strm` is an initialized inflate stream, where it was initialized.
        unsafe { inflateReset(strm) }
    }

    /// `png_inflate_claim`: begin a new zlib stream, with the window size
    /// its header names. Returns the zlib code. It may free what zlib held
    /// (`inflateReset2` drops a window of another size), so the caller holds
    /// nothing that needs a drop.
    pub(crate) fn claim(&mut self) -> c_int {
        self.detach();
        // `PNG_MAXIMUM_INFLATE_WINDOW` asks for the largest window whatever
        // the header names, and then the header's window is not checked.
        // The one field is read through the pointer: this stream is a field of
        // the struct and borrowed, and a reference to the whole struct would
        // overlap that borrow.
        let max_window = if self.ctx.png.is_null() {
            false
        } else {
            // SAFETY: the struct is live, and the read ends here.
            let options = unsafe { (*self.ctx.png).options };
            (options >> OPTION_MAXIMUM_INFLATE_WINDOW) & 3 == OPTION_ON
        };
        let window_bits = if max_window { 15 } else { 0 };
        self.start_check = !max_window;
        if !self.armed() {
            return codes::Z_STREAM_ERROR;
        }
        let strm: *mut ZStream = &raw mut self.strm;
        if self.initialized {
            // zlib frees a window of another size and only then forgets it
            // (inflate.c, inflateReset2): a free hook that raises in between
            // would leave destroy to free it again. Not started until the
            // reset returns, so such a raise leaks zlib's state instead, as
            // `end` does.
            self.initialized = false;
            // SAFETY: `strm` is an initialized inflate stream, where it was
            // initialized.
            let ret = unsafe { inflateReset2(strm, window_bits) };
            self.initialized = true;
            ret
        } else {
            // SAFETY: `strm` is a zeroed z_stream, `zlibVersion` returns a
            // static string and `size_of::<ZStream>()` is the C struct's
            // size.
            let version = unsafe { zlibVersion() };
            let size = c_int::try_from(size_of::<ZStream>()).unwrap_or(0);
            // SAFETY: as above.
            let ret = unsafe { inflateInit2_(strm, window_bits, version, size) };
            if ret == codes::Z_OK {
                self.initialized = true;
                self.home = strm;
            }
            ret
        }
    }

    /// `png_inflate_detach_buffers`.
    pub(crate) fn detach(&mut self) {
        self.strm.next_in = std::ptr::null();
        self.strm.avail_in = 0;
        self.strm.next_out = std::ptr::null_mut();
        self.strm.avail_out = 0;
    }

    /// Where zlib's next input is, for tests.
    #[cfg(test)]
    pub(crate) fn next_in_ptr(&self) -> *const u8 {
        self.strm.next_in
    }

    /// Whether zlib's next input lies inside the stream's own input block,
    /// which only this stream writes and frees. Input that points anywhere
    /// else (a handler's array, the application's progressive buffer, the
    /// save buffer) is not the stream's to keep across a call that may have
    /// been left by a jump.
    pub(crate) fn input_is_own(&self) -> bool {
        let at = self.strm.next_in as usize;
        let start = self.input_ptr as usize;
        !self.input_ptr.is_null() && at >= start && at - start <= self.input_cap
    }

    /// Whether zlib has used all the input it was given.
    pub(crate) fn needs_input(&self) -> bool {
        self.strm.avail_in == 0
    }

    /// Bytes zlib has not consumed yet.
    pub(crate) fn unconsumed(&self) -> usize {
        self.strm.avail_in as usize
    }

    /// The input block and its size in bytes (NULL and 0 before the first
    /// `read_input_space`).
    pub(crate) fn input_block(&self) -> (*mut u8, usize) {
        (self.input_ptr, self.input_cap)
    }

    /// Record a new input block, from the hooks, in place of the one
    /// `take_input` gave up.
    pub(crate) fn set_input(&mut self, ptr: *mut u8, cap: usize) {
        self.input_ptr = ptr;
        self.input_cap = cap;
    }

    /// The first `n` bytes of the input block are zlib's next input.
    pub(crate) fn input_ready(&mut self, n: usize) {
        self.strm.next_in = self.input_ptr;
        self.strm.avail_in = codes::stream_window(n.min(self.input_cap));
    }

    /// `png_zlib_inflate` with `Z_NO_FLUSH`: inflate into `out`. Returns the
    /// zlib code and the bytes written. The input pointer is the one
    /// `input_ready` set.
    ///
    /// # Safety
    /// `out` is valid for writes of `len` bytes, and nothing else uses them
    /// during the call.
    pub(crate) unsafe fn inflate_into(&mut self, out: *mut u8, len: usize) -> (c_int, usize) {
        // SAFETY: the caller's contract.
        unsafe { self.inflate_flush(out, len, Z_NO_FLUSH) }
    }

    /// `png_zlib_inflate` with the given flush mode.
    ///
    /// # Safety
    /// As `inflate_into`.
    pub(crate) unsafe fn inflate_flush(
        &mut self,
        out: *mut u8,
        len: usize,
        flush: c_int,
    ) -> (c_int, usize) {
        if self.start_check && self.strm.avail_in > 0 {
            // SAFETY: `next_in` points at `avail_in` readable bytes.
            let first = unsafe { self.strm.next_in.read() };
            if first >> 4 > 7 {
                self.strm.msg = c"invalid window size (libpng)".as_ptr();
                return (Z_DATA_ERROR, 0);
            }
            self.start_check = false;
        }
        // Verified (ZS1): at most zlib's `uInt`.
        let len = codes::stream_window(len);
        if !self.armed() {
            return (codes::Z_STREAM_ERROR, 0);
        }
        self.strm.next_out = out;
        self.strm.avail_out = len;
        // SAFETY: the stream is initialized where it still is, `next_in` and
        // `next_out` point at the lengths given, per the caller and
        // `input_ready`.
        let ret = unsafe { inflate(&raw mut self.strm, flush) };
        // Verified (ZS1): what zlib wrote of `len`, never more.
        let written = codes::stream_used(len, self.strm.avail_out);
        self.strm.next_out = std::ptr::null_mut();
        self.strm.avail_out = 0;
        (ret, written)
    }

    /// `png_inflate` with `finish` set: inflate all of `input`, a whole zlib
    /// stream, into at most `limit` bytes. With `out` the bytes are stored
    /// there (what does not fit is dropped); without it they are only
    /// counted, which is the first of upstream's two passes. Returns the zlib
    /// code (`Z_STREAM_END` when it all fitted), the bytes produced and the
    /// bytes of `input` used. The caller detaches the stream afterwards,
    /// since zlib still points into `input`.
    pub(crate) fn inflate_all(
        &mut self,
        input: &[u8],
        limit: usize,
        mut out: Option<&mut [u8]>,
    ) -> (c_int, usize, usize) {
        // SAFETY: `input` outlives the loop, and the caller detaches the
        // stream before `input` goes.
        unsafe { self.input_from(input.as_ptr(), input.len()) };
        // Verified (IN2): the total and the budget left make up `limit`
        // after every pass.
        let mut total = codes::InflateTotal::new(limit);
        let mut window = [0u8; 1024];
        loop {
            // Verified (IN1): the window, and Z_FINISH once it takes all
            // that is left.
            let (room, flush) = total.window(window.len());
            // SAFETY: `window` is writable for `room` bytes.
            let (ret, written) = unsafe { self.inflate_flush(window.as_mut_ptr(), room, flush) };
            let at = total.produced();
            // Verified (IN1, IN2): this call's bytes, within the window and
            // the budget, moved from the budget to the total.
            let w = total.step(room, written);
            if let Some(dst) = out.as_deref_mut().and_then(|o| o.get_mut(at..)) {
                let n = w.min(dst.len());
                dst[..n].copy_from_slice(&window[..n]);
            }
            if ret != codes::Z_OK {
                // Verified (ZS1): the input used, never more than given.
                let used = codes::input_used(input.len(), self.unconsumed());
                return (ret, total.produced(), used);
            }
        }
    }

    /// Make `bytes`, which stay valid while zlib uses them, the next input.
    ///
    /// # Safety
    /// `ptr` is valid for reads of `len` bytes until zlib has used them or
    /// the input is replaced.
    pub(crate) unsafe fn input_from(&mut self, ptr: *const u8, len: usize) {
        self.strm.next_in = ptr;
        self.strm.avail_in = codes::stream_window(len);
    }

    /// `png_zstream_error`, which keeps the message it sets: zlib's own if
    /// it left one, else the one for `ret`. A message already set stays,
    /// until the stream is claimed again.
    pub(crate) fn stream_error(&mut self, ret: c_int) {
        if self.strm.msg.is_null() {
            self.strm.msg = codes::message(ret).as_ptr();
        }
    }

    /// The message of the stream, as `png_zstream_error` left it.
    pub(crate) fn current_message(&self) -> &'static CStr {
        if self.strm.msg.is_null() {
            c""
        } else {
            // SAFETY: zlib's messages, and libpng's own, are static
            // NUL-terminated strings.
            unsafe { CStr::from_ptr(self.strm.msg) }
        }
    }

    /// `png_zstream_error`: zlib's own message if it left one, else the
    /// message for `ret`.
    pub(crate) fn message(&self, ret: c_int) -> &'static CStr {
        if self.strm.msg.is_null() {
            codes::message(ret)
        } else {
            // SAFETY: zlib's messages, and libpng's own, are static
            // NUL-terminated strings.
            unsafe { CStr::from_ptr(self.strm.msg) }
        }
    }
}

impl Drop for Inflater {
    fn drop(&mut self) {
        // `end_streams` has ended it where a hook can raise; this is for the
        // streams that never saw a hook.
        self.end();
    }
}

/// A deflate stream, for the image data and for compressed text. Like
/// `Inflater`, it stays where it was initialized.
pub(crate) struct Deflater {
    strm: ZStream,
    /// What the trampolines in `strm` know.
    ctx: ZCtx,
    /// Where `strm` was when `deflateInit2` ran.
    home: *const ZStream,
    initialized: bool,
}

/// What one `Deflater::step` did.
pub(crate) struct Step {
    pub(crate) ret: c_int,
    pub(crate) consumed: usize,
    pub(crate) produced: usize,
}

impl Deflater {
    /// A stream that allocates for `png`, which is NULL only in the tests.
    pub(crate) fn new(png: *const PngStruct) -> Deflater {
        Deflater {
            strm: stream(),
            ctx: ZCtx {
                png,
                notes: Notes::default(),
            },
            home: std::ptr::null(),
            initialized: false,
        }
    }

    fn armed(&mut self) -> bool {
        arm(&mut self.strm, &mut self.ctx, self.home, self.initialized)
    }

    /// The first warning the allocator left, for the caller to raise.
    #[cfg(test)]
    pub(crate) fn take_note(&mut self) -> Option<&'static CStr> {
        self.ctx.notes.take_first()
    }

    /// Every warning the allocator left, in order, for the caller to raise; none is left behind.
    fn take_notes(&mut self) -> Notes {
        std::mem::take(&mut self.ctx.notes)
    }

    /// End the stream, which calls the free hook for what zlib holds. The
    /// caller holds nothing that needs a drop.
    pub(crate) fn end(&mut self) {
        if self.initialized {
            let usable = self.armed();
            self.initialized = false;
            if usable {
                // SAFETY: the stream was initialized where it still is, and
                // is not used again until it is claimed afresh.
                unsafe { deflateEnd(&raw mut self.strm) };
            }
        }
    }

    /// The end of `png_deflate_claim`: start a stream with these
    /// parameters. Upstream compares the parameters with the previous ones
    /// through fields it never sets, so a stream that exists is always ended
    /// and made again; so is this one. Returns the zlib code. Ending and
    /// making call the hooks, so the caller holds nothing that needs a drop.
    pub(crate) fn claim(&mut self, p: &cg_libpng_core::wzlib::Params) -> c_int {
        self.end();
        self.strm.next_in = std::ptr::null();
        self.strm.avail_in = 0;
        self.strm.next_out = std::ptr::null_mut();
        self.strm.avail_out = 0;
        self.strm.msg = std::ptr::null();
        // SAFETY: `zlibVersion` returns a static string.
        let version = unsafe { zlibVersion() };
        let size = c_int::try_from(size_of::<ZStream>()).unwrap_or(0);
        self.initialized = false;
        let home: *mut ZStream = &raw mut self.strm;
        self.armed();
        // SAFETY: the z_stream is zeroed or was ended, `version` and `size`
        // describe the C struct.
        let ret = unsafe {
            deflateInit2_(
                home,
                p.level,
                p.method,
                p.window_bits,
                p.mem_level,
                p.strategy,
                version,
                size,
            )
        };
        if ret == codes::Z_OK {
            self.initialized = true;
            self.home = home;
        }
        ret
    }

    /// `deflate` over `input` into `out`, as `png_compress_IDAT` and
    /// `png_text_compress` drive it. A stream that was not claimed gives
    /// `Z_STREAM_ERROR`.
    pub(crate) fn step(&mut self, input: &[u8], out: &mut [u8], flush: c_int) -> Step {
        if !self.initialized || !self.armed() {
            return Step {
                ret: codes::Z_STREAM_ERROR,
                consumed: 0,
                produced: 0,
            };
        }
        // Verified (ZS1): the windows, at most zlib's `uInt`.
        let avail_in = codes::stream_window(input.len());
        let avail_out = codes::stream_window(out.len());
        self.strm.next_in = input.as_ptr();
        self.strm.avail_in = avail_in;
        self.strm.next_out = out.as_mut_ptr();
        self.strm.avail_out = avail_out;
        // SAFETY: the stream is initialized, and `next_in` and `next_out`
        // point at slices of the lengths set.
        let ret = unsafe { deflate(&raw mut self.strm, flush) };
        // Verified (ZS1): what zlib used of each window, never more.
        let consumed = codes::stream_used(avail_in, self.strm.avail_in);
        let produced = codes::stream_used(avail_out, self.strm.avail_out);
        self.strm.next_in = std::ptr::null();
        self.strm.avail_in = 0;
        self.strm.next_out = std::ptr::null_mut();
        self.strm.avail_out = 0;
        Step {
            ret,
            consumed,
            produced,
        }
    }

    /// `png_zstream_error`: zlib's own message if it left one, else the
    /// message for `ret`; kept until the stream is claimed again.
    pub(crate) fn error_message(&mut self, ret: c_int) -> &'static CStr {
        if self.strm.msg.is_null() {
            self.strm.msg = codes::message(ret).as_ptr();
        }
        // SAFETY: zlib's messages, and libpng's own, are static
        // NUL-terminated strings.
        unsafe { CStr::from_ptr(self.strm.msg) }
    }

    /// Set the stream's message to a static string (`zstream.msg = ...`).
    pub(crate) fn set_message(&mut self, message: &'static CStr) {
        self.strm.msg = message.as_ptr();
    }
}

impl Drop for Deflater {
    fn drop(&mut self) {
        // As for `Inflater`.
        self.end();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    thread_local! {
        static ZALLOCS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    /// Serves the first block and refuses every other.
    ///
    /// # Safety
    /// None: it calls `malloc` or returns NULL.
    unsafe extern "C-unwind" fn first_block_only(_png: *mut PngStruct, size: usize) -> *mut c_void {
        unsafe extern "C" {
            fn malloc(size: usize) -> *mut c_void;
        }
        let n = ZALLOCS.with(|c| {
            c.set(c.get() + 1);
            c.get()
        });
        if n == 1 {
            // SAFETY: a plain allocation.
            unsafe { malloc(size) }
        } else {
            std::ptr::null_mut()
        }
    }

    /// `free`.
    ///
    /// # Safety
    /// `block` is NULL or from `malloc`.
    unsafe extern "C-unwind" fn plain_free(_png: *mut PngStruct, block: *mut c_void) {
        unsafe extern "C" {
            fn free(block: *mut c_void);
        }
        // SAFETY: the caller's contract.
        unsafe { free(block) }
    }

    /// `deflateInit2` allocates its state, then four buffers it checks together (zlib's deflate.c): a hook that refuses the four leaves one "Out of memory" for each, as upstream's `png_zalloc` warns for each (`png_malloc_warn`), in order.
    #[test]
    fn every_refused_block_leaves_its_warning() {
        let mut png = Box::new(PngStruct::new(std::ptr::null_mut(), None, None));
        png.malloc_fn = Some(crate::call_out::App::<crate::state::MallocFn>::new(
            first_block_only,
        ));
        png.free_fn = Some(crate::call_out::App::<crate::state::FreeFn>::new(
            plain_free,
        ));
        ZALLOCS.with(|c| c.set(0));
        let mut z = Deflater::new(&raw const *png);
        let params = cg_libpng_core::wzlib::Params {
            level: 6,
            method: 8,
            window_bits: 15,
            mem_level: 8,
            strategy: 0,
        };
        assert_eq!(z.claim(&params), codes::Z_MEM_ERROR);
        assert_eq!(
            ZALLOCS.with(std::cell::Cell::get),
            5,
            "the state and four buffers"
        );
        let mut notes = std::vec::Vec::new();
        while let Some(n) = z.take_note() {
            notes.push(n);
        }
        assert_eq!(notes, [c"Out of memory"; 4]);
        z.end();
    }

    /// Leaves on the first warning, as a warning function that `longjmp`s does; the unit tests' stand-in is a `Raised` panic.
    ///
    /// # Safety
    /// None: it panics.
    unsafe extern "C-unwind" fn leave_on_warning(_png: *mut PngStruct, _message: *const c_char) {
        std::panic::panic_any(crate::testutil::Raised("left".into()));
    }

    /// A warning function that leaves on the first of a call's notes drops the rest: none is raised by a later call (review of PR #199, notes on 610871a, point 3).
    #[test]
    fn a_warning_that_leaves_drops_the_other_notes() {
        let mut png = Box::new(PngStruct::new(
            std::ptr::null_mut(),
            None,
            Some(crate::call_out::App::<crate::state::MessageFn>::new(
                leave_on_warning,
            )),
        ));
        png.malloc_fn = Some(crate::call_out::App::<crate::state::MallocFn>::new(
            first_block_only,
        ));
        png.free_fn = Some(crate::call_out::App::<crate::state::FreeFn>::new(
            plain_free,
        ));
        ZALLOCS.with(|c| c.set(0));
        let png_ptr: *mut PngStruct = &raw mut *png;
        let mut z = Deflater::new(png_ptr);
        let params = cg_libpng_core::wzlib::Params {
            level: 6,
            method: 8,
            window_bits: 15,
            mem_level: 8,
            strategy: 0,
        };
        assert_eq!(z.claim(&params), codes::Z_MEM_ERROR);
        png.write.deflater = Some(z);
        // SAFETY: `png_ptr` is live and nothing borrows it; nothing droppable is live in these frames but what the unwind drops.
        let outcome = crate::testutil::raising(|| unsafe { raise_deflater_note(png_ptr) });
        assert_eq!(outcome, Err("left".into()));
        let z = png.write.deflater.as_mut().unwrap();
        assert_eq!(z.take_note(), None, "no note is left for a later call");
        z.end();
    }

    /// "hello" as zlib compresses it.
    const HELLO: [u8; 13] = [
        0x78, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15,
    ];

    fn feed(z: &mut Inflater, data: &'static [u8]) {
        // SAFETY: `data` is static, so it outlives the stream's use of it.
        unsafe { z.input_from(data.as_ptr(), data.len()) };
    }

    /// `inflate_all` into a buffer of `limit` bytes: the code, the bytes and
    /// the input used.
    fn all(z: &mut Inflater, input: &[u8], limit: usize) -> (c_int, Vec<u8>, usize) {
        let mut out = vec![0u8; limit];
        let (ret, n, used) = z.inflate_all(input, limit, Some(&mut out));
        z.detach();
        out.truncate(n);
        (ret, out, used)
    }

    #[test]
    fn inflates_a_stream() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        feed(&mut z, &HELLO);
        let mut out = [0u8; 16];
        // SAFETY: `out` is writable for 16 bytes.
        let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), out.len()) };
        assert_eq!(ret, codes::Z_STREAM_END);
        assert_eq!(&out[..n], b"hello");
        assert!(z.needs_input());
    }

    #[test]
    fn stops_when_the_output_is_full_and_resumes() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        feed(&mut z, &HELLO);
        let mut out = [0u8; 2];
        // SAFETY: `out` is writable for 2 bytes.
        let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), 2) };
        assert_eq!((ret, n, &out[..]), (codes::Z_OK, 2, &b"he"[..]));
        // SAFETY: as above.
        let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), 2) };
        assert_eq!((ret, n, &out[..]), (codes::Z_OK, 2, &b"ll"[..]));
        // SAFETY: as above.
        let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), 2) };
        assert_eq!((ret, n, out[0]), (codes::Z_STREAM_END, 1, b'o'));
    }

    #[test]
    fn needs_more_input_when_the_stream_is_cut_short() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        feed(&mut z, &HELLO[..6]);
        let mut out = [0u8; 16];
        // SAFETY: `out` is writable for 16 bytes.
        let (ret, first) = unsafe { z.inflate_into(out.as_mut_ptr(), 16) };
        assert_eq!(ret, codes::Z_OK);
        assert!(z.needs_input());
        feed(&mut z, &HELLO[6..]);
        // SAFETY: `first <= 16`, so the offset stays inside `out`.
        let tail = unsafe { out.as_mut_ptr().add(first) };
        // SAFETY: the rest of `out` is writable.
        let (ret, second) = unsafe { z.inflate_into(tail, 16 - first) };
        assert_eq!(ret, codes::Z_STREAM_END);
        assert_eq!(&out[..first + second], b"hello");
    }

    #[test]
    fn a_window_size_zlib_would_not_accept_is_refused_first() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        feed(&mut z, &[0x88, 0x1c, 0, 0, 0]);
        let mut out = [0u8; 4];
        // SAFETY: `out` is writable for 4 bytes.
        let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), 4) };
        assert_eq!((ret, n), (Z_DATA_ERROR, 0));
        assert_eq!(z.message(ret), c"invalid window size (libpng)");
    }

    #[test]
    fn damaged_data_is_a_data_error_with_zlibs_message() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        feed(&mut z, &[0x78, 0x9c, 0xff, 0xff, 0xff, 0xff]);
        let mut out = [0u8; 16];
        // SAFETY: `out` is writable for 16 bytes.
        let (ret, _) = unsafe { z.inflate_into(out.as_mut_ptr(), 16) };
        assert_eq!(ret, Z_DATA_ERROR);
        assert!(!z.message(ret).to_bytes().is_empty());
    }

    #[test]
    fn a_second_claim_starts_a_new_stream() {
        let mut z = Inflater::new(std::ptr::null());
        for _ in 0..2 {
            assert_eq!(z.claim(), codes::Z_OK);
            feed(&mut z, &HELLO);
            let mut out = [0u8; 16];
            // SAFETY: `out` is writable for 16 bytes.
            let (ret, n) = unsafe { z.inflate_into(out.as_mut_ptr(), 16) };
            assert_eq!((ret, &out[..n]), (codes::Z_STREAM_END, &b"hello"[..]));
        }
    }

    #[test]
    fn inflate_all_fits_within_the_limit() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, used) = all(&mut z, &HELLO, 5);
        assert_eq!(
            (ret, &out[..], used),
            (codes::Z_STREAM_END, &b"hello"[..], 13)
        );
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, _) = all(&mut z, &HELLO, 100);
        assert_eq!((ret, &out[..]), (codes::Z_STREAM_END, &b"hello"[..]));
    }

    #[test]
    fn inflate_all_stops_at_the_limit() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, _) = all(&mut z, &HELLO, 4);
        assert_eq!(ret, codes::Z_BUF_ERROR);
        assert_eq!(&out[..], b"hell");
        assert_eq!(z.message(ret), c"truncated");
    }

    #[test]
    fn inflate_all_reports_a_truncated_stream_and_trailing_data() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, _) = all(&mut z, &HELLO[..8], 100);
        assert_eq!(ret, codes::Z_BUF_ERROR);
        assert_eq!(&out[..], b"hello");
        assert_eq!(z.claim(), codes::Z_OK);
        let mut longer = HELLO.to_vec();
        longer.extend_from_slice(&[1, 2, 3]);
        let (ret, _, used) = all(&mut z, &longer, 100);
        assert_eq!((ret, used), (codes::Z_STREAM_END, 13));
    }

    #[test]
    fn inflate_all_of_a_stream_that_expands_beyond_one_window() {
        // 3000 zeros, deflated by hand with a stored block per 1000.
        let mut raw = vec![0x78, 0x01];
        for block in 0..3u8 {
            raw.push(u8::from(block == 2));
            raw.extend_from_slice(&1000u16.to_le_bytes());
            raw.extend_from_slice(&(!1000u16).to_le_bytes());
            raw.extend_from_slice(&[7u8; 1000]);
        }
        let (mut a, mut b) = (1u32, 0u32);
        for _ in 0..3000 {
            a = (a + 7) % 65521;
            b = (b + a) % 65521;
        }
        raw.extend_from_slice(&((b << 16) | a).to_be_bytes());
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, used) = all(&mut z, &raw, 3000);
        assert_eq!(
            (ret, out.len(), used),
            (codes::Z_STREAM_END, 3000, raw.len())
        );
        assert!(out.iter().all(|&x| x == 7));
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, _) = all(&mut z, &raw, 2999);
        assert_eq!((ret, out.len()), (codes::Z_BUF_ERROR, 2999));
    }

    #[test]
    fn counting_pass_agrees_with_the_storing_pass() {
        let mut z = Inflater::new(std::ptr::null());
        assert_eq!(z.claim(), codes::Z_OK);
        let counted = z.inflate_all(&HELLO, 100, None);
        z.detach();
        assert_eq!(counted, (codes::Z_STREAM_END, 5, 13));
        assert_eq!(z.claim(), codes::Z_OK);
        let (ret, out, used) = all(&mut z, &HELLO, 100);
        assert_eq!((ret, out.len(), used), (counted.0, counted.1, counted.2));
        // Cut at the limit, both passes stop at the same byte.
        assert_eq!(z.claim(), codes::Z_OK);
        let counted = z.inflate_all(&HELLO, 3, None);
        z.detach();
        assert_eq!((counted.0, counted.1), (codes::Z_BUF_ERROR, 3));
    }

    #[test]
    fn a_message_for_a_code_zlib_left_none_for() {
        let z = Inflater::new(std::ptr::null());
        assert_eq!(z.message(codes::Z_BUF_ERROR), c"truncated");
    }
}

/// Test support: what this zlib allocates.
#[cfg(test)]
pub(crate) mod test_support {
    use super::*;

    /// The sizes of the blocks this zlib allocates for an inflate stream that
    /// has produced output (its state, and its window): a test that sees a raise
    /// leave a stream's memory behind can tell those blocks by size, which
    /// differs between zlib releases (7160 bytes of state in 1.3, 7176 in 1.4).
    pub(crate) fn inflate_block_sizes() -> std::vec::Vec<usize> {
        use std::cell::RefCell;
        thread_local! {
            static SIZES: RefCell<std::vec::Vec<usize>> = const { RefCell::new(std::vec::Vec::new()) };
        }
        unsafe extern "C" {
            fn calloc(n: usize, size: usize) -> *mut c_void;
            fn free(p: *mut c_void);
        }
        /// zlib's allocator: records the size, then `calloc`.
        ///
        /// # Safety
        /// Called by zlib, as a `zalloc`.
        unsafe extern "C" fn record(_: *mut c_void, items: c_uint, size: c_uint) -> *mut c_void {
            crate::guard::guard(|| {
                let n = usize::try_from(u64::from(items) * u64::from(size)).unwrap_or(usize::MAX);
                SIZES.with(|s| s.borrow_mut().push(n));
                // SAFETY: `calloc` of a size zlib asked for.
                unsafe { calloc(1, n) }
            })
        }
        /// zlib's free.
        ///
        /// # Safety
        /// `p` is NULL or a block `record` returned.
        unsafe extern "C" fn release(_: *mut c_void, p: *mut c_void) {
            // SAFETY: `p` is NULL or from `calloc`, per the contract.
            crate::guard::guard(|| unsafe { free(p) })
        }
        SIZES.with(|s| s.borrow_mut().clear());
        // zlib's compression of "hello".
        let input = [
            0x78u8, 0x9c, 0xcb, 0x48, 0xcd, 0xc9, 0xc9, 0x07, 0x00, 0x06, 0x2c, 0x02, 0x15,
        ];
        let mut out = [0u8; 16];
        let mut strm = ZStream {
            next_in: input.as_ptr(),
            avail_in: c_uint::try_from(input.len()).unwrap_or(0),
            total_in: 0,
            next_out: out.as_mut_ptr(),
            avail_out: c_uint::try_from(out.len()).unwrap_or(0),
            total_out: 0,
            msg: std::ptr::null(),
            state: std::ptr::null_mut(),
            zalloc: Some(record),
            zfree: Some(release),
            opaque: std::ptr::null_mut(),
            data_type: 0,
            adler: 0,
            reserved: 0,
        };
        let stream_size = c_int::try_from(size_of::<ZStream>()).unwrap_or(0);
        // SAFETY: zlib's version string, static.
        let version = unsafe { zlibVersion() };
        // SAFETY: `strm` is a z_stream with our allocator, its buffers live.
        unsafe { inflateInit2_(&mut strm, 15, version, stream_size) };
        // SAFETY: as above, after `inflateInit2_`.
        unsafe { inflate(&mut strm, 4) };
        // SAFETY: as above; the stream ends here.
        unsafe { inflateEnd(&mut strm) };
        SIZES.with(|s| s.borrow().clone())
    }
}
