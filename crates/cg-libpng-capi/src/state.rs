//! The `png_struct` and `png_info` the application holds pointers to. The
//! headers declare both opaque, so their layout is ours.

use std::ffi::{c_char, c_int, c_void};

use cg_libpng_core::crc;
use cg_libpng_core::dispatch::Seen;
use cg_libpng_core::ihdr::Ihdr;
use cg_libpng_core::info::{Chromaticities, Color8, Color16, Working};
use cg_libpng_core::interlace::{PIECES, Piece};
use cg_libpng_core::read::RowReader;
use cg_libpng_core::report;
use cg_libpng_core::stored::{KeepPolicy, Raw, UnknownChunk};

use crate::call_out::App;
use crate::chunk_mem::ChunkBuf;
use crate::row_mem::RowBufs;
use crate::wbuf_mem::Block;
use crate::zlib::{Deflater, Inflater};

/// `png_error_ptr`: the application's error and warning callbacks.
pub(crate) type MessageFn = unsafe extern "C-unwind" fn(*mut PngStruct, *const c_char);

/// `png_malloc_ptr`: the application's allocator. `alloc::alloc_base` calls
/// it.
pub(crate) type MallocFn = unsafe extern "C-unwind" fn(*mut PngStruct, usize) -> *mut c_void;

/// `png_free_ptr`: the application's `free`; see `MallocFn`.
pub(crate) type FreeFn = unsafe extern "C-unwind" fn(*mut PngStruct, *mut c_void);

/// `png_longjmp_ptr`: the application's `longjmp`, which never returns.
pub(crate) type LongjmpFn = unsafe extern "C-unwind" fn(*mut c_void, c_int) -> !;

/// `png_user_chunk_ptr`: the application's handler for unknown chunks.
pub(crate) type UserChunkFn =
    unsafe extern "C-unwind" fn(*mut PngStruct, *mut UnknownChunk) -> c_int;

/// `png_read_status_ptr` and `png_write_status_ptr`: called after each row.
pub(crate) type RowStatusFn = unsafe extern "C-unwind" fn(*mut PngStruct, u32, c_int);

/// `png_user_transform_ptr`: the application's per-row transform. The row
/// info is opaque here until the read and write paths build it.
pub(crate) type UserTransformFn = unsafe extern "C-unwind" fn(*mut PngStruct, *mut c_void, *mut u8);

/// `png_struct`'s `transformations` bits that the registration functions set.
pub(crate) mod transform {
    pub(crate) const USER_TRANSFORM: u32 = 0x0010_0000;
}

/// A pointer the application keeps for its callbacks; the default is NULL.
#[derive(Clone, Copy)]
pub(crate) struct UserPtr(pub(crate) *mut c_void);

impl Default for UserPtr {
    fn default() -> Self {
        UserPtr(std::ptr::null_mut())
    }
}

/// Settings and hooks the application gives before reading or writing, which
/// the read and write paths act on.
// The paths that read most of these are not written yet.
#[allow(dead_code)]
#[derive(Default)]
pub(crate) struct Pending {
    pub(crate) read_row_fn: Option<App<RowStatusFn>>,
    pub(crate) write_row_fn: Option<App<RowStatusFn>>,
    pub(crate) read_user_transform_fn: Option<App<UserTransformFn>>,
    pub(crate) write_user_transform_fn: Option<App<UserTransformFn>>,
    pub(crate) transformations: u32,
    /// `png_struct::shift`: the significant bits `png_set_shift` was given.
    pub(crate) shift: Color8,
    /// `png_set_gamma`, as fixed point.
    pub(crate) file_gamma: i32,
    pub(crate) screen_gamma: i32,
    pub(crate) zlib_text_strategy: i32,
    /// `png_set_user_transform_info`: the pointer, and the depth and channels
    /// of the pixels the user transform makes (0 for no change).
    pub(crate) user_transform_ptr: UserPtr,
    pub(crate) user_transform_depth: u8,
    pub(crate) user_transform_channels: u8,
    /// `png_set_background` (and `png_set_alpha_mode`, which composes on
    /// black): the colour, its gamma and what the gamma means
    /// (`PNG_BACKGROUND_GAMMA_*`).
    pub(crate) background: Color16,
    pub(crate) background_gamma: i32,
    pub(crate) background_gamma_type: u8,
    /// `png_struct::default_gamma`, from `png_set_alpha_mode`.
    pub(crate) default_gamma: i32,
    /// `PNG_FLAG_OPTIMIZE_ALPHA`.
    pub(crate) optimize_alpha: bool,
    /// `png_struct::rgb_to_gray_red_coeff` and `_green_coeff` (of 32768), and
    /// whether `png_set_rgb_to_gray` set them.
    pub(crate) rgb_to_gray_red: u16,
    pub(crate) rgb_to_gray_green: u16,
    pub(crate) rgb_to_gray_set: bool,
    /// `png_set_filler` on a read struct: the filler sample, and whether it
    /// goes after the pixel (`PNG_FLAG_FILLER_AFTER`).
    pub(crate) filler: u16,
    pub(crate) filler_after: bool,
    /// The image is interlaced (set from the IHDR).
    pub(crate) interlaced: bool,
    /// `PNG_FLAG_ROW_INIT`: row processing has started, so transforms can no
    /// longer be requested.
    pub(crate) row_init: bool,
    /// `PNG_FLAG_DETECT_UNINITIALIZED`.
    pub(crate) detect_uninitialized: bool,
}

/// `png_get_io_state`'s values.
pub(crate) mod io {
    pub(crate) const READING: u32 = 0x0001;
    pub(crate) const WRITING: u32 = 0x0002;
    pub(crate) const SIGNATURE: u32 = 0x0010;
    pub(crate) const CHUNK_HDR: u32 = 0x0020;
    pub(crate) const CHUNK_DATA: u32 = 0x0040;
    pub(crate) const CHUNK_CRC: u32 = 0x0080;
}

/// `png_struct`'s `mode` bits.
pub(crate) mod mode {
    pub(crate) const HAVE_IHDR: u32 = 0x01;
    pub(crate) const HAVE_PLTE: u32 = 0x02;
    pub(crate) const HAVE_IDAT: u32 = 0x04;
    pub(crate) const AFTER_IDAT: u32 = 0x08;
    pub(crate) const HAVE_IEND: u32 = 0x10;
    pub(crate) const WROTE_INFO_BEFORE_PLTE: u32 = 0x100;
    pub(crate) const WROTE_TIME: u32 = 0x200;
    pub(crate) const HAVE_SIGNATURE: u32 = 0x1000;
    pub(crate) const HAVE_CHUNK_AFTER_IDAT: u32 = 0x2000;
    pub(crate) const WROTE_EXIF: u32 = 0x4000;
    pub(crate) const IS_READ: u32 = 0x8000;
}

/// `png_progressive_info_ptr` and `png_progressive_end_ptr`.
pub(crate) type InfoFn = unsafe extern "C-unwind" fn(*mut PngStruct, *mut PngInfo);
/// `png_progressive_row_ptr`.
pub(crate) type RowFn = unsafe extern "C-unwind" fn(*mut PngStruct, *mut u8, u32, c_int);

/// What a progressive reader keeps between calls of `png_process_data`.
pub(crate) struct PushState {
    /// `process_mode`.
    pub(crate) mode: u8,
    /// `push_length`: the length of the chunk being read.
    pub(crate) length: u32,
    /// `save_buffer`: a block from the hooks (`len` is its size) holding the
    /// bytes pushed and not used yet, from `save_pos` to `save_len`.
    pub(crate) save: Raw<u8>,
    pub(crate) save_len: usize,
    pub(crate) save_pos: usize,
    /// While `process_idat_data` reads from the save buffer, zlib points
    /// into this block: it must not move or go back to the hooks, whatever
    /// a row callback does (a pause that saves). NULL when nothing reads.
    pub(crate) pinned: *const u8,
    /// The pinned block, replaced meanwhile, kept to be freed once nothing
    /// reads it.
    pub(crate) retired: Raw<u8>,
    /// What is left of the application's buffer, valid only during
    /// `png_process_data`.
    pub(crate) current: *const u8,
    pub(crate) current_len: usize,
    /// `buffer_size`: bytes saved and pending together.
    pub(crate) buffer_size: usize,
    pub(crate) info_fn: Option<App<InfoFn>>,
    pub(crate) row_fn: Option<App<RowFn>>,
    pub(crate) end_fn: Option<App<InfoFn>>,
    /// Bytes of the row buffer zlib has filled (upstream's `next_out`).
    pub(crate) row_have: usize,
    /// `png_set_progressive_read_fn` was called.
    pub(crate) active: bool,
}

impl Default for PushState {
    fn default() -> Self {
        PushState {
            mode: 0,
            length: 0,
            save: Raw::NONE,
            save_len: 0,
            save_pos: 0,
            pinned: std::ptr::null(),
            retired: Raw::NONE,
            current: std::ptr::null(),
            current_len: 0,
            buffer_size: 0,
            info_fn: None,
            row_fn: None,
            end_fn: None,
            row_have: 0,
            active: false,
        }
    }
}

/// What a read struct keeps while it reads a stream.
pub(crate) struct ReadState {
    /// The running CRC of the chunk being read (`png_struct::crc`).
    pub(crate) crc: u32,
    /// Bytes of the current IDAT chunk not yet read.
    pub(crate) idat_size: u32,
    /// How much of an IDAT chunk is read at a time (`IDAT_read_size`).
    pub(crate) idat_read_size: u32,
    pub(crate) inflater: Option<Inflater>,
    /// The inflate stream belongs to the IDAT data (`zowner == png_IDAT`).
    pub(crate) zstream_claimed: bool,
    /// The zlib stream of the IDAT data has ended (`PNG_FLAG_ZSTREAM_ENDED`).
    pub(crate) zstream_ended: bool,
    /// The IHDR the stream gave (`png_struct`'s width, color_type, ...).
    pub(crate) image: Option<Ihdr>,
    /// The chunks read so far, for the duplicate check.
    pub(crate) seen: Seen,
    /// `png_struct::chunk_gamma`: the gamma the chunks gave, by the PNGv3
    /// order of precedence; 0 when none did.
    pub(crate) chunk_gamma: i32,
    /// `png_struct::sig_bit`: the significant bits the sBIT chunk gave.
    pub(crate) sig_bit: Color8,
    /// `png_struct::chromaticities`, from a cHRM chunk when no mDCV came
    /// first; only the RGB to gray coefficients use them.
    pub(crate) chromaticities: Option<Chromaticities>,
    /// `png_struct::palette_lookup` (the 32768 entry cube, empty for none)
    /// and `quantize_index` (256 entries, empty for none).
    pub(crate) palette_lookup: Raw<u8>,
    pub(crate) quantize_index: Raw<u8>,
    /// Each palette index's alpha for the palette expansion:
    /// `transform::alpha_table` of `working.trans_alpha` and
    /// `working.num_trans`, rebuilt by `transforms::refresh_alpha_table`
    /// wherever either changes (#673).
    pub(crate) alpha_table: [u8; 256],
    /// `png_struct::rgb_to_gray_status`: a non-gray pixel was found.
    pub(crate) rgb_to_gray_status: u8,
    /// `png_struct::background_1`: the background at gamma 1.0, and
    /// whether `PNG_BACKGROUND_IS_GRAY` is set.
    pub(crate) background_1: Color16,
    pub(crate) background_is_gray: bool,
    /// The tables to and from linear light, for composing and encoding alpha.
    pub(crate) gamma_to_1: Raw<u8>,
    pub(crate) gamma_from_1: Raw<u8>,
    pub(crate) gamma_16_to_1: Raw<u16>,
    pub(crate) gamma_16_from_1: Raw<u16>,
    /// `png_struct::gamma_table` (empty for none), `gamma_16_table`
    /// (`gamma_shift` says how it is indexed).
    pub(crate) gamma_table: Raw<u8>,
    pub(crate) gamma_16_table: Raw<u16>,
    pub(crate) gamma_shift: u32,
    /// `png_struct::trans_color` for a gray or RGB image with tRNS.
    pub(crate) trans_color: Color16,
    /// `png_struct::sig_bytes`: signature bytes the application has read.
    pub(crate) sig_bytes: u8,
    /// `png_struct::read_buffer`: room for a whole chunk's data.
    pub(crate) chunk_buf: ChunkBuf,
    /// Room for the entries of an sPLT chunk while it is stored.
    pub(crate) scratch: ChunkBuf,
    /// `png_struct::unknown_chunk`: the unknown chunk being handled, and
    /// the data it points to.
    pub(crate) unknown_chunk: UnknownChunk,
    pub(crate) unknown_buf: ChunkBuf,
    /// `png_struct::num_palette_max`: the largest palette index in the
    /// image data so far, -1 when the check is off.
    pub(crate) num_palette_max: i32,
    /// `png_struct::info_rowbytes`: the row size `png_read_update_info`
    /// reported, 0 before it did.
    pub(crate) info_rowbytes: usize,
    /// The row state, once `png_read_start_row` has made it.
    pub(crate) rows: Option<RowReader>,
    /// The buffers `rows` works in; the fence allocates them (design 5.5).
    pub(crate) bufs: RowBufs,
    /// The pieces of a row combine `pngrs_combine` applies at a time
    /// (rows.rs, `combine`), kept here so that no call clears a new array.
    pub(crate) combine_batch: [Piece; PIECES],
}

/// An empty piece, for `ReadState::combine_batch` before its first combine.
const NO_PIECE: Piece = Piece {
    at: 0,
    len: 0,
    mask: 0,
};

impl ReadState {
    fn new() -> ReadState {
        ReadState {
            crc: 0,
            idat_size: 0,
            // PNG_IDAT_READ_SIZE
            idat_read_size: 8192,
            inflater: None,
            zstream_claimed: false,
            zstream_ended: false,
            rows: None,
            bufs: RowBufs::NONE,
            combine_batch: [NO_PIECE; PIECES],
            info_rowbytes: 0,
            sig_bit: Color8::default(),
            chromaticities: None,
            palette_lookup: Raw::NONE,
            quantize_index: Raw::NONE,
            alpha_table: [0xff; 256],
            rgb_to_gray_status: 0,
            background_1: Color16::default(),
            background_is_gray: false,
            gamma_to_1: Raw::NONE,
            gamma_from_1: Raw::NONE,
            gamma_16_to_1: Raw::NONE,
            gamma_16_from_1: Raw::NONE,
            gamma_table: Raw::NONE,
            gamma_16_table: Raw::NONE,
            gamma_shift: 0,
            num_palette_max: 0,
            image: None,
            seen: Seen::empty(),
            chunk_gamma: 0,
            trans_color: Color16::default(),
            sig_bytes: 0,
            chunk_buf: ChunkBuf::NONE,
            scratch: ChunkBuf::NONE,
            unknown_chunk: UnknownChunk {
                pad_end: [0; 7],
                pad_name: [0; 3],
                name: [0; 5],
                data: std::ptr::null_mut(),
                size: 0,
                location: 0,
            },
            unknown_buf: ChunkBuf::NONE,
        }
    }
}

/// What a write struct keeps while it writes a stream.
pub(crate) struct WriteState {
    /// The running CRC of the chunk being written (`png_struct::crc`).
    pub(crate) crc: u32,
    /// The compressor, made at the first claim.
    pub(crate) deflater: Option<Deflater>,
    /// `png_struct::zowner`: the chunk name that holds the compressor, 0
    /// when none does.
    pub(crate) zowner: u32,
    /// `png_struct::zbuffer_size`: the size of the IDAT chunks.
    pub(crate) zbuffer_size: usize,
    /// The IDAT output waiting for a full chunk, `zbuffer_size` bytes of
    /// room of which `zfill` are used.
    pub(crate) zbuffer: Block,
    pub(crate) zfill: usize,
    /// The compressed data of a text chunk, in hook-served pieces of
    /// `zbuffer_size` linked from `pieces_head` as upstream keeps it
    /// (`compressed_len` bytes in all). See `wbuf_mem`.
    pub(crate) pieces_head: *mut u8,
    pub(crate) pieces_tail: *mut u8,
    pub(crate) compressed_len: usize,
    /// The pieces of the chunks being written, each chunk's chain in front
    /// of the one it interrupted: a write callback may write a compressed
    /// chunk of its own, which must not free the outer chunk's pieces.
    /// Each chunk frees its chain when it is written; a raise leaves the
    /// chains for the destroy (`wbuf_mem::detach_pieces`).
    pub(crate) pieces_writing: *mut u8,
    /// The row after filtering, with its filter byte, and the filter's
    /// output.
    pub(crate) filtered: Block,
    /// The image the IHDR gave and what follows from it.
    pub(crate) image: Option<Ihdr>,
    pub(crate) channels: u8,
    pub(crate) pixel_depth: u8,
    pub(crate) rowbytes: usize,
    /// What the application's rows look like (`usr_*`).
    pub(crate) usr_width: u32,
    pub(crate) usr_bit_depth: u8,
    pub(crate) usr_channels: u8,
    pub(crate) row_number: u32,
    pub(crate) pass: usize,
    pub(crate) num_rows: u32,
    /// `png_struct::do_filter`.
    pub(crate) do_filter: u8,
    /// The row being built, with its filter byte; and the previous one when
    /// a filter needs it (empty otherwise).
    pub(crate) row_buf: Block,
    pub(crate) prev_row: Block,
    /// Whether `png_write_start_row` has run.
    pub(crate) started: bool,
    pub(crate) num_palette_max: i32,
    /// `PNG_FLAG_FILLER_AFTER`.
    pub(crate) filler_after: bool,
    /// The compression parameters (`png_set_compression_*`).
    pub(crate) level: i32,
    pub(crate) mem_level: i32,
    pub(crate) window_bits: i32,
    pub(crate) method: i32,
    pub(crate) text_level: i32,
    pub(crate) text_mem_level: i32,
    pub(crate) text_window_bits: i32,
    pub(crate) text_method: i32,
    /// `png_set_compression_strategy`: the strategy for the image data, when
    /// the application chose one (`PNG_FLAG_ZLIB_CUSTOM_STRATEGY`).
    pub(crate) strategy: Option<i32>,
    /// `png_set_flush`: rows between flushes, 0 for none; and the rows since
    /// the last flush.
    pub(crate) flush_dist: u32,
    pub(crate) flush_rows: u32,
}

impl WriteState {
    fn new() -> WriteState {
        WriteState {
            crc: 0,
            deflater: None,
            zowner: 0,
            // PNG_ZBUF_SIZE
            zbuffer_size: 8192,
            zbuffer: Block::NONE,
            zfill: 0,
            pieces_head: std::ptr::null_mut(),
            pieces_tail: std::ptr::null_mut(),
            pieces_writing: std::ptr::null_mut(),
            compressed_len: 0,
            filtered: Block::NONE,
            image: None,
            channels: 0,
            pixel_depth: 0,
            rowbytes: 0,
            usr_width: 0,
            usr_bit_depth: 0,
            usr_channels: 0,
            row_number: 0,
            pass: 0,
            num_rows: 0,
            do_filter: 0,
            row_buf: Block::NONE,
            prev_row: Block::NONE,
            started: false,
            num_palette_max: 0,
            filler_after: false,
            level: -1,
            mem_level: 8,
            window_bits: 15,
            method: 8,
            text_level: -1,
            text_mem_level: 8,
            text_window_bits: 15,
            text_method: 8,
            strategy: None,
            flush_dist: 0,
            flush_rows: 0,
        }
    }
}

/// `png_rw_ptr`: the application's read or write callback.
pub(crate) type RwFn = unsafe extern "C-unwind" fn(*mut PngStruct, *mut u8, usize);

/// `png_flush_ptr`: the application's flush callback.
pub(crate) type FlushFn = unsafe extern "C-unwind" fn(*mut PngStruct);

/// An I/O callback slot. `Default` is upstream's stdio function, which
/// treats `io_ptr` as a `FILE *`; the read and write paths run it.
#[derive(Clone, Copy)]
pub(crate) enum Hook<F> {
    Unset,
    Default,
    User(F),
    /// The simplified API's read from a memory buffer, `png_image_memory_read`
    /// (`simplified::memory_read`), dispatched in Rust.
    Memory,
}

impl<F> Hook<F> {
    pub(crate) fn is_set(&self) -> bool {
        !matches!(self, Hook::Unset)
    }
}

/// `sizeof(jmp_buf)` in glibc, the C library the supported builds run on.
/// libpng returns a buffer it holds itself when the application's `jmp_buf`
/// is no larger than its own, and `png_set_longjmp_fn` compares later sizes
/// against this value (tests/abi/smoke.c checks it against the compiler's).
#[cfg(target_arch = "x86_64")]
pub(crate) const JMP_BUF_LOCAL: usize = 200;
#[cfg(target_arch = "aarch64")]
pub(crate) const JMP_BUF_LOCAL: usize = 312;

/// The words of `png_struct::jmp_buf_local`.
pub(crate) const JMP_BUF_WORDS: usize = JMP_BUF_LOCAL.div_ceil(size_of::<u64>());

/// What the application holds as `png_structp`.
pub(crate) struct PngStruct {
    pub(crate) error_ptr: *mut c_void,
    pub(crate) error_fn: Option<App<MessageFn>>,
    pub(crate) warning_fn: Option<App<MessageFn>>,
    /// The `jmp_buf` the application calls `setjmp` on: this one when its
    /// size fits `JMP_BUF_LOCAL` (`png_struct::jmp_buf_local`), else a block
    /// from the hooks. The struct itself is only 8-aligned, as the hooks
    /// promise, so the local one is words of 8 bytes, which is the
    /// alignment of glibc's `jmp_buf` on both targets.
    pub(crate) jmp_buf_local: [u64; JMP_BUF_WORDS],
    pub(crate) jmp_buf_big: Raw<u128>,
    /// Whether `png_set_longjmp_fn` has chosen one of the two.
    pub(crate) jmp_buf_set: bool,
    /// 0 when the application's size fitted in `JMP_BUF_LOCAL`, as upstream
    /// records it; otherwise the size that was asked for.
    pub(crate) jmp_buf_size: usize,
    pub(crate) longjmp_fn: Option<App<LongjmpFn>>,
    /// The last error message the library formatted itself (a chunk's name
    /// and text, a fixed-point overflow), NUL-terminated: the error function
    /// gets a pointer to it, which stays valid after the function jumps
    /// (ABI-017).
    pub(crate) error_text: [u8; report::CAPACITY],
    /// An internal struct of the simplified API: `fail` jumps to the setjmp
    /// of `png_image_*` (csrc/safe_execute.c) instead of calling an error
    /// function.
    pub(crate) unwind_errors: bool,
    pub(crate) benign_errors_warn: bool,
    pub(crate) app_warnings_warn: bool,
    pub(crate) app_errors_warn: bool,
    pub(crate) io_ptr: *mut c_void,
    /// `png_get_mem_ptr`: what the application gave for its memory hooks.
    pub(crate) mem_ptr: *mut c_void,
    pub(crate) malloc_fn: Option<App<MallocFn>>,
    pub(crate) free_fn: Option<App<FreeFn>>,
    pub(crate) read_fn: Hook<App<RwFn>>,
    pub(crate) write_fn: Hook<App<RwFn>>,
    pub(crate) flush_fn: Hook<App<FlushFn>>,
    /// `png_set_user_limits`, `png_set_chunk_cache_max` and
    /// `png_set_chunk_malloc_max`; the defaults are upstream's.
    pub(crate) width_max: u32,
    pub(crate) height_max: u32,
    pub(crate) chunk_cache_max: u32,
    pub(crate) chunk_malloc_max: usize,
    pub(crate) crc_critical: crc::Critical,
    pub(crate) crc_ancillary: crc::Ancillary,
    /// `png_permit_mng_features`' mask.
    pub(crate) mng_features_permitted: u32,
    /// `png_set_option`: two bits for each even option number.
    pub(crate) options: u32,
    /// `png_get_io_state`: what the last read or write was.
    pub(crate) io_state: u32,
    /// `png_struct::time_buffer`: where `png_convert_to_rfc1123` writes.
    pub(crate) time_buffer: [u8; 29],
    /// The decoder's own palette and transparency; `png_get_valid` reports
    /// tRNS only when it holds some entries.
    pub(crate) working: Working,
    /// `png_struct`'s `mode`: what has been read or written so far
    /// (`mode::*`).
    pub(crate) mode: u32,
    /// `png_set_keep_unknown_chunks`.
    pub(crate) keep: KeepPolicy,
    pub(crate) pending: Pending,
    pub(crate) read: ReadState,
    pub(crate) push: PushState,
    pub(crate) write: WriteState,
    /// `png_set_read_user_chunk_fn`.
    pub(crate) user_chunk_ptr: *mut c_void,
    pub(crate) read_user_chunk_fn: Option<App<UserChunkFn>>,
    /// The name of the chunk being handled, which prefixes chunk messages.
    pub(crate) chunk_name: u32,
}

impl PngStruct {
    /// A read struct, else a write struct (`PNG_IS_READ_STRUCT`).
    pub(crate) fn is_read(&self) -> bool {
        self.mode & mode::IS_READ != 0
    }

    pub(crate) fn new(
        error_ptr: *mut c_void,
        error_fn: Option<App<MessageFn>>,
        warning_fn: Option<App<MessageFn>>,
    ) -> Self {
        PngStruct {
            error_ptr,
            error_fn,
            warning_fn,
            jmp_buf_local: [0; JMP_BUF_WORDS],
            jmp_buf_big: Raw::NONE,
            jmp_buf_set: false,
            jmp_buf_size: 0,
            longjmp_fn: None,
            error_text: [0; report::CAPACITY],
            unwind_errors: false,
            benign_errors_warn: false,
            app_warnings_warn: false,
            app_errors_warn: false,
            io_ptr: std::ptr::null_mut(),
            mem_ptr: std::ptr::null_mut(),
            malloc_fn: None,
            free_fn: None,
            read_fn: Hook::Unset,
            write_fn: Hook::Unset,
            flush_fn: Hook::Unset,
            width_max: 1_000_000,
            height_max: 1_000_000,
            chunk_cache_max: 1000,
            chunk_malloc_max: 8_000_000,
            crc_critical: crc::Critical::default(),
            crc_ancillary: crc::Ancillary::default(),
            mng_features_permitted: 0,
            options: 0,
            io_state: 0,
            time_buffer: [0; 29],
            working: Working::default(),
            mode: 0,
            keep: KeepPolicy::default(),
            pending: Pending::default(),
            read: ReadState::new(),
            push: PushState::default(),
            write: WriteState::new(),
            user_chunk_ptr: std::ptr::null_mut(),
            read_user_chunk_fn: None,
            chunk_name: 0,
        }
    }
}

/// What the application holds as `png_infop`: the core's info model.
pub(crate) use cg_libpng_core::info::Info as PngInfo;
