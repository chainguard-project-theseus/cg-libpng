//! Reading the chunks before the image data: the signature, `png_read_info`
//! and the handlers of the chunks that fill a `png_info`.
//!
//! Upstream: `png_read_sig` and the `png_handle_*` functions in pngrutil.c
//! and `png_read_info` in pngread.c.
//!
//! The handlers call the public setters, as upstream's do, so an
//! application's replacement of a warning or error handler sees the same
//! messages. Like the functions in read.rs they hold no value that needs
//! dropping when they call a callback or raise an error. The handlers take
//! raw pointers to a png_struct and png_info that the callers have checked
//! to be live.

use std::ffi::{CStr, c_char, c_int};

use cg_libpng_core::chunkdata::{
    self, AfterUser, Cache, Image, Invalid, ItxtBody, KEEP_AS_DEFAULT, KEEP_NEVER, Store, Trns,
};
use cg_libpng_core::dispatch::{self, Handled, IdatGate, Known, PlteRead, Verdict};
use cg_libpng_core::getval::{self, SigVerdict};
use cg_libpng_core::icc::{self, Complaint, IccpHead, Scan};
use cg_libpng_core::info::{self, Chromaticities, Color, Color16, MAX_PALETTE_LENGTH};
use cg_libpng_core::stored::{Splt, SpltEntry, Text, UnknownChunk};
use cg_libpng_core::zlib::{self, Z_MEM_ERROR, Z_OK};

use crate::arrays::RawExt;
use crate::blobs::{Bytes, steal_iccp};
use crate::calibration::{png_set_pCAL, set_text as set_scal_text};
use crate::chunk_mem::{
    ChunkBuf, Slot, chunk_buf, free_slot, fresh_slot, fresh_unknown_block, read_unknown_block,
};
use crate::chunks::{
    png_set_PLTE, png_set_bKGD, png_set_hIST, png_set_oFFs, png_set_pHYs, png_set_sBIT,
    png_set_tIME, png_set_tRNS,
};
use crate::color::{
    png_set_cHRM_fixed, png_set_cICP, png_set_cLLI_fixed, png_set_gAMA_fixed, png_set_mDCV_fixed,
    png_set_sRGB,
};
use crate::data_chunks::{png_set_eXIf_1, png_set_sPLT, png_set_unknown_chunks, set_text_2};
use crate::error::{
    app_warning, benign_error, chunk_benign_error, chunk_error, chunk_warning, fail, raise_warning,
};
use crate::guard::guard;
use crate::header::png_set_IHDR;
use crate::keep::for_chunk;
use crate::read::{IDAT, crc_finish, crc_finish_critical, crc_read, read_chunk_header, read_data};
use crate::state::{PngInfo, PngStruct, io, mode};
use crate::util::with;

const IEND: u32 = u32::from_be_bytes(*b"IEND");
const IHDR: u32 = u32::from_be_bytes(*b"IHDR");
const PLTE: u32 = u32::from_be_bytes(*b"PLTE");

/// A png_struct known to be live and a read struct, for the short field
/// accesses the handlers make. The reference lives only inside `get`, so
/// none is held across a callback.
#[derive(Clone, Copy)]
struct Png(*mut PngStruct);

impl Png {
    fn get<R>(self, f: impl FnOnce(&mut PngStruct) -> R) -> R {
        // SAFETY: handlers are called with a live png_struct, and `f` makes
        // no callback.
        unsafe { with(self.0, f) }
    }

    /// The facts about the image the chunk parsers need.
    fn image(self) -> Image {
        self.get(|p| {
            let ihdr = p.read.image.unwrap_or_default();
            Image {
                color_type: ihdr.color_type,
                bit_depth: ihdr.bit_depth,
                channels: ihdr.channels(),
                have_plte: p.mode & mode::HAVE_PLTE != 0,
                num_palette: p.working.num_palette,
            }
        })
    }

    /// Read `n` bytes of the chunk into `buf`, through the CRC.
    fn read(self, buf: &mut [u8]) {
        // SAFETY: `buf` is valid for `buf.len()` bytes of writes.
        unsafe { crc_read(self.0, buf.as_mut_ptr(), buf.len()) };
    }

    /// `png_read_buffer`: room for `n` bytes of the chunk, which only
    /// grows; None when the allocator refuses or `n` is over the limit.
    fn buffer(self, n: usize) -> Option<*mut u8> {
        // Verified (ML1): the block is within the application's limit.
        if !chunkdata::within_limit(n, self.get(|p| p.chunk_malloc_max)) {
            return None;
        }
        // The old block is freed through the hook, which may raise.
        // SAFETY: `self` is a live read struct and the handlers hold no
        // value that needs a drop at a call of this.
        let block = unsafe { chunk_buf(self.0, n) };
        (!block.is_null()).then_some(block)
    }

    /// `png_crc_finish`: true when the CRC was bad.
    fn finish(self, skip: u32) -> bool {
        // SAFETY: `self` is a live read struct.
        unsafe { crc_finish(self.0, skip) }
    }

    /// Skip the rest of a refused chunk and raise the benign error.
    fn refuse(self, length: u32, why: Invalid) -> Handled {
        self.finish(length);
        chunk_benign_error(self.0, why.0);
        Handled::Error
    }

    /// Raise the benign error for a chunk already read in full.
    fn invalid(self, why: Invalid) -> Handled {
        chunk_benign_error(self.0, why.0);
        Handled::Error
    }
}

/// `png_read_sig`: read and check the PNG signature the application has
/// not already read.
///
/// # Safety
/// `png_ptr` is a live read struct.
pub(crate) unsafe fn read_sig(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    let png = Png(png_ptr);
    // Verified (SI2): the bytes left to read, and whether the signature
    // mode bit is set.
    let sig_bytes = png.get(|p| p.read.sig_bytes);
    let Some((count, mark)) = getval::read_sig_plan(sig_bytes) else {
        return;
    };
    let checked = usize::from(sig_bytes);
    let mut sig = [0u8; 8];
    png.get(|p| p.io_state = io::READING | io::SIGNATURE);
    // SAFETY: the tail of `sig` is valid for the `count` bytes to read
    // (`checked + count == 8`).
    unsafe { read_data(png_ptr, sig[checked..].as_mut_ptr(), count) };
    png.get(|p| p.read.sig_bytes = 8);
    // The bytes read are the info's signature, whether they are right or not.
    // SAFETY: `info` is live and nothing else borrows it.
    guard(|| unsafe { &mut *info }.signature[checked..].copy_from_slice(&sig[checked..]));
    // Verified (SI1): `png_sig_cmp` over all but the last 4 bytes tells a
    // file that is not a PNG from one damaged by a text-mode transfer.
    match getval::sig_verdict(&sig, checked, count) {
        SigVerdict::Match => {}
        SigVerdict::NotPng => fail(png_ptr, c"Not a PNG file"),
        SigVerdict::Corrupted => fail(png_ptr, c"PNG file corrupted by ASCII conversion"),
    }
    if mark {
        png.get(|p| p.mode |= mode::HAVE_SIGNATURE);
    }
}

/// `png_handle_IHDR`.
fn handle_ihdr(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    png.get(|p| p.mode |= mode::HAVE_IHDR);
    let mut buf = [0u8; 13];
    png.read(&mut buf);
    png.finish(0);
    // Verified (IR1): the decode and the 31 bit range check.
    let Some(h) = chunkdata::ihdr_fields(&buf) else {
        fail(png_ptr, c"PNG unsigned integer out of range");
    };
    png.get(|p| {
        p.read.image = Some(h);
        p.pending.interlaced = h.interlace_type != 0;
    });
    // `png_set_IHDR` validates the whole header and raises the error.
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_IHDR(
            png_ptr,
            info,
            h.width,
            h.height,
            c_int::from(h.bit_depth),
            c_int::from(h.color_type),
            c_int::from(h.interlace_type),
            c_int::from(h.compression_type),
            c_int::from(h.filter_type),
        );
    }
    Handled::Ok
}

/// `png_handle_PLTE`.
fn handle_plte(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let (mode_bits, color_type, bit_depth, seen_trns_or_bkgd) = png.get(|p| {
        let ihdr = p.read.image.unwrap_or_default();
        (
            p.mode,
            ihdr.color_type,
            ihdr.bit_depth,
            p.read.seen.has(Known::Trns) || p.read.seen.has(Known::Bkgd),
        )
    });
    let palette_image = color_type == 3;
    // Verified (PG1): the refusal choice.
    let errmsg: Option<&CStr> =
        dispatch::plte_read_check(mode_bits, color_type, length, seen_trns_or_bkgd).map(
            |r| match r {
                PlteRead::Duplicate => c"duplicate",
                PlteRead::OutOfPlace => c"out of place",
                PlteRead::Grayscale => c"ignored in grayscale PNG",
                PlteRead::Invalid => c"invalid",
            },
        );
    let Some(errmsg) = errmsg else {
        // A palette with more entries than the bit depth allows is
        // truncated, silently.
        let num = info::plte_count(palette_image, bit_depth, length);
        let mut buf = [0u8; 3 * MAX_PALETTE_LENGTH];
        let n = (num * 3) as usize;
        png.read(&mut buf[..n]);
        // SAFETY: `png_ptr` is a live read struct.
        unsafe { crc_finish_critical(png_ptr, length - 3 * num, !palette_image) };
        let palette = info::palette_from_rgb(&buf, num);
        png.get(|p| p.mode |= mode::HAVE_PLTE);
        // SAFETY: `png_ptr` and `info` are live and `palette` holds `num`
        // entries.
        unsafe {
            png_set_PLTE(
                png_ptr,
                info,
                palette.as_ptr(),
                c_int::try_from(num).unwrap_or(0),
            )
        };
        return Handled::Ok;
    };
    if palette_image {
        png.finish(length);
        chunk_error(png_ptr, errmsg);
    }
    // Not critical to this image.
    // SAFETY: `png_ptr` is a live read struct.
    unsafe { crc_finish_critical(png_ptr, length, true) };
    chunk_benign_error(png_ptr, errmsg);
    Handled::Error
}

/// `png_handle_IEND`.
fn handle_iend(png_ptr: *mut PngStruct, length: u32) -> Handled {
    let png = Png(png_ptr);
    png.get(|p| p.mode |= mode::AFTER_IDAT | mode::HAVE_IEND);
    if length != 0 {
        chunk_benign_error(png_ptr, c"invalid");
    }
    // SAFETY: `png_ptr` is a live read struct.
    unsafe { crc_finish_critical(png_ptr, length, true) };
    Handled::Ok
}

/// `png_handle_gAMA`.
fn handle_gama(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 4];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    let gamma = match chunkdata::gama(&buf) {
        Ok(g) => g,
        Err(why) => return png.invalid(why.invalid()),
    };
    // SAFETY: `png_ptr` and `info` are live.
    unsafe { png_set_gAMA_fixed(png_ptr, info, gamma) };
    // Verified (GQ1): gAMA is last in the precedence, so it only fills an
    // empty gamma.
    png.get(|p| p.read.chunk_gamma = chunkdata::gama_precedence(p.read.chunk_gamma, gamma));
    Handled::Ok
}

/// `png_handle_sBIT`.
fn handle_sbit(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let img = png.image();
    let truelen = chunkdata::sbit_len(&img);
    if length as usize != truelen {
        return png.refuse(length, Invalid(c"bad length"));
    }
    let mut buf = [0u8; 4];
    png.read(&mut buf[..truelen]);
    if png.finish(0) {
        return Handled::Error;
    }
    match chunkdata::sbit(&img, &buf[..truelen]) {
        Ok(bits) => {
            png.get(|p| p.read.sig_bit = bits);
            // SAFETY: `png_ptr` and `info` are live.
            unsafe { png_set_sBIT(png_ptr, info, &bits) }
        }
        Err(why) => return png.invalid(why.invalid()),
    }
    Handled::Ok
}

/// `png_handle_cHRM`.
fn handle_chrm(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 32];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    let v = match chunkdata::chrm(&buf) {
        Ok(v) => v,
        Err(why) => return png.invalid(why.invalid()),
    };
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_cHRM_fixed(
            png_ptr, info, v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
        );
    }
    // Only the RGB to gray coefficients use the primaries, and mDCV's win.
    png.get(|p| {
        if !p.read.seen.has(Known::Mdcv) {
            p.read.chromaticities = Some(Chromaticities {
                white_x: v[0],
                white_y: v[1],
                red_x: v[2],
                red_y: v[3],
                green_x: v[4],
                green_y: v[5],
                blue_x: v[6],
                blue_y: v[7],
            });
        }
    });
    Handled::Ok
}

/// `png_handle_sRGB`.
fn handle_srgb(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 1];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    let intent = match chunkdata::srgb(buf[0]) {
        Ok(i) => i,
        Err(why) => return png.invalid(why.invalid()),
    };
    // SAFETY: `png_ptr` and `info` are live.
    unsafe { png_set_sRGB(png_ptr, info, intent) };
    // Verified (GQ1): the PNGv3 precedence for the gamma, cICP, sRGB, gAMA.
    png.get(|p| {
        p.read.chunk_gamma =
            chunkdata::srgb_precedence(p.read.seen.has(Known::Cicp), p.read.chunk_gamma);
    });
    Handled::Ok
}

/// `png_handle_tRNS`.
fn handle_trns(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let img = png.image();
    if let Err(why) = chunkdata::trns_check(&img, length) {
        return png.refuse(length, why.invalid());
    }
    let mut buf = [0u8; MAX_PALETTE_LENGTH];
    let n = length as usize;
    png.read(&mut buf[..n]);
    let num_trans: u16;
    match chunkdata::trns(&img, &buf, length) {
        Trns::Gray(gray) => {
            num_trans = 1;
            png.get(|p| p.read.trans_color.gray = gray);
        }
        Trns::Rgb { red, green, blue } => {
            num_trans = 1;
            png.get(|p| {
                p.read.trans_color.red = red;
                p.read.trans_color.green = green;
                p.read.trans_color.blue = blue;
            });
        }
        Trns::Alpha(count) => num_trans = count,
    }
    png.get(|p| p.working.num_trans = num_trans);
    if png.finish(0) {
        png.get(|p| p.working.num_trans = 0);
        return Handled::Error;
    }
    let color: Color16 = png.get(|p| p.read.trans_color);
    // For gray and RGB images `buf` holds no alpha values; upstream passes
    // its buffer all the same.
    // SAFETY: `png_ptr` and `info` are live, `buf` holds 256 bytes.
    unsafe { png_set_tRNS(png_ptr, info, buf.as_ptr(), c_int::from(num_trans), &color) };
    Handled::Ok
}

/// `png_handle_bKGD`.
fn handle_bkgd(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let img = png.image();
    let truelen = match chunkdata::bkgd_len(&img, length) {
        Ok(n) => n,
        Err(why) => return png.refuse(length, why.invalid()),
    };
    let mut buf = [0u8; 6];
    png.read(&mut buf[..truelen]);
    if png.finish(0) {
        return Handled::Error;
    }
    let (info_palette, palette) = {
        // SAFETY: `info` is live.
        let n = unsafe { (*info).num_palette };
        let palette = png.get(|p| {
            let mut copy = [Color::default(); MAX_PALETTE_LENGTH];
            // SAFETY: `p.working.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
            let from = unsafe { p.working.palette.as_slice() };
            if let Some(head) = copy.get_mut(..from.len()) {
                head.copy_from_slice(from);
            }
            copy
        });
        (n, palette)
    };
    match chunkdata::bkgd(&img, &buf, info_palette, &palette) {
        // SAFETY: `png_ptr` and `info` are live.
        Ok(bg) => unsafe { png_set_bKGD(png_ptr, info, &bg) },
        Err(why) => return png.invalid(why.invalid()),
    }
    Handled::Ok
}

/// `png_handle_hIST`.
fn handle_hist(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let num_palette = png.get(|p| p.working.num_palette);
    let num = match chunkdata::hist_len(length, num_palette) {
        Ok(n) => n,
        Err(why) => return png.refuse(length, why.invalid()),
    };
    let mut hist = [0u16; MAX_PALETTE_LENGTH];
    for entry in hist.iter_mut().take(num) {
        let mut b = [0u8; 2];
        png.read(&mut b);
        *entry = chunkdata::be16(&b);
    }
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: `png_ptr` and `info` are live and `hist` holds 256 entries.
    unsafe { png_set_hIST(png_ptr, info, hist.as_ptr()) };
    Handled::Ok
}

/// `png_handle_pHYs`.
fn handle_phys(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 9];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_pHYs(
            png_ptr,
            info,
            chunkdata::be32(&buf),
            chunkdata::be32(&buf[4..]),
            c_int::from(buf[8]),
        );
    }
    Handled::Ok
}

/// `png_handle_oFFs`.
fn handle_offs(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 9];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_oFFs(
            png_ptr,
            info,
            chunkdata::be_i32(&buf),
            chunkdata::be_i32(&buf[4..]),
            c_int::from(buf[8]),
        );
    }
    Handled::Ok
}

/// `png_handle_tIME`.
fn handle_time(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    png.get(|p| {
        if p.mode & mode::HAVE_IDAT != 0 {
            p.mode |= mode::AFTER_IDAT;
        }
    });
    let mut buf = [0u8; 7];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    let t = chunkdata::time(&buf);
    // SAFETY: `png_ptr` and `info` are live.
    unsafe { png_set_tIME(png_ptr, info, &t) };
    Handled::Ok
}

/// `png_handle_cICP`.
fn handle_cicp(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 4];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: `png_ptr` and `info` are live.
    unsafe { png_set_cICP(png_ptr, info, buf[0], buf[1], buf[2], buf[3]) };
    Handled::Ok
}

/// `png_handle_cLLI`.
fn handle_clli(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 8];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_cLLI_fixed(
            png_ptr,
            info,
            chunkdata::be32(&buf),
            chunkdata::be32(&buf[4..]),
        )
    };
    Handled::Ok
}

/// `png_handle_mDCV`.
fn handle_mdcv(png_ptr: *mut PngStruct, info: *mut PngInfo) -> Handled {
    let png = Png(png_ptr);
    let mut buf = [0u8; 24];
    png.read(&mut buf);
    if png.finish(0) {
        return Handled::Error;
    }
    // Verified (GQ1): the values are two bytes in units of 1/50000; the
    // setter takes them as fixed point in 1/100000, white point first.
    let [
        white_x,
        white_y,
        red_x,
        red_y,
        green_x,
        green_y,
        blue_x,
        blue_y,
    ] = chunkdata::mdcv_xy(&buf);
    // SAFETY: `png_ptr` and `info` are live.
    unsafe {
        png_set_mDCV_fixed(
            png_ptr,
            info,
            white_x,
            white_y,
            red_x,
            red_y,
            green_x,
            green_y,
            blue_x,
            blue_y,
            chunkdata::be32(&buf[16..]),
            chunkdata::be32(&buf[20..]),
        );
    }
    // The mastering colour space's primaries are the ones the RGB to gray
    // coefficients use, ahead of cHRM's.
    png.get(|p| {
        p.read.chromaticities = Some(Chromaticities {
            white_x,
            white_y,
            red_x,
            red_y,
            green_x,
            green_y,
            blue_x,
            blue_y,
        });
    });
    Handled::Ok
}

/// `png_handle_eXIf`.
fn handle_exif(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let n = length as usize;
    let buf = png.buffer(n);
    let Some(buf) = buf else {
        png.finish(length);
        return png.invalid(Invalid(c"out of memory"));
    };
    // SAFETY: `buf` holds room for `n` bytes, which stay put while the
    // chunk is read.
    unsafe { crc_read(png_ptr, buf, n) };
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: the `n` bytes were just read into `buf`.
    let data = unsafe { std::slice::from_raw_parts(buf, n) };
    if let Err(why) = chunkdata::exif(data) {
        return png.invalid(why.invalid());
    }
    // SAFETY: `png_ptr` and `info` are live and `buf` holds `n` bytes.
    unsafe { png_set_eXIf_1(png_ptr, info, length, buf) };
    Handled::Ok
}

/// The text and sPLT handlers' check of the chunk cache limit; Some when the
/// chunk is not to be read.
fn cache_full(png: Png, length: u32, splt: bool) -> Option<Handled> {
    match png.get(|p| chunkdata::cache_gate(&mut p.chunk_cache_max)) {
        Cache::Proceed => None,
        Cache::SkipQuietly => {
            png.finish(length);
            Some(Handled::Error)
        }
        Cache::SkipWithMessage => {
            if splt {
                raise_warning(png.0, c"No space in chunk cache for sPLT");
                png.finish(length);
            } else {
                png.finish(length);
                chunk_benign_error(png.0, c"no space in chunk cache");
            }
            Some(Handled::Error)
        }
    }
}

/// Read a chunk of `length` bytes into the buffer, with room for a NUL
/// after it when `terminate` is set. Err is the handler's result.
fn read_chunk_data(png: Png, length: u32, terminate: bool) -> Result<*mut u8, Handled> {
    let n = length as usize;
    let Some(buf) = png.buffer(n + usize::from(terminate)) else {
        png.finish(length);
        return Err(png.invalid(Invalid(c"out of memory")));
    };
    // SAFETY: `buf` holds room for `n` bytes, which stay put while the
    // chunk is read.
    unsafe { crc_read(png.0, buf, n) };
    Ok(buf)
}

/// The `length` bytes of the chunk and the NUL after them.
///
/// # Safety
/// `buf` holds `length` bytes and a NUL (`read_chunk_data` left room for
/// it), and nothing writes it while the returned slice is used.
unsafe fn chunk_bytes<'a>(buf: *mut u8, length: u32) -> &'a [u8] {
    // SAFETY: the buffer holds `length` bytes and the NUL `read_chunk_data`
    // left room for; nothing else uses it while the handler runs.
    unsafe { std::slice::from_raw_parts(buf, length as usize + 1) }
}

/// `png_handle_tEXt`.
fn handle_text(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    if let Some(done) = cache_full(png, length, false) {
        return done;
    }
    let buf = match read_chunk_data(png, length, true) {
        Ok(b) => b,
        Err(done) => return done,
    };
    // SAFETY: the buffer has room for the NUL, one byte past the chunk.
    unsafe { buf.wrapping_add(length as usize).write(0) };
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: the chunk buffer holds `length` bytes and the NUL, and nothing writes it while the slice is used.
    let t = chunkdata::text(unsafe { chunk_bytes(buf, length) }, length as usize);
    let key = buf.cast::<c_char>();
    let body = buf.wrapping_add(t.text_start).cast::<c_char>();
    let text = Text {
        compression: -1,
        pad: [0; 4],
        key,
        text: body,
        text_length: t.text_len,
        itxt_length: 0,
        lang: std::ptr::null_mut(),
        lang_key: std::ptr::null_mut(),
    };
    // SAFETY: `png_ptr` and `info` are live; `text` points into the buffer.
    if unsafe { set_text_2(png_ptr, info, &text, 1) } == 0 {
        return Handled::Ok;
    }
    png.invalid(Invalid(c"out of memory"))
}

/// `png_decompress_chunk`: inflate the compressed tail of the chunk in the
/// buffer, after `prefix` bytes, into a new buffer that keeps the prefix,
/// followed by a NUL when `terminate` is set. Returns the length of the
/// text, or zlib's message. A chunk with data after the stream raises the
/// benign error.
fn decompress_chunk(
    png_ptr: *mut PngStruct,
    chunk_length: usize,
    prefix: usize,
    terminate: bool,
) -> Result<usize, &'static CStr> {
    let png = Png(png_ptr);
    let limit_max = png.get(|p| {
        p.read
            .inflater
            .get_or_insert_with(|| crate::zlib::Inflater::new(png_ptr));
        p.chunk_malloc_max
    });
    // The stream, derived from `png_ptr` at each use: a pointer kept from one
    // `png.get` would not survive the next one's borrow of the whole struct.
    let z = || crate::zlib::inflater_ptr(png_ptr);
    // Verified (ZC1): the prefix and NUL, and the room left for the text.
    let Some((overhead, room)) = zlib::inflate_room(limit_max, prefix, terminate) else {
        // SAFETY: `z` points into the live struct, which nothing borrows now.
        return Err(unsafe { (*z()).message(Z_MEM_ERROR) });
    };
    // Claiming may free what zlib held, through the application's hook, so
    // it runs outside `png.get`.
    // SAFETY: as above.
    let ret = unsafe { (*z()).claim() };
    // SAFETY: as above; nothing droppable is live.
    unsafe { crate::zlib::raise_inflater_note(png_ptr) };
    if ret != Z_OK {
        // SAFETY: as above.
        return Err(unsafe { (*z()).message(ret) });
    }
    // Pass one counts the text, so the block that holds it can come from the
    // hooks, outside `get`.
    // zlib may call the application's allocator inside the inflate, so the
    // call holds a borrow of the stream alone (`z`), not of the whole struct;
    // the chunk buffer is hook memory, not part of the struct.
    let (input_ptr, input_len) = png.get(|p| {
        // SAFETY: `p.read.chunk_buf` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        let input = &unsafe { p.read.chunk_buf.bytes() }[prefix..chunk_length];
        (input.as_ptr(), input.len())
    });
    // SAFETY: `input_ptr` is valid for `input_len` bytes, which nothing frees
    // or writes during the call.
    let input = unsafe { std::slice::from_raw_parts(input_ptr, input_len) };
    // SAFETY: `z` points into the live struct, which nothing borrows now.
    let zs = unsafe { &mut *z() };
    let (ret, produced, used) = zs.inflate_all(input, room, None);
    zs.detach();
    // Verified (ZC1): the code, or the block's size and whether input was
    // left over.
    let counted = zlib::counted_verdict(ret, produced, used, input_len, overhead)
        .map_err(|code| zs.message(code));
    let mut old = ChunkBuf::NONE;
    let (result, extra) = match counted {
        Err(message) => (Err(message), false),
        Ok((size, extra)) => {
            // The scratch slot holds the block until it becomes the chunk buffer, so a raise from the claim or the note below leaves it where destroy finds it.
            // SAFETY: `png_ptr` is live and nothing droppable needs a raise.
            let block = unsafe { fresh_slot(png_ptr, Slot::Scratch, size) };
            // Pass two inflates again into the block. Claiming may free what
            // zlib held, so it too runs outside `get`.
            let ret = if block.is_null() {
                Z_MEM_ERROR
            } else {
                // SAFETY: as above.
                let ret = unsafe { (*z()).claim() };
                // SAFETY: as above; nothing droppable is live.
                unsafe { crate::zlib::raise_inflater_note(png_ptr) };
                ret
            };
            let result = if ret != Z_OK {
                // SAFETY: `z` points into the live struct, which nothing
                // borrows now.
                Err(unsafe { (*z()).message(ret) })
            } else {
                // SAFETY: `block` is valid for `size.max(1) >= size` bytes.
                let text = unsafe { std::slice::from_raw_parts_mut(block, size) };
                // SAFETY: as for the first pass; `z` is as above.
                let (ret, again, _) = unsafe { &mut *z() }.inflate_all(
                    input,
                    room,
                    text.get_mut(prefix..).and_then(|t| t.get_mut(..produced)),
                );
                // The allocator's note, as soon as zlib returns and before
                // its code is acted on (ABI-013); the block is still in the
                // scratch slot, where a raise leaves it for the destroy.
                // SAFETY: `png_ptr` is live, and nothing droppable is live.
                unsafe { crate::zlib::raise_inflater_note(png_ptr) };
                // SAFETY: as above.
                let zs = unsafe { &mut *z() };
                zs.detach();
                // Verified (ZC1): the stream ended with the count of the
                // first pass, or the code to report.
                if let Some(code) = zlib::filled_verdict(ret, again, produced) {
                    Err(zs.message(code))
                } else {
                    png.get(|p| {
                        let read = &mut p.read;
                        // SAFETY: `read.chunk_buf` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
                        let head = unsafe { read.chunk_buf.bytes() }
                            .get(..prefix)
                            .unwrap_or(&[]);
                        text[..prefix].copy_from_slice(head);
                        old = std::mem::replace(
                            &mut read.chunk_buf,
                            ChunkBuf::of(block, size.max(1)),
                        );
                        read.scratch = ChunkBuf::NONE;
                    });
                    Ok(produced)
                }
            };
            if result.is_err() && !block.is_null() {
                // The block never became the chunk buffer; it is freed below.
                old = ChunkBuf::of(block, size.max(1));
                png.get(|p| p.read.scratch = ChunkBuf::NONE);
            }
            // libpng raises the extra data only once the text is stored.
            (result, extra && result.is_ok())
        }
    };
    // The old block goes back through the hook, which may raise.
    // SAFETY: `old` is NULL or a block from `alloc_base`; nothing droppable
    // is live.
    unsafe { crate::alloc::free_base(png_ptr, old.ptr().cast()) };
    // SAFETY: `png_ptr` is live, and nothing droppable is live here.
    unsafe { crate::zlib::raise_inflater_note(png_ptr) };
    if extra {
        chunk_benign_error(png_ptr, c"extra compressed data");
    }
    result
}

/// `png_handle_zTXt`.
fn handle_ztxt(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    if let Some(done) = cache_full(png, length, false) {
        return done;
    }
    let buf = match read_chunk_data(png, length, false) {
        Ok(b) => b,
        Err(done) => return done,
    };
    if png.finish(0) {
        return Handled::Error;
    }
    let n = length as usize;
    // SAFETY: the buffer holds `n` bytes.
    let head = unsafe { std::slice::from_raw_parts(buf, n) };
    let kl = match chunkdata::ztxt_head(head, n) {
        Ok(kl) => kl,
        Err(why) => return png.invalid(why.invalid()),
    };
    let text_len = match decompress_chunk(png_ptr, n, kl + 2, true) {
        Ok(len) => len,
        Err(message) => return png.invalid(Invalid(message)),
    };
    let Some(buf) = png.buffer(0) else {
        return png.invalid(Invalid(c"Read failure in png_handle_zTXt"));
    };
    let body = buf.wrapping_add(kl + 2).cast::<c_char>();
    let text = Text {
        compression: 0,
        pad: [0; 4],
        key: buf.cast::<c_char>(),
        text: body,
        text_length: text_len,
        itxt_length: 0,
        lang: std::ptr::null_mut(),
        lang_key: std::ptr::null_mut(),
    };
    // SAFETY: `png_ptr` and `info` are live; `text` points into the buffer.
    if unsafe { set_text_2(png_ptr, info, &text, 1) } == 0 {
        return Handled::Ok;
    }
    png.invalid(Invalid(c"out of memory"))
}

/// `png_handle_iTXt`.
fn handle_itxt(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    if let Some(done) = cache_full(png, length, false) {
        return done;
    }
    let buf = match read_chunk_data(png, length, true) {
        Ok(b) => b,
        Err(done) => return done,
    };
    // SAFETY: the buffer has room for the NUL, one byte past the chunk.
    unsafe { buf.wrapping_add(length as usize).write(0) };
    if png.finish(0) {
        return Handled::Error;
    }
    let n = length as usize;
    // SAFETY: the chunk buffer holds `length` bytes and the NUL, and nothing writes it while the slice is used.
    let head = match chunkdata::itxt_head(unsafe { chunk_bytes(buf, length) }, n) {
        Ok(h) => h,
        Err(why) => return png.invalid(why.invalid()),
    };
    let (buf, text_length, compressed) = match head.body {
        ItxtBody::Plain(len) => (buf, len, false),
        ItxtBody::Compressed => {
            let len = match decompress_chunk(png_ptr, n, head.prefix_length, true) {
                Ok(len) => len,
                Err(message) => return png.invalid(Invalid(message)),
            };
            match png.buffer(0) {
                Some(b) => (b, len, true),
                None => return png.invalid(Invalid(c"out of memory")),
            }
        }
    };
    // SAFETY: the text ends inside the buffer, which has a byte for the NUL.
    unsafe { buf.wrapping_add(head.prefix_length + text_length).write(0) };
    let lang = buf.wrapping_add(head.language_offset).cast::<c_char>();
    let lang_key = buf
        .wrapping_add(head.translated_keyword_offset)
        .cast::<c_char>();
    let body = buf.wrapping_add(head.prefix_length).cast::<c_char>();
    let text = Text {
        compression: if compressed { 2 } else { 1 },
        pad: [0; 4],
        key: buf.cast::<c_char>(),
        text: body,
        text_length: 0,
        itxt_length: text_length,
        lang,
        lang_key,
    };
    // SAFETY: `png_ptr` and `info` are live; `text` points into the buffer.
    if unsafe { set_text_2(png_ptr, info, &text, 1) } == 0 {
        return Handled::Ok;
    }
    png.invalid(Invalid(c"out of memory"))
}

/// `png_handle_sPLT`.
fn handle_splt(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    if let Some(done) = cache_full(png, length, true) {
        return done;
    }
    let buf = match read_chunk_data(png, length, true) {
        Ok(b) => b,
        Err(done) => return done,
    };
    // SAFETY: the buffer has room for the NUL, one byte past the chunk.
    unsafe { buf.wrapping_add(length as usize).write(0) };
    if png.finish(0) {
        return Handled::Error;
    }
    // SAFETY: the chunk buffer holds `length` bytes and the NUL, and nothing writes it while the slice is used.
    let bytes = unsafe { chunk_bytes(buf, length) };
    let head = match chunkdata::splt_head(bytes, length as usize) {
        Ok(h) => h,
        Err(why) => {
            raise_warning(png_ptr, why.invalid().0);
            return Handled::Error;
        }
    };
    // The entries go into a hook-served block, outside `get`.
    let count = head.layout().count;
    // SAFETY: `png_ptr` is live and nothing droppable needs a raise here.
    let entries = unsafe {
        fresh_slot(
            png_ptr,
            Slot::Scratch,
            count.saturating_mul(size_of::<SpltEntry>()),
        )
    }
    .cast::<SpltEntry>();
    if entries.is_null() {
        crate::alloc::warn_out_of_memory(png_ptr);
        raise_warning(png_ptr, c"sPLT chunk requires too much memory");
        return Handled::Error;
    }
    // SAFETY: the block holds `count` entries, zeroed (a valid entry) and
    // aligned for the entry (malloc's alignment), and nothing else uses it
    // while the slice lives.
    let out = unsafe { std::slice::from_raw_parts_mut(entries, count) };
    // The buffer holds the chunk and its NUL and the block has a slot per
    // entry, so it fills every one.
    let filled = chunkdata::splt_fill(bytes, &head, out);
    debug_assert!(filled);
    let palette = Splt {
        name: buf.cast::<c_char>(),
        depth: head.layout().depth,
        pad_depth: [0; 7],
        entries,
        nentries: i32::try_from(count).unwrap_or(i32::MAX),
        pad_end: [0; 4],
    };
    // SAFETY: `png_ptr` and `info` are live; `palette` points into the
    // buffer and the scratch entries.
    unsafe { png_set_sPLT(png_ptr, info, &palette, 1) };
    // The info holds a copy.
    // SAFETY: `png_ptr` is live; nothing droppable is live.
    unsafe { free_slot(png_ptr, Slot::Scratch) };
    Handled::Ok
}

/// `png_handle_pCAL`.
fn handle_pcal(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let buf = match read_chunk_data(png, length, true) {
        Ok(b) => b,
        Err(done) => return done,
    };
    // SAFETY: the buffer has room for the NUL, one byte past the chunk.
    unsafe { buf.wrapping_add(length as usize).write(0) };
    if png.finish(0) {
        return Handled::Error;
    }
    let n = length as usize;
    // SAFETY: the chunk buffer holds `length` bytes and the NUL, and nothing writes it while the slice is used.
    let bytes = unsafe { chunk_bytes(buf, length) };
    let head = match chunkdata::pcal_head(bytes, n) {
        Ok(h) => h,
        Err(why) => return png.invalid(why.invalid()),
    };
    if head.unrecognized {
        chunk_benign_error(png_ptr, c"unrecognized equation type");
    }
    let mut starts = [0usize; 255];
    if let Err(why) =
        chunkdata::pcal_param_starts(bytes, n, head.units_offset, head.nparams, &mut starts)
    {
        return png.invalid(why.invalid());
    }
    let mut params = [std::ptr::null_mut::<c_char>(); 255];
    let starts = &starts[..usize::from(head.nparams)];
    for (slot, &start) in params.iter_mut().zip(starts) {
        *slot = buf.wrapping_add(start).cast::<c_char>();
    }
    // SAFETY: `png_ptr` and `info` are live; the strings are NUL-terminated
    // inside the buffer and `params` holds `nparams` of them.
    unsafe {
        png_set_pCAL(
            png_ptr,
            info,
            buf.cast::<c_char>(),
            head.x0,
            head.x1,
            c_int::from(head.kind),
            c_int::from(head.nparams),
            buf.wrapping_add(head.units_offset).cast::<c_char>(),
            params.as_mut_ptr(),
        );
    }
    Handled::Ok
}

/// `png_handle_sCAL`.
fn handle_scal(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let buf = match read_chunk_data(png, length, true) {
        Ok(b) => b,
        Err(done) => return done,
    };
    // SAFETY: the buffer has room for the NUL, one byte past the chunk.
    unsafe { buf.wrapping_add(length as usize).write(0) };
    if png.finish(0) {
        return Handled::Error;
    }
    let n = length as usize;
    // SAFETY: the chunk buffer holds `length` bytes and the NUL, and nothing writes it while the slice is used.
    let bytes = unsafe { chunk_bytes(buf, length) };
    // The width runs from byte 1 to its NUL, the height to the end.
    let (unit, width, height) = match chunkdata::scal_parts(bytes, n) {
        Ok(v) => v,
        Err(why) => return png.invalid(why.invalid()),
    };
    // SAFETY: the bytes are readable until the call returns, and both pointers are NULL or live.
    unsafe {
        set_scal_text(
            png_ptr,
            info,
            c_int::from(unit),
            Bytes::of(width),
            Bytes::of(height),
        )
    };
    Handled::Ok
}

/// `png_cache_unknown_chunk`: read the chunk into the png_struct's
/// `unknown_chunk`. False when it was too big, which is reported.
fn cache_unknown_chunk(png_ptr: *mut PngStruct, length: u32) -> bool {
    let png = Png(png_ptr);
    // SAFETY: `png_ptr` is live and nothing droppable is live.
    unsafe { free_slot(png_ptr, Slot::Unknown) };
    let (mut have, fits) = png.get(|p| {
        let name = p.chunk_name.to_be_bytes();
        p.read.unknown_chunk.data = std::ptr::null_mut();
        // Verified (ML1): the block is within the application's limit.
        let fits = chunkdata::within_limit(length as usize, p.chunk_malloc_max);
        if fits {
            p.read.unknown_chunk.name = [name[0], name[1], name[2], name[3], 0];
            p.read.unknown_chunk.size = length as usize;
            // The low byte of `mode`: the bits that say where the chunk is.
            p.read.unknown_chunk.location = p.mode.to_le_bytes()[0];
        }
        (length == 0, fits)
    });
    if fits && length > 0 {
        // SAFETY: as above.
        let data = unsafe { fresh_unknown_block(png_ptr, length as usize) };
        if data.is_null() {
            crate::alloc::warn_out_of_memory(png_ptr);
        } else {
            png.get(|p| p.read.unknown_chunk.data = data);
            have = true;
        }
    }
    let ok = have;
    if !ok {
        png.finish(length);
        chunk_benign_error(png_ptr, c"unknown chunk exceeds memory limits");
        return false;
    }
    if length > 0 {
        let data = png.get(|p| p.read.unknown_chunk.data);
        // SAFETY: `data` is the block `fresh_unknown_block` made, of `length` bytes, and nothing has been read into it.
        unsafe { read_unknown_block(png_ptr, data, length as usize) };
    }
    png.finish(0);
    true
}

/// `png_handle_unknown`: a chunk that is unknown, or known but not read
/// here. `keep` is the application's setting for the chunk.
pub(crate) fn handle_unknown(
    png_ptr: *mut PngStruct,
    info: *mut PngInfo,
    length: u32,
    keep: i32,
) -> Handled {
    let png = Png(png_ptr);
    let mut handled = Handled::Discarded;
    let mut keep = keep;
    let (user_fn, name) = png.get(|p| (p.read_user_chunk_fn, p.chunk_name));
    let ancillary = name & 0x2000_0000 != 0;
    if let Some(callback) = user_fn {
        if cache_unknown_chunk(png_ptr, length) {
            // From the caller's pointer, not a borrow: the callback calls
            // back into the library, which borrows the struct again.
            // SAFETY: `png_ptr` is live; only an address is formed.
            let chunk: *mut UnknownChunk = unsafe { &raw mut (*png_ptr).read.unknown_chunk };
            // SAFETY: the application's callback, called as the C API
            // defines, with the chunk it may read.
            let ret = unsafe { callback.call(png_ptr, chunk) };
            // The default as the callback left it: it may have called
            // png_set_keep_unknown_chunks (upstream reads it here).
            let user_default = png.get(|p| p.keep.default);
            match chunkdata::after_user(ret, keep, user_default) {
                AfterUser::Error => chunk_error(png_ptr, c"error in user chunk"),
                AfterUser::Handled => {
                    handled = Handled::Ok;
                    keep = KEEP_NEVER;
                }
                AfterUser::Unhandled { keep: k, forced } => {
                    if forced {
                        chunk_warning(png_ptr, c"Saving unknown chunk:");
                        app_warning(
                            png_ptr,
                            c"forcing save of an unhandled chunk; please call png_set_keep_unknown_chunks",
                        );
                    }
                    keep = k;
                }
            }
        } else {
            keep = KEEP_NEVER;
        }
    } else {
        if keep == KEEP_AS_DEFAULT {
            keep = png.get(|p| p.keep.default);
        }
        if chunkdata::is_kept(keep, ancillary) {
            if !cache_unknown_chunk(png_ptr, length) {
                keep = KEEP_NEVER;
            }
        } else {
            png.finish(length);
        }
    }
    if chunkdata::is_kept(keep, ancillary) {
        match png.get(|p| chunkdata::store_gate(&mut p.chunk_cache_max)) {
            Store::NoWithMessage => chunk_benign_error(png_ptr, c"no space in chunk cache"),
            Store::No => {}
            Store::Yes => {
                // SAFETY: `png_ptr` is live; only an address is formed.
                let chunk: *const UnknownChunk =
                    unsafe { &raw const (*png_ptr).read.unknown_chunk };
                // SAFETY: `png_ptr` and `info` are live; the chunk and its
                // data are the png_struct's own.
                unsafe { png_set_unknown_chunks(png_ptr, info, chunk, 1) };
                handled = Handled::Saved;
            }
        }
    }
    // Frees what `unknown_chunk.data` holds, and clears it.
    // SAFETY: `png_ptr` is live and nothing droppable is live.
    unsafe { free_slot(png_ptr, Slot::Unknown) };
    if handled < Handled::Saved && !ancillary {
        chunk_error(png_ptr, c"unhandled critical chunk");
    }
    handled
}

/// `PNG_INFLATE_BUF_SIZE`.
const INFLATE_BUF_SIZE: usize = 1024;

/// `png_icc_profile_error`: raise one complaint about the profile named
/// `name` as a benign error.
fn raise_complaint(png_ptr: *mut PngStruct, name: &[u8], c: Complaint) {
    let mut text = [0u8; 200];
    {
        let m = icc::message(name, c);
        let n = m.len().min(text.len() - 1);
        text[..n].copy_from_slice(&m[..n]);
    }
    chunk_benign_error(
        png_ptr,
        CStr::from_bytes_until_nul(&text).unwrap_or_default(),
    );
}

/// Raise the complaints of a check in order, and say whether it passed. A
/// `Verdict` holds its complaints in place, so nothing needs dropping while
/// a benign error may be raised.
fn raise_verdict(png_ptr: *mut PngStruct, name: &[u8], verdict: icc::Verdict) -> bool {
    for c in verdict.complaints() {
        raise_complaint(png_ptr, name, *c);
    }
    verdict.passed()
}

/// `png_inflate_read`: inflate from the zlib stream into `out`, taking more
/// of the chunk (`chunk_bytes` are left) as zlib needs it, read into
/// `input`, the caller's stack buffer as upstream's `local_buffer`. `out_size`
/// is left holding the bytes of `out` not filled. Returns the zlib code.
fn inflate_read(
    png_ptr: *mut PngStruct,
    input: &mut [u8; INFLATE_BUF_SIZE],
    chunk_bytes: &mut u32,
    out: *mut u8,
    out_size: &mut usize,
    finish: bool,
) -> c_int {
    let png = Png(png_ptr);
    let mut room = 0usize;
    let mut done = 0usize;
    loop {
        if png.get(|p| p.read.inflater.as_ref().is_none_or(|z| z.needs_input())) {
            // Verified (IN1): the bytes read next and the bytes then left.
            let (read_size, left) = zlib::take_input(*chunk_bytes, INFLATE_BUF_SIZE);
            *chunk_bytes = left;
            if read_size > 0 {
                // SAFETY: `input` holds `INFLATE_BUF_SIZE` bytes.
                unsafe { crc_read(png_ptr, input.as_mut_ptr(), read_size) };
            }
            let at = input.as_ptr();
            png.get(|p| {
                if let Some(z) = p.read.inflater.as_mut() {
                    // SAFETY: `input` is the caller's, live until the stream
                    // is detached at the end of the chunk.
                    unsafe { z.input_from(at, read_size) };
                }
            });
        }
        if room == 0 {
            // Verified (IN1): at most `IO_MAX` bytes, and the bytes then left.
            let (avail, rest) = zlib::out_window(*out_size);
            *out_size = rest;
            room = avail;
        }
        // Verified (IN1): no flush while chunk bytes are left.
        let flush = zlib::read_flush(*chunk_bytes, finish);
        let target = out.wrapping_add(done);
        // SAFETY: `png_ptr` is live, and the borrow ends with the statement.
        let inflater = unsafe { (*png_ptr).read.inflater.as_mut() };
        let (ret, written) = match inflater {
            // SAFETY: `target` is valid for `room` bytes of `out`, which
            // nothing else touches.
            Some(z) => unsafe { z.inflate_flush(target, room, flush) },
            None => (cg_libpng_core::zlib::Z_STREAM_ERROR, 0),
        };
        // SAFETY: `png_ptr` is live, and nothing droppable is live here.
        unsafe { crate::zlib::raise_inflater_note(png_ptr) };
        // Verified (IN1): the bytes written in all, the window left, and
        // whether to call again.
        let more;
        (done, room, more) = zlib::read_step(ret, written, room, done, *out_size);
        if !more {
            *out_size = out_size.saturating_add(room);
            png.get(|p| {
                if let Some(z) = p.read.inflater.as_mut() {
                    z.stream_error(ret);
                }
            });
            return ret;
        }
    }
}

/// The message the stream holds, after `inflate_read` set it.
fn stream_message(png: Png) -> &'static CStr {
    png.get(|p| {
        p.read
            .inflater
            .as_ref()
            .map_or(c"zstream unclaimed", |z| z.current_message())
    })
}

/// `png_handle_iCCP`.
#[allow(clippy::too_many_lines)]
fn handle_iccp(png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    let png = Png(png_ptr);
    let mut errmsg: Option<&CStr> = None;
    let mut keyword = [0u8; 81];
    // Verified (IK1): the bytes read with the keyword, the rest, and
    // whether the rest is too short for a deflate stream.
    let (first, mut length, too_short) = icc::iccp_split(length);
    // SAFETY: `keyword` holds 81 bytes, and `first` is at most 81.
    unsafe { crc_read(png_ptr, keyword.as_mut_ptr(), first) };
    if too_short {
        png.finish(length);
        return png.invalid(Invalid(c"too short"));
    }
    'check: {
        // Verified (IK1): the keyword length and the compressed bytes read
        // along with it. Only deflate (method 0) is understood.
        let (kl, read_length) = match icc::iccp_keyword(&keyword, first) {
            Ok(head) => head,
            Err(IccpHead::BadKeyword) => {
                errmsg = Some(c"bad keyword");
                break 'check;
            }
            Err(IccpHead::BadMethod) => {
                errmsg = Some(c"bad compression method");
                break 'check;
            }
        };
        png.get(|p| {
            p.read
                .inflater
                .get_or_insert_with(|| crate::zlib::Inflater::new(png_ptr));
        });
        // The stream, derived from `png_ptr` at each use: the note below
        // borrows the stream again, which a kept pointer would not survive.
        let z = || crate::zlib::inflater_ptr(png_ptr);
        // Claiming may free what zlib held, through the application's hook,
        // so it runs outside `png.get`.
        // SAFETY: `z()` points into the live struct, which nothing borrows now.
        let ret = unsafe { (*z()).claim() };
        // SAFETY: as above; nothing droppable is live.
        unsafe { crate::zlib::raise_inflater_note(png_ptr) };
        let claimed = if ret == Z_OK {
            Ok(())
        } else {
            // SAFETY: as above.
            unsafe { (*z()).stream_error(ret) };
            // SAFETY: as above.
            Err(unsafe { (*z()).current_message() })
        };
        if let Err(message) = claimed {
            errmsg = Some(message);
            break 'check;
        }
        // The compressed data read along with the keyword is zlib's first
        // input.
        let rest = keyword.as_ptr().wrapping_add(kl + 2);
        png.get(|p| {
            if let Some(z) = p.read.inflater.as_mut() {
                // SAFETY: `keyword` outlives the claim, which ends below.
                unsafe { z.input_from(rest, read_length) };
            }
        });
        let name = &keyword[..kl];
        // zlib's input, on the stack as upstream's `local_buffer`.
        let mut local = [0u8; INFLATE_BUF_SIZE];
        let mut header = [0u8; 132];
        let mut size = header.len();
        inflate_read(
            png_ptr,
            &mut local,
            &mut length,
            header.as_mut_ptr(),
            &mut size,
            false,
        );
        if size != 0 {
            // The profile is cut short.
            errmsg = Some(stream_message(png));
        } else {
            let profile_length = chunkdata::be32(&header);
            let max = png.get(|p| p.chunk_malloc_max);
            if raise_verdict(png_ptr, name, icc::check_length(profile_length, max)) {
                let color_type = png.get(|p| p.read.image.map_or(0, |i| i.color_type));
                if raise_verdict(
                    png_ptr,
                    name,
                    icc::check_header(profile_length, &header, color_type),
                ) {
                    // Verified (IY1): the table's size and the body's place
                    // and size, which every header `check_header` passes has,
                    // so the `else` arm is never taken.
                    let layout = icc::iccp_layout(profile_length, &header);
                    let buffer = layout.map(|_| png.buffer(profile_length as usize));
                    match (layout, buffer) {
                        (Some(_), Some(None)) => errmsg = Some(c"out of memory"),
                        (Some(layout), Some(Some(profile))) => {
                            // SAFETY: the buffer holds `profile_length >= 132`
                            // bytes.
                            unsafe { std::ptr::copy_nonoverlapping(header.as_ptr(), profile, 132) };
                            let mut size = layout.table_len;
                            let table = profile.wrapping_add(132);
                            inflate_read(png_ptr, &mut local, &mut length, table, &mut size, false);
                            if size != 0 {
                                errmsg = Some(stream_message(png));
                            } else if iccp_tag_table_ok(
                                png_ptr,
                                name,
                                profile_length,
                                profile,
                                layout.body_at,
                            ) {
                                let mut size = layout.body_len;
                                let body = profile.wrapping_add(layout.body_at);
                                inflate_read(
                                    png_ptr,
                                    &mut local,
                                    &mut length,
                                    body,
                                    &mut size,
                                    true,
                                );
                                let benign_warns = png.get(|p| p.benign_errors_warn);
                                if length > 0 && !benign_warns {
                                    errmsg = Some(c"extra compressed data");
                                } else if size == 0 {
                                    if length > 0 {
                                        chunk_warning(png_ptr, c"extra compressed data");
                                    }
                                    png.finish(length);
                                    // The name, with its NUL: at most 79 bytes.
                                    let mut named = [0u8; 128];
                                    let n = name.len().min(127);
                                    named[..n].copy_from_slice(&name[..n]);
                                    // The profile, in the chunk buffer, is
                                    // the png_info's now, as upstream steals
                                    // its read buffer.
                                    // SAFETY: both are live and distinct, the
                                    // chunk buffer holds the profile, and
                                    // nothing droppable is live.
                                    let stored = unsafe {
                                        steal_iccp(
                                            png_ptr,
                                            info,
                                            Bytes::of(&named[..=n]),
                                            profile_length as usize,
                                        )
                                    };
                                    if let Err(message) = stored {
                                        png.get(|p| {
                                            if let Some(z) = p.read.inflater.as_mut() {
                                                z.detach();
                                            }
                                        });
                                        return png.invalid(Invalid(message));
                                    }
                                    png.get(|p| {
                                        if let Some(z) = p.read.inflater.as_mut() {
                                            z.detach();
                                        }
                                    });
                                    return Handled::Ok;
                                }
                                if errmsg.is_none() {
                                    errmsg = Some(stream_message(png));
                                }
                            }
                        }
                        // No layout: never, after `check_header` passed.
                        _ => {}
                    }
                }
            }
        }
        png.get(|p| {
            if let Some(z) = p.read.inflater.as_mut() {
                z.detach();
            }
        });
    }
    png.finish(length);
    if let Some(message) = errmsg {
        chunk_benign_error(png_ptr, message);
    }
    Handled::Error
}

/// `png_icc_check_tag_table` over the header and tag table in `profile`,
/// the first `table_end` bytes, raising each complaint as the scan finds it.
fn iccp_tag_table_ok(
    png_ptr: *mut PngStruct,
    name: &[u8],
    profile_length: u32,
    profile: *mut u8,
    table_end: usize,
) -> bool {
    // SAFETY: the buffer holds the header and the table just read.
    let bytes = unsafe { std::slice::from_raw_parts(profile, table_end) };
    let mut scan = icc::TagScan::new(profile_length, bytes);
    loop {
        match scan.step() {
            Scan::Warning(c) => raise_complaint(png_ptr, name, c),
            Scan::Failed(c) => {
                raise_complaint(png_ptr, name, c);
                return false;
            }
            Scan::Done => return true,
        }
    }
}

/// A chunk this build does not read yet: skipped, and not counted as seen.
fn skip_chunk(png_ptr: *mut PngStruct, length: u32) -> Handled {
    Png(png_ptr).finish(length);
    Handled::Discarded
}

/// `png_handle_chunk`: check the chunk's place and size, run its handler
/// and note it as seen.
///
/// # Safety
/// `png_ptr` and `info` are live, and the chunk header has just been read.
pub(crate) unsafe fn handle_chunk(
    png_ptr: *mut PngStruct,
    info: *mut PngInfo,
    length: u32,
) -> Handled {
    let png = Png(png_ptr);
    let name = png.get(|p| p.chunk_name);
    let known = Known::from_name(name.to_be_bytes());
    let mut handled = Handled::Error;
    let mut errmsg: Option<&'static CStr> = None;
    match known {
        Some(kind) if kind.supported() => {
            let (mode_bits, seen, max) = png.get(|p| (p.mode, p.read.seen, p.chunk_malloc_max));
            match dispatch::check(kind, mode_bits, seen, length, max as u64) {
                Verdict::MissingIhdr => chunk_error(png_ptr, c"missing IHDR"),
                Verdict::Refuse(why) => errmsg = Some(why.text()),
                // SAFETY: the caller's contract.
                Verdict::Handle => handled = run_handler(kind, png_ptr, info, length),
            }
        }
        _ => handled = handle_unknown(png_ptr, info, length, KEEP_AS_DEFAULT),
    }
    if let Some(why) = errmsg {
        if name & 0x2000_0000 == 0 {
            // A critical chunk: stop immediately.
            chunk_error(png_ptr, why);
        }
        // An ancillary chunk: skip its data.
        png.finish(length);
        chunk_benign_error(png_ptr, why);
    } else if handled.counts_as_seen()
        && let Some(kind) = known
    {
        png.get(|p| p.read.seen.add(kind));
    }
    handled
}

/// Run the handler of a supported chunk.
fn run_handler(kind: Known, png_ptr: *mut PngStruct, info: *mut PngInfo, length: u32) -> Handled {
    {
        match kind {
            Known::Ihdr => handle_ihdr(png_ptr, info),
            Known::Plte => handle_plte(png_ptr, info, length),
            Known::Iend => handle_iend(png_ptr, length),
            Known::Gama => handle_gama(png_ptr, info),
            Known::Sbit => handle_sbit(png_ptr, info, length),
            Known::Chrm => handle_chrm(png_ptr, info),
            Known::Srgb => handle_srgb(png_ptr, info),
            Known::Trns => handle_trns(png_ptr, info, length),
            Known::Bkgd => handle_bkgd(png_ptr, info, length),
            Known::Hist => handle_hist(png_ptr, info, length),
            Known::Phys => handle_phys(png_ptr, info),
            Known::Offs => handle_offs(png_ptr, info),
            Known::Time => handle_time(png_ptr, info),
            Known::Cicp => handle_cicp(png_ptr, info),
            Known::Clli => handle_clli(png_ptr, info),
            Known::Mdcv => handle_mdcv(png_ptr, info),
            Known::Exif => handle_exif(png_ptr, info, length),
            Known::Text => handle_text(png_ptr, info, length),
            Known::Ztxt => handle_ztxt(png_ptr, info, length),
            Known::Itxt => handle_itxt(png_ptr, info, length),
            Known::Splt => handle_splt(png_ptr, info, length),
            Known::Pcal => handle_pcal(png_ptr, info, length),
            Known::Scal => handle_scal(png_ptr, info, length),
            Known::Iccp => handle_iccp(png_ptr, info, length),
            // IDAT is handled by the caller.
            _ => skip_chunk(png_ptr, length),
        }
    }
}

/// `png_read_end`: the chunks after the image data, up to IEND. `info` may
/// be NULL, when the chunks are skipped.
///
/// # Safety
/// `png_ptr` is a live read struct and `info` is NULL or live.
pub(crate) unsafe fn read_end(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    let png = Png(png_ptr);
    // The image data may not have been read to its end, or read at all.
    if png.get(|p| for_chunk(p, IDAT.to_be_bytes()).unwrap_or(0)) == 0 {
        // SAFETY: the caller's contract.
        unsafe { crate::read::read_finish_idat(png_ptr) };
    }
    // Report a palette index past the palette.
    let palette_overrun = png.get(|p| {
        p.read.image.is_some_and(|i| i.color_type == 3)
            && p.read.num_palette_max >= i32::from(p.working.num_palette)
    });
    if palette_overrun {
        benign_error(png_ptr, c"Read palette index exceeding num_palette");
    }
    loop {
        // SAFETY: the caller's contract.
        let length = unsafe { read_chunk_header(png_ptr) };
        let name = png.get(|p| p.chunk_name);
        if name != IDAT {
            png.get(|p| p.mode |= mode::HAVE_CHUNK_AFTER_IDAT | mode::AFTER_IDAT);
        }
        if name == IEND || name == IHDR {
            // SAFETY: the caller's contract.
            unsafe { handle_chunk(png_ptr, info, length) };
        } else if info.is_null() {
            png.finish(length);
        } else {
            let keep = png.get(|p| for_chunk(p, name.to_be_bytes()).unwrap_or(0));
            if keep != 0 {
                // `too_many_idats` (verified, FV2).
                if name == IDAT
                    && png.get(|p| dispatch::too_many_idats(length, p.read.zstream_ended, p.mode))
                {
                    chunk_benign_error(png_ptr, c".Too many IDATs found");
                }
                handle_unknown(png_ptr, info, length, i32::from(keep));
                if name == PLTE {
                    png.get(|p| p.mode |= mode::HAVE_PLTE);
                }
            } else if name == IDAT {
                // Zero-length IDATs are legal after the last one, but not
                // after other chunks. The reader does not always read all
                // the deflate data, so longer ones are tolerated too.
                if png.get(|p| dispatch::too_many_idats(length, p.read.zstream_ended, p.mode)) {
                    chunk_benign_error(png_ptr, c"..Too many IDATs found");
                }
                png.finish(length);
            } else {
                // SAFETY: the caller's contract.
                unsafe { handle_chunk(png_ptr, info, length) };
            }
        }
        if png.get(|p| p.mode & mode::HAVE_IEND != 0) {
            break;
        }
    }
}

/// `png_read_info`: the signature and every chunk up to the start of the
/// image data.
///
/// # Safety
/// `png_ptr` is a live read struct and `info` a live png_info.
pub(crate) unsafe fn read_info(png_ptr: *mut PngStruct, info: *mut PngInfo) {
    let png = Png(png_ptr);
    // SAFETY: the caller's contract.
    unsafe { read_sig(png_ptr, info) };
    loop {
        // SAFETY: the caller's contract.
        let length = unsafe { read_chunk_header(png_ptr) };
        let name = png.get(|p| p.chunk_name);
        if name == IDAT {
            let (mode_bits, color_type) =
                png.get(|p| (p.mode, p.read.image.map_or(0, |i| i.color_type)));
            // Verified (PG1): the gate.
            match dispatch::idat_gate(mode_bits, color_type) {
                IdatGate::MissingIhdr => chunk_error(png_ptr, c"Missing IHDR before IDAT"),
                IdatGate::MissingPlte => chunk_error(png_ptr, c"Missing PLTE before IDAT"),
                IdatGate::TooMany => chunk_benign_error(png_ptr, c"Too many IDATs found"),
                IdatGate::Start => {}
            }
            png.get(|p| p.mode |= mode::HAVE_IDAT);
        } else if png.get(|p| p.mode & mode::HAVE_IDAT != 0) {
            png.get(|p| p.mode |= mode::HAVE_CHUNK_AFTER_IDAT | mode::AFTER_IDAT);
        }
        if name == IHDR || name == IEND {
            // SAFETY: the caller's contract.
            unsafe { handle_chunk(png_ptr, info, length) };
            continue;
        }
        let keep = png.get(|p| for_chunk(p, name.to_be_bytes()).unwrap_or(0));
        if keep != 0 {
            // The application asked to keep or discard this chunk as an
            // unknown one.
            handle_unknown(png_ptr, info, length, i32::from(keep));
            if name == PLTE {
                png.get(|p| p.mode |= mode::HAVE_PLTE);
            } else if name == IDAT {
                png.get(|p| p.read.idat_size = 0);
                break;
            }
        } else if name == IDAT {
            png.get(|p| p.read.idat_size = length);
            break;
        } else {
            // SAFETY: the caller's contract.
            unsafe { handle_chunk(png_ptr, info, length) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::{chunk, read_struct, warnings};
    use cg_libpng_core::chunk::SIGNATURE;
    use cg_libpng_core::info::{
        INFO_BKGD, INFO_CHRM, INFO_CICP, INFO_CLLI, INFO_EXIF, INFO_GAMA, INFO_HIST, INFO_ICCP,
        INFO_MDCV, INFO_OFFS, INFO_PCAL, INFO_PHYS, INFO_PLTE, INFO_SBIT, INFO_SCAL, INFO_SRGB,
        INFO_TIME, INFO_TRNS,
    };

    fn ihdr(w: u32, h: u32, depth: u8, color: u8) -> Vec<u8> {
        let mut d = Vec::new();
        d.extend_from_slice(&w.to_be_bytes());
        d.extend_from_slice(&h.to_be_bytes());
        d.extend_from_slice(&[depth, color, 0, 0, 0]);
        chunk(b"IHDR", &d)
    }

    fn png(chunks: &[Vec<u8>]) -> Vec<u8> {
        let mut out = SIGNATURE.to_vec();
        for c in chunks {
            out.extend_from_slice(c);
        }
        // The data that ends read_info.
        out.extend(chunk(b"IDAT", &[1, 2, 3]));
        out
    }

    /// Read the info of `stream`, with benign errors as warnings.
    fn read(stream: Vec<u8>) -> (Box<PngStruct>, Box<PngInfo>, Vec<String>) {
        let (mut p, _src) = read_struct(stream);
        std::mem::forget(_src);
        p.benign_errors_warn = true;
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        (p, info, w)
    }

    #[test]
    fn reads_the_header_and_stops_at_the_image_data() {
        let (p, info, w) = read(png(&[ihdr(7, 5, 8, 2)]));
        assert!(w.is_empty(), "{w:?}");
        assert_eq!((info.ihdr.width, info.ihdr.height), (7, 5));
        assert_eq!((info.ihdr.bit_depth, info.ihdr.color_type), (8, 2));
        assert_eq!(p.read.image, Some(info.ihdr));
        assert_eq!(p.read.idat_size, 3);
        assert_eq!(p.read.sig_bytes, 8);
        assert_ne!(p.mode & mode::HAVE_SIGNATURE, 0);
        assert_eq!(
            p.mode & (mode::HAVE_IHDR | mode::HAVE_IDAT),
            mode::HAVE_IHDR | mode::HAVE_IDAT
        );
        assert!(p.read.seen.has(Known::Ihdr));
    }

    fn be(values: &[u32]) -> Vec<u8> {
        values.iter().flat_map(|v| v.to_be_bytes()).collect()
    }

    #[test]
    fn the_simple_chunks_fill_the_info() {
        let mut mdcv = Vec::new();
        for v in [1u16, 2, 3, 4, 5, 6, 7, 8] {
            mdcv.extend_from_slice(&v.to_be_bytes());
        }
        mdcv.extend(be(&[1000, 5]));
        let (p, info, w) = read(png(&[
            ihdr(4, 4, 8, 2),
            chunk(b"gAMA", &be(&[45455])),
            chunk(
                b"cHRM",
                &be(&[31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000]),
            ),
            chunk(b"sBIT", &[5, 6, 7]),
            chunk(b"pHYs", &[0, 0, 0x0b, 0x13, 0, 0, 0x0b, 0x13, 1]),
            chunk(b"oFFs", &[0, 0, 0, 10, 0xff, 0xff, 0xff, 0xf6, 1]),
            chunk(b"tIME", &[0x07, 0xe9, 12, 31, 23, 59, 58]),
            chunk(b"cICP", &[1, 13, 0, 1]),
            chunk(b"cLLI", &be(&[10_000, 4000])),
            chunk(b"mDCV", &mdcv),
            chunk(b"eXIf", &[0x49, 0x49, 0x2a, 0x00, 8, 0, 0, 0]),
            chunk(b"bKGD", &[0, 1, 0, 2, 0, 3]),
        ]));
        assert!(w.is_empty(), "{w:?}");
        for bit in [
            INFO_GAMA, INFO_CHRM, INFO_SBIT, INFO_PHYS, INFO_OFFS, INFO_TIME, INFO_CICP, INFO_CLLI,
            INFO_MDCV, INFO_EXIF, INFO_BKGD,
        ] {
            assert_eq!(info.valid & bit, bit, "{bit:#x}");
        }
        assert_eq!(info.gamma, 45455);
        assert_eq!(info.chrm.white_x, 31270);
        assert_eq!(info.chrm.blue_y, 6000);
        assert_eq!(
            (info.sig_bit.red, info.sig_bit.green, info.sig_bit.blue),
            (5, 6, 7)
        );
        assert_eq!((info.x_pixels_per_unit, info.phys_unit_type), (2835, 1));
        assert_eq!((info.x_offset, info.y_offset), (10, -10));
        assert_eq!((info.mod_time.year, info.mod_time.second), (2025, 58));
        assert_eq!(info.max_cll, 10_000);
        assert_eq!(info.mastering.red_x, 1);
        assert_eq!(info.mastering.white_x, 7);
        assert_eq!((info.background.red, info.background.blue), (1, 3));
        assert_eq!(info.exif.len, 8);
        assert_eq!(p.read.chunk_gamma, 45455);
    }

    #[test]
    fn a_palette_image_reads_its_palette_and_the_chunks_after_it() {
        let plte = [255, 0, 0, 0, 255, 0, 0, 0, 255];
        let (p, info, w) = read(png(&[
            ihdr(4, 4, 8, 3),
            chunk(b"PLTE", &plte),
            chunk(b"tRNS", &[10, 20]),
            chunk(b"hIST", &[0, 1, 0, 2, 0, 3]),
            chunk(b"bKGD", &[1]),
        ]));
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.num_palette, 3);
        // SAFETY: `info.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        assert_eq!(unsafe { info.palette.as_slice() }[1].green, 255);
        assert_ne!(p.mode & mode::HAVE_PLTE, 0);
        assert_eq!(
            info.valid & (INFO_PLTE | INFO_TRNS | INFO_HIST | INFO_BKGD),
            INFO_PLTE | INFO_TRNS | INFO_HIST | INFO_BKGD
        );
        assert_eq!(info.num_trans, 2);
        assert_eq!(p.working.num_trans, 2);
        // SAFETY: `info.hist` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        assert_eq!(unsafe { info.hist.as_slice() }[2], 3);
        // The palette index became its colour.
        assert_eq!((info.background.index, info.background.green), (1, 255));
    }

    #[test]
    fn a_palette_longer_than_the_bit_depth_allows_is_cut() {
        // Two bits allow 4 entries; the chunk holds 6.
        let plte: Vec<u8> = (1..=18).collect();
        let (_, info, w) = read(png(&[ihdr(4, 4, 2, 3), chunk(b"PLTE", &plte)]));
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.num_palette, 4);
        // SAFETY: `info.palette` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        assert_eq!(unsafe { info.palette.as_slice() }[3].red, 10);
    }

    #[test]
    fn gray_and_rgb_transparency_are_a_colour() {
        let (p, info, w) = read(png(&[ihdr(2, 2, 16, 0), chunk(b"tRNS", &[0x12, 0x34])]));
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.trans_color.gray, 0x1234);
        assert_eq!(p.working.num_trans, 1);
        let (_, info, w) = read(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"tRNS", &[0, 1, 0, 2, 0, 3]),
        ]));
        assert!(w.is_empty(), "{w:?}");
        assert_eq!((info.trans_color.red, info.trans_color.blue), (1, 3));
    }

    #[test]
    fn the_gamma_follows_the_chunk_precedence() {
        // sRGB, then gAMA: sRGB's gamma stays.
        let (p, ..) = read(png(&[
            ihdr(1, 1, 8, 2),
            chunk(b"sRGB", &[0]),
            chunk(b"gAMA", &be(&[50000])),
        ]));
        assert_eq!(p.read.chunk_gamma, 45455);
        // gAMA, then sRGB: sRGB replaces it.
        let (p, ..) = read(png(&[
            ihdr(1, 1, 8, 2),
            chunk(b"gAMA", &be(&[50000])),
            chunk(b"sRGB", &[0]),
        ]));
        assert_eq!(p.read.chunk_gamma, 45455);
        // gAMA alone.
        let (p, ..) = read(png(&[ihdr(1, 1, 8, 2), chunk(b"gAMA", &be(&[50000]))]));
        assert_eq!(p.read.chunk_gamma, 50000);
    }

    /// The warnings a stream of `ihdr` and `extra` raises with benign
    /// errors allowed, and the info.
    fn refused(first: Vec<u8>, extra: Vec<Vec<u8>>) -> (Box<PngInfo>, Vec<String>) {
        let mut chunks = vec![first];
        chunks.extend(extra);
        let (_, info, w) = read(png(&chunks));
        (info, w)
    }

    fn one_warning(w: &[String], ends: &str) {
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(w[0].ends_with(ends), "{w:?}");
    }

    #[test]
    fn refused_chunks_are_benign_errors_and_leave_the_info_alone() {
        let rgb = || ihdr(4, 4, 8, 2);
        let (info, w) = refused(rgb(), vec![chunk(b"gAMA", &be(&[0x8000_0000]))]);
        one_warning(&w, "invalid");
        assert_eq!(info.valid & INFO_GAMA, 0);
        let (info, w) = refused(rgb(), vec![chunk(b"sRGB", &[4])]);
        one_warning(&w, "invalid");
        assert_eq!(info.valid & INFO_SRGB, 0);
        let (info, w) = refused(rgb(), vec![chunk(b"sBIT", &[5, 6])]);
        one_warning(&w, "bad length");
        assert_eq!(info.valid & INFO_SBIT, 0);
        let (_, w) = refused(rgb(), vec![chunk(b"sBIT", &[5, 6, 9])]);
        one_warning(&w, "invalid");
        let (_, w) = refused(
            rgb(),
            vec![chunk(b"cHRM", &be(&[0x8000_0000, 1, 2, 3, 4, 5, 6, 7]))],
        );
        one_warning(&w, "invalid");
        let (_, w) = refused(rgb(), vec![chunk(b"eXIf", &[1, 2, 3, 4])]);
        one_warning(&w, "invalid");
        let (_, w) = refused(rgb(), vec![chunk(b"bKGD", &[1, 1, 0, 2, 0, 3])]);
        one_warning(&w, "invalid color");
    }

    #[test]
    fn refused_chunks_are_skipped_and_the_stream_goes_on() {
        // The chunk after a refused one is still read.
        let (info, w) = refused(
            ihdr(4, 4, 8, 2),
            vec![chunk(b"sRGB", &[9]), chunk(b"gAMA", &be(&[45455]))],
        );
        one_warning(&w, "invalid");
        assert_eq!(info.gamma, 45455);
    }

    #[test]
    fn chunks_out_of_place_or_repeated_are_refused_by_the_table() {
        let rgb = || ihdr(4, 4, 8, 2);
        let (_, w) = refused(
            rgb(),
            vec![chunk(b"gAMA", &be(&[1])), chunk(b"gAMA", &be(&[2]))],
        );
        one_warning(&w, "duplicate");
        let (_, w) = refused(
            rgb(),
            vec![chunk(b"PLTE", &[1, 2, 3]), chunk(b"gAMA", &be(&[1]))],
        );
        one_warning(&w, "out of place");
        let (_, w) = refused(rgb(), vec![chunk(b"gAMA", &[0, 0, 1])]);
        one_warning(&w, "too short");
        let (_, w) = refused(rgb(), vec![chunk(b"gAMA", &[0, 0, 0, 0, 1])]);
        one_warning(&w, "too long");
    }

    #[test]
    fn palette_and_transparency_that_do_not_fit_are_refused() {
        let (_, w) = refused(ihdr(4, 4, 8, 0), vec![chunk(b"PLTE", &[1, 2, 3])]);
        one_warning(&w, "ignored in grayscale PNG");
        let (_, w) = refused(ihdr(4, 4, 8, 2), vec![chunk(b"PLTE", &[1, 2, 3, 4])]);
        one_warning(&w, "invalid");
        // A colour image's palette after tRNS is out of place.
        let (_, w) = refused(
            ihdr(4, 4, 8, 2),
            vec![
                chunk(b"tRNS", &[0, 1, 0, 2, 0, 3]),
                chunk(b"PLTE", &[1, 2, 3]),
            ],
        );
        one_warning(&w, "out of place");
        let (_, w) = refused(ihdr(4, 4, 8, 6), vec![chunk(b"tRNS", &[0, 1])]);
        one_warning(&w, "invalid with alpha channel");
        let (_, w) = refused(ihdr(4, 4, 8, 0), vec![chunk(b"tRNS", &[0, 1, 2])]);
        one_warning(&w, "invalid");
        let (_, w) = refused(
            ihdr(4, 4, 8, 3),
            vec![chunk(b"PLTE", &[1, 2, 3]), chunk(b"tRNS", &[1, 2])],
        );
        one_warning(&w, "invalid");
        let (_, w) = refused(
            ihdr(4, 4, 8, 3),
            vec![chunk(b"PLTE", &[1, 2, 3]), chunk(b"hIST", &[0, 1, 0, 2])],
        );
        one_warning(&w, "invalid");
        let (_, w) = refused(
            ihdr(4, 4, 8, 3),
            vec![chunk(b"PLTE", &[1, 2, 3]), chunk(b"bKGD", &[1])],
        );
        one_warning(&w, "invalid index");
    }

    #[test]
    fn a_bad_crc_in_a_palette_the_image_does_not_need_is_a_warning() {
        // The palette of an RGB image is handled as an ancillary chunk, so
        // a bad CRC warns and the chunk is still used.
        let mut plte = chunk(b"PLTE", &[1, 2, 3]);
        let n = plte.len();
        plte[n - 1] ^= 0xff;
        let (_, info, w) = read(png(&[ihdr(4, 4, 8, 2), plte]));
        one_warning(&w, "CRC error");
        assert_eq!(info.num_palette, 1);
    }

    // ---------------------------------------------- text, sPLT, pCAL, sCAL

    use crate::calibration::{png_get_pCAL, png_get_sCAL};
    use crate::data_chunks::{png_get_sPLT, png_get_text, png_get_unknown_chunks};
    use cg_libpng_core::chunkdata::{KEEP_ALWAYS, KEEP_IF_SAFE};
    /// `png_set_keep_unknown_chunks` on a struct a test built.
    fn keep_set(p: &mut PngStruct, keep: i32, names: &[[u8; 4]], num: i32) {
        let records: Vec<u8> = names
            .iter()
            .flat_map(|n| [n[0], n[1], n[2], n[3], 0])
            .collect();
        // SAFETY: `p` is live; the records are `num` of five bytes.
        let set = unsafe { crate::keep::set(p, keep, records.as_ptr(), num) };
        set.unwrap();
    }
    use std::ffi::c_void;

    /// A C string at `p`, as text.
    fn cstr(p: *const c_char) -> String {
        // SAFETY: the library hands out NUL-terminated strings.
        unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
    }

    /// The text entries of the info: (compression, key, text, itxt_length,
    /// lang, lang_key).
    fn texts(
        p: &PngStruct,
        info: &mut PngInfo,
    ) -> Vec<(i32, String, String, usize, String, String)> {
        let mut ptr: *mut Text = std::ptr::null_mut();
        let mut n: c_int = 0;
        // SAFETY: both are live.
        unsafe { png_get_text(p, info, &mut ptr, &mut n) };
        (0..usize::try_from(n).unwrap())
            .map(|i| {
                let at = ptr.wrapping_add(i);
                // SAFETY: entry `i` is inside the array the getter returned.
                let t = unsafe { at.read() };
                let opt = |q: *mut c_char| if q.is_null() { String::new() } else { cstr(q) };
                (
                    t.compression,
                    cstr(t.key),
                    opt(t.text),
                    t.itxt_length,
                    opt(t.lang),
                    opt(t.lang_key),
                )
            })
            .collect()
    }

    #[test]
    fn text_chunks_become_text_entries() {
        let z = crate::testutil::zlib_stored(b"compressed text");
        let mut ztxt = b"zkey\0\0".to_vec();
        ztxt.extend_from_slice(&z);
        let mut itxt_plain = b"ikey\0\0\0en\0Schl\0plain".to_vec();
        let mut itxt_z = b"zikey\0\x01\0de\0\0".to_vec();
        itxt_z.extend_from_slice(&z);
        itxt_plain.shrink_to_fit();
        let (p, mut info, w) = read(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"tEXt", b"Title\0A title"),
            chunk(b"zTXt", &ztxt),
            chunk(b"iTXt", &itxt_plain),
            chunk(b"iTXt", &itxt_z),
        ]));
        assert!(w.is_empty(), "{w:?}");
        let t = texts(&p, &mut info);
        assert_eq!(t.len(), 4);
        assert_eq!(
            t[0],
            (
                -1,
                "Title".into(),
                "A title".into(),
                0,
                String::new(),
                String::new()
            )
        );
        assert_eq!(t[1].0, 0);
        assert_eq!(
            (t[1].1.as_str(), t[1].2.as_str()),
            ("zkey", "compressed text")
        );
        assert_eq!(
            (t[2].0, t[2].1.as_str(), t[2].2.as_str()),
            (1, "ikey", "plain")
        );
        assert_eq!(
            (t[2].3, t[2].4.as_str(), t[2].5.as_str()),
            (5, "en", "Schl")
        );
        assert_eq!(
            (t[3].0, t[3].2.as_str(), t[3].3),
            (2, "compressed text", 15)
        );
        assert_eq!(t[3].4, "de");
    }

    #[test]
    fn text_without_a_nul_or_with_nothing_after_it() {
        let (p, mut info, w) = read(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"tEXt", b"onlykey"),
            chunk(b"tEXt", b"k\0"),
        ]));
        assert!(w.is_empty(), "{w:?}");
        let t = texts(&p, &mut info);
        assert_eq!((t[0].1.as_str(), t[0].2.as_str()), ("onlykey", ""));
        assert_eq!((t[1].1.as_str(), t[1].2.as_str()), ("k", ""));
    }

    #[test]
    fn refused_text_chunks_are_benign_errors() {
        let z = crate::testutil::zlib_stored(b"x");
        let with = |prefix: &[u8]| {
            let mut d = prefix.to_vec();
            d.extend_from_slice(&z);
            d
        };
        let rgb = || ihdr(2, 2, 8, 2);
        let (_, w) = refused(rgb(), vec![chunk(b"zTXt", &with(b"\0\0"))]);
        one_warning(&w, "bad keyword");
        let (_, w) = refused(rgb(), vec![chunk(b"zTXt", &with(b"k\0\x01"))]);
        one_warning(&w, "unknown compression type");
        let (_, w) = refused(rgb(), vec![chunk(b"zTXt", b"k\0\0")]);
        one_warning(&w, "too short");
        let (_, w) = refused(rgb(), vec![chunk(b"zTXt", b"abcdefghijkl\0\0")]);
        one_warning(&w, "truncated");
        let (_, w) = refused(rgb(), vec![chunk(b"zTXt", &with(b"k\0\0")[..9])]);
        assert_eq!(w.len(), 1, "{w:?}");
        let (_, w) = refused(rgb(), vec![chunk(b"iTXt", b"\0\0\0\0\0\0")]);
        one_warning(&w, "bad keyword");
        let (_, w) = refused(rgb(), vec![chunk(b"iTXt", b"k\0\x05\0\0\0x")]);
        one_warning(&w, "bad compression info");
        let (_, w) = refused(rgb(), vec![chunk(b"iTXt", &with(b"k\0\x01\0\0\0")[..9])]);
        assert_eq!(w.len(), 1, "{w:?}");
    }

    #[test]
    fn text_over_the_cache_limit_is_dropped() {
        let (mut p, _src) = read_struct(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"tEXt", b"a\0one"),
            chunk(b"tEXt", b"b\0two"),
            chunk(b"tEXt", b"c\0three"),
        ]));
        p.benign_errors_warn = true;
        p.chunk_cache_max = 3;
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        // The second chunk used the last room: it is reported, and the
        // third is dropped quietly.
        one_warning(&w, "no space in chunk cache");
        let t = texts(&p, &mut info);
        assert_eq!(t.len(), 1);
        assert_eq!(t[0].1, "a");
    }

    #[test]
    fn splt_chunks_become_palettes() {
        let mut d = b"pal\0\x08".to_vec();
        d.extend_from_slice(&[1, 2, 3, 4, 0, 5, 5, 6, 7, 8, 1, 0]);
        let (p, mut info, w) = read(png(&[ihdr(2, 2, 8, 2), chunk(b"sPLT", &d)]));
        assert!(w.is_empty(), "{w:?}");
        let mut got: *mut Splt = std::ptr::null_mut();
        // SAFETY: both are live.
        let n = unsafe { png_get_sPLT(&*p, &mut *info, &mut got) };
        assert_eq!(n, 1);
        // SAFETY: the getter returned one entry.
        let pal = unsafe { got.read() };
        assert_eq!(
            (cstr(pal.name), pal.depth, pal.nentries),
            ("pal".into(), 8, 2)
        );
        // SAFETY: the palette has two entries.
        let e = unsafe { std::slice::from_raw_parts(pal.entries, 2) };
        assert_eq!((e[0].red, e[0].alpha, e[0].frequency), (1, 4, 5));
        assert_eq!((e[1].blue, e[1].frequency), (7, 256));
    }

    #[test]
    fn malformed_splt_chunks_are_warned_about() {
        let (_, w) = refused(ihdr(2, 2, 8, 2), vec![chunk(b"sPLT", b"name")]);
        one_warning(&w, "malformed sPLT chunk");
        let (_, w) = refused(ihdr(2, 2, 8, 2), vec![chunk(b"sPLT", b"p\0\x08\x01\x02")]);
        one_warning(&w, "sPLT chunk has bad length");
    }

    #[test]
    fn pcal_and_scal_chunks_fill_the_info() {
        let mut pcal = b"scale\0".to_vec();
        pcal.extend_from_slice(&(-5i32).to_be_bytes());
        pcal.extend_from_slice(&7i32.to_be_bytes());
        pcal.extend_from_slice(&[0, 2]);
        pcal.extend_from_slice(b"mm\x001.5\x002");
        let (p, mut info, w) = read(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"pCAL", &pcal),
            chunk(b"sCAL", b"\x021.5\x00200"),
        ]));
        assert!(w.is_empty(), "{w:?}");
        let (mut purpose, mut units): (*mut c_char, *mut c_char) =
            (std::ptr::null_mut(), std::ptr::null_mut());
        let (mut x0, mut x1, mut kind, mut n) = (0, 0, 0, 0);
        let mut params: *mut *mut c_char = std::ptr::null_mut();
        // SAFETY: both are live and every output is valid.
        let got = unsafe {
            png_get_pCAL(
                &*p,
                &mut *info,
                &mut purpose,
                &mut x0,
                &mut x1,
                &mut kind,
                &mut n,
                &mut units,
                &mut params,
            )
        };
        assert_eq!(got, INFO_PCAL);
        assert_eq!(
            (cstr(purpose), x0, x1, kind, n, cstr(units)),
            ("scale".into(), -5, 7, 0, 2, "mm".into())
        );
        let second = params.wrapping_add(1);
        // SAFETY: two parameters and the NULL after them.
        let a = unsafe { params.read() };
        // SAFETY: as above.
        let b = unsafe { second.read() };
        assert_eq!((cstr(a), cstr(b)), ("1.5".into(), "2".into()));
        let (mut unit, mut width, mut height) = (0, 0.0, 0.0);
        // SAFETY: both are live and every output is valid.
        let got = unsafe { png_get_sCAL(&*p, &mut *info, &mut unit, &mut width, &mut height) };
        assert_eq!((got, unit, width, height), (INFO_SCAL, 2, 1.5, 200.0));
    }

    #[test]
    fn refused_pcal_and_scal_chunks() {
        let rgb = || ihdr(2, 2, 8, 2);
        let (_, w) = refused(rgb(), vec![chunk(b"pCAL", b"scale\0\0\0\0\0\0\0\0\0\0\0")]);
        one_warning(&w, "invalid");
        let mut bad = b"p\0".to_vec();
        bad.extend_from_slice(&[0; 8]);
        bad.extend_from_slice(&[0, 3]);
        bad.extend_from_slice(b"mm\0a\0b");
        let (_, w) = refused(rgb(), vec![chunk(b"pCAL", &bad)]);
        one_warning(&w, "invalid parameter count");
        let (_, w) = refused(rgb(), vec![chunk(b"sCAL", b"\x031\x001")]);
        one_warning(&w, "invalid unit");
        let (_, w) = refused(rgb(), vec![chunk(b"sCAL", b"\x01-1\x001")]);
        one_warning(&w, "non-positive width");
        let (_, w) = refused(rgb(), vec![chunk(b"sCAL", b"\x011\x00x")]);
        one_warning(&w, "bad height format");
    }

    fn unknown_chunks(p: &PngStruct, info: &mut PngInfo) -> Vec<(String, Vec<u8>, u8)> {
        let mut ptr: *mut UnknownChunk = std::ptr::null_mut();
        // SAFETY: both are live.
        let n = unsafe { png_get_unknown_chunks(p, info, &mut ptr) };
        (0..usize::try_from(n).unwrap())
            .map(|i| {
                let at = ptr.wrapping_add(i);
                // SAFETY: entry `i` is inside the array the getter returned.
                let c = unsafe { at.read() };
                let name = String::from_utf8_lossy(&c.name[..4]).into_owned();
                let data = if c.size == 0 {
                    Vec::new()
                } else {
                    // SAFETY: the chunk holds `size` bytes.
                    unsafe { std::slice::from_raw_parts(c.data, c.size) }.to_vec()
                };
                (name, data, c.location)
            })
            .collect()
    }

    /// Read `stream` with the unknown-chunk policy `keep` as the default.
    fn read_keeping(stream: Vec<u8>, keep: i32) -> (Box<PngStruct>, Box<PngInfo>, Vec<String>) {
        let (mut p, _src) = read_struct(stream);
        p.benign_errors_warn = true;
        keep_set(&mut p, keep, &[], 0);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        (p, info, w)
    }

    #[test]
    fn unknown_chunks_are_dropped_by_default_and_kept_when_asked() {
        let stream = || {
            png(&[
                ihdr(2, 2, 8, 2),
                chunk(b"vpAg", &[1, 2, 3]),
                chunk(b"prVt", &[9]),
                chunk(b"gAMA", &be(&[45455])),
            ])
        };
        let (p, mut info, w) = read_keeping(stream(), KEEP_AS_DEFAULT);
        assert!(w.is_empty(), "{w:?}");
        assert!(unknown_chunks(&p, &mut info).is_empty());
        // Always: both, with the place they came at (after IHDR).
        let (p, mut info, w) = read_keeping(stream(), KEEP_ALWAYS);
        assert!(w.is_empty(), "{w:?}");
        let got = unknown_chunks(&p, &mut info);
        assert_eq!(got.len(), 2);
        assert_eq!(
            (got[0].0.as_str(), got[0].1.as_slice()),
            ("vpAg", &[1u8, 2, 3][..])
        );
        assert_eq!(got[0].2, 1);
        assert_eq!(
            (got[1].0.as_str(), got[1].1.as_slice()),
            ("prVt", &[9u8][..])
        );
        // If safe: vpAg is safe to copy (bit 5 of the last letter), prVt is not.
        let (p, mut info, _) = read_keeping(stream(), KEEP_IF_SAFE);
        let got = unknown_chunks(&p, &mut info);
        assert_eq!(got.len(), 2, "both are ancillary");
        assert_eq!(info.gamma, 45455, "known chunks are still read");
    }

    #[test]
    fn a_chunk_with_its_own_policy_is_handled_as_unknown() {
        let (mut p, _src) = read_struct(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"gAMA", &be(&[45455])),
            chunk(b"tIME", &[0x07, 0xe9, 12, 31, 23, 59, 58]),
        ]));
        p.benign_errors_warn = true;
        keep_set(&mut p, KEEP_ALWAYS, &[*b"gAMA"], 1);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        assert!(warnings().is_empty());
        assert_eq!(info.valid & INFO_GAMA, 0, "gAMA was kept as unknown");
        assert_eq!(info.valid & INFO_TIME, INFO_TIME);
        assert_eq!(unknown_chunks(&p, &mut info)[0].0, "gAMA");
    }

    thread_local! {
        static SEEN_BY_USER: std::cell::RefCell<Vec<(String, usize)>> = const { std::cell::RefCell::new(Vec::new()) };
        static USER_RETURNS: std::cell::Cell<c_int> = const { std::cell::Cell::new(0) };
    }

    /// # Safety
    /// `chunk` is the live unknown chunk the reader passes.
    unsafe extern "C-unwind" fn user_chunk(
        _png: *mut PngStruct,
        chunk: *mut UnknownChunk,
    ) -> c_int {
        // SAFETY: the library passes a live chunk.
        let c = unsafe { chunk.read() };
        SEEN_BY_USER.with(|s| {
            s.borrow_mut()
                .push((String::from_utf8_lossy(&c.name[..4]).into_owned(), c.size));
        });
        USER_RETURNS.with(std::cell::Cell::get)
    }

    fn read_with_user(
        stream: Vec<u8>,
        returns: c_int,
        default: i32,
    ) -> (Box<PngStruct>, Box<PngInfo>, Vec<String>) {
        SEEN_BY_USER.with(|s| s.borrow_mut().clear());
        USER_RETURNS.with(|r| r.set(returns));
        let (mut p, _src) = read_struct(stream);
        p.benign_errors_warn = true;
        p.app_warnings_warn = true;
        p.read_user_chunk_fn = Some(crate::call_out::App::<crate::state::UserChunkFn>::new(
            user_chunk,
        ));
        p.user_chunk_ptr = std::ptr::null_mut::<c_void>();
        keep_set(&mut p, default, &[], 0);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        (p, info, w)
    }

    #[test]
    fn the_user_chunk_callback_sees_the_chunk_and_can_take_it() {
        let stream = || png(&[ihdr(2, 2, 8, 2), chunk(b"vpAg", &[1, 2, 3])]);
        // Handled: not kept, whatever the policy.
        let (p, mut info, w) = read_with_user(stream(), 1, KEEP_ALWAYS);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(
            SEEN_BY_USER.with(|s| s.borrow().clone()),
            vec![("vpAg".to_string(), 3)]
        );
        assert!(unknown_chunks(&p, &mut info).is_empty());
        // Not handled: kept if safe, with a warning that the application
        // did not ask for that.
        let (p, mut info, w) = read_with_user(stream(), 0, KEEP_AS_DEFAULT);
        assert_eq!(w.len(), 2, "{w:?}");
        assert!(w[0].ends_with("Saving unknown chunk:"), "{w:?}");
        assert!(w[1].contains("forcing save of an unhandled chunk"), "{w:?}");
        assert_eq!(unknown_chunks(&p, &mut info).len(), 1);
        // Not handled, and the application asked to keep it: no warning.
        let (p, mut info, w) = read_with_user(stream(), 0, KEEP_ALWAYS);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(unknown_chunks(&p, &mut info).len(), 1);
    }

    #[test]
    fn unknown_chunks_over_the_cache_limit_are_not_stored() {
        let (mut p, _src) = read_struct(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"vpAg", &[1]),
            chunk(b"vpAh", &[2]),
            chunk(b"vpAi", &[3]),
        ]));
        p.benign_errors_warn = true;
        p.chunk_cache_max = 3;
        keep_set(&mut p, KEEP_ALWAYS, &[], 0);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        // The first is stored, the second used the last room and is
        // reported, the third is dropped quietly.
        one_warning(&warnings(), "no space in chunk cache");
        assert_eq!(unknown_chunks(&p, &mut info).len(), 1);
    }

    #[test]
    fn an_unknown_chunk_longer_than_the_memory_limit_is_dropped_with_a_warning() {
        let (mut p, _src) = read_struct(png(&[ihdr(2, 2, 8, 2), chunk(b"vpAg", &[0; 100])]));
        p.benign_errors_warn = true;
        p.chunk_malloc_max = 50;
        keep_set(&mut p, KEEP_ALWAYS, &[], 0);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        one_warning(&warnings(), "unknown chunk exceeds memory limits");
        assert!(unknown_chunks(&p, &mut info).is_empty());
    }

    /// Read the info of `stream` under the memory limit `max`, with benign
    /// errors as warnings.
    fn read_limited(stream: Vec<u8>, max: usize) -> (Box<PngStruct>, Box<PngInfo>, Vec<String>) {
        let (mut p, src) = read_struct(stream);
        std::mem::forget(src);
        p.benign_errors_warn = true;
        p.chunk_malloc_max = max;
        keep_set(&mut p, KEEP_ALWAYS, &[], 0);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        (p, info, w)
    }

    #[test]
    fn an_unknown_chunk_of_exactly_the_memory_limit_is_kept() {
        let stream = || png(&[ihdr(2, 2, 8, 2), chunk(b"vpAg", &[7; 100])]);
        let (p, mut info, w) = read_limited(stream(), 100);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(unknown_chunks(&p, &mut info).len(), 1);
        let (p, mut info, w) = read_limited(stream(), 99);
        one_warning(&w, "unknown chunk exceeds memory limits");
        assert!(unknown_chunks(&p, &mut info).is_empty());
    }

    #[test]
    fn a_text_buffer_with_its_nul_is_within_the_memory_limit() {
        // A tEXt of 7 bytes passes the table's limit of 7 but its buffer,
        // with the NUL, is 8 bytes, as png_read_buffer is asked for.
        let stream = || png(&[ihdr(2, 2, 8, 2), chunk(b"tEXt", b"k\0hello")]);
        let (p, mut info, w) = read_limited(stream(), 7);
        one_warning(&w, "out of memory");
        assert!(texts(&p, &mut info).is_empty());
        let (p, mut info, w) = read_limited(stream(), 8);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(texts(&p, &mut info)[0].2, "hello");
    }

    #[test]
    fn data_after_a_compressed_text_stream_is_reported() {
        let mut z = crate::testutil::zlib_stored(b"hi");
        z.extend_from_slice(&[1, 2, 3]);
        let mut d = b"zkey\0\0".to_vec();
        d.extend_from_slice(&z);
        let (p, mut info, w) = read(png(&[ihdr(2, 2, 8, 2), chunk(b"zTXt", &d)]));
        one_warning(&w, "extra compressed data");
        // The text is still stored.
        assert_eq!(texts(&p, &mut info)[0].2, "hi");
    }

    #[test]
    fn splt_over_the_cache_limit_warns_with_its_own_message() {
        let mut d = b"p\0\x08".to_vec();
        d.extend_from_slice(&[1, 2, 3, 4, 0, 5]);
        let (mut p, _src) = read_struct(png(&[
            ihdr(2, 2, 8, 2),
            chunk(b"sPLT", &d),
            chunk(b"sPLT", &d),
            chunk(b"sPLT", &d),
        ]));
        p.benign_errors_warn = true;
        p.chunk_cache_max = 3;
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        let w = warnings();
        assert_eq!(w, vec!["No space in chunk cache for sPLT".to_string()]);
        let mut got: *mut Splt = std::ptr::null_mut();
        // SAFETY: both are live.
        assert_eq!(unsafe { png_get_sPLT(&*p, &mut *info, &mut got) }, 1);
    }

    #[test]
    fn an_unrecognized_pcal_equation_type_is_reported_and_the_chunk_goes_on() {
        let mut pcal = b"p\0".to_vec();
        pcal.extend_from_slice(&[0; 8]);
        pcal.extend_from_slice(&[9, 0]);
        pcal.extend_from_slice(b"mm");
        let (_, _, w) = read(png(&[ihdr(2, 2, 8, 2), chunk(b"pCAL", &pcal)]));
        assert_eq!(w.len(), 2, "{w:?}");
        assert!(w[0].ends_with("unrecognized equation type"), "{w:?}");
        assert!(w[1].ends_with("Invalid pCAL equation type"), "{w:?}");
    }

    #[test]
    fn a_handled_chunk_is_not_kept_even_when_its_own_policy_says_always() {
        SEEN_BY_USER.with(|s| s.borrow_mut().clear());
        USER_RETURNS.with(|r| r.set(1));
        let (mut p, _src) = read_struct(png(&[ihdr(2, 2, 8, 2), chunk(b"vpAg", &[1, 2, 3])]));
        p.benign_errors_warn = true;
        p.read_user_chunk_fn = Some(crate::call_out::App::<crate::state::UserChunkFn>::new(
            user_chunk,
        ));
        keep_set(&mut p, KEEP_ALWAYS, &[*b"vpAg"], 1);
        let mut info = Box::new(PngInfo::default());
        warnings();
        // SAFETY: both are live and `p` is a read struct.
        unsafe { read_info(&mut *p, &mut *info) };
        assert_eq!(SEEN_BY_USER.with(|s| s.borrow().len()), 1);
        assert!(unknown_chunks(&p, &mut info).is_empty());
    }

    #[test]
    fn a_kept_known_chunk_counts_as_seen_and_a_dropped_one_does_not() {
        let animation = |keep| {
            read_keeping(
                png(&[ihdr(2, 2, 8, 2), chunk(b"acTL", &[0, 0, 0, 1, 0, 0, 0, 0])]),
                keep,
            )
        };
        let (p, mut info, _) = animation(KEEP_ALWAYS);
        assert!(p.read.seen.has(Known::Actl));
        assert_eq!(unknown_chunks(&p, &mut info)[0].0, "acTL");
        let (p, ..) = animation(KEEP_AS_DEFAULT);
        assert!(!p.read.seen.has(Known::Actl));
    }

    // ----------------------------------------------------------------- iCCP

    const D50: [u8; 12] = [
        0x00, 0x00, 0xf6, 0xd6, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0xd3, 0x2d,
    ];

    /// A profile of `total` bytes that passes the checks, with `edit` applied.
    fn icc_profile(total: usize, edit: impl Fn(&mut Vec<u8>)) -> Vec<u8> {
        // Room for the whole header even when the profile is shorter.
        let mut p = vec![0x55u8; total.max(160)];
        let put =
            |p: &mut Vec<u8>, at: usize, v: u32| p[at..at + 4].copy_from_slice(&v.to_be_bytes());
        put(&mut p, 0, u32::try_from(total).unwrap());
        p[8] = 2;
        put(&mut p, 12, 0x6d6e_7472);
        put(&mut p, 16, 0x5247_4220);
        put(&mut p, 20, 0x5859_5a20);
        put(&mut p, 36, 0x6163_7370);
        put(&mut p, 64, 0);
        p[68..80].copy_from_slice(&D50);
        put(&mut p, 128, 1);
        put(&mut p, 132, 0x7774_7074);
        put(&mut p, 136, 144);
        put(&mut p, 140, 20);
        edit(&mut p);
        p.truncate(total);
        p
    }

    fn iccp(keyword: &[u8], profile: &[u8]) -> Vec<u8> {
        let mut d = keyword.to_vec();
        d.extend_from_slice(&[0, 0]);
        d.extend_from_slice(&crate::testutil::zlib_stored(profile));
        chunk(b"iCCP", &d)
    }

    fn read_iccp(color_type: u8, profile: &[u8]) -> (Box<PngInfo>, Vec<String>) {
        let (info, w) = refused(
            ihdr(2, 2, 8, color_type),
            vec![iccp(b"test profile", profile)],
        );
        (info, w)
    }

    #[test]
    fn a_good_profile_is_kept() {
        let profile = icc_profile(200, |_| {});
        let (info, w) = read_iccp(2, &profile);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.valid & INFO_ICCP, INFO_ICCP);
        let kept = info.iccp.as_ref().unwrap();
        // SAFETY: `kept.name` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        assert_eq!(unsafe { kept.name.as_slice() }, b"test profile\0");
        // SAFETY: `kept.profile` is a live block: the fence frees it only outside this call, and no `&mut` to its items is live.
        assert_eq!(unsafe { kept.profile.as_slice() }, profile);
    }

    #[test]
    fn a_profile_with_complaints_is_judged_as_upstream_does() {
        // Messages produced by Wolfi's libpng 1.6.59.
        let rgb_on_gray = read_iccp(0, &icc_profile(200, |_| {}));
        one_warning(
            &rgb_on_gray.1,
            "profile 'test profile': 'RGB ': RGB color space not permitted on grayscale PNG",
        );
        assert_eq!(rgb_on_gray.0.valid & INFO_ICCP, 0);
        let (info, w) = read_iccp(
            2,
            &icc_profile(200, |p| p[153 - 1..153 + 3].copy_from_slice(&[0, 0, 0, 0])),
        );
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.valid & INFO_ICCP, INFO_ICCP);
        let misaligned = icc_profile(200, |p| p[136..140].copy_from_slice(&153u32.to_be_bytes()));
        let (info, w) = read_iccp(2, &misaligned);
        one_warning(
            &w,
            "profile 'test profile': 'wtpt': ICC profile tag start not a multiple of 4",
        );
        assert_eq!(info.valid & INFO_ICCP, INFO_ICCP, "a warning only");
        let outside = icc_profile(200, |p| p[136..140].copy_from_slice(&190u32.to_be_bytes()));
        let (info, w) = read_iccp(2, &outside);
        one_warning(
            &w,
            "profile 'test profile': 'wtpt': ICC profile tag outside profile",
        );
        assert_eq!(info.valid & INFO_ICCP, 0);
        let bad_sig = icc_profile(200, |p| {
            p[36..40].copy_from_slice(&0x6163_7371u32.to_be_bytes())
        });
        one_warning(
            &read_iccp(2, &bad_sig).1,
            "profile 'test profile': 'acsq': invalid signature",
        );
        let intent = icc_profile(200, |p| p[64..68].copy_from_slice(&7u32.to_be_bytes()));
        let (info, w) = read_iccp(2, &intent);
        one_warning(
            &w,
            "profile 'test profile': 7h: intent outside defined range",
        );
        assert_eq!(info.valid & INFO_ICCP, INFO_ICCP);
        let tags = icc_profile(200, |p| p[128..132].copy_from_slice(&1000u32.to_be_bytes()));
        one_warning(
            &read_iccp(2, &tags).1,
            "profile 'test profile': 3E8h: tag count too large",
        );
    }

    #[test]
    fn a_profile_cut_short_reports_the_end_of_the_stream() {
        // 100 bytes: the stream ends before the 132-byte header does.
        let (info, w) = read_iccp(2, &icc_profile(100, |_| {}));
        one_warning(&w, "iCCP: unexpected end of LZ stream");
        assert_eq!(info.valid & INFO_ICCP, 0);
    }

    #[test]
    fn a_header_stating_a_shorter_length_is_read_to_that_length() {
        // The reference keeps it: the stated length is the profile's.
        let profile = icc_profile(200, |p| p[0..4].copy_from_slice(&199u32.to_be_bytes()));
        let (info, w) = read_iccp(2, &profile);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.iccp.as_ref().unwrap().profile.len, 199);
    }

    #[test]
    fn refused_iccp_chunks() {
        let z = crate::testutil::zlib_stored(&icc_profile(200, |_| {}));
        let with = |head: &[u8]| {
            let mut d = head.to_vec();
            d.extend_from_slice(&z);
            chunk(b"iCCP", &d)
        };
        let rgb = || ihdr(2, 2, 8, 2);
        let (_, w) = refused(rgb(), vec![with(b"\0\0")]);
        one_warning(&w, "bad keyword");
        let (_, w) = refused(rgb(), vec![with(b"name\0\x01")]);
        one_warning(&w, "bad compression method");
        let (_, w) = refused(rgb(), vec![chunk(b"iCCP", b"abcdefghijkl\0\0")]);
        one_warning(&w, "too short");
        let long = [b'k'; 80];
        let mut head = long.to_vec();
        head.extend_from_slice(&[0, 0]);
        let (_, w) = refused(rgb(), vec![with(&head)]);
        one_warning(&w, "bad keyword");
        // A keyword of 79 characters is fine.
        let mut head = long[..79].to_vec();
        head.extend_from_slice(&[0, 0]);
        let (info, w) = refused(rgb(), vec![with(&head)]);
        assert!(w.is_empty(), "{w:?}");
        assert_eq!(info.iccp.as_ref().unwrap().name.len, 80);
    }

    #[test]
    fn extra_data_after_a_profile_is_a_warning_when_benign_errors_warn() {
        // Data beyond what zlib was given in its last read is left in the
        // chunk, and that is what is reported.
        let mut z = crate::testutil::zlib_stored(&icc_profile(200, |_| {}));
        z.extend_from_slice(&[7u8; 2000]);
        let mut d = b"test profile\0\0".to_vec();
        d.extend_from_slice(&z);
        let (info, w) = refused(ihdr(2, 2, 8, 2), vec![chunk(b"iCCP", &d)]);
        one_warning(&w, "extra compressed data");
        assert_eq!(info.valid & INFO_ICCP, INFO_ICCP);
    }

    #[test]
    fn the_compressed_part_must_be_at_least_eleven_bytes() {
        // The keyword read takes 81 bytes of the chunk; what is left must
        // hold the shortest deflate stream.
        let chunk_of = |total: usize| {
            let mut d = b"abc\0\0".to_vec();
            d.resize(total, 0x55);
            chunk(b"iCCP", &d)
        };
        let (_, w) = refused(ihdr(2, 2, 8, 2), vec![chunk_of(91)]);
        one_warning(&w, "too short");
        let (_, w) = refused(ihdr(2, 2, 8, 2), vec![chunk_of(92)]);
        assert_eq!(w.len(), 1, "{w:?}");
        assert!(!w[0].ends_with("too short"), "{w:?}");
    }

    #[test]
    fn a_header_stating_less_than_a_header_is_refused() {
        let profile = icc_profile(200, |p| p[0..4].copy_from_slice(&100u32.to_be_bytes()));
        let (info, w) = read_iccp(2, &profile);
        one_warning(&w, "profile 'test profile': 64h: too short");
        assert_eq!(info.valid & INFO_ICCP, 0);
    }

    #[test]
    fn iend_marks_the_end_of_the_data() {
        let (mut p, _src) = read_struct(chunk(b"IEND", &[]));
        p.mode |= mode::HAVE_IHDR;
        // SAFETY: `p` is a live read struct.
        let length = unsafe { read_chunk_header(&mut *p) };
        assert_eq!(handle_iend(&mut *p, length), Handled::Ok);
        assert_eq!(
            p.mode & (mode::AFTER_IDAT | mode::HAVE_IEND),
            mode::AFTER_IDAT | mode::HAVE_IEND
        );
    }
}
