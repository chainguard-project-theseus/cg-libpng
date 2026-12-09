//! The value logic of the info and byte getters: `png_sig_cmp`'s span and
//! comparison, the pHYs and oFFs unit selections, pixels per metre to
//! pixels per inch, and the fixed point pixel aspect ratio's range tests;
//! also the signature readers' verdicts and steps (SI1, SI2) and the
//! progressive reader's buffer plan (PF1).
//! Upstream: `png_sig_cmp` in png.c, the getters in pngget.c, and
//! `png_push_fill_buffer`, `png_push_read_IDAT` and
//! `PNG_PUSH_SAVE_BUFFER_IF_FULL` in pngpread.c.
//!
//! Every function in this file is verified (verus/theorems/GT1.md and the
//! theorems above). The fence reads the info and the caller's bytes, and
//! writes the outputs.

use crate::chunk::SIGNATURE;
use crate::gamma::muldiv;
use crate::ihdr::UINT_31_MAX;
use vstd::prelude::*;

verus! {

/// `PNG_RESOLUTION_METER`: a pHYs unit of the metre.
pub const RESOLUTION_METER: u8 = 1;

/// `PNG_OFFSET_PIXEL`: an oFFs unit of the pixel.
pub const OFFSET_PIXEL: u8 = 0;

/// `PNG_OFFSET_MICROMETER`: an oFFs unit of the micrometre.
pub const OFFSET_MICROMETER: u8 = 1;

/// The number of signature bytes `png_sig_cmp` compares: `num_to_check`
/// clamped to the bytes of the signature from `start`, or `None` (the
/// result -1) when that is no byte at all.
///
/// Verified (verus/theorems/GT1.md): exactly that.
pub fn sig_len(start: usize, num_to_check: usize) -> (r: Option<usize>)
    ensures
        num_to_check == 0 || start > 7 ==> r is None,
        num_to_check >= 1 && start <= 7 ==> r == Some(
            if num_to_check <= 8 - start {
                num_to_check
            } else {
                (8 - start) as usize
            },
        ),
{
    // Upstream's order of tests: the count clamped to 8, refused below 1,
    // the start refused beyond 7, then the count clamped to the end.
    let mut n = num_to_check;
    if n > 8 {
        n = 8;
    } else if n < 1 {
        return None;
    }
    if start > 7 {
        return None;
    }
    if start + n > 8 {
        n = 8 - start;
    }
    Some(n)
}

/// The difference of the first byte of `given` that differs from the
/// signature byte at the same place, `given` standing at `start` in the
/// signature; 0 when none from `i` on differs.
pub open spec fn spec_sig_diff(given: Seq<u8>, start: int, i: int) -> int
    decreases given.len() - i,
{
    if i < 0 || i >= given.len() {
        0
    } else if given[i] != SIGNATURE@[start + i] {
        given[i] as int - SIGNATURE@[start + i] as int
    } else {
        spec_sig_diff(given, start, i + 1)
    }
}

/// `png_sig_cmp`'s comparison: the first nonzero difference
/// `given[i] - signature[start + i]`, or 0 when `given` is the signature's
/// bytes from `start`.
///
/// Verified (verus/theorems/GT1.md): exactly `spec_sig_diff` from 0.
pub fn sig_diff(given: &[u8], start: usize) -> (r: i32)
    requires
        start + given.len() <= 8,
    ensures
        r == spec_sig_diff(given@, start as int, 0),
{
    let mut i: usize = 0;
    while i < given.len()
        invariant
            i <= given.len(),
            start + given.len() <= 8,
            spec_sig_diff(given@, start as int, 0) == spec_sig_diff(given@, start as int, i as int),
        decreases given.len() - i,
    {
        let a = given[i];
        let b = SIGNATURE[start + i];
        if a != b {
            return a as i32 - b as i32;
        }
        i += 1;
    }
    0
}

/// The number of bytes `png_sig_cmp` compares from `start` for
/// `num_to_check`, 0 when it refuses (`sig_len`'s answer).
pub open spec fn spec_sig_span(start: int, num_to_check: int) -> int {
    if num_to_check < 1 || start > 7 {
        0
    } else if num_to_check <= 8 - start {
        num_to_check
    } else {
        8 - start
    }
}

/// Whether `png_sig_cmp(sig, start, num_to_check)` returns 0: it compares
/// some bytes, and each of `sig`'s bytes in its span is the signature's.
pub open spec fn spec_sig_agrees(sig: Seq<u8>, start: int, num_to_check: int) -> bool {
    &&& spec_sig_span(start, num_to_check) > 0
    &&& forall|j: int|
        #![trigger sig[j]]
        start <= j < start + spec_sig_span(start, num_to_check) ==> sig[j] == SIGNATURE@[j]
}

/// `num_to_check - 4` in `size_t`, as `png_push_read_sig` computes it.
pub open spec fn spec_less4(num_to_check: usize) -> usize {
    if num_to_check >= 4 {
        (num_to_check - 4) as usize
    } else {
        (num_to_check + (usize::MAX - 3)) as usize
    }
}

/// `png_sig_cmp(sig, start, num_to_check) == 0` for a signature buffer.
///
/// Verified (verus/theorems/SI1.md): exactly `spec_sig_agrees`.
pub fn sig_agrees(sig: &[u8; 8], start: usize, num_to_check: usize) -> (r: bool)
    ensures
        r == spec_sig_agrees(sig@, start as int, num_to_check as int),
{
    let n = match sig_len(start, num_to_check) {
        None => return false,
        Some(n) => n,
    };
    let mut j = start;
    while j < start + n
        invariant
            start <= 7,
            1 <= n,
            n == spec_sig_span(start as int, num_to_check as int),
            start <= j <= start + n <= 8,
            forall|k: int| start <= k < j ==> sig@[k] == SIGNATURE@[k],
        decreases start + n - j,
    {
        if sig[j] != SIGNATURE[j] {
            return false;
        }
        j += 1;
    }
    true
}

/// The signature check's answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SigVerdict {
    /// The bytes checked are the signature's.
    Match,
    /// "Not a PNG file".
    NotPng,
    /// "PNG file corrupted by ASCII conversion".
    Corrupted,
}

/// The readers' verdict on the signature bytes `sig` from `checked`, for
/// `num_to_check` of them (`png_read_sig`: the rest of the 8;
/// `png_push_read_sig`: those available): a match when `png_sig_cmp`
/// agrees; otherwise not a PNG when fewer than 4 bytes were checked before
/// and `png_sig_cmp` over `num_to_check - 4` (wrapped in `size_t`) does not
/// agree either, else corrupted.
///
/// Verified (verus/theorems/SI1.md): exactly that, in upstream's order.
pub fn sig_verdict(sig: &[u8; 8], checked: usize, num_to_check: usize) -> (r: SigVerdict)
    ensures
        r == if spec_sig_agrees(sig@, checked as int, num_to_check as int) {
            SigVerdict::Match
        } else if checked < 4 && !spec_sig_agrees(
            sig@,
            checked as int,
            spec_less4(num_to_check) as int,
        ) {
            SigVerdict::NotPng
        } else {
            SigVerdict::Corrupted
        },
{
    if sig_agrees(sig, checked, num_to_check) {
        return SigVerdict::Match;
    }
    let less4 = if num_to_check >= 4 {
        num_to_check - 4
    } else {
        num_to_check + (usize::MAX - 3)
    };
    if checked < 4 && !sig_agrees(sig, checked, less4) {
        SigVerdict::NotPng
    } else {
        SigVerdict::Corrupted
    }
}

/// `png_read_sig`'s plan for `checked` signature bytes checked before:
/// nothing once there are 8 or more; otherwise the bytes to read (the rest
/// of the 8) and whether to set `PNG_HAVE_PNG_SIGNATURE` (fewer than 3
/// checked before).
///
/// Verified (verus/theorems/SI2.md): exactly that.
pub fn read_sig_plan(checked: u8) -> (r: Option<(usize, bool)>)
    ensures
        checked >= 8 ==> r is None,
        checked < 8 ==> r == Some(((8 - checked) as usize, checked < 3)),
{
    if checked >= 8 {
        None
    } else {
        Some(((8 - checked) as usize, checked < 3))
    }
}

/// `png_push_read_sig`'s step for `checked` signature bytes checked before
/// and `available` bytes buffered: the bytes to check (the rest of the 8,
/// or those available when fewer), the bytes checked after, and whether the
/// reader moves to chunk mode (8 or more checked).
///
/// Verified (verus/theorems/SI2.md): exactly that; the sum never wraps.
pub fn push_sig_step(checked: u8, available: usize) -> (r: (usize, u8, bool))
    ensures
        r.0 == if checked >= 8 {
            0usize
        } else if available < (8 - checked) as usize {
            available
        } else {
            (8 - checked) as usize
        },
        r.1 == checked + r.0,
        r.2 == (r.1 >= 8),
{
    let rest: usize = if checked >= 8 {
        0
    } else {
        (8 - checked) as usize
    };
    let num = if available < rest {
        available
    } else {
        rest
    };
    #[allow(clippy::cast_possible_truncation)]  // num <= 8, so the sum fits (Verus checks it)
    let after = checked + num as u8;
    (num, after, after >= 8)
}

/// `png_push_fill_buffer`'s split of a read of `length` bytes, with `saved`
/// bytes left in the save buffer and `current` in the application's: the
/// bytes copied from the save buffer, then from the application's. The
/// rest of the read is zeros.
///
/// Verified (verus/theorems/PF1.md): exactly that; both fit the read.
pub fn fill_split(length: usize, saved: usize, current: usize) -> (r: (usize, usize))
    ensures
        r.0 == if length < saved {
            length
        } else {
            saved
        },
        r.1 == if length - r.0 < current {
            (length - r.0) as usize
        } else {
            current
        },
        r.0 + r.1 <= length,
{
    let n = if length < saved {
        length
    } else {
        saved
    };
    let rest = length - n;
    let m = if rest < current {
        rest
    } else {
        current
    };
    (n, m)
}

/// `png_push_read_IDAT`'s next piece from a source of `have` bytes, with
/// `idat_size` bytes of the chunk left and `buffer_size` bytes of input
/// (0 after a pause): none when any of them is used up, else the smaller of
/// the source and the chunk.
///
/// Verified (verus/theorems/PF1.md): exactly that.
pub fn idat_piece(have: usize, idat_size: u32, buffer_size: usize) -> (r: Option<usize>)
    ensures
        r == if idat_size == 0 || have == 0 || buffer_size == 0 {
            None::<usize>
        } else if (have as int) < (idat_size as int) {
            Some(have)
        } else {
            Some(idat_size as usize)
        },
        r matches Some(n) ==> 0 < n <= have,
{
    if idat_size == 0 || have == 0 || buffer_size == 0 {
        return None;
    }
    let chunk = idat_size as usize;
    Some(
        if have < chunk {
            have
        } else {
            chunk
        },
    )
}

/// The save buffer's read position after `n` bytes are used from position
/// `save_pos` of `save_len`: at most `save_len`, never wrapping.
///
/// Verified (verus/theorems/PF1.md): `min(save_pos + n, save_len)`.
pub fn save_advance(save_pos: usize, save_len: usize, n: usize) -> (r: usize)
    ensures
        r == if save_pos + n > save_len {
            save_len as int
        } else {
            save_pos + n
        },
{
    if save_pos > save_len || n > save_len - save_pos {
        save_len
    } else {
        save_pos + n
    }
}

/// The application's buffer after `n` bytes are used with `current_len`
/// left: the pointer's advance (`n`, at most `current_len`) and the bytes
/// then left.
///
/// Verified (verus/theorems/PF1.md): exactly that.
pub fn current_advance(current_len: usize, n: usize) -> (r: (usize, usize))
    ensures
        r.0 == if n > current_len {
            current_len
        } else {
            n
        },
        r.1 == current_len - r.0,
{
    let w = if n > current_len {
        current_len
    } else {
        n
    };
    (w, current_len - w)
}

/// `PNG_PUSH_SAVE_BUFFER_IF_FULL`: whether a chunk of `length` bytes and
/// its 4 byte CRC is not all within the `buffer_size` bytes buffered.
///
/// Verified (verus/theorems/PF1.md): exactly `length + 4 > buffer_size`.
pub fn chunk_incomplete(length: u32, buffer_size: usize) -> (r: bool)
    ensures
        r == (length as int + 4 > buffer_size as int),
{
    buffer_size < 4 || length as usize > buffer_size - 4
}

/// What `png_push_save_buffer` does with its block before it keeps the
/// bytes not yet used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SavePlan {
    /// The block holds them.
    Fits,
    /// A new block of this many bytes.
    Grow(usize),
    /// "Potential overflow of save_buffer".
    Overflow,
}

/// `png_push_save_buffer`'s sizing: `have` saved bytes and `extra` bytes
/// of the application's to keep, in a block of `cap` bytes with
/// `tail_room` bytes after the saved ones; a `pinned` block cannot slide
/// its bytes to the front, so only that tail counts.
///
/// Verified (verus/theorems/SB1.md): an overflow when `have + extra`
/// overflows, else the block fits by that rule, else an overflow when
/// `have + extra + 256` does, else a new block of that size.
pub fn save_plan(have: usize, extra: usize, cap: usize, pinned: bool, tail_room: usize) -> (r:
    SavePlan)
    ensures
        r == if have + extra > usize::MAX {
            SavePlan::Overflow
        } else if (pinned && extra <= tail_room) || (!pinned && have + extra <= cap) {
            SavePlan::Fits
        } else if have + extra + 256 > usize::MAX {
            SavePlan::Overflow
        } else {
            SavePlan::Grow((have + extra + 256) as usize)
        },
{
    if extra > usize::MAX - have {
        return SavePlan::Overflow;
    }
    let need = have + extra;
    let fits = if pinned {
        extra <= tail_room
    } else {
        need <= cap
    };
    if fits {
        SavePlan::Fits
    } else if need > usize::MAX - 256 {
        SavePlan::Overflow
    } else {
        SavePlan::Grow(need + 256)
    }
}

/// The save length after `n` bytes are copied in at `at`, in a block of
/// `block_len` bytes: `Some(at + n)` exactly when they are within it.
///
/// Verified (verus/theorems/SB1.md): exactly that.
pub fn save_tail(at: usize, n: usize, block_len: usize) -> (r: Option<usize>)
    ensures
        r == if at + n <= block_len {
            Some((at + n) as usize)
        } else {
            None::<usize>
        },
{
    if at > block_len || n > block_len - at {
        None
    } else {
        Some(at + n)
    }
}

/// The pHYs values the per-metre getters return: the x and y resolutions
/// and, for `png_get_pixels_per_meter`, the one they share. All 0 unless
/// the unit is the metre; the shared one is also 0 when they differ.
///
/// Verified (verus/theorems/GT1.md): exactly that.
pub fn per_meter(x: u32, y: u32, unit: u8) -> (r: (u32, u32, u32))
    ensures
        unit != 1 ==> r == (0u32, 0u32, 0u32),
        unit == 1 ==> r == (x, y, if x == y { x } else { 0u32 }),
{
    if unit != RESOLUTION_METER {
        return (0, 0, 0);
    }
    (x, y, if x == y { x } else { 0 })
}

/// The oFFs values the getters for `want` (`OFFSET_MICROMETER` or
/// `OFFSET_PIXEL`) return: the offsets when the unit is `want`, else 0.
///
/// Verified (verus/theorems/GT1.md): exactly that.
pub fn offset_in(x: i32, y: i32, unit: u8, want: u8) -> (r: (i32, i32))
    ensures
        r == if unit == want { (x, y) } else { (0i32, 0i32) },
{
    if unit == want {
        (x, y)
    } else {
        (0, 0)
    }
}

/// `ppi_from_ppm`: pixels per metre to pixels per inch, `ppm * 127 / 5000`
/// rounded (`png_muldiv`); 0 for a value above `PNG_UINT_31_MAX` or a
/// result `png_muldiv` refuses.
///
/// Verified (verus/theorems/GT1.md): 0 above `PNG_UINT_31_MAX` and for 0;
/// otherwise `muldiv`'s result (seam S-cm1) when it is not negative.
#[inline]
pub fn ppi_from_ppm(ppm: u32) -> (r: u32)
    ensures
        ppm > UINT_31_MAX ==> r == 0,
        ppm == 0 ==> r == 0,
{
    if ppm > UINT_31_MAX {
        return 0;
    }
    #[allow(clippy::cast_possible_wrap)]  // at most PNG_UINT_31_MAX here
    let p = ppm as i32;
    match muldiv(p, 127, 5000) {
        #[allow(clippy::cast_sign_loss)]  // not negative here
        Some(v) if v >= 0 => v as u32,
        _ => 0,
    }
}

/// `png_get_pixel_aspect_ratio_fixed`: `y * 100000 / x` rounded
/// (`png_muldiv`), from the pHYs resolutions; 0 when either is 0 or above
/// `PNG_UINT_31_MAX`, or the result overflows.
///
/// Verified (verus/theorems/GT1.md): 0 outside that range; otherwise
/// `muldiv`'s result (seam S-cm1), or 0 when it refuses.
#[inline]
pub fn aspect_ratio_fixed(x: u32, y: u32) -> (r: i32)
    ensures
        x == 0 || y == 0 || x > UINT_31_MAX || y > UINT_31_MAX ==> r == 0,
{
    if x == 0 || y == 0 || x > UINT_31_MAX || y > UINT_31_MAX {
        return 0;
    }
    #[allow(clippy::cast_possible_wrap)]  // 1 to PNG_UINT_31_MAX here
    let (xi, yi) = (x as i32, y as i32);
    muldiv(yi, 100_000, xi).unwrap_or(0)
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// `sig_verdict` against both fences' earlier tests: `png_read_sig`'s
    /// slice comparisons and `png_push_read_sig`'s two `png_sig_cmp` calls
    /// (here `sig_len` and `sig_diff`, GT1).
    #[test]
    fn sig_verdict_is_the_readers_tests() {
        let cmp = |sig: &[u8; 8], start: usize, num: usize| match sig_len(start, num) {
            None => -1,
            Some(n) => sig_diff(&sig[start..start + n], start),
        };
        let mut sigs = vec![SIGNATURE, [0; 8], *b"\x89PNG\n\x1a\n\0", *b"GIF89a\0\0"];
        for i in 0..8 {
            for flip in [1u8, 0x80, 0xff] {
                let mut s = SIGNATURE;
                s[i] ^= flip;
                sigs.push(s);
            }
        }
        let nums = [
            0usize,
            1,
            2,
            3,
            4,
            5,
            6,
            7,
            8,
            9,
            usize::MAX - 2,
            usize::MAX,
        ];
        let mut seen = [false; 3];
        for sig in &sigs {
            for checked in 0..10usize {
                for num in nums {
                    let push = if cmp(sig, checked, num) == 0 {
                        SigVerdict::Match
                    } else if checked < 4 && cmp(sig, checked, num.wrapping_sub(4)) != 0 {
                        SigVerdict::NotPng
                    } else {
                        SigVerdict::Corrupted
                    };
                    let got = sig_verdict(sig, checked, num);
                    assert_eq!(got, push, "{sig:?} {checked} {num}");
                    seen[got as usize] = true;
                }
                if checked < 8 {
                    let read = if sig[checked..] == SIGNATURE[checked..] {
                        SigVerdict::Match
                    } else if checked < 4 && sig[checked..4] != SIGNATURE[checked..4] {
                        SigVerdict::NotPng
                    } else {
                        SigVerdict::Corrupted
                    };
                    assert_eq!(
                        sig_verdict(sig, checked, 8 - checked),
                        read,
                        "{sig:?} {checked}"
                    );
                }
            }
        }
        assert_eq!(seen, [true; 3]);
    }

    /// `read_sig_plan` and `push_sig_step` against both fences' earlier
    /// arithmetic and tests.
    #[test]
    fn sig_bookkeeping_is_the_readers() {
        for checked in 0..=255u8 {
            let c = usize::from(checked);
            let read = if c >= 8 { None } else { Some((8 - c, c < 3)) };
            assert_eq!(read_sig_plan(checked), read, "{checked}");
            for available in [0usize, 1, 2, 3, 4, 7, 8, 9, 100, usize::MAX] {
                let num = (8 - c.min(8)).min(available);
                let after = u8::try_from((c + num).min(255)).unwrap_or(8);
                assert_eq!(
                    push_sig_step(checked, available),
                    (num, after, after >= 8),
                    "{checked} {available}"
                );
            }
        }
    }

    #[test]
    fn sig_len_clamps_in_upstreams_order() {
        assert_eq!(sig_len(0, 0), None);
        assert_eq!(sig_len(8, 1), None);
        assert_eq!(sig_len(0, 1), Some(1));
        assert_eq!(sig_len(0, 8), Some(8));
        assert_eq!(sig_len(0, 9), Some(8));
        assert_eq!(sig_len(0, usize::MAX), Some(8));
        assert_eq!(sig_len(7, 1), Some(1));
        assert_eq!(sig_len(7, 2), Some(1));
        assert_eq!(sig_len(3, 5), Some(5));
        assert_eq!(sig_len(3, 6), Some(5));
        assert_eq!(sig_len(usize::MAX, 1), None);
    }

    #[test]
    fn sig_diff_is_the_first_difference() {
        assert_eq!(sig_diff(&SIGNATURE, 0), 0);
        assert_eq!(sig_diff(&SIGNATURE[3..], 3), 0);
        assert_eq!(sig_diff(&[], 8), 0);
        assert_eq!(sig_diff(&[137, 81, 0], 0), 1);
        assert_eq!(sig_diff(&[136], 0), -1);
        assert_eq!(sig_diff(&[0, 0], 6), -26);
        assert_eq!(sig_diff(&[71, 13, 255], 3), 245);
    }

    #[test]
    fn per_meter_needs_the_metre() {
        assert_eq!(per_meter(2835, 2835, 1), (2835, 2835, 2835));
        assert_eq!(per_meter(2835, 2834, 1), (2835, 2834, 0));
        assert_eq!(per_meter(2835, 2835, 0), (0, 0, 0));
        assert_eq!(per_meter(2835, 2835, 2), (0, 0, 0));
    }

    #[test]
    fn offset_in_needs_the_unit() {
        assert_eq!(
            offset_in(5, -6, OFFSET_MICROMETER, OFFSET_MICROMETER),
            (5, -6)
        );
        assert_eq!(offset_in(5, -6, OFFSET_PIXEL, OFFSET_MICROMETER), (0, 0));
        assert_eq!(offset_in(5, -6, OFFSET_PIXEL, OFFSET_PIXEL), (5, -6));
        assert_eq!(offset_in(5, -6, OFFSET_MICROMETER, OFFSET_PIXEL), (0, 0));
    }

    #[test]
    fn ppi_rounds_and_refuses_above_uint_31() {
        assert_eq!(ppi_from_ppm(0), 0);
        assert_eq!(ppi_from_ppm(2835), 72);
        assert_eq!(ppi_from_ppm(3780), 96);
        assert_eq!(ppi_from_ppm(UINT_31_MAX), 54_546_085);
        assert_eq!(ppi_from_ppm(UINT_31_MAX + 1), 0);
        assert_eq!(ppi_from_ppm(u32::MAX), 0);
    }

    #[test]
    fn aspect_ratio_fixed_tests_the_range() {
        assert_eq!(aspect_ratio_fixed(1, 1), 100_000);
        assert_eq!(aspect_ratio_fixed(2, 1), 50_000);
        assert_eq!(aspect_ratio_fixed(3, 2), 66_667);
        assert_eq!(aspect_ratio_fixed(UINT_31_MAX, UINT_31_MAX), 100_000);
        assert_eq!(aspect_ratio_fixed(UINT_31_MAX, 1), 0);
        assert_eq!(aspect_ratio_fixed(0, 1), 0);
        assert_eq!(aspect_ratio_fixed(1, 0), 0);
        assert_eq!(aspect_ratio_fixed(UINT_31_MAX + 1, 1), 0);
        assert_eq!(aspect_ratio_fixed(1, UINT_31_MAX + 1), 0);
        // 100,000 times 2^31 - 1 overflows.
        assert_eq!(aspect_ratio_fixed(1, UINT_31_MAX), 0);
    }

    /// The progressive buffer plan (PF1) against the fence's earlier code
    /// in `push_fill_buffer`, `push_read_idat` and
    /// `save_if_chunk_incomplete`, wherever that code did not overflow.
    #[test]
    fn push_buffer_plan_is_the_fences() {
        const N: [usize; 8] = [0, 1, 2, 3, 4, 8192, usize::MAX - 1, usize::MAX];
        for length in N {
            for saved in N {
                for current in N {
                    let n = length.min(saved);
                    let m = if n < length && current != 0 {
                        (length - n).min(current)
                    } else {
                        0
                    };
                    assert_eq!(fill_split(length, saved, current), (n, m));
                }
            }
        }
        let mut seen = [false; 2];
        for have in N {
            for idat_size in [0u32, 1, 4, 8192, u32::MAX] {
                for buffer_size in [0usize, 1, usize::MAX] {
                    let earlier = if idat_size == 0 || have == 0 || buffer_size == 0 {
                        None
                    } else {
                        Some(have.min(idat_size as usize))
                    };
                    let got = idat_piece(have, idat_size, buffer_size);
                    assert_eq!(got, earlier);
                    seen[usize::from(got.is_some())] = true;
                }
            }
        }
        assert_eq!(seen, [true, true]);
        for save_pos in N {
            for save_len in N {
                for n in N {
                    if let Some(sum) = save_pos.checked_add(n) {
                        assert_eq!(save_advance(save_pos, save_len, n), sum.min(save_len));
                    } else {
                        assert_eq!(save_advance(save_pos, save_len, n), save_len);
                    }
                }
            }
        }
        for current_len in N {
            for n in N {
                let w = n.min(current_len);
                assert_eq!(current_advance(current_len, n), (w, current_len - w));
            }
        }
        for length in [0u32, 1, 4, 8192, u32::MAX] {
            for buffer_size in N {
                let earlier = usize::try_from(length)
                    .unwrap_or(usize::MAX)
                    .saturating_add(4)
                    > buffer_size;
                assert_eq!(chunk_incomplete(length, buffer_size), earlier);
            }
        }
    }

    /// `save_plan` and `save_tail` against the fence's earlier code.
    #[test]
    fn save_buffer_sizing_is_the_fences() {
        const N: [usize; 9] = [
            0,
            1,
            2,
            255,
            256,
            8192,
            usize::MAX - 256,
            usize::MAX - 1,
            usize::MAX,
        ];
        let mut seen = [false; 3];
        for have in N {
            for extra in N {
                for cap in N {
                    for pinned in [false, true] {
                        for tail_room in N {
                            let earlier = match have.checked_add(extra) {
                                None => SavePlan::Overflow,
                                Some(need) => {
                                    let fits = if pinned {
                                        extra <= tail_room
                                    } else {
                                        need <= cap
                                    };
                                    if fits {
                                        SavePlan::Fits
                                    } else {
                                        match extra
                                            .checked_add(256)
                                            .and_then(|e| have.checked_add(e))
                                        {
                                            Some(size) => SavePlan::Grow(size),
                                            None => SavePlan::Overflow,
                                        }
                                    }
                                }
                            };
                            let got = save_plan(have, extra, cap, pinned, tail_room);
                            assert_eq!(got, earlier);
                            seen[match got {
                                SavePlan::Fits => 0,
                                SavePlan::Grow(_) => 1,
                                SavePlan::Overflow => 2,
                            }] = true;
                        }
                    }
                }
            }
        }
        assert_eq!(seen, [true; 3]);
        for at in N {
            for n in N {
                for block_len in N {
                    let earlier = at.checked_add(n).filter(|&end| end <= block_len);
                    assert_eq!(save_tail(at, n, block_len), earlier);
                }
            }
        }
    }
}
