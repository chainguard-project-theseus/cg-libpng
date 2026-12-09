//! The zlib return codes and the messages libpng gives them,
//! `png_decompress_chunk`'s size plan and verdicts (theorem ZC1), and the
//! inflate loops' buffer plan (theorem IN1), the IDAT readers' output
//! plan and outcomes (theorem IA1), and the counts around each zlib call
//! (theorem ZS1).
//!
//! Upstream: `png_zstream_error` in png.c, `PNG_UNEXPECTED_ZLIB_RETURN`
//! in pngpriv.h, `png_decompress_chunk`, `png_inflate_read`,
//! `png_inflate`, `png_crc_finish_critical` and `png_read_IDAT_data` in
//! pngrutil.c, and `png_process_IDAT_data` in pngpread.c.

use std::ffi::CStr;

use vstd::prelude::*;

verus! {

pub const Z_OK: i32 = 0;
pub const Z_STREAM_END: i32 = 1;
pub const Z_NEED_DICT: i32 = 2;
pub const Z_ERRNO: i32 = -1;
pub const Z_STREAM_ERROR: i32 = -2;
pub const Z_DATA_ERROR: i32 = -3;
pub const Z_MEM_ERROR: i32 = -4;
pub const Z_BUF_ERROR: i32 = -5;
pub const Z_VERSION_ERROR: i32 = -6;
/// `PNG_UNEXPECTED_ZLIB_RETURN`: a value libpng keeps for a code zlib does
/// not define.
pub const UNEXPECTED_RETURN: i32 = -7;

/// zlib's flush modes.
pub const Z_NO_FLUSH: i32 = 0;
pub const Z_SYNC_FLUSH: i32 = 2;
pub const Z_FINISH: i32 = 4;

/// The largest output window one zlib call takes (`uInt`'s range), as
/// `ZLIB_IO_MAX`.
pub const IO_MAX: usize = 0xffff_ffff;

/// The next read of a chunk with `left` bytes into a buffer of `buf`
/// bytes: the bytes read and the bytes then left. Upstream's
/// `png_inflate_read` and `png_crc_finish_critical`.
pub fn take_input(left: u32, buf: usize) -> (r: (usize, u32))
    ensures
        r.0 == if (left as int) < (buf as int) {
            left as int
        } else {
            buf as int
        },
        r.0 + r.1 == left,
{
    if (left as usize) < buf {
        (left as usize, 0)
    } else {
        // `buf` is at most `left`, a `u32`, so nothing is cut.
        #[allow(clippy::cast_possible_truncation)]
        let taken = buf as u32;
        (buf, left - taken)
    }
}

/// `png_inflate_read`'s next output window from the `out_size` bytes not
/// yet given to zlib: at most `IO_MAX` bytes, and the bytes then left.
pub fn out_window(out_size: usize) -> (r: (usize, usize))
    ensures
        r.0 == if out_size > 0xffff_ffff {
            0xffff_ffff
        } else {
            out_size
        },
        r.0 + r.1 == out_size,
{
    if out_size > IO_MAX {
        (IO_MAX, out_size - IO_MAX)
    } else {
        (out_size, 0)
    }
}

/// `png_inflate_read`'s flush mode: none while chunk bytes are left, then
/// `Z_FINISH` when the stream must end here, else `Z_SYNC_FLUSH`.
pub fn read_flush(chunk_bytes: u32, finish: bool) -> (r: i32)
    ensures
        r == if chunk_bytes > 0 {
            Z_NO_FLUSH
        } else if finish {
            Z_FINISH
        } else {
            Z_SYNC_FLUSH
        },
{
    if chunk_bytes > 0 {
        Z_NO_FLUSH
    } else if finish {
        Z_FINISH
    } else {
        Z_SYNC_FLUSH
    }
}

/// After a call of `png_inflate_read` that returned `ret` and wrote
/// `written` bytes into a window of `room`, with `done` bytes written
/// before and `out_size` not yet given to zlib: the bytes written in all,
/// the window left, and whether to call again (`Z_OK` with output room
/// left). `written` counts at most the window, as zlib's contract says;
/// it is clamped to it, so the step holds for every value.
pub fn read_step(ret: i32, written: usize, room: usize, done: usize, out_size: usize) -> (r: (
    usize,
    usize,
    bool,
))
    ensures
        ({
            let w = if written > room {
                room as int
            } else {
                written as int
            };
            &&& r.1 == room - w
            &&& r.0 == if done + w > usize::MAX {
                usize::MAX as int
            } else {
                done + w
            }
            &&& r.2 == (ret == Z_OK && (out_size > 0 || r.1 > 0))
        }),
{
    let w = if written > room {
        room
    } else {
        written
    };
    let left = room - w;
    (done.saturating_add(w), left, ret == Z_OK && (out_size > 0 || left > 0))
}

/// `png_inflate`'s next window from the `budget` bytes the text may still
/// take, into a buffer of `buf` bytes, and its flush mode: `Z_FINISH` once
/// the window takes the whole budget, else none.
pub fn all_window(budget: usize, buf: usize) -> (r: (usize, i32))
    ensures
        r.0 == if budget < buf {
            budget
        } else {
            buf
        },
        r.1 == if budget > r.0 {
            Z_NO_FLUSH
        } else {
            Z_FINISH
        },
{
    let room = if budget < buf {
        budget
    } else {
        buf
    };
    (room, if budget - room > 0 {
        Z_NO_FLUSH
    } else {
        Z_FINISH
    })
}

/// After a call of `png_inflate` that wrote `written` bytes into a window of
/// `room`, with `produced` bytes counted before and `budget` left: the bytes
/// of this call (clamped to the window, as in `read_step`), the bytes
/// counted in all and the budget left, each saturating, so the step holds
/// for every value.
pub fn all_step(budget: usize, room: usize, written: usize, produced: usize) -> (r: (
    usize,
    usize,
    usize,
))
    ensures
        r.0 == if written > room {
            room
        } else {
            written
        },
        r.1 == if produced + r.0 > usize::MAX {
            usize::MAX as int
        } else {
            produced + r.0
        },
        r.2 == if budget < r.0 {
            0
        } else {
            budget - r.0
        },
{
    let w = if written > room {
        room
    } else {
        written
    };
    (w, produced.saturating_add(w), budget.saturating_sub(w))
}

/// `png_inflate`'s running total across its loop: the bytes produced and
/// the budget left of a limit fixed at the start.
///
/// Verified (verus/theorems/IN2.md): its type invariant keeps
/// `produced + budget == limit`, so `produced <= limit` after any number of
/// steps, whatever counts zlib returns.
pub struct InflateTotal {
    produced: usize,
    budget: usize,
    limit: Ghost<usize>,
}

impl InflateTotal {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.produced + self.budget == self.limit@
    }

    /// The bytes produced so far.
    pub closed spec fn spec_produced(&self) -> usize {
        self.produced
    }

    /// The budget left.
    pub closed spec fn spec_budget(&self) -> usize {
        self.budget
    }

    /// The limit the total started from.
    pub closed spec fn spec_limit(&self) -> usize {
        self.limit@
    }

    /// The total and the budget make up the limit, so the total is within
    /// it.
    pub open spec fn spec_whole(&self) -> bool {
        &&& self.spec_produced() + self.spec_budget() == self.spec_limit()
        &&& self.spec_produced() <= self.spec_limit()
    }

    /// Nothing produced yet, the whole `limit` to give.
    pub fn new(limit: usize) -> (r: Self)
        ensures
            r.spec_produced() == 0,
            r.spec_budget() == limit,
            r.spec_limit() == limit,
            r.spec_whole(),
    {
        InflateTotal { produced: 0, budget: limit, limit: Ghost(limit) }
    }

    /// The bytes produced so far.
    pub fn produced(&self) -> (r: usize)
        ensures
            r == self.spec_produced(),
            self.spec_whole(),
    {
        proof {
            use_type_invariant(self);
        }
        self.produced
    }

    /// The next window into a buffer of `buf` bytes and its flush mode, as
    /// IN1's `all_window` over the budget left.
    pub fn window(&self, buf: usize) -> (r: (usize, i32))
        ensures
            r.0 == if self.spec_budget() < buf {
                self.spec_budget()
            } else {
                buf
            },
            r.1 == if self.spec_budget() > r.0 {
                Z_NO_FLUSH
            } else {
                Z_FINISH
            },
    {
        all_window(self.budget, buf)
    }

    /// Count a call that wrote `written` bytes into a window of `room`: the
    /// bytes of this call, clamped to the window and to the budget left (a
    /// window from `window` is within it), which move from the budget to
    /// the total.
    pub fn step(&mut self, room: usize, written: usize) -> (w: usize)
        ensures
            w == if written <= room && written <= old(self).spec_budget() {
                written
            } else if room <= old(self).spec_budget() {
                room
            } else {
                old(self).spec_budget()
            },
            final(self).spec_produced() == old(self).spec_produced() + w,
            final(self).spec_budget() == old(self).spec_budget() - w,
            final(self).spec_limit() == old(self).spec_limit(),
            final(self).spec_whole(),
    {
        proof {
            use_type_invariant(&*self);
        }
        let cap = if room < self.budget {
            room
        } else {
            self.budget
        };
        // IN1: within `cap`, within the budget, so neither count saturates.
        let (w, produced, budget) = all_step(self.budget, cap, written, self.produced);
        *self = InflateTotal { produced, budget, limit: self.limit };
        w
    }
}

/// The bytes `png_decompress_chunk` keeps besides the text: the chunk's
/// `prefix` and, when `terminate` is set, a NUL after the text.
pub open spec fn spec_overhead(prefix: usize, terminate: bool) -> int {
    prefix + if terminate {
        1int
    } else {
        0int
    }
}

/// `png_decompress_chunk`'s room: under the chunk memory limit `limit`, the
/// overhead and the bytes left for the text. None when the limit does not
/// hold the overhead, which upstream reports as `Z_MEM_ERROR`.
pub fn inflate_room(limit: usize, prefix: usize, terminate: bool) -> (r: Option<(usize, usize)>)
    ensures
        r.is_none() <==> (limit as int) < spec_overhead(prefix, terminate),
        r matches Some((overhead, room)) ==> {
            &&& overhead == spec_overhead(prefix, terminate)
            &&& room == limit - overhead
        },
{
    let nul: usize = if terminate {
        1
    } else {
        0
    };
    if prefix > limit || limit - prefix < nul {
        return None;
    }
    let overhead = prefix + nul;
    Some((overhead, limit - overhead))
}

/// The first, counting pass's verdict, for zlib's code `ret`, the `produced`
/// bytes of text and the `used` bytes of `input_len`: the code when it is
/// not `Z_STREAM_END`; else the size of the block that holds the overhead
/// and the text, and whether input was left over ("extra compressed
/// data"). A size past `usize::MAX` is `Z_MEM_ERROR`, as an allocation
/// that fails; it cannot happen when `produced` is within the room.
pub fn counted_verdict(
    ret: i32,
    produced: usize,
    used: usize,
    input_len: usize,
    overhead: usize,
) -> (r: Result<(usize, bool), i32>)
    ensures
        ret != Z_STREAM_END ==> r == Err::<(usize, bool), i32>(ret),
        ret == Z_STREAM_END && overhead + produced > usize::MAX ==> r == Err::<(usize, bool), i32>(
            Z_MEM_ERROR,
        ),
        ret == Z_STREAM_END && overhead + produced <= usize::MAX ==> r == Ok::<(usize, bool), i32>(
            ((overhead + produced) as usize, used != input_len),
        ),
{
    if ret != Z_STREAM_END {
        return Err(ret);
    }
    if produced > usize::MAX - overhead {
        return Err(Z_MEM_ERROR);
    }
    Ok((overhead + produced, used != input_len))
}

/// The second, filling pass's verdict, for zlib's code `ret` and the `again`
/// bytes it wrote where the first pass counted `produced`: None when the
/// stream ended with the same count; `Z_DATA_ERROR` when it ended with
/// another; else the code.
pub fn filled_verdict(ret: i32, again: usize, produced: usize) -> (r: Option<i32>)
    ensures
        r == if ret != Z_STREAM_END {
            Some(ret)
        } else if again != produced {
            Some(Z_DATA_ERROR)
        } else {
            None::<i32>
        },
{
    if ret != Z_STREAM_END {
        Some(ret)
    } else if again != produced {
        Some(Z_DATA_ERROR)
    } else {
        None
    }
}

/// The length zlib is given for a buffer of `len` bytes: its `uInt`
/// `avail_in` or `avail_out`, at most `0xffff_ffff` (the rest is given at
/// a later call, or not at all).
pub fn stream_window(len: usize) -> (r: u32)
    ensures
        r == if len > 0xffff_ffff {
            0xffff_ffffu32
        } else {
            len as u32
        },
{
    if len > IO_MAX {
        u32::MAX
    } else {
        // `len` is at most `u32::MAX` here, so nothing is cut.
        #[allow(clippy::cast_possible_truncation)]
        let w = len as u32;
        w
    }
}

/// The bytes zlib used of the `given` it had in `avail_in` or `avail_out`,
/// with `left` there after the call. zlib's contract says `left <= given`;
/// a larger `left` counts as none used, so the count holds for every value.
pub fn stream_used(given: u32, left: u32) -> (r: usize)
    ensures
        r == if left > given {
            0
        } else {
            given - left
        },
{
    if left > given {
        0
    } else {
        (given - left) as usize
    }
}

/// The bytes of an input of `len` that zlib used, with `left` of it not
/// used; as `stream_used`, a larger `left` counts as none used.
pub fn input_used(len: usize, left: usize) -> (r: usize)
    ensures
        r == if left > len {
            0
        } else {
            len - left
        },
{
    len.saturating_sub(left)
}

/// What `png_read_IDAT_data` does after a call of `inflate` that returned
/// `ret`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdatPump {
    /// The stream ended (`Z_STREAM_END`).
    Ended,
    /// zlib failed: the code's message, an error while reading rows.
    Failed,
    /// Go on (`Z_OK`).
    Going,
}

/// `png_read_IDAT_data`'s reading of zlib's code `ret`.
pub fn idat_pump(ret: i32) -> (r: IdatPump)
    ensures
        r == if ret == 1 {
            IdatPump::Ended
        } else if ret != 0 {
            IdatPump::Failed
        } else {
            IdatPump::Going
        },
{
    if ret == Z_STREAM_END {
        IdatPump::Ended
    } else if ret != Z_OK {
        IdatPump::Failed
    } else {
        IdatPump::Going
    }
}

/// `png_read_IDAT_data`'s step after a call of `inflate` that wrote
/// `written` bytes with `left` bytes of output left. Reading rows, the
/// output pointer's advance (the count clamped to the window, which zlib's
/// contract says it never exceeds) and the output then left. Checking the
/// end with no output, no advance and the bytes zlib produced beyond the
/// image added to `left` (saturating; only ever tested against 0).
pub fn idat_step(reading: bool, written: usize, left: usize) -> (r: (usize, usize))
    ensures
        reading ==> r.0 == (if written > left {
            left
        } else {
            written
        }) && r.1 == left - r.0,
        !reading ==> r.0 == 0 && r.1 == (if left + written > usize::MAX {
            usize::MAX as int
        } else {
            left + written
        }),
{
    if reading {
        let w = if written > left {
            left
        } else {
            written
        };
        (w, left - w)
    } else {
        (0, left.saturating_add(written))
    }
}

/// How `png_read_IDAT_data` ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdatTail {
    /// The output is full, or nothing came beyond the image.
    Done,
    /// Rows were left unfilled: "Not enough image data", an error.
    NotEnough,
    /// Output came beyond the image: "Too much image data", benign.
    TooMuch,
}

/// `png_read_IDAT_data`'s ending, with `left` bytes of output left (or
/// produced beyond the image when not `reading`).
pub fn idat_tail(left: usize, reading: bool) -> (r: IdatTail)
    ensures
        r == if left == 0 {
            IdatTail::Done
        } else if reading {
            IdatTail::NotEnough
        } else {
            IdatTail::TooMuch
        },
{
    if left == 0 {
        IdatTail::Done
    } else if reading {
        IdatTail::NotEnough
    } else {
        IdatTail::TooMuch
    }
}

/// `png_process_IDAT_data`'s row buffer after a call of `inflate` that
/// wrote `written` bytes into a window of `room` with `have` bytes there
/// before: the count clamped to the window, added saturating.
pub fn push_idat_have(have: usize, written: usize, room: usize) -> (r: usize)
    ensures
        ({
            let w = if written > room {
                room as int
            } else {
                written as int
            };
            r == if have + w > usize::MAX {
                usize::MAX as int
            } else {
                have + w
            }
        }),
{
    let w = if written > room {
        room
    } else {
        written
    };
    have.saturating_add(w)
}

/// `png_process_IDAT_data`'s output window for `inflate`: `room` bytes at
/// offset `at` of a row buffer of `buf_len` bytes, with `have` of the
/// `need` bytes a row takes already there. Always inside the buffer; when
/// `have <= need <= buf_len` it is the rest of the row exactly.
pub fn push_idat_window(buf_len: usize, need: usize, have: usize) -> (r: (usize, usize))
    ensures
        ({
            let end = if need < buf_len {
                need
            } else {
                buf_len
            };
            &&& r.0 == if have < end {
                have
            } else {
                end
            }
            &&& r.1 == end - r.0
        }),
        r.0 + r.1 <= buf_len,
        have <= need <= buf_len ==> r.0 == have && r.1 == need - have,
{
    let end = if need < buf_len {
        need
    } else {
        buf_len
    };
    let at = if have < end {
        have
    } else {
        end
    };
    (at, end - at)
}

/// What `png_process_IDAT_data` does after a call of `inflate`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushIdat {
    /// An error code past the image: "Truncated compressed data in IDAT",
    /// a warning.
    Truncated,
    /// `Z_DATA_ERROR` within the image: "IDAT: ADLER32 checksum mismatch",
    /// benign.
    Checksum,
    /// Another error code within the image: "Decompression error in
    /// IDAT", an error.
    Failed,
    /// Output past the image: "Extra compressed data in IDAT", a warning.
    Extra,
    /// A complete row: process it.
    Row,
    /// Go on.
    More,
}

/// `png_process_IDAT_data`'s choice for zlib's code `ret`, whether the
/// rows are all read (`past_image`), and the `have` bytes of the `need`
/// a row takes. Every error code ends the stream.
pub fn push_idat_outcome(ret: i32, past_image: bool, have: usize, need: usize) -> (r: PushIdat)
    ensures
        r == if ret != 0 && ret != 1 {
            if past_image {
                PushIdat::Truncated
            } else if ret == -3 {
                PushIdat::Checksum
            } else {
                PushIdat::Failed
            }
        } else if have != 0 && past_image {
            PushIdat::Extra
        } else if have != 0 && have >= need {
            PushIdat::Row
        } else {
            PushIdat::More
        },
{
    if ret != Z_OK && ret != Z_STREAM_END {
        if past_image {
            PushIdat::Truncated
        } else if ret == Z_DATA_ERROR {
            PushIdat::Checksum
        } else {
            PushIdat::Failed
        }
    } else if have != 0 && past_image {
        PushIdat::Extra
    } else if have != 0 && have >= need {
        PushIdat::Row
    } else {
        PushIdat::More
    }
}

/// PI1 with IA1: past the image (`interlace::push_past_image`), the choice
/// is never a row, whatever zlib's code and the counts, so no further row
/// is processed; and an error code there only warns.
pub proof fn lemma_past_image_no_row(ret: i32, have: usize, need: usize, o: PushIdat)
    requires
        call_ensures(push_idat_outcome, (ret, true, have, need), o),
    ensures
        o != PushIdat::Row,
        o != PushIdat::Checksum,
        o != PushIdat::Failed,
{
}

} // verus!

/// The message for `ret` when zlib left none in the stream. Every code has
/// one, the success codes included.
pub fn message(ret: i32) -> &'static CStr {
    match ret {
        Z_STREAM_END => c"unexpected end of LZ stream",
        Z_NEED_DICT => c"missing LZ dictionary",
        Z_ERRNO => c"zlib IO error",
        Z_STREAM_ERROR => c"bad parameters to zlib",
        Z_DATA_ERROR => c"damaged LZ stream",
        Z_MEM_ERROR => c"insufficient memory",
        Z_BUF_ERROR => c"truncated",
        Z_VERSION_ERROR => c"unsupported zlib version",
        UNEXPECTED_RETURN => c"unexpected zlib return",
        _ => c"unexpected zlib return code",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decompress_plan_is_the_fences() {
        // The fence's earlier code: the overhead and the room under the
        // limit, the first pass's verdict and size, the second's verdict.
        const EDGE: [usize; 8] = [0, 1, 2, 79, 80, 1000, usize::MAX - 1, usize::MAX];
        let mut seen = [0usize; 2];
        for limit in EDGE {
            for prefix in EDGE {
                for terminate in [false, true] {
                    let earlier = prefix
                        .checked_add(usize::from(terminate))
                        .filter(|&overhead| limit >= overhead)
                        .map(|overhead| (overhead, limit - overhead));
                    assert_eq!(inflate_room(limit, prefix, terminate), earlier);
                    seen[usize::from(earlier.is_some())] += 1;
                }
            }
        }
        assert!(seen[0] > 0 && seen[1] > 0);
        let codes = [
            Z_OK,
            Z_STREAM_END,
            Z_NEED_DICT,
            Z_DATA_ERROR,
            Z_MEM_ERROR,
            Z_BUF_ERROR,
        ];
        for ret in codes {
            for produced in EDGE {
                for overhead in [0usize, 1, 3, 81] {
                    for (used, input_len) in [(5, 5), (4, 5), (0, 0)] {
                        let earlier = if ret != Z_STREAM_END {
                            Err(ret)
                        } else {
                            match overhead.checked_add(produced) {
                                Some(size) => Ok((size, used != input_len)),
                                None => Err(Z_MEM_ERROR),
                            }
                        };
                        assert_eq!(
                            counted_verdict(ret, produced, used, input_len, overhead),
                            earlier
                        );
                    }
                }
                for again in EDGE {
                    let earlier = if ret != Z_STREAM_END || again != produced {
                        Some(if ret == Z_STREAM_END {
                            Z_DATA_ERROR
                        } else {
                            ret
                        })
                    } else {
                        None
                    };
                    assert_eq!(filled_verdict(ret, again, produced), earlier);
                }
            }
        }
    }

    #[test]
    fn inflate_plan_is_the_fences() {
        // The fence's earlier arithmetic, wherever it did not overflow, and
        // the clamp where zlib would break its contract.
        const N: [usize; 9] = [
            0,
            1,
            2,
            1023,
            1024,
            1025,
            0xffff_ffff,
            0x1_0000_0000,
            usize::MAX,
        ];
        for left in [0u32, 1, 1023, 1024, 1025, u32::MAX] {
            for buf in [0usize, 1, 1024, 0xffff_ffff, usize::MAX] {
                let read = buf.min(left as usize);
                assert_eq!(
                    take_input(left, buf),
                    (read, left - u32::try_from(read).unwrap())
                );
            }
        }
        for out_size in N {
            let avail = out_size.min(u32::MAX as usize);
            assert_eq!(out_window(out_size), (avail, out_size - avail));
        }
        for chunk_bytes in [0u32, 1, u32::MAX] {
            for finish in [false, true] {
                let earlier = if chunk_bytes > 0 {
                    0
                } else if finish {
                    4
                } else {
                    2
                };
                assert_eq!(read_flush(chunk_bytes, finish), earlier);
            }
        }
        let mut seen = [false; 2];
        for ret in [Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_DATA_ERROR] {
            for room in N {
                for written in N {
                    for done in [0usize, 5, usize::MAX - 1] {
                        for out_size in [0usize, 1, 1 << 40] {
                            let got = read_step(ret, written, room, done, out_size);
                            if written <= room && done.checked_add(written).is_some() {
                                let left = room - written;
                                assert_eq!(
                                    got,
                                    (
                                        done + written,
                                        left,
                                        ret == Z_OK && (out_size > 0 || left > 0)
                                    )
                                );
                                seen[usize::from(got.2)] = true;
                            } else {
                                let w = written.min(room);
                                assert_eq!((got.0, got.1), (done.saturating_add(w), room - w));
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(seen, [true, true]);
        for budget in N {
            for buf in [1usize, 1024] {
                let room = budget.min(buf);
                let flush = if budget - room > 0 { 0 } else { 4 };
                assert_eq!(all_window(budget, buf), (room, flush));
                for written in N {
                    for produced in [0usize, 7, usize::MAX] {
                        let got = all_step(budget, room, written, produced);
                        if written <= room && produced.checked_add(written).is_some() {
                            assert_eq!(got, (written, produced + written, budget - written));
                        } else {
                            let w = written.min(room);
                            assert_eq!(got, (w, produced.saturating_add(w), budget - w));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn inflate_total_is_the_fences() {
        // The fence's earlier loop, with `all_window` and `all_step` over
        // its own `produced` and `budget`, for runs of counts zlib might
        // give (some past their window), and the total within the limit.
        const LIMITS: [usize; 8] = [0, 1, 2, 1023, 1024, 1025, 3007, usize::MAX];
        const RUNS: [&[usize]; 6] = [
            &[0],
            &[1, 1, 1],
            &[1024, 1024, 1024, 1024],
            &[usize::MAX, 5, usize::MAX],
            &[1023, 2000, 0, 7],
            &[3, 1025, 1024, 1, usize::MAX, usize::MAX],
        ];
        for limit in LIMITS {
            for buf in [1usize, 1024] {
                for run in RUNS {
                    let mut total = InflateTotal::new(limit);
                    let (mut produced, mut budget) = (0usize, limit);
                    for &written in run {
                        let (room, flush) = total.window(buf);
                        assert_eq!(all_window(budget, buf), (room, flush));
                        let at = total.produced();
                        assert_eq!(at, produced);
                        let w = total.step(room, written);
                        let (w0, counted, left) = all_step(budget, room, written, produced);
                        assert_eq!(w, w0);
                        assert_eq!(w, written.min(room));
                        (produced, budget) = (counted, left);
                        assert_eq!(total.produced(), produced);
                        assert_eq!(total.window(usize::MAX).0, budget);
                        assert_eq!(produced + budget, limit);
                    }
                }
            }
        }
        // A window wider than the budget is cut to it.
        let mut total = InflateTotal::new(5);
        assert_eq!(total.step(9, 9), 5);
        assert_eq!(total.produced(), 5);
        assert_eq!(total.window(1024), (0, Z_FINISH));
        assert_eq!(total.step(9, 9), 0);
        assert_eq!(total.produced(), 5);
    }

    #[test]
    fn stream_counts_are_the_fences() {
        // The fence's earlier `c_uint::try_from(len).unwrap_or(c_uint::MAX)`
        // and its subtractions, wherever they did not overflow.
        const N: [usize; 9] = [
            0,
            1,
            2,
            1024,
            0x8000_0000,
            0xffff_fffe,
            0xffff_ffff,
            0x1_0000_0000,
            usize::MAX,
        ];
        for len in N {
            assert_eq!(stream_window(len), u32::try_from(len).unwrap_or(u32::MAX));
            for left in N {
                let got = input_used(len, left);
                if left <= len {
                    assert_eq!(got, len - left);
                } else {
                    assert_eq!(got, 0);
                }
            }
        }
        for given in [0u32, 1, 2, 1024, u32::MAX - 1, u32::MAX] {
            for left in [0u32, 1, 2, 1024, u32::MAX - 1, u32::MAX] {
                let got = stream_used(given, left);
                if left <= given {
                    assert_eq!(got, (given - left) as usize);
                } else {
                    assert_eq!(got, 0);
                }
            }
        }
    }

    #[test]
    fn idat_plan_is_the_fences() {
        // The fence's earlier code in `read_idat_data`, `pump_status` and
        // `process_idat_data`, wherever its arithmetic did not overflow,
        // and the clamp where zlib would break its contract.
        const N: [usize; 7] = [0, 1, 2, 8193, 0xffff_ffff, usize::MAX - 1, usize::MAX];
        let codes = [
            Z_OK,
            Z_STREAM_END,
            Z_NEED_DICT,
            Z_STREAM_ERROR,
            Z_DATA_ERROR,
            Z_MEM_ERROR,
            Z_BUF_ERROR,
        ];
        for ret in codes {
            let earlier = if ret == Z_STREAM_END {
                IdatPump::Ended
            } else if ret != Z_OK {
                IdatPump::Failed
            } else {
                IdatPump::Going
            };
            assert_eq!(idat_pump(ret), earlier);
        }
        for left in N {
            for written in N {
                let got = idat_step(true, written, left);
                if written <= left {
                    assert_eq!(got, (written, left - written));
                } else {
                    assert_eq!(got, (left, 0));
                }
                assert_eq!(
                    idat_step(false, written, left),
                    (0, left.saturating_add(written))
                );
            }
            for reading in [false, true] {
                let earlier = if left == 0 {
                    IdatTail::Done
                } else if reading {
                    IdatTail::NotEnough
                } else {
                    IdatTail::TooMuch
                };
                assert_eq!(idat_tail(left, reading), earlier);
            }
        }
        let mut seen = [false; 6];
        for have in N {
            for room in N {
                for written in N {
                    let got = push_idat_have(have, written, room);
                    if written <= room && have.checked_add(written).is_some() {
                        assert_eq!(got, have + written);
                    } else {
                        assert_eq!(got, have.saturating_add(written.min(room)));
                    }
                }
            }
            for need in N {
                for past_image in [false, true] {
                    for ret in codes {
                        let earlier = if ret != Z_OK && ret != Z_STREAM_END {
                            if past_image {
                                PushIdat::Truncated
                            } else if ret == Z_DATA_ERROR {
                                PushIdat::Checksum
                            } else {
                                PushIdat::Failed
                            }
                        } else if have != 0 {
                            if past_image {
                                PushIdat::Extra
                            } else if have >= need {
                                PushIdat::Row
                            } else {
                                PushIdat::More
                            }
                        } else {
                            PushIdat::More
                        };
                        let got = push_idat_outcome(ret, past_image, have, need);
                        assert_eq!(got, earlier);
                        seen[got as usize] = true;
                    }
                }
            }
        }
        assert_eq!(seen, [true; 6]);
    }

    #[test]
    fn idat_window_is_the_fences() {
        // The fence's earlier window `(have, need.saturating_sub(have))`
        // wherever it lay inside the buffer, and always inside the buffer.
        const N: [usize; 8] = [0, 1, 2, 3, 8193, 0xffff_ffff, usize::MAX - 1, usize::MAX];
        for buf_len in N {
            for need in N {
                for have in N {
                    let (at, room) = push_idat_window(buf_len, need, have);
                    assert!(at.checked_add(room).is_some_and(|end| end <= buf_len));
                    if have <= need && need <= buf_len {
                        assert_eq!((at, room), (have, need.saturating_sub(have)));
                    } else {
                        assert_eq!(at, have.min(need).min(buf_len));
                        assert_eq!(room, need.min(buf_len) - at);
                    }
                }
            }
        }
    }

    #[test]
    fn each_code_has_its_message() {
        for (code, text) in [
            (Z_OK, "unexpected zlib return code"),
            (Z_STREAM_END, "unexpected end of LZ stream"),
            (Z_NEED_DICT, "missing LZ dictionary"),
            (Z_ERRNO, "zlib IO error"),
            (Z_STREAM_ERROR, "bad parameters to zlib"),
            (Z_DATA_ERROR, "damaged LZ stream"),
            (Z_MEM_ERROR, "insufficient memory"),
            (Z_BUF_ERROR, "truncated"),
            (Z_VERSION_ERROR, "unsupported zlib version"),
            (UNEXPECTED_RETURN, "unexpected zlib return"),
            (42, "unexpected zlib return code"),
            (-99, "unexpected zlib return code"),
        ] {
            assert_eq!(message(code).to_str().unwrap(), text, "{code}");
        }
    }
}
