//! The progressive reader's step: what each pass of `png_process_data`'s
//! loop (`png_process_some_data`) reads first, from the mode, the chunk
//! header held and the bytes buffered. Every step with bytes buffered takes
//! at least one, saves them all, or moves to a later mode, so a measure of
//! the bytes buffered and the mode falls at every step and the loop ends
//! (CVE-2014-0333, an endless loop on an empty IDAT).
//! Upstream: `png_process_some_data`, `png_push_read_sig`,
//! `png_push_read_chunk` and `png_push_read_IDAT` in pngpread.c.
//!
//! Every function in this file is verified (verus/theorems/PD1.md). The
//! fence reads the state, carries the step out and makes the callbacks.

use crate::getval::{chunk_incomplete, idat_piece, push_sig_step};
use vstd::prelude::*;

verus! {

/// `PNG_READ_SIG_MODE`.
pub const SIG_MODE: u8 = 0;

/// `PNG_READ_CHUNK_MODE`.
pub const CHUNK_MODE: u8 = 1;

/// `PNG_READ_IDAT_MODE`.
pub const IDAT_MODE: u8 = 2;

/// The reader's state at the start of a step, as the step's decision reads
/// it.
#[derive(Clone, Copy, Debug)]
pub struct PushView {
    /// The process mode.
    pub mode: u8,
    /// `PNG_HAVE_CHUNK_HEADER`: a chunk header was read and its chunk is not
    /// finished.
    pub header: bool,
    /// The chunk held is IDAT.
    pub idat: bool,
    /// The signature bytes checked so far (`sig_bytes`).
    pub sig_bytes: u8,
    /// The chunk's length (`push_length`).
    pub length: u32,
    /// The bytes of the IDAT chunk not yet read (`idat_size`).
    pub idat_size: u32,
    /// The saved bytes not yet used.
    pub saved: usize,
    /// The application's bytes not yet used (`current_buffer_size`).
    pub current: usize,
    /// The bytes buffered (`buffer_size`).
    pub buffer_size: usize,
}

/// What a step reads first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PushStep {
    /// Check `n` signature bytes, `after` checked in all, and move to chunk
    /// mode when `chunk_mode` (SI2's `push_sig_step`).
    Sig { n: usize, after: u8, chunk_mode: bool },
    /// Fewer bytes buffered than the step's first read (a chunk header's 8,
    /// an IDAT CRC's 4): save them all, which ends the call.
    Save,
    /// Read the 8 byte header of the next chunk, in chunk mode.
    ChunkHeader,
    /// Read the 8 byte header of the next chunk, in IDAT mode.
    IdatHeader,
    /// A chunk header held in chunk mode. An IDAT moves to IDAT mode; any
    /// other chunk is read whole, its data and CRC, or, `incomplete`, its
    /// bytes are saved.
    Body { idat: bool, incomplete: bool },
    /// The step's first piece of IDAT data: `n` bytes, from the save
    /// buffer or the application's.
    Data { from_save: bool, n: usize },
    /// The IDAT chunk's 4 byte CRC.
    Crc,
    /// Nothing more to read: end the call (`buffer_size` to 0).
    Stop,
}

/// The mode's place in the measure: the signature, then the chunks, then
/// the image data and the rest.
pub open spec fn rank(mode: u8) -> int {
    if mode == SIG_MODE {
        2
    } else if mode == CHUNK_MODE {
        1
    } else {
        0
    }
}

/// `buffer` less `n`, at least 0, as the fence's saturating counts.
pub open spec fn taken(buffer: int, n: int) -> int {
    if n >= buffer {
        0
    } else {
        buffer - n
    }
}

/// The bytes buffered after the step's first read, and the mode then. The
/// rest of the step only takes or saves more bytes; where it takes none,
/// the mode is this one.
pub open spec fn after(s: PushStep, v: PushView) -> (int, u8) {
    let buffer = v.buffer_size as int;
    match s {
        PushStep::Sig { n, chunk_mode, .. } => (
            taken(buffer, n as int),
            if chunk_mode {
                CHUNK_MODE
            } else {
                v.mode
            },
        ),
        PushStep::Save | PushStep::Stop => (0, v.mode),
        PushStep::ChunkHeader | PushStep::IdatHeader => (taken(buffer, 8), v.mode),
        PushStep::Body { idat, incomplete } => if idat {
            (buffer, IDAT_MODE)
        } else if incomplete {
            (0, v.mode)
        } else {
            (taken(buffer, v.length as int + 4), v.mode)
        },
        PushStep::Data { n, .. } => (taken(buffer, n as int), v.mode),
        PushStep::Crc => (taken(buffer, 4), v.mode),
    }
}

/// The measure of a reader with `buffer` bytes buffered in `mode`: the
/// bytes first, then the mode's rank.
pub open spec fn measure(buffer: int, mode: u8) -> int {
    3 * buffer + rank(mode)
}

/// `a` (bytes buffered, mode) is below `buffer` bytes in `mode`: fewer
/// bytes, or as many in a mode of lower rank.
pub open spec fn below(a: (int, u8), buffer: int, mode: u8) -> bool {
    0 <= a.0 && (a.0 < buffer || (a.0 == buffer && rank(a.1) < rank(mode)))
}

/// `png_process_some_data`'s step for the reader's state `v`: what it
/// reads first.
///
/// Verified (verus/theorems/PD1.md): the choice is upstream's for each mode
/// (the signature by SI2, the header's 8 bytes, the chunk by PF1's
/// `chunk_incomplete`, the IDAT piece by PF1's `idat_piece` from the saved
/// bytes and then the application's, the CRC's 4 bytes); and with bytes
/// buffered, the state after the first read is below `v` in the measure,
/// for every state.
#[inline]
pub fn push_step(v: PushView) -> (r: PushStep)
    ensures
        v.buffer_size == 0 ==> r == PushStep::Stop,
        v.buffer_size > 0 && v.mode == SIG_MODE ==> r == (PushStep::Sig {
            n: if v.sig_bytes >= 8 {
                0usize
            } else if v.buffer_size < (8 - v.sig_bytes) as usize {
                v.buffer_size
            } else {
                (8 - v.sig_bytes) as usize
            },
            after: (v.sig_bytes + if v.sig_bytes >= 8 {
                0int
            } else if v.buffer_size < (8 - v.sig_bytes) as usize {
                v.buffer_size as int
            } else {
                (8 - v.sig_bytes) as int
            }) as u8,
            chunk_mode: v.sig_bytes >= 8 || v.buffer_size >= (8 - v.sig_bytes) as usize,
        }),
        v.buffer_size > 0 && (v.mode == CHUNK_MODE || v.mode == IDAT_MODE) && !v.header ==> r == (
        if v.buffer_size < 8 {
            PushStep::Save
        } else if v.mode == CHUNK_MODE {
            PushStep::ChunkHeader
        } else {
            PushStep::IdatHeader
        }),
        v.buffer_size > 0 && v.mode == CHUNK_MODE && v.header ==> r == (PushStep::Body {
            idat: v.idat,
            incomplete: v.length as int + 4 > v.buffer_size as int,
        }),
        v.buffer_size > 0 && v.mode == IDAT_MODE && v.header && v.idat_size == 0 ==> r == (
        if v.buffer_size < 4 {
            PushStep::Save
        } else {
            PushStep::Crc
        }),
        v.buffer_size > 0 && v.mode == IDAT_MODE && v.header && v.idat_size > 0 ==> r == (
        if v.saved > 0 {
            PushStep::Data {
                from_save: true,
                n: if (v.saved as int) < (v.idat_size as int) {
                    v.saved
                } else {
                    v.idat_size as usize
                },
            }
        } else if v.current > 0 {
            PushStep::Data {
                from_save: false,
                n: if (v.current as int) < (v.idat_size as int) {
                    v.current
                } else {
                    v.idat_size as usize
                },
            }
        } else {
            PushStep::Stop
        }),
        v.mode > IDAT_MODE ==> r == PushStep::Stop,
        v.buffer_size > 0 ==> below(after(r, v), v.buffer_size as int, v.mode),
{
    if v.buffer_size == 0 {
        return PushStep::Stop;
    }
    if v.mode == SIG_MODE {
        let (n, after, chunk_mode) = push_sig_step(v.sig_bytes, v.buffer_size);
        return PushStep::Sig { n, after, chunk_mode };
    }
    if v.mode != CHUNK_MODE && v.mode != IDAT_MODE {
        return PushStep::Stop;
    }
    if !v.header {
        return if v.buffer_size < 8 {
            PushStep::Save
        } else if v.mode == CHUNK_MODE {
            PushStep::ChunkHeader
        } else {
            PushStep::IdatHeader
        };
    }
    if v.mode == CHUNK_MODE {
        return PushStep::Body { idat: v.idat, incomplete: chunk_incomplete(v.length, v.buffer_size) };
    }
    if v.idat_size == 0 {
        return if v.buffer_size < 4 {
            PushStep::Save
        } else {
            PushStep::Crc
        };
    }
    match idat_piece(v.saved, v.idat_size, v.buffer_size) {
        Some(n) => PushStep::Data { from_save: true, n },
        // With no byte saved or current, `buffer_size` would not count the
        // bytes buffered; the fence keeps it from that state (PD1's
        // premise), and there the call ends.
        None => match idat_piece(v.current, v.idat_size, v.buffer_size) {
            Some(n) => PushStep::Data { from_save: false, n },
            None => PushStep::Stop,
        },
    }
}

/// PD1's measure: a state the step leaves, with at most `after`'s bytes
/// buffered and, at exactly that count, `after`'s mode, is lower in
/// `measure`, which is never negative and starts at most
/// `3 * buffer_size + 2`; so `png_process_data`'s loop runs at most
/// `3 * buffer_size + 2` steps.
pub proof fn lemma_step_lowers_measure(s: PushStep, v: PushView, b: int, m: u8)
    requires
        v.buffer_size > 0,
        below(after(s, v), v.buffer_size as int, v.mode),
        0 <= b <= after(s, v).0,
        b == after(s, v).0 ==> m == after(s, v).1,
    ensures
        0 <= measure(b, m) < measure(v.buffer_size as int, v.mode),
        measure(v.buffer_size as int, v.mode) <= 3 * v.buffer_size + 2,
{
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    fn rank_of(mode: u8) -> u8 {
        match mode {
            SIG_MODE => 2,
            CHUNK_MODE => 1,
            _ => 0,
        }
    }

    /// The bytes and mode after the step's first read, as `after` says,
    /// written out as the fence carries each step out.
    fn effect(s: PushStep, v: PushView) -> (usize, u8) {
        let take = |n: usize| v.buffer_size.saturating_sub(n);
        match s {
            PushStep::Sig { n, chunk_mode, .. } => {
                (take(n), if chunk_mode { CHUNK_MODE } else { v.mode })
            }
            PushStep::Save | PushStep::Stop => (0, v.mode),
            PushStep::ChunkHeader | PushStep::IdatHeader => (take(8), v.mode),
            PushStep::Body { idat: true, .. } => (v.buffer_size, IDAT_MODE),
            PushStep::Body {
                incomplete: true, ..
            } => (0, v.mode),
            PushStep::Body { .. } => (take(usize::try_from(v.length).unwrap() + 4), v.mode),
            PushStep::Data { n, .. } => (take(n), v.mode),
            PushStep::Crc => (take(4), v.mode),
        }
    }

    fn views() -> Vec<PushView> {
        let mut out = Vec::new();
        for mode in [0u8, 1, 2, 3, 6, 255] {
            for header in [false, true] {
                for idat in [false, true] {
                    for sig_bytes in [0u8, 1, 3, 7, 8] {
                        for length in [0u32, 1, 4, 13, 0x7fff_ffff] {
                            for idat_size in [0u32, 1, 5, 0x7fff_ffff] {
                                for (saved, current) in
                                    [(0, 0), (0, 1), (1, 0), (3, 5), (0, 9), (9, 0)]
                                {
                                    for extra in [0usize, 1] {
                                        // The fence's premise: `buffer_size`
                                        // is at most the bytes held; the
                                        // wrapped sum is less.
                                        let held: usize = saved + current;
                                        let buffer_size = held.saturating_sub(extra);
                                        out.push(PushView {
                                            mode,
                                            header,
                                            idat,
                                            sig_bytes,
                                            length,
                                            idat_size,
                                            saved,
                                            current,
                                            buffer_size,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }

    #[test]
    fn every_step_with_bytes_buffered_lowers_the_measure() {
        for v in views() {
            let s = push_step(v);
            if v.buffer_size == 0 {
                assert_eq!(s, PushStep::Stop, "{v:?}");
                continue;
            }
            let (b, m) = effect(s, v);
            assert!(
                b < v.buffer_size || (b == v.buffer_size && rank_of(m) < rank_of(v.mode)),
                "{v:?}: {s:?} leaves {b} bytes in mode {m}"
            );
        }
    }

    #[test]
    fn the_step_is_the_one_upstream_takes() {
        for v in views() {
            let s = push_step(v);
            if v.buffer_size == 0 {
                continue;
            }
            let want = match v.mode {
                SIG_MODE => {
                    let (n, after, chunk_mode) = push_sig_step(v.sig_bytes, v.buffer_size);
                    PushStep::Sig {
                        n,
                        after,
                        chunk_mode,
                    }
                }
                CHUNK_MODE | IDAT_MODE if !v.header && v.buffer_size < 8 => PushStep::Save,
                CHUNK_MODE if !v.header => PushStep::ChunkHeader,
                IDAT_MODE if !v.header => PushStep::IdatHeader,
                CHUNK_MODE => PushStep::Body {
                    idat: v.idat,
                    incomplete: u64::from(v.length) + 4 > v.buffer_size as u64,
                },
                IDAT_MODE if v.idat_size == 0 && v.buffer_size < 4 => PushStep::Save,
                IDAT_MODE if v.idat_size == 0 => PushStep::Crc,
                IDAT_MODE if v.saved > 0 => PushStep::Data {
                    from_save: true,
                    n: v.saved.min(v.idat_size as usize),
                },
                IDAT_MODE if v.current > 0 => PushStep::Data {
                    from_save: false,
                    n: v.current.min(v.idat_size as usize),
                },
                _ => PushStep::Stop,
            };
            assert_eq!(s, want, "{v:?}");
        }
    }

    /// CVE-2014-0333: an empty IDAT. In chunk mode its header moves the
    /// reader to IDAT mode with no data left in the chunk; there the next
    /// step reads the CRC, or saves when it is not all buffered.
    #[test]
    fn an_empty_idat_reads_its_crc_or_saves() {
        let held = PushView {
            mode: CHUNK_MODE,
            header: true,
            idat: true,
            sig_bytes: 8,
            length: 0,
            idat_size: 0,
            saved: 0,
            current: 12,
            buffer_size: 12,
        };
        assert_eq!(
            push_step(held),
            PushStep::Body {
                idat: true,
                incomplete: false
            }
        );
        let idat = PushView {
            mode: IDAT_MODE,
            ..held
        };
        assert_eq!(push_step(idat), PushStep::Crc);
        for n in 1..4 {
            let short = PushView {
                current: n,
                buffer_size: n,
                ..idat
            };
            assert_eq!(push_step(short), PushStep::Save);
        }
    }

    /// The reader fed one byte at a time: each step takes the byte, saves
    /// it, or moves on from the signature at 8 checked.
    #[test]
    fn one_byte_at_a_time_each_step_takes_or_saves_it() {
        for v in views() {
            if v.buffer_size != 1 {
                continue;
            }
            let s = push_step(v);
            let ok = match s {
                PushStep::Sig { n, chunk_mode, .. } => n == 1 || chunk_mode,
                PushStep::Save | PushStep::Stop => true,
                PushStep::Body { idat, incomplete } => idat || incomplete,
                PushStep::Data { n, .. } => n == 1,
                PushStep::ChunkHeader | PushStep::IdatHeader | PushStep::Crc => false,
            };
            assert!(ok, "{v:?}: {s:?}");
        }
    }
}
