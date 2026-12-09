//! Message text the error functions build. Upstream: `png_format_buffer`
//! and `png_fixed_error` in pngerror.c.
//!
//! The messages live in a fixed buffer, not a `String`, so a fence function
//! can hold one across an application callback that jumps away.
//!
//! `chunk_text`, `fixed_text` and the helpers they call are verified
//! (verus/theorems/TB1.md): the message is exactly upstream's text, the
//! hex digit table is indexed in bounds, and nothing writes past the
//! buffer or its final NUL.
//!
//! `jmp_plan` is `png_set_longjmp_fn`'s decision (verified,
//! verus/theorems/JB1.md): the buffer `png_jmpbuf` returns holds the size
//! the application states.

use std::ffi::CStr;
use vstd::prelude::*;

verus! {

/// `PNG_MAX_ERROR_TEXT`.
pub const MAX_ERROR_TEXT: usize = 196;

/// The bytes a `Message` holds, its NUL included.
pub const CAPACITY: usize = 24 + MAX_ERROR_TEXT;

/// A NUL-terminated message of at most `CAPACITY - 1` bytes.
#[derive(Clone, Copy)]
pub struct Message {
    buf: [u8; CAPACITY],
}

impl Message {
    fn new() -> (r: (Message, usize))
        ensures
            r.1 == 0,
            forall|k: int| 0 <= k < CAPACITY ==> r.0.buf@[k] == 0,
    {
        (Message { buf: [0;CAPACITY] }, 0)
    }
}

/// `isnonalpha`: a byte outside `A`-`Z` and `a`-`z`.
pub open spec fn spec_non_alpha(c: u8) -> bool {
    !(65 <= c <= 122) || (91 <= c <= 96)
}

/// `isnonalpha`: whether a chunk name byte is shown in hex.
const fn non_alpha(c: u8) -> (r: bool)
    ensures
        r == spec_non_alpha(c),
{
    !(65 <= c && c <= 122) || (91 <= c && c <= 96)
}

/// The upper-case hex digit for `d`, 0 to 15.
pub open spec fn spec_hex(d: int) -> u8 {
    if d < 10 {
        (48 + d) as u8
    } else {
        (55 + d) as u8
    }
}

/// `png_digit[d]`.
pub(crate) fn hex_digit(d: u8) -> (r: u8)
    requires
        d < 16,
    ensures
        r == spec_hex(d as int),
{
    let digits: [u8; 16] = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70];
    digits[d as usize]
}

/// A byte as two upper-case hex digits, high nibble first.
pub fn hex_pair(b: u8) -> (r: (u8, u8))
    ensures
        r.0 == spec_hex(b as int / 16),
        r.1 == spec_hex(b as int % 16),
{
    proof {
        assert(b >> 4u8 == b / 16 && b & 15u8 == b % 16) by (bit_vector);
    }
    (hex_digit(b >> 4), hex_digit(b & 15))
}

/// How `png_format_buffer` shows one byte of a chunk name: itself, or
/// `[hh]` in upper-case hex.
pub open spec fn spec_name_byte(c: u8) -> Seq<u8> {
    if spec_non_alpha(c) {
        seq![91u8, spec_hex((c / 16) as int), spec_hex((c % 16) as int), 93u8]
    } else {
        seq![c]
    }
}

/// The chunk name as `png_format_buffer` shows it, most significant byte
/// first.
pub open spec fn spec_name(chunk_name: u32) -> Seq<u8> {
    spec_name_byte((chunk_name >> 24u32) as u8) + spec_name_byte((chunk_name >> 16u32) as u8)
        + spec_name_byte((chunk_name >> 8u32) as u8) + spec_name_byte(chunk_name as u8)
}

/// The first `n` bytes of `s`, or all of it when it is shorter.
pub open spec fn spec_take(s: Seq<u8>, n: int) -> Seq<u8> {
    if s.len() <= n {
        s
    } else {
        s.subrange(0, n)
    }
}

/// `png_format_buffer`'s text: the name, `: `, and at most
/// `PNG_MAX_ERROR_TEXT - 1` bytes of the message.
pub open spec fn spec_chunk_text(chunk_name: u32, text: Seq<u8>) -> Seq<u8> {
    spec_name(chunk_name) + seq![58u8, 32u8] + spec_take(text, MAX_ERROR_TEXT - 1)
}

/// `fixed point overflow in `.
pub open spec fn spec_fixed_prefix() -> Seq<u8> {
    seq![
        102u8, 105, 120, 101, 100, 32, 112, 111, 105, 110, 116, 32, 111, 118, 101, 114, 102,
        108, 111, 119, 32, 105, 110, 32,
    ]
}

/// `png_fixed_error`'s text: the prefix, then at most
/// `PNG_MAX_ERROR_TEXT - 1` bytes of the name.
pub open spec fn spec_fixed_text(name: Seq<u8>) -> Seq<u8> {
    spec_fixed_prefix() + spec_take(name, MAX_ERROR_TEXT - 1)
}

/// `msg` holds exactly `s`, then zeros to the end of the buffer.
pub closed spec fn spec_holds(msg: Message, s: Seq<u8>) -> bool {
    &&& s.len() <= CAPACITY - 1
    &&& msg.buf@.subrange(0, s.len() as int) == s
    &&& forall|k: int| s.len() <= k < CAPACITY ==> msg.buf@[k] == 0
}

/// Append at most `limit` bytes of `text` to `msg` at `pos`, stopping one
/// short of the buffer's end so its last byte stays NUL.
fn append(
    msg: &mut Message,
    pos: usize,
    text: &[u8],
    limit: usize,
    Ghost(prefix): Ghost<Seq<u8>>,
) -> (end: usize)
    requires
        pos <= CAPACITY - 1,
        prefix.len() == pos,
        spec_holds(*old(msg), prefix),
    ensures
        end as int == pos + spec_take(spec_take(text@, limit as int), CAPACITY - 1 - pos).len(),
        spec_holds(
            *final(msg),
            prefix + spec_take(spec_take(text@, limit as int), CAPACITY - 1 - pos),
        ),
{
    // The bytes to copy: `limit` of the text, and no more than the room
    // left before the final NUL.
    let mut n = text.len();
    if limit < n {
        n = limit;
    }
    if CAPACITY - 1 - pos < n {
        n = CAPACITY - 1 - pos;
    }
    let end = pos + n;
    let ghost before = msg.buf@;
    let buf: &mut [u8] = &mut msg.buf;
    buf[pos..end].copy_from_slice(&text[..n]);
    proof {
        let after = msg.buf@;
        let t = spec_take(spec_take(text@, limit as int), CAPACITY - 1 - pos);
        assert(t =~= text@.subrange(0, n as int));
        assert forall|k: int| 0 <= k < pos implies #[trigger] after[k] == before[k] by {
            assert(after.subrange(0, pos as int)[k] == after[k]);
            assert(before.subrange(0, pos as int)[k] == before[k]);
        }
        assert forall|k: int| pos <= k < end implies #[trigger] after[k] == text@[k - pos] by {
            assert(after.subrange(pos as int, end as int)[k - pos] == after[k]);
        }
        assert forall|k: int| end <= k < CAPACITY implies #[trigger] after[k] == 0 by {
            assert(after.subrange(end as int, CAPACITY as int)[k - end] == after[k]);
            assert(before.subrange(end as int, CAPACITY as int)[k - end] == before[k]);
        }
        assert(after.subrange(0, end as int) =~= prefix + t);
    }
    end
}

/// One byte of a chunk name, as `png_format_buffer` shows it.
fn append_name_byte(msg: &mut Message, pos: usize, c: u8, Ghost(prefix): Ghost<Seq<u8>>) -> (end:
    usize)
    requires
        pos + 4 <= CAPACITY - 1,
        prefix.len() == pos,
        spec_holds(*old(msg), prefix),
    ensures
        end as int == pos + spec_name_byte(c).len(),
        spec_holds(*final(msg), prefix + spec_name_byte(c)),
{
    if non_alpha(c) {
        assert(c >> 4 == c / 16 && c & 15 == c % 16 && c >> 4 < 16 && c & 15 < 16) by (bit_vector);
        let shown = [91u8, hex_digit(c >> 4), hex_digit(c & 15), 93u8];
        let end = append(msg, pos, &shown, 4, Ghost(prefix));
        assert(spec_take(spec_take(shown@, 4), CAPACITY - 1 - pos) =~= spec_name_byte(c));
        end
    } else {
        let shown = [c];
        let end = append(msg, pos, &shown, 1, Ghost(prefix));
        assert(spec_take(spec_take(shown@, 1), CAPACITY - 1 - pos) =~= spec_name_byte(c));
        end
    }
}

/// `png_format_buffer`: the chunk name, then `: ` and the message. Bytes of
/// the name that are not letters show as `[hh]`.
#[allow(clippy::cast_possible_truncation)]  // each cast takes one byte of the name
pub fn chunk_text(chunk_name: u32, text: &[u8]) -> (msg: Message)
    ensures
        spec_holds(msg, spec_chunk_text(chunk_name, text@)),
{
    let (mut msg, pos) = Message::new();
    let ghost s0 = Seq::<u8>::empty();
    assert(msg.buf@.subrange(0, 0) =~= s0);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 24) as u8, Ghost(s0));
    let ghost s1 = s0 + spec_name_byte((chunk_name >> 24u32) as u8);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 16) as u8, Ghost(s1));
    let ghost s2 = s1 + spec_name_byte((chunk_name >> 16u32) as u8);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 8) as u8, Ghost(s2));
    let ghost s3 = s2 + spec_name_byte((chunk_name >> 8u32) as u8);
    let pos = append_name_byte(&mut msg, pos, chunk_name as u8, Ghost(s3));
    let ghost s4 = s3 + spec_name_byte(chunk_name as u8);
    assert(s4 =~= spec_name(chunk_name));
    let sep = [58u8, 32u8];
    let pos = append(&mut msg, pos, &sep, 2, Ghost(s4));
    let ghost s5 = s4 + spec_take(spec_take(sep@, 2), CAPACITY - 1 - s4.len());
    assert(spec_take(spec_take(sep@, 2), CAPACITY - 1 - s4.len()) =~= seq![58u8, 32u8]);
    append(&mut msg, pos, text, MAX_ERROR_TEXT - 1, Ghost(s5));
    proof {
        let t = spec_take(text@, MAX_ERROR_TEXT - 1);
        assert(spec_take(t, CAPACITY - 1 - pos) =~= t);
        assert(s5 + t =~= spec_chunk_text(chunk_name, text@));
    }
    msg
}

/// `png_format_buffer` for a NULL message: the chunk name alone, with no `: `. Bytes of the name that are not letters show as `[hh]`.
#[allow(clippy::cast_possible_truncation)]  // each cast takes one byte of the name
pub fn chunk_name_text(chunk_name: u32) -> (msg: Message)
    ensures
        spec_holds(msg, spec_name(chunk_name)),
{
    let (mut msg, pos) = Message::new();
    let ghost s0 = Seq::<u8>::empty();
    assert(msg.buf@.subrange(0, 0) =~= s0);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 24) as u8, Ghost(s0));
    let ghost s1 = s0 + spec_name_byte((chunk_name >> 24u32) as u8);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 16) as u8, Ghost(s1));
    let ghost s2 = s1 + spec_name_byte((chunk_name >> 16u32) as u8);
    let pos = append_name_byte(&mut msg, pos, (chunk_name >> 8) as u8, Ghost(s2));
    let ghost s3 = s2 + spec_name_byte((chunk_name >> 8u32) as u8);
    append_name_byte(&mut msg, pos, chunk_name as u8, Ghost(s3));
    let ghost s4 = s3 + spec_name_byte(chunk_name as u8);
    assert(s4 =~= spec_name(chunk_name));
    msg
}

/// `png_fixed_error`'s message: `fixed point overflow in <name>`.
pub fn fixed_text(name: &[u8]) -> (msg: Message)
    ensures
        spec_holds(msg, spec_fixed_text(name@)),
{
    let (mut msg, pos) = Message::new();
    let ghost s0 = Seq::<u8>::empty();
    assert(msg.buf@.subrange(0, 0) =~= s0);
    let prefix: [u8; 24] = [
        102, 105, 120, 101, 100, 32, 112, 111, 105, 110, 116, 32, 111, 118, 101, 114, 102, 108,
        111, 119, 32, 105, 110, 32,
    ];
    let pos = append(&mut msg, pos, &prefix, 24, Ghost(s0));
    let ghost s1 = s0 + spec_take(spec_take(prefix@, 24), CAPACITY - 1);
    assert(spec_take(spec_take(prefix@, 24), CAPACITY - 1) =~= spec_fixed_prefix());
    append(&mut msg, pos, name, MAX_ERROR_TEXT - 1, Ghost(s1));
    proof {
        let t = spec_take(name@, MAX_ERROR_TEXT - 1);
        assert(spec_take(t, CAPACITY - 1 - pos) =~= t);
        assert(s1 + t =~= spec_fixed_text(name@));
    }
    msg
}

/// The bytes of one word of the block `png_set_longjmp_fn` allocates for
/// a `jmp_buf` larger than the struct's own (a `u128`, for its alignment).
pub const JMP_BUF_WORD: usize = 16;

/// What `png_set_longjmp_fn` does with the size the application states
/// (pngerror.c).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JmpPlan {
    /// The buffer `png_jmpbuf` returns serves: mark it set and record
    /// `record` as its size (0 for the struct's own).
    Ready { record: usize },
    /// The size does not fit the struct's own buffer: allocate `words`
    /// words, then record the size.
    NeedsBlock { words: usize },
    /// The size differs from the one recorded: "Application jmp_buf size
    /// changed", and NULL.
    SizeChanged,
}

/// The words of a block for a `jmp_buf` of `size` bytes.
pub open spec fn spec_jmp_words(size: int) -> int {
    (size + 15) / 16
}

/// The size a later call must state: the struct's own buffer's when the
/// recorded size is 0, as upstream's `png_ptr->jmp_buf_size`.
pub open spec fn spec_jmp_known(recorded: usize, local: usize) -> int {
    if recorded == 0 {
        local as int
    } else {
        recorded as int
    }
}

/// The bytes of the buffer `png_jmpbuf` returns once set: the struct's own
/// (`local` bytes) when the recorded size is 0, else the block of
/// `spec_jmp_words(recorded)` words allocated for it.
pub open spec fn spec_jmp_bytes(recorded: usize, local: usize) -> int {
    if recorded == 0 {
        local as int
    } else {
        spec_jmp_words(recorded as int) * 16
    }
}

/// The fields' invariant from a fresh struct (unset, 0) on: a recorded
/// size other than 0 is a set block's, larger than the struct's own.
pub open spec fn spec_jmp_state(set: bool, recorded: usize, local: usize) -> bool {
    recorded == 0 || (set && recorded > local)
}

/// `png_set_longjmp_fn`'s decision, from whether a buffer is set, the
/// size recorded, the size stated and the struct's own buffer's size.
pub fn jmp_plan(set: bool, recorded: usize, size: usize, local: usize) -> (r: JmpPlan)
    ensures
        match r {
            JmpPlan::Ready { record } => {
                &&& size <= spec_jmp_bytes(record, local)
                &&& if set {
                    record == recorded && size == spec_jmp_known(recorded, local)
                } else {
                    record == 0 && size <= local
                }
                &&& spec_jmp_state(set, recorded, local) ==> spec_jmp_state(true, record, local)
            },
            JmpPlan::NeedsBlock { words } => {
                &&& !set && size > local
                &&& words == spec_jmp_words(size as int)
                &&& size <= words * 16 < size + 16
                &&& spec_jmp_state(true, size, local)
                &&& spec_jmp_bytes(size, local) == words * 16
            },
            JmpPlan::SizeChanged => set && size != spec_jmp_known(recorded, local),
        },
{
    if !set {
        if size <= local {
            JmpPlan::Ready { record: 0 }
        } else {
            let words = size / JMP_BUF_WORD + if size.is_multiple_of(JMP_BUF_WORD) {
                0
            } else {
                1
            };
            JmpPlan::NeedsBlock { words }
        }
    } else {
        let known = if recorded == 0 {
            local
        } else {
            recorded
        };
        if known == size {
            JmpPlan::Ready { record: recorded }
        } else {
            JmpPlan::SizeChanged
        }
    }
}

} // verus!

impl Message {
    /// The message as a C string.
    pub fn as_c_str(&self) -> &CStr {
        CStr::from_bytes_until_nul(&self.buf).unwrap_or(c"")
    }
}

/// `png_format_buffer` for a C message (`chunk_text`).
pub fn chunk_message(chunk_name: u32, text: &CStr) -> Message {
    chunk_text(chunk_name, text.to_bytes())
}

/// `png_format_buffer`'s message for a NULL message: the chunk name alone (`chunk_name_text`).
pub fn chunk_name_message(chunk_name: u32) -> Message {
    chunk_name_text(chunk_name)
}

/// `png_fixed_error`'s message: `fixed point overflow in <name>`
/// (`fixed_text`).
pub fn fixed_overflow_message(name: &CStr) -> Message {
    fixed_text(name.to_bytes())
}

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    fn text(m: &Message) -> String {
        m.as_c_str().to_string_lossy().into_owned()
    }

    #[test]
    fn a_null_message_gives_the_chunk_name_alone() {
        assert_eq!(
            text(&chunk_name_message(u32::from_be_bytes(*b"IDAT"))),
            "IDAT"
        );
        assert_eq!(
            text(&chunk_name_message(u32::from_be_bytes([
                b'a', 0, 0xff, b'Z'
            ]))),
            "a[00][FF]Z"
        );
    }

    #[test]
    fn a_chunk_name_of_letters_is_shown_as_is() {
        let m = chunk_message(u32::from_be_bytes(*b"IHDR"), c"bad thing");
        assert_eq!(text(&m), "IHDR: bad thing");
    }

    #[test]
    fn bytes_that_are_not_letters_show_in_hex() {
        assert_eq!(text(&chunk_message(0, c"x")), "[00][00][00][00]: x");
        // '[' (91) and '`' (96) sit between the upper and lower case runs.
        let m = chunk_message(u32::from_be_bytes(*b"a[`z"), c"x");
        assert_eq!(text(&m), "a[5B][60]z: x");
        let m = chunk_message(u32::from_be_bytes([0xff, b'A', 64, 123]), c"x");
        assert_eq!(text(&m), "[FF]A[40][7B]: x");
    }

    #[test]
    fn the_message_is_cut_at_the_error_text_limit() {
        let long = std::ffi::CString::new("m".repeat(500)).unwrap();
        let m = chunk_message(u32::from_be_bytes(*b"IDAT"), &long);
        assert_eq!(text(&m).len(), 4 + 2 + (MAX_ERROR_TEXT - 1));
        let f = fixed_overflow_message(&long);
        assert_eq!(text(&f).len(), 24 + (MAX_ERROR_TEXT - 1));
    }

    #[test]
    fn the_fixed_point_message() {
        assert_eq!(
            text(&fixed_overflow_message(c"png_set_gAMA")),
            "fixed point overflow in png_set_gAMA"
        );
    }

    /// The struct's own buffer on x86-64 glibc.
    const LOCAL: usize = 200;

    #[test]
    fn a_first_size_that_fits_uses_the_structs_own_buffer() {
        for size in [0, 1, LOCAL - 1, LOCAL] {
            assert_eq!(
                jmp_plan(false, 0, size, LOCAL),
                JmpPlan::Ready { record: 0 },
                "{size}"
            );
        }
    }

    #[test]
    fn a_first_size_beyond_the_structs_own_needs_a_block_of_whole_words() {
        for (size, words) in [
            (LOCAL + 1, 13),
            (LOCAL + 8, 13),
            (LOCAL + 9, 14),
            (LOCAL * 2, 25),
            (usize::MAX - 15, usize::MAX / 16),
            (usize::MAX, usize::MAX / 16 + 1),
        ] {
            assert_eq!(
                jmp_plan(false, 0, size, LOCAL),
                JmpPlan::NeedsBlock { words },
                "{size}"
            );
        }
    }

    #[test]
    fn a_later_size_must_be_the_recorded_one() {
        // The struct's own buffer: its size, not the first call's.
        assert_eq!(
            jmp_plan(true, 0, LOCAL, LOCAL),
            JmpPlan::Ready { record: 0 }
        );
        for size in [0, 1, LOCAL - 1, LOCAL + 1, usize::MAX] {
            assert_eq!(jmp_plan(true, 0, size, LOCAL), JmpPlan::SizeChanged);
        }
        // A block: the size it was made for.
        let big = LOCAL + 1;
        assert_eq!(
            jmp_plan(true, big, big, LOCAL),
            JmpPlan::Ready { record: big }
        );
        for size in [0, LOCAL, big - 1, big + 1, usize::MAX] {
            assert_eq!(jmp_plan(true, big, size, LOCAL), JmpPlan::SizeChanged);
        }
    }

    /// Every pair of calls from a fresh struct, applied as the fence does:
    /// each `Ready` names a buffer of at least the size stated.
    #[test]
    fn every_buffer_given_holds_the_size_stated() {
        let sizes = [0, 1, LOCAL - 1, LOCAL, LOCAL + 1, LOCAL + 16, usize::MAX];
        for first in sizes {
            for second in sizes {
                let (mut set, mut recorded, mut bytes) = (false, 0usize, 0u128);
                for size in [first, second] {
                    match jmp_plan(set, recorded, size, LOCAL) {
                        JmpPlan::Ready { record } => {
                            if !set {
                                bytes = LOCAL as u128;
                            }
                            (set, recorded) = (true, record);
                            assert!(size as u128 <= bytes, "{first} {second}");
                        }
                        JmpPlan::NeedsBlock { words } => {
                            bytes = words as u128 * 16;
                            assert!(size as u128 <= bytes && bytes < size as u128 + 16);
                            (set, recorded) = (true, size);
                        }
                        JmpPlan::SizeChanged => assert!(set),
                    }
                }
            }
        }
    }
}
