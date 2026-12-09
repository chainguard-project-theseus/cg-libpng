//! PNG chunk framing: the signature, then chunks of a length, a type, data
//! and a CRC. This is the first thing every reader does with untrusted
//! bytes; it checks the framing and the chunk type, and nothing else.
//!
//! The chunk-type check and the CRC table are verified
//! (verus/theorems/CF1.md), and so are the signature check, the framing
//! of each chunk and the CRC over its bytes (verus/theorems/CF2.md).

use vstd::prelude::*;

verus! {

/// The eight bytes every PNG file starts with.
pub const SIGNATURE: [u8; 8] = [0x89, b'P', b'N', b'G', 0x0d, 0x0a, 0x1a, 0x0a];

/// The largest chunk length the PNG specification allows (2^31 - 1).
pub const MAX_CHUNK_LEN: u32 = 0x7fff_ffff;

/// The bytes a chunk adds around its data: length, type and CRC.
pub const CHUNK_OVERHEAD: usize = 12;

/// Why the framing is wrong.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FrameError {
    /// The input does not start with [`SIGNATURE`].
    BadSignature,
    /// The input ends inside a chunk.
    Truncated,
    /// A chunk's length is above [`MAX_CHUNK_LEN`].
    LengthTooLarge,
    /// A chunk's type is not four ASCII letters with an uppercase third letter, the form libpng's `check_chunk_name` accepts.
    BadType,
}

/// One chunk, borrowed from the input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Chunk<'a> {
    /// The four type bytes.
    pub kind: [u8; 4],
    /// The chunk data.
    pub data: &'a [u8],
    /// Whether the stored CRC matches the type and data.
    pub crc_ok: bool,
}

/// The chunks of a PNG file, in order. After the first error the iterator ends. It does not stop at IEND: the bytes after it are read as chunks, so a reader of a PNG file stops there itself.
// Verus gives a derived `Clone` that is not `Copy` no specification;
// nothing verified clones a `Chunks`.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Debug, Clone)]
pub struct Chunks<'a> {
    rest: &'a [u8],
}

impl<'a> View for Chunks<'a> {
    type V = Seq<u8>;

    /// The input not yet read.
    closed spec fn view(&self) -> Seq<u8> {
        self.rest@
    }
}

/// The big-endian `u32` in the four bytes of `s` from `i`, as
/// `u32::from_be_bytes` reads them (the PNG specification's byte order).
pub open spec fn spec_be32(s: Seq<u8>, i: int) -> u32 {
    ((s[i] as u32) << 24u32) | ((s[i + 1] as u32) << 16u32) | ((s[i + 2] as u32) << 8u32) | (
    s[i + 3] as u32)
}

/// Whether `input` starts with [`SIGNATURE`].
pub open spec fn spec_has_signature(input: Seq<u8>) -> bool {
    input.len() >= 8 && input.subrange(0, 8) == SIGNATURE@
}

/// The length field of the chunk that starts `s`.
pub open spec fn spec_frame_len(s: Seq<u8>) -> int {
    spec_be32(s, 0) as int
}

/// The error the framing of the chunk that starts `s` has, in libpng's
/// order: a short header, then the length limit, then the type, then data
/// or a CRC that runs past the input. `None` when the chunk is well formed.
pub open spec fn spec_frame_error(s: Seq<u8>) -> Option<FrameError> {
    if s.len() < 8 {
        Some(FrameError::Truncated)
    } else if spec_be32(s, 0) > MAX_CHUNK_LEN {
        Some(FrameError::LengthTooLarge)
    } else if !(spec_is_letter(s[4]) && spec_is_letter(s[5]) && spec_is_upper(s[6])
        && spec_is_letter(s[7])) {
        Some(FrameError::BadType)
    } else if s.len() < CHUNK_OVERHEAD as int + spec_frame_len(s) {
        Some(FrameError::Truncated)
    } else {
        None
    }
}

/// The big-endian `u32` in the four bytes of `s` from `i`.
pub(crate) fn be32(s: &[u8], i: usize) -> (r: u32)
    requires
        i + 4 <= s@.len(),
    ensures
        r == spec_be32(s@, i as int),
{
    ((s[i] as u32) << 24) | ((s[i + 1] as u32) << 16) | ((s[i + 2] as u32) << 8) | (s[i + 3] as u32)
}

/// `png_get_uint_31`'s value: the big-endian `u32` in the first four bytes
/// of `s`, or `None` (the error "PNG unsigned integer out of range") when
/// it is above `PNG_UINT_31_MAX`.
///
/// Verified (verus/theorems/TM1.md): exactly that.
#[inline]
pub fn uint_31(s: &[u8; 4]) -> (r: Option<u32>)
    ensures
        spec_be32(s@, 0) <= crate::ihdr::UINT_31_MAX ==> r == Some(spec_be32(s@, 0)),
        spec_be32(s@, 0) > crate::ihdr::UINT_31_MAX ==> r is None,
{
    let v = be32(s.as_slice(), 0);
    if v > crate::ihdr::UINT_31_MAX {
        None
    } else {
        Some(v)
    }
}

/// Checks the signature and returns the chunks that follow it.
pub fn chunks(input: &[u8]) -> (r: Result<Chunks<'_>, FrameError>)
    ensures
        match r {
            Ok(c) => spec_has_signature(input@) && c@ == input@.subrange(8, input@.len() as int),
            Err(e) => !spec_has_signature(input@) && e == FrameError::BadSignature,
        },
{
    if input.len() >= 8 && input[0] == SIGNATURE[0] && input[1] == SIGNATURE[1] && input[2]
        == SIGNATURE[2] && input[3] == SIGNATURE[3] && input[4] == SIGNATURE[4] && input[5]
        == SIGNATURE[5] && input[6] == SIGNATURE[6] && input[7] == SIGNATURE[7] {
        assert(input@.subrange(0, 8) =~= SIGNATURE@);
        Ok(Chunks { rest: &input[8..] })
    } else {
        proof {
            if input@.len() >= 8 && input@.subrange(0, 8) == SIGNATURE@ {
                assert(input@[0] == input@.subrange(0, 8)[0]);
                assert(input@[1] == input@.subrange(0, 8)[1]);
                assert(input@[2] == input@.subrange(0, 8)[2]);
                assert(input@[3] == input@.subrange(0, 8)[3]);
                assert(input@[4] == input@.subrange(0, 8)[4]);
                assert(input@[5] == input@.subrange(0, 8)[5]);
                assert(input@[6] == input@.subrange(0, 8)[6]);
                assert(input@[7] == input@.subrange(0, 8)[7]);
            }
        }
        Err(FrameError::BadSignature)
    }
}

/// The chunk that starts `rest`, and the input after it.
fn parse<'a>(rest: &'a [u8]) -> (r: Result<(Chunk<'a>, &'a [u8]), FrameError>)
    ensures
        match r {
            Ok((c, after)) => {
                let n = spec_frame_len(rest@);
                &&& spec_frame_error(rest@) == None::<FrameError>
                &&& c.kind@ == rest@.subrange(4, 8)
                &&& c.data@ == rest@.subrange(8, 8 + n)
                &&& after@ == rest@.subrange(12 + n, rest@.len() as int)
                &&& c.crc_ok == (spec_crc32(0, rest@.subrange(4, 8 + n)) == spec_be32(rest@, 8 + n))
            },
            Err(e) => spec_frame_error(rest@) == Some(e),
        },
{
    if rest.len() < 8 {
        return Err(FrameError::Truncated);
    }
    let len = be32(rest, 0);
    if len > MAX_CHUNK_LEN {
        return Err(FrameError::LengthTooLarge);
    }
    let kind = [rest[4], rest[5], rest[6], rest[7]];
    if !is_valid_type(kind) {
        return Err(FrameError::BadType);
    }
    if ((rest.len() - 8) as u64) < (len as u64) + 4 {
        return Err(FrameError::Truncated);
    }
    let n = len as usize;
    let data = &rest[8..8 + n];
    let stored = be32(rest, 8 + n);
    let crc = crc32_update(crc32_update(0, kind.as_slice()), data);
    proof {
        let s = rest@;
        assert(kind@ =~= s.subrange(4, 8));
        assert(s.subrange(4, 8) + s.subrange(8, 8 + n) =~= s.subrange(4, 8 + n));
        lemma_crc32_append(0, s.subrange(4, 8), s.subrange(8, 8 + n));
    }
    Ok((Chunk { kind, data, crc_ok: crc == stored }, &rest[12 + n..]))
}

/// One step of the iterator over `rest`: the next item, and the input
/// left after it. An error ends the input.
fn step<'a>(rest: &'a [u8]) -> (r: (Option<Result<Chunk<'a>, FrameError>>, &'a [u8]))
    ensures
        match r.0 {
            None => rest@.len() == 0 && r.1@.len() == 0,
            Some(Ok(c)) => {
                let n = spec_frame_len(rest@);
                &&& spec_frame_error(rest@) == None::<FrameError>
                &&& c.kind@ == rest@.subrange(4, 8)
                &&& c.data@ == rest@.subrange(8, 8 + n)
                &&& r.1@ == rest@.subrange(12 + n, rest@.len() as int)
            },
            Some(Err(e)) => rest@.len() > 0 && spec_frame_error(rest@) == Some(e) && r.1@.len()
                == 0,
        },
{
    if rest.is_empty() {
        return (None, rest);
    }
    match parse(rest) {
        Ok((chunk, after)) => (Some(Ok(chunk)), after),
        Err(e) => (Some(Err(e)), &rest[rest.len()..]),
    }
}

} // verus!

verus! {

/// `png_chunk_ancillary`: bit 5 of the first byte of the name (a
/// lowercase first letter).
///
/// Verified (verus/theorems/FV1.md): true exactly when bit 5 of the
/// name's first (most significant) byte is set.
pub fn is_ancillary(chunk_name: u32) -> (r: bool)
    ensures
        r == ((chunk_name >> 24u32) & 0x20u32 != 0),
{
    assert((chunk_name & 0x2000_0000u32 != 0) == ((chunk_name >> 24u32) & 0x20u32 != 0))
        by (bit_vector);
    chunk_name & 0x2000_0000 != 0
}

} // verus!

impl<'a> Iterator for Chunks<'a> {
    type Item = Result<Chunk<'a>, FrameError>;

    fn next(&mut self) -> Option<Self::Item> {
        let (item, rest) = step(self.rest);
        self.rest = rest;
        item
    }
}

verus! {

/// An ASCII letter, `A`-`Z` or `a`-`z`: what `u8::is_ascii_alphabetic`
/// accepts.
pub open spec fn spec_is_letter(b: u8) -> bool {
    (0x41 <= b && b <= 0x5a) || (0x61 <= b && b <= 0x7a)
}

/// An ASCII uppercase letter, `A`-`Z`: what `u8::is_ascii_uppercase`
/// accepts.
pub open spec fn spec_is_upper(b: u8) -> bool {
    0x41 <= b && b <= 0x5a
}

/// A chunk type libpng's `check_chunk_name` accepts: four letters, the
/// third uppercase.
pub open spec fn spec_is_valid_type(kind: [u8; 4]) -> bool {
    spec_is_letter(kind@[0]) && spec_is_letter(kind@[1]) && spec_is_upper(kind@[2])
        && spec_is_letter(kind@[3])
}

/// One step of building the CRC table: shift right, and fold in the
/// reflected ISO 3309 polynomial when the bit shifted out is set.
pub open spec fn spec_crc_step(c: u32) -> u32 {
    if c & 1 == 1 {
        0xedb8_8320u32 ^ (c >> 1)
    } else {
        c >> 1
    }
}

/// `spec_crc_step` applied `k` times to `c`.
pub open spec fn spec_crc_steps(c: u32, k: nat) -> u32
    decreases k,
{
    if k == 0 {
        c
    } else {
        spec_crc_step(spec_crc_steps(c, (k - 1) as nat))
    }
}

/// Entry `n` of the CRC table: eight steps from `n`, as the PNG
/// specification's sample CRC code (Annex D) builds it.
pub open spec fn spec_crc_entry(n: u32) -> u32 {
    spec_crc_steps(n, 8)
}

// `u8::is_ascii_alphabetic`'s and `is_ascii_uppercase`'s ranges written
// out, so that Verus reads the comparisons themselves rather than a
// trusted contract for the methods.
const fn is_letter(b: u8) -> (r: bool)
    ensures
        r == spec_is_letter(b),
{
    (b >= b'A' && b <= b'Z') || (b >= b'a' && b <= b'z')
}

const fn is_upper(b: u8) -> (r: bool)
    ensures
        r == spec_is_upper(b),
{
    b >= b'A' && b <= b'Z'
}

/// Four ASCII letters, the third uppercase: libpng's `check_chunk_name` accepts exactly these.
pub const fn is_valid_type(kind: [u8; 4]) -> (r: bool)
    ensures
        r == spec_is_valid_type(kind),
{
    is_letter(kind[0]) && is_letter(kind[1]) && is_upper(kind[2]) && is_letter(kind[3])
}

/// The CRC table: entry `n` is `spec_crc_entry(n)`.
const fn crc_table() -> (table: [u32; 256])
    ensures
        forall|i: int| 0 <= i < 256 ==> table@[i] == spec_crc_entry(i as u32),
{
    let mut table = [0u32; 256];
    let mut n: u32 = 0;
    while n < 256
        invariant
            n <= 256,
            forall|i: int| 0 <= i < n ==> table@[i] == spec_crc_entry(i as u32),
        decreases 256 - n,
    {
        let mut c = n;
        let mut k: u32 = 0;
        while k < 8
            invariant
                n < 256,
                k <= 8,
                c == spec_crc_steps(n, k as nat),
                forall|i: int| 0 <= i < n ==> table@[i] == spec_crc_entry(i as u32),
            decreases 8 - k,
        {
            c = if c & 1 == 1 {
                0xedb8_8320 ^ (c >> 1)
            } else {
                c >> 1
            };
            k += 1;
        }
        table[n as usize] = c;
        n += 1;
    }
    table
}

exec const CRC_TABLE: [u32; 256]
    ensures
        forall|i: int| 0 <= i < 256 ==> CRC_TABLE@[i] == spec_crc_entry(i as u32),
{
    crc_table()
}

/// The table-driven CRC register after `s`, from register `c`: each byte
/// is folded in through the table entry its low byte with the register
/// selects (`spec_crc_entry`, the PNG specification's table).
pub open spec fn spec_crc_reg(c: u32, s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 {
        c
    } else {
        let p = spec_crc_reg(c, s.drop_last());
        spec_crc_entry((p ^ (s.last() as u32)) & 0xff) ^ (p >> 8u32)
    }
}

/// The PNG CRC-32 (ISO 3309) of `s`, continuing from `crc`: the register
/// starts at `!crc` and ends complemented, as the specification's
/// `update_crc` and `crc` do.
pub open spec fn spec_crc32(crc: u32, s: Seq<u8>) -> u32 {
    !spec_crc_reg(!crc, s)
}

/// The register over `a + b` is the register over `a`, then `b`.
pub proof fn lemma_crc_reg_append(c: u32, a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_crc_reg(c, a + b) == spec_crc_reg(spec_crc_reg(c, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_crc_reg_append(c, a, b.drop_last());
    }
}

/// A CRC continued over `b` from the CRC of `a` is the CRC of `a + b`.
pub proof fn lemma_crc32_append(crc: u32, a: Seq<u8>, b: Seq<u8>)
    ensures
        spec_crc32(spec_crc32(crc, a), b) == spec_crc32(crc, a + b),
{
    let r = spec_crc_reg(!crc, a);
    assert(!(!r) == r) by (bit_vector);
    lemma_crc_reg_append(!crc, a, b);
}

/// One table step is linear over XOR (#629).
proof fn lemma_step_xor(a: u32, b: u32)
    ensures
        spec_crc_step(a ^ b) == spec_crc_step(a) ^ spec_crc_step(b),
{
    assert((if (a ^ b) & 1 == 1 {
        0xedb8_8320u32 ^ ((a ^ b) >> 1)
    } else {
        (a ^ b) >> 1
    }) == (if a & 1 == 1 {
        0xedb8_8320u32 ^ (a >> 1)
    } else {
        a >> 1
    }) ^ (if b & 1 == 1 {
        0xedb8_8320u32 ^ (b >> 1)
    } else {
        b >> 1
    })) by (bit_vector);
}

/// So are `k` steps.
proof fn lemma_steps_xor(a: u32, b: u32, k: nat)
    ensures
        spec_crc_steps(a ^ b, k) == spec_crc_steps(a, k) ^ spec_crc_steps(b, k),
    decreases k,
{
    if k > 0 {
        lemma_steps_xor(a, b, (k - 1) as nat);
        lemma_step_xor(spec_crc_steps(a, (k - 1) as nat), spec_crc_steps(b, (k - 1) as nat));
    }
}

/// `i` steps, then `j`, are `i + j` steps.
proof fn lemma_steps_add(a: u32, i: nat, j: nat)
    ensures
        spec_crc_steps(spec_crc_steps(a, i), j) == spec_crc_steps(a, i + j),
    decreases j,
{
    if j > 0 {
        lemma_steps_add(a, i, (j - 1) as nat);
    }
}

/// Steps over low bits that are all zero only shift.
proof fn lemma_steps_shr(a: u32, k: u32)
    requires
        k <= 24,
        (a >> k) << k == a,
    ensures
        spec_crc_steps(a, k as nat) == a >> k,
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as u32;
        assert((a >> k1) << k1 == a && (a >> k1) & 1 == 0 && (a >> k1) >> 1 == a >> k) by (bit_vector)
            requires
                1 <= k <= 24,
                k1 == k - 1,
                (a >> k) << k == a,
        ;
        lemma_steps_shr(a, k1);
        assert((k - 1) as nat == k1 as nat);
    } else {
        assert(a >> 0u32 == a) by (bit_vector);
    }
}

/// A byte `b` moved up `t` bits comes back after `t` steps.
proof fn lemma_steps_lane(b: u32, t: u32)
    requires
        b < 256,
        t <= 24,
    ensures
        spec_crc_steps(b << t, t as nat) == b,
{
    assert(((b << t) >> t) << t == b << t && (b << t) >> t == b) by (bit_vector)
        requires
            b < 256,
            t <= 24,
    ;
    lemma_steps_shr(b << t, t);
}

/// The table step of one byte is eight steps of the register with the byte folded in.
proof fn lemma_byte_step(p: u32, b: u8)
    ensures
        spec_crc_entry((p ^ (b as u32)) & 0xff) ^ (p >> 8u32) == spec_crc_steps(p ^ (b as u32), 8),
{
    let x = p ^ (b as u32);
    let lo = x & 0xff;
    let hi = x & 0xffff_ff00;
    assert(x == lo ^ hi && (hi >> 8u32) << 8u32 == hi && hi >> 8u32 == p >> 8u32) by (bit_vector)
        requires
            x == p ^ (b as u32),
            lo == x & 0xff,
            hi == x & 0xffff_ff00,
    ;
    lemma_steps_xor(lo, hi, 8);
    lemma_steps_shr(hi, 8);
}

/// The little-endian word of up to four bytes, built with XOR.
pub open spec fn spec_le_word(s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 || s.len() > 4 {
        0
    } else {
        spec_le_word(s.drop_last()) ^ ((s.last() as u32) << ((8 * (s.len() - 1)) as u32))
    }
}

/// The register over up to four bytes is `8 * len` steps with their word folded in.
proof fn lemma_word_steps(r: u32, s: Seq<u8>)
    requires
        s.len() <= 4,
    ensures
        spec_crc_reg(r, s) == spec_crc_steps(r ^ spec_le_word(s), 8 * s.len()),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(r ^ 0u32 == r) by (bit_vector);
    } else {
        let s1 = s.drop_last();
        let b = s.last();
        let q = s1.len();
        let t = (8 * q) as u32;
        lemma_word_steps(r, s1);
        let w1 = spec_le_word(s1);
        let p = spec_crc_reg(r, s1);
        // p == steps(r ^ w1, t)
        lemma_byte_step(p, b);
        // reg(r, s) == steps(p ^ b, 8)
        let lane = (b as u32) << t;
        assert(r ^ (w1 ^ lane) == (r ^ w1) ^ lane) by (bit_vector);
        lemma_steps_add(r ^ w1 ^ lane, t as nat, 8);
        lemma_steps_xor(r ^ w1, lane, t as nat);
        lemma_steps_lane(b as u32, t);
        assert(t as nat == 8 * q);
        assert(8 * q + 8 == 8 * s.len());
    }
}

/// A register's bytes, each moved down to the low byte.
pub open spec fn spec_lane(x: u32, k: int) -> u32 {
    if k == 0 {
        x & 0xff
    } else if k == 1 {
        (x >> 8u32) & 0xff
    } else if k == 2 {
        (x >> 16u32) & 0xff
    } else {
        (x >> 24u32) & 0xff
    }
}

/// `K` steps of `x` are the XOR of `K - 8 * k` steps of each of its bytes `k`.
proof fn lemma_steps_lanes(x: u32, big: nat)
    requires
        big >= 24,
    ensures
        spec_crc_steps(x, big) == spec_crc_steps(spec_lane(x, 0), big) ^ spec_crc_steps(
            spec_lane(x, 1),
            (big - 8) as nat,
        ) ^ spec_crc_steps(spec_lane(x, 2), (big - 16) as nat) ^ spec_crc_steps(
            spec_lane(x, 3),
            (big - 24) as nat,
        ),
{
    let l0 = spec_lane(x, 0);
    let l1 = spec_lane(x, 1);
    let l2 = spec_lane(x, 2);
    let l3 = spec_lane(x, 3);
    assert(l0 == x & 0xff && l1 == (x >> 8u32) & 0xff && l2 == (x >> 16u32) & 0xff && l3 == (x
        >> 24u32) & 0xff);
    let a1 = l1 << 8u32;
    let a2 = l2 << 16u32;
    let a3 = l3 << 24u32;
    assert(x == l0 ^ a1 ^ a2 ^ a3 && l0 < 256 && l1 < 256 && l2 < 256 && l3 < 256) by (bit_vector)
        requires
            l0 == x & 0xff,
            l1 == (x >> 8u32) & 0xff,
            l2 == (x >> 16u32) & 0xff,
            l3 == (x >> 24u32) & 0xff,
            a1 == l1 << 8u32,
            a2 == l2 << 16u32,
            a3 == l3 << 24u32,
    ;
    lemma_steps_xor(l0 ^ a1 ^ a2, a3, big);
    lemma_steps_xor(l0 ^ a1, a2, big);
    lemma_steps_xor(l0, a1, big);
    lemma_steps_lane(l1, 8);
    lemma_steps_lane(l2, 16);
    lemma_steps_lane(l3, 24);
    lemma_steps_add(a1, 8, (big - 8) as nat);
    lemma_steps_add(a2, 16, (big - 16) as nat);
    lemma_steps_add(a3, 24, (big - 24) as nat);
}

/// Table `j` of the slicing CRC: entry `n` is `8 * (j + 1)` steps from `n`.
pub open spec fn spec_slice_entry(j: int, n: u32) -> u32 {
    spec_crc_steps(n, (8 * (j + 1)) as nat)
}

/// The slicing tables, table `j` at `256 * j` (#629, #649).
const fn crc_slices() -> (table: [u32; 4096])
    ensures
        forall|j: int, i: int|
            0 <= j < 16 && 0 <= i < 256 ==> #[trigger] table@[256 * j + i] == spec_slice_entry(
                j,
                i as u32,
            ),
{
    let mut table = [0u32; 4096];
    let mut j: u32 = 0;
    while j < 16
        invariant
            j <= 16,
            forall|jj: int, i: int|
                0 <= jj < j && 0 <= i < 256 ==> #[trigger] table@[256 * jj + i]
                    == spec_slice_entry(jj, i as u32),
        decreases 16 - j,
    {
        let mut n: u32 = 0;
        while n < 256
            invariant
                j < 16,
                n <= 256,
                forall|jj: int, i: int|
                    0 <= jj < j && 0 <= i < 256 ==> #[trigger] table@[256 * jj + i]
                        == spec_slice_entry(jj, i as u32),
                forall|i: int|
                    0 <= i < n ==> #[trigger] table@[256 * j + i] == spec_slice_entry(
                        j as int,
                        i as u32,
                    ),
            decreases 256 - n,
        {
            let mut c = n;
            let mut k: u32 = 0;
            let steps = 8 * (j + 1);
            while k < steps
                invariant
                    j < 16,
                    n < 256,
                    steps == 8 * (j + 1),
                    k <= steps,
                    c == spec_crc_steps(n, k as nat),
                    forall|jj: int, i: int|
                        0 <= jj < j && 0 <= i < 256 ==> #[trigger] table@[256 * jj + i]
                            == spec_slice_entry(jj, i as u32),
                    forall|i: int|
                        0 <= i < n ==> #[trigger] table@[256 * j + i] == spec_slice_entry(
                            j as int,
                            i as u32,
                        ),
                decreases steps - k,
            {
                c = if c & 1 == 1 {
                    0xedb8_8320 ^ (c >> 1)
                } else {
                    c >> 1
                };
                k += 1;
            }
            table[(256 * j + n) as usize] = c;
            n += 1;
        }
        j += 1;
    }
    table
}

exec const CRC_SLICES: [u32; 4096]
    ensures
        forall|j: int, i: int|
            0 <= j < 16 && 0 <= i < 256 ==> #[trigger] CRC_SLICES@[256 * j + i] == spec_slice_entry(
                j,
                i as u32,
            ),
{
    crc_slices()
}

/// Entry `n` of slicing table `j`.
#[inline(always)]
fn slice_entry(j: usize, n: u32) -> (r: u32)
    requires
        j < 16,
        n < 256,
    ensures
        r == spec_slice_entry(j as int, n),
{
    let r = CRC_SLICES[256 * j + n as usize];
    assert(r == spec_slice_entry(j as int, (n as int) as u32));
    r
}

/// `K` steps of word `y` as four slicing table entries, table `j` for
/// byte `j0 - k` (`K == 8 * (j0 + 1)`).
proof fn lemma_word_entries(y: u32, j0: int)
    requires
        3 <= j0 < 16,
    ensures
        spec_crc_steps(y, (8 * (j0 + 1)) as nat) == spec_slice_entry(j0, spec_lane(y, 0))
            ^ spec_slice_entry(j0 - 1, spec_lane(y, 1)) ^ spec_slice_entry(j0 - 2, spec_lane(y, 2))
            ^ spec_slice_entry(j0 - 3, spec_lane(y, 3)),
{
    let big = (8 * (j0 + 1)) as nat;
    lemma_steps_lanes(y, big);
    assert((big - 8) as nat == (8 * (j0 - 1 + 1)) as nat);
    assert((big - 16) as nat == (8 * (j0 - 2 + 1)) as nat);
    assert((big - 24) as nat == (8 * (j0 - 3 + 1)) as nat);
}

/// The register over 16 bytes: the XOR of the slicing tables' entries for
/// the bytes of the register with the first four folded in, and for the
/// other twelve (#649).
proof fn lemma_slice16(r: u32, s: Seq<u8>)
    requires
        s.len() == 16,
    ensures
        ({
            let x = r ^ spec_le_word(s.subrange(0, 4));
            let yb = spec_le_word(s.subrange(4, 8));
            let yc = spec_le_word(s.subrange(8, 12));
            let yd = spec_le_word(s.subrange(12, 16));
            spec_crc_reg(r, s) == spec_slice_entry(15, spec_lane(x, 0)) ^ spec_slice_entry(
                14,
                spec_lane(x, 1),
            ) ^ spec_slice_entry(13, spec_lane(x, 2)) ^ spec_slice_entry(12, spec_lane(x, 3))
                ^ spec_slice_entry(11, spec_lane(yb, 0)) ^ spec_slice_entry(10, spec_lane(yb, 1))
                ^ spec_slice_entry(9, spec_lane(yb, 2)) ^ spec_slice_entry(8, spec_lane(yb, 3))
                ^ spec_slice_entry(7, spec_lane(yc, 0)) ^ spec_slice_entry(6, spec_lane(yc, 1))
                ^ spec_slice_entry(5, spec_lane(yc, 2)) ^ spec_slice_entry(4, spec_lane(yc, 3))
                ^ spec_slice_entry(3, spec_lane(yd, 0)) ^ spec_slice_entry(2, spec_lane(yd, 1))
                ^ spec_slice_entry(1, spec_lane(yd, 2)) ^ spec_slice_entry(0, spec_lane(yd, 3))
        }),
{
    let a = s.subrange(0, 4);
    let b = s.subrange(4, 8);
    let c = s.subrange(8, 12);
    let d = s.subrange(12, 16);
    assert(s =~= ((a + b) + c) + d);
    lemma_crc_reg_append(r, (a + b) + c, d);
    lemma_crc_reg_append(r, a + b, c);
    lemma_crc_reg_append(r, a, b);
    let x = r ^ spec_le_word(a);
    let yb = spec_le_word(b);
    let yc = spec_le_word(c);
    let yd = spec_le_word(d);
    // After a: steps(x, 32).
    lemma_word_steps(r, a);
    let m1 = spec_crc_steps(x, 32);
    // After b: steps(x, 64) ^ steps(yb, 32).
    lemma_word_steps(m1, b);
    lemma_steps_xor(m1, yb, 32);
    lemma_steps_add(x, 32, 32);
    let x64 = spec_crc_steps(x, 64);
    let b32 = spec_crc_steps(yb, 32);
    let m2 = x64 ^ b32;
    assert(spec_crc_reg(r, a + b) == m2);
    // After c: steps(x, 96) ^ steps(yb, 64) ^ steps(yc, 32).
    lemma_word_steps(m2, c);
    assert(m2 ^ yc == x64 ^ (b32 ^ yc)) by (bit_vector)
        requires
            m2 == x64 ^ b32,
    ;
    lemma_steps_xor(x64, b32 ^ yc, 32);
    lemma_steps_xor(b32, yc, 32);
    lemma_steps_add(x, 64, 32);
    lemma_steps_add(yb, 32, 32);
    let x96 = spec_crc_steps(x, 96);
    let b64 = spec_crc_steps(yb, 64);
    let c32 = spec_crc_steps(yc, 32);
    let m3 = x96 ^ (b64 ^ c32);
    assert(spec_crc_reg(r, (a + b) + c) == m3);
    // After d: steps(x, 128) ^ steps(yb, 96) ^ steps(yc, 64) ^ steps(yd, 32).
    lemma_word_steps(m3, d);
    assert(m3 ^ yd == x96 ^ (b64 ^ (c32 ^ yd))) by (bit_vector)
        requires
            m3 == x96 ^ (b64 ^ c32),
    ;
    lemma_steps_xor(x96, b64 ^ (c32 ^ yd), 32);
    lemma_steps_xor(b64, c32 ^ yd, 32);
    lemma_steps_xor(c32, yd, 32);
    lemma_steps_add(x, 96, 32);
    lemma_steps_add(yb, 64, 32);
    lemma_steps_add(yc, 32, 32);
    let big_x = spec_crc_steps(x, 128);
    let big_b = spec_crc_steps(yb, 96);
    let big_c = spec_crc_steps(yc, 64);
    let big_d = spec_crc_steps(yd, 32);
    assert(spec_crc_reg(r, s) == big_x ^ (big_b ^ (big_c ^ big_d)));
    lemma_word_entries(x, 15);
    lemma_word_entries(yb, 11);
    lemma_word_entries(yc, 7);
    lemma_word_entries(yd, 3);
    let t0 = spec_slice_entry(15, spec_lane(x, 0));
    let t1 = spec_slice_entry(14, spec_lane(x, 1));
    let t2 = spec_slice_entry(13, spec_lane(x, 2));
    let t3 = spec_slice_entry(12, spec_lane(x, 3));
    let t4 = spec_slice_entry(11, spec_lane(yb, 0));
    let t5 = spec_slice_entry(10, spec_lane(yb, 1));
    let t6 = spec_slice_entry(9, spec_lane(yb, 2));
    let t7 = spec_slice_entry(8, spec_lane(yb, 3));
    let t8 = spec_slice_entry(7, spec_lane(yc, 0));
    let t9 = spec_slice_entry(6, spec_lane(yc, 1));
    let t10 = spec_slice_entry(5, spec_lane(yc, 2));
    let t11 = spec_slice_entry(4, spec_lane(yc, 3));
    let t12 = spec_slice_entry(3, spec_lane(yd, 0));
    let t13 = spec_slice_entry(2, spec_lane(yd, 1));
    let t14 = spec_slice_entry(1, spec_lane(yd, 2));
    let t15 = spec_slice_entry(0, spec_lane(yd, 3));
    assert(big_x == t0 ^ t1 ^ t2 ^ t3);
    assert(big_b == t4 ^ t5 ^ t6 ^ t7);
    assert(big_c == t8 ^ t9 ^ t10 ^ t11);
    assert(big_d == t12 ^ t13 ^ t14 ^ t15);
    assert(big_x ^ (big_b ^ (big_c ^ big_d)) == t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7 ^ t8 ^ t9
        ^ t10 ^ t11 ^ t12 ^ t13 ^ t14 ^ t15) by (bit_vector)
        requires
            big_x == t0 ^ t1 ^ t2 ^ t3,
            big_b == t4 ^ t5 ^ t6 ^ t7,
            big_c == t8 ^ t9 ^ t10 ^ t11,
            big_d == t12 ^ t13 ^ t14 ^ t15,
    ;
}

/// A word's lanes are its bytes (#649).
proof fn lemma_word_lanes(w: Seq<u8>)
    requires
        w.len() == 4,
    ensures
        spec_lane(spec_le_word(w), 0) == w[0] as u32,
        spec_lane(spec_le_word(w), 1) == w[1] as u32,
        spec_lane(spec_le_word(w), 2) == w[2] as u32,
        spec_lane(spec_le_word(w), 3) == w[3] as u32,
{
    lemma_le_word4(w);
    let y = spec_le_word(w);
    let (c4, c5, c6, c7) = (w[0] as u32, w[1] as u32, w[2] as u32, w[3] as u32);
    assert(y & 0xff == c4 && (y >> 8u32) & 0xff == c5 && (y >> 16u32) & 0xff == c6 && (y
        >> 24u32) & 0xff == c7) by (bit_vector)
        requires
            y == c4 ^ (c5 << 8u32) ^ (c6 << 16u32) ^ (c7 << 24u32),
            c4 < 256,
            c5 < 256,
            c6 < 256,
            c7 < 256,
    ;
}

/// The word of four bytes, written out.
proof fn lemma_le_word4(s: Seq<u8>)
    requires
        s.len() == 4,
    ensures
        spec_le_word(s) == (s[0] as u32) ^ ((s[1] as u32) << 8u32) ^ ((s[2] as u32) << 16u32) ^ ((
        s[3] as u32) << 24u32),
{
    let s3 = s.drop_last();
    let s2 = s3.drop_last();
    let s1 = s2.drop_last();
    let s0 = s1.drop_last();
    assert(s0.len() == 0);
    assert(spec_le_word(s0) == 0);
    assert(spec_le_word(s1) == spec_le_word(s0) ^ ((s1.last() as u32) << 0u32));
    assert(spec_le_word(s2) == spec_le_word(s1) ^ ((s2.last() as u32) << 8u32));
    assert(spec_le_word(s3) == spec_le_word(s2) ^ ((s3.last() as u32) << 16u32));
    assert(spec_le_word(s) == spec_le_word(s3) ^ ((s.last() as u32) << 24u32));
    let (a, b, c, d) = (s[0] as u32, s[1] as u32, s[2] as u32, s[3] as u32);
    assert(s1.last() == s[0] && s2.last() == s[1] && s3.last() == s[2] && s.last() == s[3]);
    assert((0u32 ^ (a << 0u32)) ^ (b << 8u32) ^ (c << 16u32) ^ (d << 24u32) == a ^ (b << 8u32) ^ (c
        << 16u32) ^ (d << 24u32)) by (bit_vector);
}

/// The braid's block (#627): five lanes of eight bytes, zlib's braided CRC
/// (crc32.c, `N` 5, `W` 8). Each lane's register is carried over the
/// block on its own, so the five run side by side.
pub const BRAID_BLOCK: usize = 40;

/// The braid tables: table `t` is slicing table `32 + t`, entry `n` being
/// `8 * (33 + t)` steps from `n` (a byte, then `32 + t` zero bytes).
const fn crc_braid_tables() -> (table: [u32; 2048])
    ensures
        forall|t: int, i: int|
            0 <= t < 8 && 0 <= i < 256 ==> #[trigger] table@[256 * t + i] == spec_slice_entry(
                32 + t,
                i as u32,
            ),
{
    let mut table = [0u32; 2048];
    let mut t: u32 = 0;
    while t < 8
        invariant
            t <= 8,
            forall|tt: int, i: int|
                0 <= tt < t && 0 <= i < 256 ==> #[trigger] table@[256 * tt + i]
                    == spec_slice_entry(32 + tt, i as u32),
        decreases 8 - t,
    {
        let mut n: u32 = 0;
        while n < 256
            invariant
                t < 8,
                n <= 256,
                forall|tt: int, i: int|
                    0 <= tt < t && 0 <= i < 256 ==> #[trigger] table@[256 * tt + i]
                        == spec_slice_entry(32 + tt, i as u32),
                forall|i: int|
                    0 <= i < n ==> #[trigger] table@[256 * t + i] == spec_slice_entry(
                        32 + t as int,
                        i as u32,
                    ),
            decreases 256 - n,
        {
            let mut c = n;
            let mut k: u32 = 0;
            let steps = 8 * (33 + t);
            while k < steps
                invariant
                    t < 8,
                    n < 256,
                    steps == 8 * (33 + t),
                    k <= steps,
                    c == spec_crc_steps(n, k as nat),
                    forall|tt: int, i: int|
                        0 <= tt < t && 0 <= i < 256 ==> #[trigger] table@[256 * tt + i]
                            == spec_slice_entry(32 + tt, i as u32),
                    forall|i: int|
                        0 <= i < n ==> #[trigger] table@[256 * t + i] == spec_slice_entry(
                            32 + t as int,
                            i as u32,
                        ),
                decreases steps - k,
            {
                c = if c & 1 == 1 {
                    0xedb8_8320 ^ (c >> 1)
                } else {
                    c >> 1
                };
                k += 1;
            }
            assert(8 * (32 + t as int + 1) == steps as int);
            table[(256 * t + n) as usize] = c;
            n += 1;
        }
        t += 1;
    }
    table
}

exec const CRC_BRAID: [u32; 2048]
    ensures
        forall|t: int, i: int|
            0 <= t < 8 && 0 <= i < 256 ==> #[trigger] CRC_BRAID@[256 * t + i] == spec_slice_entry(
                32 + t,
                i as u32,
            ),
{
    crc_braid_tables()
}

/// Entry `n` of braid table `t`.
#[inline(always)]
fn braid_entry(t: usize, n: u32) -> (r: u32)
    requires
        t < 8,
        n < 256,
    ensures
        r == spec_slice_entry(32 + t as int, n),
{
    let r = CRC_BRAID[256 * t + n as usize];
    assert(r == spec_slice_entry(32 + t as int, (n as int) as u32));
    r
}

/// `lemma_word_entries` for any table index, not only the slicing tables'.
proof fn lemma_word_entries_any(y: u32, j0: int)
    requires
        3 <= j0,
    ensures
        spec_crc_steps(y, (8 * (j0 + 1)) as nat) == spec_slice_entry(j0, spec_lane(y, 0))
            ^ spec_slice_entry(j0 - 1, spec_lane(y, 1)) ^ spec_slice_entry(j0 - 2, spec_lane(y, 2))
            ^ spec_slice_entry(j0 - 3, spec_lane(y, 3)),
{
    let big = (8 * (j0 + 1)) as nat;
    lemma_steps_lanes(y, big);
    assert((big - 8) as nat == (8 * (j0 - 1 + 1)) as nat);
    assert((big - 16) as nat == (8 * (j0 - 2 + 1)) as nat);
    assert((big - 24) as nat == (8 * (j0 - 3 + 1)) as nat);
}

/// Steps of 0 are 0.
proof fn lemma_steps_zero(k: nat)
    ensures
        spec_crc_steps(0, k) == 0,
{
    lemma_steps_xor(0, 0, k);
    assert(0u32 ^ 0u32 == 0u32) by (bit_vector);
    let z = spec_crc_steps(0, k);
    assert(z == 0) by (bit_vector)
        requires
            z == z ^ z,
    ;
}

/// Steps are linear over a five-term XOR.
proof fn lemma_steps_xor5(a: u32, b: u32, c: u32, d: u32, e: u32, k: nat)
    ensures
        spec_crc_steps(a ^ b ^ c ^ d ^ e, k) == spec_crc_steps(a, k) ^ spec_crc_steps(b, k)
            ^ spec_crc_steps(c, k) ^ spec_crc_steps(d, k) ^ spec_crc_steps(e, k),
{
    lemma_steps_xor(a ^ b ^ c ^ d, e, k);
    lemma_steps_xor(a ^ b ^ c, d, k);
    lemma_steps_xor(a ^ b, c, k);
    lemma_steps_xor(a, b, k);
}

/// A register is its own steps over the bytes XOR the bytes' register from
/// 0: the CRC is linear in its start.
proof fn lemma_reg_split(r: u32, s: Seq<u8>)
    ensures
        spec_crc_reg(r, s) == spec_crc_steps(r, 8 * s.len()) ^ spec_crc_reg(0, s),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(r == r ^ 0u32) by (bit_vector);
    } else {
        let t = s.drop_last();
        let b = s.last();
        lemma_reg_split(r, t);
        let p = spec_crc_reg(r, t);
        let q = spec_crc_reg(0, t);
        let a = spec_crc_steps(r, 8 * t.len());
        lemma_byte_step(p, b);
        lemma_byte_step(q, b);
        assert(p ^ (b as u32) == a ^ (q ^ (b as u32))) by (bit_vector)
            requires
                p == a ^ q,
        ;
        lemma_steps_xor(a, q ^ (b as u32), 8);
        lemma_steps_add(r, 8 * t.len(), 8);
        assert(8 * t.len() + 8 == 8 * s.len());
    }
}

/// The register from 0 over a lane's eight bytes: its low word moved 64
/// steps and its high word 32.
proof fn lemma_lane_chunk(l: Seq<u8>)
    requires
        l.len() == 8,
    ensures
        spec_crc_reg(0, l) == spec_crc_steps(spec_le_word(l.subrange(0, 4)), 64)
            ^ spec_crc_steps(spec_le_word(l.subrange(4, 8)), 32),
{
    let a = l.subrange(0, 4);
    let b = l.subrange(4, 8);
    let lo = spec_le_word(a);
    let hi = spec_le_word(b);
    assert(a + b =~= l);
    lemma_crc_reg_append(0, a, b);
    lemma_word_steps(0, a);
    assert(0u32 ^ lo == lo) by (bit_vector);
    let p = spec_crc_reg(0, a);
    lemma_word_steps(p, b);
    lemma_steps_xor(p, hi, 32);
    lemma_steps_add(lo, 32, 32);
}

/// The five lanes' registers combined: the true register 320 steps on.
pub open spec fn spec_lanes(c0: u32, c1: u32, c2: u32, c3: u32, c4: u32) -> u32 {
    spec_crc_steps(c0, 320) ^ spec_crc_steps(c1, 256) ^ spec_crc_steps(c2, 192) ^ spec_crc_steps(
        c3,
        128,
    ) ^ spec_crc_steps(c4, 64)
}

/// Horner's rule over five lanes 64 steps apart.
proof fn lemma_horner5(x0: u32, x1: u32, x2: u32, x3: u32, x4: u32)
    ensures
        spec_crc_steps(
            spec_crc_steps(
                spec_crc_steps(spec_crc_steps(x0, 64) ^ x1, 64) ^ x2,
                64,
            ) ^ x3,
            64,
        ) ^ x4 == spec_crc_steps(x0, 256) ^ spec_crc_steps(x1, 192) ^ spec_crc_steps(x2, 128)
            ^ spec_crc_steps(x3, 64) ^ x4,
{
    let h1 = spec_crc_steps(x0, 64) ^ x1;
    lemma_steps_xor(spec_crc_steps(x0, 64), x1, 64);
    lemma_steps_add(x0, 64, 64);
    let h2 = spec_crc_steps(h1, 64) ^ x2;
    lemma_steps_xor(spec_crc_steps(h1, 64), x2, 64);
    lemma_steps_xor(spec_crc_steps(x0, 128), spec_crc_steps(x1, 64), 64);
    lemma_steps_add(x0, 128, 64);
    lemma_steps_add(x1, 64, 64);
    let h3 = spec_crc_steps(h2, 64) ^ x3;
    lemma_steps_xor(spec_crc_steps(h2, 64), x3, 64);
    lemma_steps_xor(
        spec_crc_steps(x0, 192) ^ spec_crc_steps(x1, 128),
        spec_crc_steps(x2, 64),
        64,
    );
    lemma_steps_xor(spec_crc_steps(x0, 192), spec_crc_steps(x1, 128), 64);
    lemma_steps_add(x0, 192, 64);
    lemma_steps_add(x1, 128, 64);
    lemma_steps_add(x2, 64, 64);
}

/// The register from 0 over a block's first `k + 1` lanes: over its first
/// `k`, 64 steps on, XOR the lane `k`'s own (`lemma_reg_split`).
proof fn lemma_prefix_lane(s: Seq<u8>, k: int)
    requires
        s.len() == 40,
        1 <= k < 5,
    ensures
        spec_crc_reg(0, s.subrange(0, 8 * k + 8)) == spec_crc_steps(
            spec_crc_reg(0, s.subrange(0, 8 * k)),
            64,
        ) ^ spec_crc_reg(0, s.subrange(8 * k, 8 * k + 8)),
{
    assert(s.subrange(0, 8 * k) + s.subrange(8 * k, 8 * k + 8) =~= s.subrange(0, 8 * k + 8));
    lemma_crc_reg_append(0, s.subrange(0, 8 * k), s.subrange(8 * k, 8 * k + 8));
    lemma_reg_split(spec_crc_reg(0, s.subrange(0, 8 * k)), s.subrange(8 * k, 8 * k + 8));
}

/// The register from 0 over a block: its five lanes' registers from 0,
/// each moved to the block's end.
proof fn lemma_block5(s: Seq<u8>)
    requires
        s.len() == 40,
    ensures
        spec_crc_reg(0, s) == spec_crc_steps(spec_crc_reg(0, s.subrange(0, 8)), 256)
            ^ spec_crc_steps(spec_crc_reg(0, s.subrange(8, 16)), 192) ^ spec_crc_steps(
            spec_crc_reg(0, s.subrange(16, 24)),
            128,
        ) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(24, 32)), 64) ^ spec_crc_reg(
            0,
            s.subrange(32, 40),
        ),
{
    let g0 = spec_crc_reg(0, s.subrange(0, 8));
    let g1 = spec_crc_reg(0, s.subrange(8, 16));
    let g2 = spec_crc_reg(0, s.subrange(16, 24));
    let g3 = spec_crc_reg(0, s.subrange(24, 32));
    let g4 = spec_crc_reg(0, s.subrange(32, 40));
    lemma_prefix_lane(s, 1);
    lemma_prefix_lane(s, 2);
    lemma_prefix_lane(s, 3);
    lemma_prefix_lane(s, 4);
    assert(s.subrange(0, 40) =~= s);
    lemma_horner5(g0, g1, g2, g3, g4);
}

/// One braid block keeps the lanes' combination the true register 320
/// steps on: each lane's register moves over the block on its own.
proof fn lemma_braid_step(
    rm: u32,
    c0: u32,
    c1: u32,
    c2: u32,
    c3: u32,
    c4: u32,
    s: Seq<u8>,
)
    requires
        s.len() == 40,
        spec_crc_steps(rm, 320) == spec_lanes(c0, c1, c2, c3, c4),
    ensures
        spec_crc_steps(spec_crc_reg(rm, s), 320) == spec_lanes(
            spec_crc_steps(c0, 320) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(0, 8)), 256),
            spec_crc_steps(c1, 320) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(8, 16)), 256),
            spec_crc_steps(c2, 320) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(16, 24)), 256),
            spec_crc_steps(c3, 320) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(24, 32)), 256),
            spec_crc_steps(c4, 320) ^ spec_crc_steps(spec_crc_reg(0, s.subrange(32, 40)), 256),
        ),
{
    let g0 = spec_crc_reg(0, s.subrange(0, 8));
    let g1 = spec_crc_reg(0, s.subrange(8, 16));
    let g2 = spec_crc_reg(0, s.subrange(16, 24));
    let g3 = spec_crc_reg(0, s.subrange(24, 32));
    let g4 = spec_crc_reg(0, s.subrange(32, 40));
    lemma_reg_split(rm, s);
    lemma_block5(s);
    let a0 = spec_crc_steps(c0, 320);
    let a1 = spec_crc_steps(c1, 256);
    let a2 = spec_crc_steps(c2, 192);
    let a3 = spec_crc_steps(c3, 128);
    let a4 = spec_crc_steps(c4, 64);
    let b0 = spec_crc_steps(g0, 256);
    let b1 = spec_crc_steps(g1, 192);
    let b2 = spec_crc_steps(g2, 128);
    let b3 = spec_crc_steps(g3, 64);
    let b4 = g4;
    // reg(rm, s) == lanes ^ X; its 320 steps, term by term.
    let x = a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ (b0 ^ b1 ^ b2 ^ b3 ^ b4);
    assert(spec_crc_reg(rm, s) == x);
    lemma_steps_xor(a0 ^ a1 ^ a2 ^ a3 ^ a4, b0 ^ b1 ^ b2 ^ b3 ^ b4, 320);
    lemma_steps_xor5(a0, a1, a2, a3, a4, 320);
    lemma_steps_xor5(b0, b1, b2, b3, b4, 320);
    lemma_steps_add(c0, 320, 320);
    lemma_steps_add(c1, 256, 320);
    lemma_steps_add(c2, 192, 320);
    lemma_steps_add(c3, 128, 320);
    lemma_steps_add(c4, 64, 320);
    lemma_steps_add(g0, 256, 320);
    lemma_steps_add(g1, 192, 320);
    lemma_steps_add(g2, 128, 320);
    lemma_steps_add(g3, 64, 320);
    // The new lanes, each moved 320, 256, ..., 64 steps.
    lemma_steps_xor(a0, b0, 320);
    lemma_steps_xor(spec_crc_steps(c1, 320), spec_crc_steps(g1, 256), 256);
    lemma_steps_xor(spec_crc_steps(c2, 320), spec_crc_steps(g2, 256), 192);
    lemma_steps_xor(spec_crc_steps(c3, 320), spec_crc_steps(g3, 256), 128);
    lemma_steps_xor(spec_crc_steps(c4, 320), spec_crc_steps(g4, 256), 64);
    lemma_steps_add(c1, 320, 256);
    lemma_steps_add(c2, 320, 192);
    lemma_steps_add(c3, 320, 128);
    lemma_steps_add(c4, 320, 64);
    lemma_steps_add(g0, 256, 320);
    lemma_steps_add(g1, 256, 256);
    lemma_steps_add(g2, 256, 192);
    lemma_steps_add(g3, 256, 128);
    lemma_steps_add(g4, 256, 64);
    let p0 = spec_crc_steps(c0, 640);
    let p1 = spec_crc_steps(c1, 576);
    let p2 = spec_crc_steps(c2, 512);
    let p3 = spec_crc_steps(c3, 448);
    let p4 = spec_crc_steps(c4, 384);
    let q0 = spec_crc_steps(g0, 576);
    let q1 = spec_crc_steps(g1, 512);
    let q2 = spec_crc_steps(g2, 448);
    let q3 = spec_crc_steps(g3, 384);
    let q4 = spec_crc_steps(g4, 320);
    assert((p0 ^ p1 ^ p2 ^ p3 ^ p4) ^ (q0 ^ q1 ^ q2 ^ q3 ^ q4) == (p0 ^ q0) ^ (p1 ^ q1) ^ (p2
        ^ q2) ^ (p3 ^ q3) ^ (p4 ^ q4)) by (bit_vector);
}

/// One lane's eight bytes at `at`, their register from `c` carried over a
/// block: eight braid table entries.
#[inline(always)]
fn lane_step(c: u32, bytes: &[u8], at: usize) -> (r: u32)
    requires
        at + 8 <= bytes@.len(),
    ensures
        r == spec_crc_steps(c, 320) ^ spec_crc_steps(
            spec_crc_reg(0, bytes@.subrange(at as int, at + 8)),
            256,
        ),
{
    let _len = bytes.len();
    let lo = le_word_at(bytes, at);
    let hi = le_word_at(bytes, at + 4);
    let x = c ^ lo;
    proof {
        assert(x & 0xff < 256 && (x >> 8) & 0xff < 256 && (x >> 16) & 0xff < 256 && x >> 24 < 256
            && hi & 0xff < 256 && (hi >> 8) & 0xff < 256 && (hi >> 16) & 0xff < 256 && hi >> 24
            < 256) by (bit_vector);
    }
    let r = braid_entry(7, x & 0xff) ^ braid_entry(6, (x >> 8) & 0xff) ^ braid_entry(
        5,
        (x >> 16) & 0xff,
    ) ^ braid_entry(4, x >> 24) ^ braid_entry(3, hi & 0xff) ^ braid_entry(2, (hi >> 8) & 0xff)
        ^ braid_entry(1, (hi >> 16) & 0xff) ^ braid_entry(0, hi >> 24);
    proof {
        let l = bytes@.subrange(at as int, at + 8);
        assert(l.subrange(0, 4) =~= bytes@.subrange(at as int, at + 4));
        assert(l.subrange(4, 8) =~= bytes@.subrange(at + 4, at + 8));
        assert(spec_lane(x, 0) == x & 0xff && spec_lane(x, 1) == (x >> 8) & 0xff && spec_lane(x, 2)
            == (x >> 16) & 0xff && spec_lane(x, 3) == x >> 24) by {
            assert((x >> 24u32) & 0xff == x >> 24u32) by (bit_vector);
        }
        assert(spec_lane(hi, 0) == hi & 0xff && spec_lane(hi, 1) == (hi >> 8) & 0xff && spec_lane(
            hi,
            2,
        ) == (hi >> 16) & 0xff && spec_lane(hi, 3) == hi >> 24) by {
            assert((hi >> 24u32) & 0xff == hi >> 24u32) by (bit_vector);
        }
        lemma_word_entries_any(x, 39);
        lemma_word_entries_any(hi, 35);
        assert((8 * (39 + 1)) as nat == 320 && (8 * (35 + 1)) as nat == 288);
        let e39 = spec_slice_entry(39, x & 0xff);
        let e38 = spec_slice_entry(38, (x >> 8) & 0xff);
        let e37 = spec_slice_entry(37, (x >> 16) & 0xff);
        let e36 = spec_slice_entry(36, x >> 24);
        let e35 = spec_slice_entry(35, hi & 0xff);
        let e34 = spec_slice_entry(34, (hi >> 8) & 0xff);
        let e33 = spec_slice_entry(33, (hi >> 16) & 0xff);
        let e32 = spec_slice_entry(32, hi >> 24);
        let sx = spec_crc_steps(x, 320);
        let sh = spec_crc_steps(hi, 288);
        assert(sx == e39 ^ e38 ^ e37 ^ e36);
        assert(sh == e35 ^ e34 ^ e33 ^ e32);
        assert(r == e39 ^ e38 ^ e37 ^ e36 ^ e35 ^ e34 ^ e33 ^ e32);
        assert(r == sx ^ sh) by (bit_vector)
            requires
                r == e39 ^ e38 ^ e37 ^ e36 ^ e35 ^ e34 ^ e33 ^ e32,
                sx == e39 ^ e38 ^ e37 ^ e36,
                sh == e35 ^ e34 ^ e33 ^ e32,
        ;
        // steps(x, 320) is the lane register's and the low word's.
        lemma_steps_xor(c, lo, 320);
        let sc = spec_crc_steps(c, 320);
        let sl = spec_crc_steps(lo, 320);
        assert(sx == sc ^ sl);
        // The lane's register from 0, 256 steps on, is the low word's 320
        // steps and the high word's 288.
        lemma_lane_chunk(l);
        assert(spec_le_word(l.subrange(0, 4)) == lo);
        assert(spec_le_word(l.subrange(4, 8)) == hi);
        let g = spec_crc_reg(0, l);
        assert(g == spec_crc_steps(lo, 64) ^ spec_crc_steps(hi, 32));
        lemma_steps_xor(spec_crc_steps(lo, 64), spec_crc_steps(hi, 32), 256);
        lemma_steps_add(lo, 64, 256);
        lemma_steps_add(hi, 32, 256);
        let sg = spec_crc_steps(g, 256);
        assert(sg == sl ^ sh);
        assert(r == sc ^ sg) by (bit_vector)
            requires
                r == sx ^ sh,
                sx == sc ^ sl,
                sg == sl ^ sh,
        ;
    }
    r
}

/// The little-endian word of the four bytes at `at`.
#[inline(always)]
fn le_word_at(bytes: &[u8], at: usize) -> (w: u32)
    requires
        at + 4 <= bytes@.len(),
    ensures
        w == spec_le_word(bytes@.subrange(at as int, at + 4)),
{
    let b0 = bytes[at] as u32;
    let b1 = bytes[at + 1] as u32;
    let b2 = bytes[at + 2] as u32;
    let b3 = bytes[at + 3] as u32;
    let w = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
    proof {
        let a = bytes@.subrange(at as int, at + 4);
        lemma_le_word4(a);
        assert(a[0] == bytes@[at as int] && a[1] == bytes@[at + 1] && a[2] == bytes@[at + 2]
            && a[3] == bytes@[at + 3]);
        assert(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) == b0 ^ (b1 << 8u32) ^ (b2 << 16u32) ^ (b3
            << 24u32)) by (bit_vector)
            requires
                b0 < 256,
                b1 < 256,
                b2 < 256,
                b3 < 256,
        ;
    }
    w
}

/// 64 steps of `y`: four slicing table entries.
#[inline(always)]
fn steps64(y: u32) -> (r: u32)
    ensures
        r == spec_crc_steps(y, 64),
{
    proof {
        assert(y & 0xff < 256 && (y >> 8) & 0xff < 256 && (y >> 16) & 0xff < 256 && y >> 24 < 256)
            by (bit_vector);
        assert(spec_lane(y, 0) == y & 0xff && spec_lane(y, 1) == (y >> 8) & 0xff && spec_lane(y, 2)
            == (y >> 16) & 0xff && spec_lane(y, 3) == y >> 24) by {
            assert((y >> 24u32) & 0xff == y >> 24u32) by (bit_vector);
        }
        lemma_word_entries(y, 7);
    }
    slice_entry(7, y & 0xff) ^ slice_entry(6, (y >> 8) & 0xff) ^ slice_entry(5, (y >> 16) & 0xff)
        ^ slice_entry(4, y >> 24)
}

/// The register over `bytes`' whole braid blocks, from `r`: every block
/// but the last through the five lanes, side by side; then the lanes
/// folded, Horner's rule over 64 steps, and the last block's register from
/// 0, by the slicing tables, XORed in (`lemma_reg_split`).
fn crc_braid(r: u32, bytes: &[u8]) -> (out: (u32, usize))
    requires
        bytes@.len() >= 2 * BRAID_BLOCK,
    ensures
        out.1 <= bytes@.len(),
        out.0 == spec_crc_reg(r, bytes@.subrange(0, out.1 as int)),
{
    let len = bytes.len();
    let blks = len / BRAID_BLOCK;
    let last = (blks - 1) * BRAID_BLOCK;
    assert(last % 40 == 0 && last + 40 <= len) by (nonlinear_arith)
        requires
            blks == len / 40,
            len >= 80,
            last == (blks - 1) * 40,
    ;
    let mut c0 = r;
    let mut c1: u32 = 0;
    let mut c2: u32 = 0;
    let mut c3: u32 = 0;
    let mut c4: u32 = 0;
    let mut i: usize = 0;
    proof {
        lemma_steps_zero(256);
        lemma_steps_zero(192);
        lemma_steps_zero(128);
        lemma_steps_zero(64);
        let a = spec_crc_steps(r, 320);
        assert(a == a ^ 0u32 ^ 0u32 ^ 0u32 ^ 0u32) by (bit_vector);
        assert(bytes@.subrange(0, 0) =~= Seq::<u8>::empty());
    }
    while i < last
        invariant
            len == bytes@.len(),
            last + BRAID_BLOCK <= len,
            last % 40 == 0,
            i % 40 == 0,
            i <= last,
            spec_crc_steps(spec_crc_reg(r, bytes@.subrange(0, i as int)), 320) == spec_lanes(
                c0,
                c1,
                c2,
                c3,
                c4,
            ),
        decreases last - i,
    {
        assert(i + 40 <= last) by (nonlinear_arith)
            requires
                i % 40 == 0,
                last % 40 == 0,
                i < last,
        ;
        // The block as a slice of its own, so every lane's index is a
        // constant below its length and no load is checked.
        let blk = vstd::slice::slice_subrange(bytes, i, i + BRAID_BLOCK);
        let n0 = lane_step(c0, blk, 0);
        let n1 = lane_step(c1, blk, 8);
        let n2 = lane_step(c2, blk, 16);
        let n3 = lane_step(c3, blk, 24);
        let n4 = lane_step(c4, blk, 32);
        proof {
            let s = bytes@.subrange(i as int, i + 40);
            assert(blk@ =~= s);
            let rm = spec_crc_reg(r, bytes@.subrange(0, i as int));
            lemma_braid_step(rm, c0, c1, c2, c3, c4, s);
            lemma_crc_reg_append(r, bytes@.subrange(0, i as int), s);
            assert(bytes@.subrange(0, i as int) + s =~= bytes@.subrange(0, i + 40));
        }
        c0 = n0;
        c1 = n1;
        c2 = n2;
        c3 = n3;
        c4 = n4;
        i += BRAID_BLOCK;
    }
    // The lanes folded: 320 steps of the register before the last block.
    let h = steps64(steps64(steps64(steps64(c0) ^ c1) ^ c2) ^ c3) ^ c4;
    let folded = steps64(h);
    let block = vstd::slice::slice_subrange(bytes, last, last + BRAID_BLOCK);
    let g = crc_reg_from(0, block, 0);
    proof {
        lemma_horner5(c0, c1, c2, c3, c4);
        let h4 = spec_crc_steps(c0, 256) ^ spec_crc_steps(c1, 192) ^ spec_crc_steps(c2, 128)
            ^ spec_crc_steps(c3, 64) ^ c4;
        lemma_steps_xor5(
            spec_crc_steps(c0, 256),
            spec_crc_steps(c1, 192),
            spec_crc_steps(c2, 128),
            spec_crc_steps(c3, 64),
            c4,
            64,
        );
        lemma_steps_add(c0, 256, 64);
        lemma_steps_add(c1, 192, 64);
        lemma_steps_add(c2, 128, 64);
        lemma_steps_add(c3, 64, 64);
        let s = bytes@.subrange(last as int, last + 40);
        assert(block@ =~= s);
        assert(s.subrange(0, 40) =~= s);
        let rm = spec_crc_reg(r, bytes@.subrange(0, last as int));
        lemma_reg_split(rm, s);
        lemma_crc_reg_append(r, bytes@.subrange(0, last as int), s);
        assert(bytes@.subrange(0, last as int) + s =~= bytes@.subrange(0, last + 40));
    }
    (folded ^ g, last + BRAID_BLOCK)
}

/// The register over `bytes[start..]`, from register `c0`: sixteen bytes a
/// step through the slicing tables (#629, #649), then a byte a step.
/// Inlined into `crc32_update`: a CRC over one byte, as a progressive read
/// fed a byte a call makes, then takes no call (#732).
#[inline(always)]
fn crc_reg_from(c0: u32, bytes: &[u8], start: usize) -> (r: u32)
    requires
        start <= bytes@.len(),
    ensures
        r == spec_crc_reg(c0, bytes@.subrange(start as int, bytes@.len() as int)),
{
    let mut c = c0;
    let mut i: usize = start;
    let len = bytes.len();
    assert(bytes@.subrange(start as int, start as int) =~= Seq::<u8>::empty());
    while len - i >= 16
        invariant
            start <= i <= len,
            len == bytes@.len(),
            c == spec_crc_reg(c0, bytes@.subrange(start as int, i as int)),
        decreases len - i,
    {
        let b0 = bytes[i] as u32;
        let b1 = bytes[i + 1] as u32;
        let b2 = bytes[i + 2] as u32;
        let b3 = bytes[i + 3] as u32;
        let x = c ^ (b0 | (b1 << 8) | (b2 << 16) | (b3 << 24));
        let ghost n = c;
        proof {
            assert(x & 0xff < 256 && (x >> 8) & 0xff < 256 && (x >> 16) & 0xff < 256 && x >> 24
                < 256) by (bit_vector);
        }
        let t0 = slice_entry(15, x & 0xff);
        let t1 = slice_entry(14, (x >> 8) & 0xff);
        let t2 = slice_entry(13, (x >> 16) & 0xff);
        let t3 = slice_entry(12, x >> 24);
        let t4 = slice_entry(11, bytes[i + 4] as u32);
        let t5 = slice_entry(10, bytes[i + 5] as u32);
        let t6 = slice_entry(9, bytes[i + 6] as u32);
        let t7 = slice_entry(8, bytes[i + 7] as u32);
        let t8 = slice_entry(7, bytes[i + 8] as u32);
        let t9 = slice_entry(6, bytes[i + 9] as u32);
        let t10 = slice_entry(5, bytes[i + 10] as u32);
        let t11 = slice_entry(4, bytes[i + 11] as u32);
        let t12 = slice_entry(3, bytes[i + 12] as u32);
        let t13 = slice_entry(2, bytes[i + 13] as u32);
        let t14 = slice_entry(1, bytes[i + 14] as u32);
        let t15 = slice_entry(0, bytes[i + 15] as u32);
        c = t0 ^ t1 ^ t2 ^ t3 ^ t4 ^ t5 ^ t6 ^ t7 ^ t8 ^ t9 ^ t10 ^ t11 ^ t12 ^ t13 ^ t14 ^ t15;
        proof {
            let s = bytes@.subrange(i as int, i + 16);
            let a = s.subrange(0, 4);
            lemma_le_word4(a);
            lemma_word_lanes(s.subrange(4, 8));
            lemma_word_lanes(s.subrange(8, 12));
            lemma_word_lanes(s.subrange(12, 16));
            assert(a[0] == bytes@[i as int] && a[1] == bytes@[i + 1] && a[2] == bytes@[i + 2]
                && a[3] == bytes@[i + 3]);
            assert(spec_le_word(a) == b0 ^ (b1 << 8u32) ^ (b2 << 16u32) ^ (b3 << 24u32));
            assert(b0 | (b1 << 8) | (b2 << 16) | (b3 << 24) == b0 ^ (b1 << 8u32) ^ (b2 << 16u32) ^ (
            b3 << 24u32)) by (bit_vector)
                requires
                    b0 < 256,
                    b1 < 256,
                    b2 < 256,
                    b3 < 256,
            ;
            assert(spec_lane(x, 0) == x & 0xff && spec_lane(x, 1) == (x >> 8) & 0xff
                && spec_lane(x, 2) == (x >> 16) & 0xff && spec_lane(x, 3) == x >> 24) by {
                assert((x >> 24u32) & 0xff == x >> 24u32) by (bit_vector);
            }
            assert(s.subrange(4, 8)[0] == bytes@[i + 4] && s.subrange(4, 8)[3] == bytes@[i + 7]);
            assert(s.subrange(4, 8)[1] == bytes@[i + 5] && s.subrange(4, 8)[2] == bytes@[i + 6]);
            assert(s.subrange(8, 12)[0] == bytes@[i + 8] && s.subrange(8, 12)[3] == bytes@[i + 11]);
            assert(s.subrange(8, 12)[1] == bytes@[i + 9] && s.subrange(8, 12)[2] == bytes@[i + 10]);
            assert(s.subrange(12, 16)[0] == bytes@[i + 12] && s.subrange(12, 16)[3] == bytes@[i
                + 15]);
            assert(s.subrange(12, 16)[1] == bytes@[i + 13] && s.subrange(12, 16)[2] == bytes@[i
                + 14]);
            lemma_slice16(n, s);
            lemma_crc_reg_append(c0, bytes@.subrange(start as int, i as int), s);
            assert(bytes@.subrange(start as int, i as int) + s =~= bytes@.subrange(
                start as int,
                i + 16,
            ));
        }
        i += 16;
    }
    while i < len
        invariant
            start <= i <= len,
            len == bytes@.len(),
            c == spec_crc_reg(c0, bytes@.subrange(start as int, i as int)),
        decreases len - i,
    {
        let b = bytes[i];
        proof {
            assert(((c ^ (b as u32)) & 0xff) < 256) by (bit_vector);
            assert(bytes@.subrange(start as int, i + 1).drop_last() =~= bytes@.subrange(
                start as int,
                i as int,
            ));
            assert(bytes@.subrange(start as int, i + 1).last() == b);
        }
        c = CRC_TABLE[((c ^ (b as u32)) & 0xff) as usize] ^ (c >> 8);
        i += 1;
    }
    c
}

/// Continues a CRC-32 (the PNG one, ISO 3309) over `bytes`. Start from 0.
///
/// Inputs of two braid blocks or more go through the braid first (#627,
/// `crc32_long`), the rest through the slicing tables and a byte a step.
/// The short path stays in this function and the braid out of it, so a
/// call over a few bytes, as a progressive read fed a byte a call makes,
/// saves no registers for the braid (#732).
pub fn crc32_update(crc: u32, bytes: &[u8]) -> (r: u32)
    ensures
        r == spec_crc32(crc, bytes@),
{
    if bytes.len() >= 2 * BRAID_BLOCK {
        return crc32_long(crc, bytes);
    }
    let tail = crc_reg_from(!crc, bytes, 0);
    assert(bytes@.subrange(0, bytes@.len() as int) =~= bytes@);
    !tail
}

/// `crc32_update` for inputs of any length: the braid over the whole
/// blocks of inputs of two blocks or more, then the rest.
#[inline(never)]
fn crc32_long(crc: u32, bytes: &[u8]) -> (r: u32)
    ensures
        r == spec_crc32(crc, bytes@),
{
    let len = bytes.len();
    let mut c = !crc;
    let mut done: usize = 0;
    assert(bytes@.subrange(0, 0) =~= Seq::<u8>::empty());
    if len >= 2 * BRAID_BLOCK {
        let (r, n) = crc_braid(c, bytes);
        c = r;
        done = n;
    }
    let tail = crc_reg_from(c, bytes, done);
    proof {
        lemma_crc_reg_append(
            !crc,
            bytes@.subrange(0, done as int),
            bytes@.subrange(done as int, len as int),
        );
        assert(bytes@.subrange(0, done as int) + bytes@.subrange(done as int, len as int)
            =~= bytes@);
    }
    !tail
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    #[test]
    fn ancillary_is_bit_5_of_the_first_byte() {
        assert!(is_ancillary(u32::from_be_bytes(*b"tEXt")));
        assert!(is_ancillary(u32::from_be_bytes(*b"zTXt")));
        assert!(!is_ancillary(u32::from_be_bytes(*b"IDAT")));
        assert!(!is_ancillary(u32::from_be_bytes(*b"PLTE")));
        assert!(is_ancillary(0x2000_0000));
        assert!(!is_ancillary(!0x2000_0000));
    }

    #[test]
    fn the_letter_tests_are_the_ascii_ones() {
        for b in 0..=u8::MAX {
            assert_eq!(is_letter(b), b.is_ascii_alphabetic(), "{b:#04x}");
            assert_eq!(is_upper(b), b.is_ascii_uppercase(), "{b:#04x}");
        }
    }

    #[test]
    fn the_crc_table_is_the_specifications() {
        // Annex D's table: entry 1, entry 128 and the last.
        assert_eq!(CRC_TABLE[0], 0);
        assert_eq!(CRC_TABLE[1], 0x7707_3096);
        assert_eq!(CRC_TABLE[128], 0xedb8_8320);
        assert_eq!(CRC_TABLE[255], 0x2d02_ef8d);
    }

    #[test]
    fn uint_31_refuses_the_top_bit() {
        assert_eq!(uint_31(&[0, 0, 0, 0]), Some(0));
        assert_eq!(uint_31(&[0x12, 0x34, 0x56, 0x78]), Some(0x1234_5678));
        assert_eq!(uint_31(&[0x7f, 0xff, 0xff, 0xff]), Some(0x7fff_ffff));
        assert_eq!(uint_31(&[0x80, 0, 0, 0]), None);
        assert_eq!(uint_31(&[0xff, 0xff, 0xff, 0xff]), None);
    }

    #[test]
    fn be32_is_from_be_bytes() {
        // CF2 states the length and the stored CRC as spec_be32, which
        // be32 computes; hold it to std's reading at every offset.
        let bytes = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0xff, 0x00];
        for i in 0..=bytes.len() - 4 {
            let want = u32::from_be_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]);
            assert_eq!(be32(&bytes, i), want);
        }
    }

    fn framed(kind: &[u8; 4], data: &[u8]) -> Vec<u8> {
        let mut v = Vec::new();
        v.extend_from_slice(&u32::try_from(data.len()).unwrap().to_be_bytes());
        v.extend_from_slice(kind);
        v.extend_from_slice(data);
        v.extend_from_slice(&crc32_update(crc32_update(0, kind), data).to_be_bytes());
        v
    }

    #[test]
    fn crc_of_iend_is_the_published_value() {
        // The IEND chunk of every PNG file ends in these four bytes.
        assert_eq!(crc32_update(0, b"IEND"), 0xae42_6082);
    }

    #[test]
    fn crc_check_value() {
        assert_eq!(crc32_update(0, b"123456789"), 0xcbf4_3926);
    }

    /// The byte-at-a-time CRC (the specification's Annex D), as an oracle.
    fn bytewise_crc(crc: u32, bytes: &[u8]) -> u32 {
        let mut c = !crc;
        for &b in bytes {
            c = CRC_TABLE[((c ^ u32::from(b)) & 0xff) as usize] ^ (c >> 8);
        }
        !c
    }

    #[test]
    fn the_braided_crc_is_the_bytewise_one() {
        // Every length from 0 to 400 (below two blocks, the braid's
        // threshold of 80, every count of whole blocks to ten, and every
        // tail after them), from five starts, over bytes that cover the
        // tables (#627).
        let data: Vec<u8> = (0..400u32)
            .map(|i| (i.wrapping_mul(2_654_435_761) >> 13).to_le_bytes()[0])
            .collect();
        for start in [0u32, 1, 0xffff_ffff, 0x1234_5678, 0x8000_0000] {
            for len in 0..=data.len() {
                let s = &data[..len];
                assert_eq!(
                    crc32_update(start, s),
                    bytewise_crc(start, s),
                    "start {start:#x} len {len}"
                );
            }
        }
        // One long input, and the braid continued across calls.
        let long: Vec<u8> = (0..100_000u32)
            .map(|i| (i ^ (i >> 7)).to_le_bytes()[0])
            .collect();
        assert_eq!(crc32_update(0, &long), bytewise_crc(0, &long));
        let (a, b) = long.split_at(12_345);
        assert_eq!(crc32_update(crc32_update(0, a), b), bytewise_crc(0, &long));
    }

    #[test]
    fn the_slicing_crc_is_the_bytewise_one() {
        // Every length up to 70 (the 8-byte steps and every tail), from
        // several starting CRCs, then one long run.
        let mut seed = 0x2545_f491_u32;
        let data: Vec<u8> = (0..5000)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                seed.to_le_bytes()[0]
            })
            .collect();
        for start in [0u32, 1, 0xffff_ffff, 0x1234_5678] {
            for len in 0..=70 {
                for at in [0, 3] {
                    let s = &data[at..at + len];
                    assert_eq!(
                        crc32_update(start, s),
                        bytewise_crc(start, s),
                        "{start} {len} {at}"
                    );
                }
            }
        }
        assert_eq!(crc32_update(7, &data), bytewise_crc(7, &data));
        // Table j is table 0 run 8 * j more steps.
        for j in 1..16 {
            for n in 0..256usize {
                let prev = CRC_SLICES[256 * (j - 1) + n];
                assert_eq!(
                    CRC_SLICES[256 * j + n],
                    CRC_TABLE[(prev & 0xff) as usize] ^ (prev >> 8)
                );
            }
        }
        assert_eq!(&CRC_SLICES[..256], &CRC_TABLE[..]);
    }

    #[test]
    fn crc_continues_across_calls() {
        let whole = crc32_update(0, b"IHDRdata");
        assert_eq!(crc32_update(crc32_update(0, b"IHDR"), b"data"), whole);
    }

    #[test]
    fn rejects_a_bad_signature() {
        assert_eq!(chunks(b"").unwrap_err(), FrameError::BadSignature);
        assert_eq!(
            chunks(b"\x89PNG\r\n\x1a").unwrap_err(),
            FrameError::BadSignature
        );
    }

    #[test]
    fn signature_alone_has_no_chunks() {
        assert_eq!(chunks(&SIGNATURE).unwrap().count(), 0);
    }

    #[test]
    fn reads_chunks_in_order() {
        let mut file = SIGNATURE.to_vec();
        file.extend(framed(b"IHDR", &[1, 2, 3]));
        file.extend(framed(b"IEND", &[]));
        let got: Vec<_> = chunks(&file).unwrap().map(Result::unwrap).collect();
        assert_eq!(got.len(), 2);
        assert_eq!(
            (got[0].kind, got[0].data, got[0].crc_ok),
            (*b"IHDR", &[1u8, 2, 3][..], true)
        );
        assert_eq!(
            (got[1].kind, got[1].data.len(), got[1].crc_ok),
            (*b"IEND", 0, true)
        );
    }

    #[test]
    fn reports_a_bad_crc_and_goes_on() {
        let mut file = SIGNATURE.to_vec();
        let mut bad = framed(b"tEXt", b"k\0v");
        let last = bad.len() - 1;
        bad[last] ^= 1;
        file.extend(bad);
        file.extend(framed(b"IEND", &[]));
        let got: Vec<_> = chunks(&file).unwrap().map(Result::unwrap).collect();
        assert_eq!(
            got.iter().map(|c| c.crc_ok).collect::<Vec<_>>(),
            [false, true]
        );
    }

    #[test]
    fn truncation_at_every_byte_is_an_error_or_a_clean_end() {
        let mut file = SIGNATURE.to_vec();
        file.extend(framed(b"IHDR", &[0; 13]));
        file.extend(framed(b"IEND", &[]));
        for cut in SIGNATURE.len()..file.len() {
            let ends_on_a_chunk = cut == SIGNATURE.len() || cut == SIGNATURE.len() + 25;
            let last = chunks(&file[..cut]).unwrap().last();
            match last {
                None => assert!(ends_on_a_chunk, "cut {cut}"),
                Some(Ok(_)) => assert!(ends_on_a_chunk, "cut {cut}"),
                Some(Err(e)) => assert_eq!(e, FrameError::Truncated, "cut {cut}"),
            }
        }
    }

    #[test]
    fn a_length_past_the_specification_limit_is_refused() {
        let mut file = SIGNATURE.to_vec();
        file.extend_from_slice(&0x8000_0000u32.to_be_bytes());
        file.extend_from_slice(b"IDAT");
        let first = chunks(&file).unwrap().next();
        assert_eq!(first, Some(Err(FrameError::LengthTooLarge)));
    }

    #[test]
    fn a_length_past_the_input_is_truncation_not_a_panic() {
        let mut file = SIGNATURE.to_vec();
        file.extend_from_slice(&MAX_CHUNK_LEN.to_be_bytes());
        file.extend_from_slice(b"IDAT");
        let first = chunks(&file).unwrap().next();
        assert_eq!(first, Some(Err(FrameError::Truncated)));
    }

    #[test]
    fn a_type_that_is_not_letters_is_refused() {
        for kind in [
            [0, 0xff, b'1', b' '],
            *b"IH1R",
            *b"IHD\0",
            [0xc9, b'H', b'D', b'R'],
        ] {
            let mut file = SIGNATURE.to_vec();
            file.extend(framed(&kind, &[]));
            let first = chunks(&file).unwrap().next();
            assert_eq!(first, Some(Err(FrameError::BadType)), "{kind:?}");
        }
    }

    #[test]
    fn a_lowercase_reserved_letter_is_refused() {
        let mut file = SIGNATURE.to_vec();
        file.extend(framed(b"IHdR", &[]));
        let first = chunks(&file).unwrap().next();
        assert_eq!(first, Some(Err(FrameError::BadType)));
    }

    #[test]
    fn the_types_the_specification_defines_are_accepted() {
        for kind in [b"IHDR", b"IDAT", b"tEXt", b"sTER", b"vpAg", b"zzZz"] {
            let mut file = SIGNATURE.to_vec();
            file.extend(framed(kind, &[]));
            let first = chunks(&file).unwrap().next();
            assert!(matches!(first, Some(Ok(_))), "{kind:?}");
        }
    }

    #[test]
    fn a_bad_type_is_reported_before_truncation() {
        let mut file = SIGNATURE.to_vec();
        file.extend_from_slice(&MAX_CHUNK_LEN.to_be_bytes());
        file.extend_from_slice(b"I1AT");
        let first = chunks(&file).unwrap().next();
        assert_eq!(first, Some(Err(FrameError::BadType)));
    }

    #[test]
    fn the_iterator_ends_after_an_error() {
        let mut file = SIGNATURE.to_vec();
        file.extend_from_slice(&[0, 0, 0]);
        let mut it = chunks(&file).unwrap();
        assert_eq!(it.next(), Some(Err(FrameError::Truncated)));
        assert_eq!(it.next(), None);
    }
}
