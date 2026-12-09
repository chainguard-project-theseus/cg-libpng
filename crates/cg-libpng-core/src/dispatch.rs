//! Which chunks the reader knows, where each may appear, and the checks
//! made before a chunk's handler runs.
//!
//! Upstream: `PNG_KNOWN_CHUNKS` in pngpriv.h and the `read_chunks` table and
//! `png_handle_chunk` in pngrutil.c.
//!
//! Everything but `Reason::text` is verified (verus/theorems/DP1.md):
//! `from_name` finds exactly the chunk a name names, `Seen` is a set of
//! chunks, every supported chunk's table row can be met, and `check`
//! hands a chunk to its handler exactly when it is in place, not a
//! forbidden duplicate and within its least and greatest lengths, the
//! memory limit among them (CVE-2017-12652's class). `too_many_idats` is
//! verified under verus/theorems/FV2.md.

use std::ffi::CStr;

use vstd::prelude::*;

verus! {

/// `png_struct::mode` bits the position checks use.
pub const HAVE_IHDR: u32 = 0x01;

pub const HAVE_PLTE: u32 = 0x02;

pub const HAVE_IDAT: u32 = 0x04;

pub const AFTER_IDAT: u32 = 0x08;

pub const HAVE_IEND: u32 = 0x10;

pub const HAVE_CHUNK_AFTER_IDAT: u32 = 0x2000;

/// The chunks libpng knows by name, in upstream's order (`PNG_INDEX_*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Known {
    Ihdr,
    Plte,
    Idat,
    Iend,
    Actl,
    Bkgd,
    Chrm,
    Cicp,
    Clli,
    Exif,
    Fctl,
    Fdat,
    Gama,
    Hist,
    Iccp,
    Itxt,
    Mdcv,
    Offs,
    Pcal,
    Phys,
    Sbit,
    Scal,
    Splt,
    Srgb,
    Text,
    Time,
    Trns,
    Ztxt,
}

/// The chunk's position in upstream's order (`PNG_INDEX_*`).
pub open spec fn spec_index(k: Known) -> u32 {
    match k {
        Known::Ihdr => 0,
        Known::Plte => 1,
        Known::Idat => 2,
        Known::Iend => 3,
        Known::Actl => 4,
        Known::Bkgd => 5,
        Known::Chrm => 6,
        Known::Cicp => 7,
        Known::Clli => 8,
        Known::Exif => 9,
        Known::Fctl => 10,
        Known::Fdat => 11,
        Known::Gama => 12,
        Known::Hist => 13,
        Known::Iccp => 14,
        Known::Itxt => 15,
        Known::Mdcv => 16,
        Known::Offs => 17,
        Known::Pcal => 18,
        Known::Phys => 19,
        Known::Sbit => 20,
        Known::Scal => 21,
        Known::Splt => 22,
        Known::Srgb => 23,
        Known::Text => 24,
        Known::Time => 25,
        Known::Trns => 26,
        Known::Ztxt => 27,
    }
}

/// The chunk's four-byte type.
pub open spec fn spec_name(k: Known) -> Seq<u8> {
    match k {
        Known::Ihdr => seq![73u8, 72, 68, 82],  // IHDR
        Known::Plte => seq![80u8, 76, 84, 69],  // PLTE
        Known::Idat => seq![73u8, 68, 65, 84],  // IDAT
        Known::Iend => seq![73u8, 69, 78, 68],  // IEND
        Known::Actl => seq![97u8, 99, 84, 76],  // acTL
        Known::Bkgd => seq![98u8, 75, 71, 68],  // bKGD
        Known::Chrm => seq![99u8, 72, 82, 77],  // cHRM
        Known::Cicp => seq![99u8, 73, 67, 80],  // cICP
        Known::Clli => seq![99u8, 76, 76, 73],  // cLLI
        Known::Exif => seq![101u8, 88, 73, 102],  // eXIf
        Known::Fctl => seq![102u8, 99, 84, 76],  // fcTL
        Known::Fdat => seq![102u8, 100, 65, 84],  // fdAT
        Known::Gama => seq![103u8, 65, 77, 65],  // gAMA
        Known::Hist => seq![104u8, 73, 83, 84],  // hIST
        Known::Iccp => seq![105u8, 67, 67, 80],  // iCCP
        Known::Itxt => seq![105u8, 84, 88, 116],  // iTXt
        Known::Mdcv => seq![109u8, 68, 67, 86],  // mDCV
        Known::Offs => seq![111u8, 70, 70, 115],  // oFFs
        Known::Pcal => seq![112u8, 67, 65, 76],  // pCAL
        Known::Phys => seq![112u8, 72, 89, 115],  // pHYs
        Known::Sbit => seq![115u8, 66, 73, 84],  // sBIT
        Known::Scal => seq![115u8, 67, 65, 76],  // sCAL
        Known::Splt => seq![115u8, 80, 76, 84],  // sPLT
        Known::Srgb => seq![115u8, 82, 71, 66],  // sRGB
        Known::Text => seq![116u8, 69, 88, 116],  // tEXt
        Known::Time => seq![116u8, 73, 77, 69],  // tIME
        Known::Trns => seq![116u8, 82, 78, 83],  // tRNS
        Known::Ztxt => seq![122u8, 84, 88, 116],  // zTXt
    }
}

/// The animation chunks, which this build knows but does not handle.
pub open spec fn spec_supported(k: Known) -> bool {
    !(k == Known::Actl || k == Known::Fctl || k == Known::Fdat)
}

/// Each chunk has its own index, below 28.
proof fn lemma_index_distinct(a: Known, b: Known)
    ensures
        spec_index(a) < 28,
        spec_index(a) == spec_index(b) ==> a == b,
{
}

/// Each chunk has its own name.
proof fn lemma_name_distinct(a: Known, b: Known)
    ensures
        spec_name(a).len() == 4,
        spec_name(a) == spec_name(b) ==> a == b,
{
    if spec_name(a) == spec_name(b) {
        assert(spec_name(a)[0] == spec_name(b)[0]);
        assert(spec_name(a)[1] == spec_name(b)[1]);
        assert(spec_name(a)[2] == spec_name(b)[2]);
        assert(spec_name(a)[3] == spec_name(b)[3]);
    }
}

impl Known {
    /// The chunk a four-byte type names, if libpng knows it.
    pub fn from_name(name: [u8; 4]) -> (r: Option<Known>)
        ensures
            r matches Some(k) ==> spec_name(k) == name@,
            r is None ==> forall|k: Known| spec_name(k) != name@,
    {
        let mut i: u32 = 0;
        while i < 28
            invariant
                i <= 28,
                forall|k: Known| spec_index(k) < i ==> spec_name(k) != name@,
            decreases 28 - i,
        {
            let k = Known::at(i);
            let n = k.name();
            if n[0] == name[0] && n[1] == name[1] && n[2] == name[2] && n[3] == name[3] {
                assert(n@ =~= name@);
                return Some(k);
            }
            proof {
                assert forall|j: Known| spec_index(j) < i + 1 implies spec_name(j) != name@ by {
                    lemma_index_distinct(j, k);
                    if spec_index(j) == i {
                        assert(n@[0] == n[0] && n@[1] == n[1] && n@[2] == n[2] && n@[3] == n[3]);
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|k: Known| spec_name(k) != name@ by {
                lemma_index_distinct(k, k);
            }
        }
        None
    }

    /// The chunk at index `i` of upstream's order.
    fn at(i: u32) -> (r: Known)
        requires
            i < 28,
        ensures
            spec_index(r) == i,
    {
        match i {
            0 => Known::Ihdr,
            1 => Known::Plte,
            2 => Known::Idat,
            3 => Known::Iend,
            4 => Known::Actl,
            5 => Known::Bkgd,
            6 => Known::Chrm,
            7 => Known::Cicp,
            8 => Known::Clli,
            9 => Known::Exif,
            10 => Known::Fctl,
            11 => Known::Fdat,
            12 => Known::Gama,
            13 => Known::Hist,
            14 => Known::Iccp,
            15 => Known::Itxt,
            16 => Known::Mdcv,
            17 => Known::Offs,
            18 => Known::Pcal,
            19 => Known::Phys,
            20 => Known::Sbit,
            21 => Known::Scal,
            22 => Known::Splt,
            23 => Known::Srgb,
            24 => Known::Text,
            25 => Known::Time,
            26 => Known::Trns,
            _ => Known::Ztxt,
        }
    }

    pub fn name(self) -> (r: [u8; 4])
        ensures
            r@ == spec_name(self),
    {
        let r = match self {
            Known::Ihdr => [73u8, 72, 68, 82],
            Known::Plte => [80u8, 76, 84, 69],
            Known::Idat => [73u8, 68, 65, 84],
            Known::Iend => [73u8, 69, 78, 68],
            Known::Actl => [97u8, 99, 84, 76],
            Known::Bkgd => [98u8, 75, 71, 68],
            Known::Chrm => [99u8, 72, 82, 77],
            Known::Cicp => [99u8, 73, 67, 80],
            Known::Clli => [99u8, 76, 76, 73],
            Known::Exif => [101u8, 88, 73, 102],
            Known::Fctl => [102u8, 99, 84, 76],
            Known::Fdat => [102u8, 100, 65, 84],
            Known::Gama => [103u8, 65, 77, 65],
            Known::Hist => [104u8, 73, 83, 84],
            Known::Iccp => [105u8, 67, 67, 80],
            Known::Itxt => [105u8, 84, 88, 116],
            Known::Mdcv => [109u8, 68, 67, 86],
            Known::Offs => [111u8, 70, 70, 115],
            Known::Pcal => [112u8, 67, 65, 76],
            Known::Phys => [112u8, 72, 89, 115],
            Known::Sbit => [115u8, 66, 73, 84],
            Known::Scal => [115u8, 67, 65, 76],
            Known::Splt => [115u8, 80, 76, 84],
            Known::Srgb => [115u8, 82, 71, 66],
            Known::Text => [116u8, 69, 88, 116],
            Known::Time => [116u8, 73, 77, 69],
            Known::Trns => [116u8, 82, 78, 83],
            Known::Ztxt => [122u8, 84, 88, 116],
        };
        assert(r@ =~= spec_name(self));
        r
    }

    /// Whether this build has a handler for the chunk. The animation chunks
    /// are known but not supported, so they are handled as unknown chunks.
    pub fn supported(self) -> (r: bool)
        ensures
            r == spec_supported(self),
    {
        !matches!(self, Known::Actl | Known::Fctl | Known::Fdat)
    }

    fn index(self) -> (r: u32)
        ensures
            r == spec_index(self),
    {
        match self {
            Known::Ihdr => 0,
            Known::Plte => 1,
            Known::Idat => 2,
            Known::Iend => 3,
            Known::Actl => 4,
            Known::Bkgd => 5,
            Known::Chrm => 6,
            Known::Cicp => 7,
            Known::Clli => 8,
            Known::Exif => 9,
            Known::Fctl => 10,
            Known::Fdat => 11,
            Known::Gama => 12,
            Known::Hist => 13,
            Known::Iccp => 14,
            Known::Itxt => 15,
            Known::Mdcv => 16,
            Known::Offs => 17,
            Known::Pcal => 18,
            Known::Phys => 19,
            Known::Sbit => 20,
            Known::Scal => 21,
            Known::Splt => 22,
            Known::Srgb => 23,
            Known::Text => 24,
            Known::Time => 25,
            Known::Trns => 26,
            Known::Ztxt => 27,
        }
    }

    fn bit(self) -> (r: u32)
        ensures
            r == 1u32 << spec_index(self),
    {
        1u32 << self.index()
    }
}

/// The chunks seen in the stream so far, for the duplicate check
/// (`png_file_has_chunk`). The default has seen none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Seen(u32);

/// Bit `j` of `s | 1 << i` is set exactly when `j` is `i` or it is set in
/// `s`.
proof fn lemma_set_bit(s: u32, i: u32, j: u32)
    requires
        i < 32,
        j < 32,
    ensures
        ((s | (1u32 << i)) & (1u32 << j) != 0) == (i == j || s & (1u32 << j) != 0),
{
    assert(((s | (1u32 << i)) & (1u32 << j) != 0) == (i == j || s & (1u32 << j) != 0))
        by (bit_vector)
        requires
            i < 32,
            j < 32,
    ;
}

impl Seen {
    /// Whether `k` has been seen.
    pub closed spec fn spec_has(self, k: Known) -> bool {
        self.0 & (1u32 << spec_index(k)) != 0
    }

    /// No chunk seen, as at the start of a stream; the same as the default.
    pub fn empty() -> (r: Seen)
        ensures
            forall|k: Known| !(#[trigger] r.spec_has(k)),
    {
        let r = Seen(0);
        proof {
            assert forall|k: Known| !(#[trigger] r.spec_has(k)) by {
                let i = spec_index(k);
                assert(0u32 & (1u32 << i) == 0) by (bit_vector);
            }
        }
        r
    }

    pub fn has(self, k: Known) -> (r: bool)
        ensures
            r == self.spec_has(k),
    {
        self.0 & k.bit() != 0
    }

    /// Mark `k` seen: it is seen after, and every other chunk is seen
    /// exactly when it was before.
    pub fn add(&mut self, k: Known)
        ensures
            forall|j: Known| #[trigger] final(self).spec_has(j) == (j == k || old(self).spec_has(j)),
    {
        let ghost s = self.0;
        self.0 |= k.bit();
        proof {
            assert forall|j: Known| #[trigger] self.spec_has(j) == (j == k || Seen(s).spec_has(j)) by {
                lemma_index_distinct(j, k);
                lemma_index_distinct(k, j);
                lemma_set_bit(s, spec_index(k), spec_index(j));
            }
        }
    }
}

/// The longest a chunk may be.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Max {
    /// At most this many bytes.
    Bytes(u32),
    /// Not checked here: the handler does it.
    NoCheck,
    /// No more than the memory limit (`png_chunk_max`).
    Limit,
}

/// One row of upstream's `read_chunks` table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spec {
    pub max: Max,
    pub min: u32,
    /// The chunk must come before these `mode` bits are set.
    pub before: u32,
    /// And after all of these.
    pub after: u32,
    pub multiple: bool,
}

/// `PNG_HAVE_PLTE | PNG_HAVE_IDAT`: the position of the chunks that must
/// precede the palette.
pub const COL: u32 = HAVE_PLTE | HAVE_IDAT;

/// `LKMin`: a keyword, its NUL and method byte, and the least zlib stream.
pub const LK_MIN: u32 = 3 + (2 + 5 + 4);

pub open spec fn spec_row(max: Max, min: u32, before: u32, after: u32, multiple: bool) -> Spec {
    Spec { max, min, before, after, multiple }
}

/// Upstream's `read_chunks` table.
pub open spec fn spec_table(k: Known) -> Spec {
    match k {
        Known::Ihdr => spec_row(Max::Bytes(13), 13, HAVE_IHDR, 0, false),
        Known::Plte => spec_row(Max::NoCheck, 0, 0, HAVE_IHDR, true),
        Known::Idat => spec_row(Max::NoCheck, 0, AFTER_IDAT, HAVE_IHDR, true),
        Known::Iend => spec_row(Max::NoCheck, 0, 0, AFTER_IDAT, false),
        Known::Trns => spec_row(Max::Bytes(256), 0, HAVE_IDAT, HAVE_IHDR, false),
        Known::Chrm => spec_row(Max::Bytes(32), 32, COL, HAVE_IHDR, false),
        Known::Gama => spec_row(Max::Bytes(4), 4, COL, HAVE_IHDR, false),
        Known::Iccp => spec_row(Max::NoCheck, LK_MIN, COL, HAVE_IHDR, false),
        Known::Sbit => spec_row(Max::Bytes(4), 1, COL, HAVE_IHDR, false),
        Known::Srgb => spec_row(Max::Bytes(1), 1, COL, HAVE_IHDR, false),
        Known::Cicp => spec_row(Max::Bytes(4), 4, COL, HAVE_IHDR, false),
        Known::Mdcv => spec_row(Max::Bytes(24), 24, COL, HAVE_IHDR, false),
        Known::Exif => spec_row(Max::Limit, 4, 0, HAVE_IHDR, false),
        Known::Clli => spec_row(Max::Bytes(8), 8, COL, HAVE_IHDR, false),
        Known::Text => spec_row(Max::NoCheck, 2, 0, HAVE_IHDR, true),
        Known::Ztxt => spec_row(Max::Limit, LK_MIN, 0, HAVE_IHDR, true),
        Known::Itxt => spec_row(Max::NoCheck, 6, 0, HAVE_IHDR, true),
        Known::Bkgd => spec_row(Max::Bytes(6), 1, HAVE_IDAT, HAVE_IHDR, false),
        Known::Hist => spec_row(Max::Bytes(1024), 0, HAVE_IDAT, HAVE_PLTE, false),
        Known::Phys => spec_row(Max::Bytes(9), 9, HAVE_IDAT, HAVE_IHDR, false),
        Known::Splt => spec_row(Max::NoCheck, 3, HAVE_IDAT, HAVE_IHDR, true),
        Known::Time => spec_row(Max::Bytes(7), 7, 0, HAVE_IHDR, false),
        Known::Actl => spec_row(Max::Bytes(8), 8, HAVE_IDAT, HAVE_IHDR, false),
        Known::Fctl => spec_row(Max::Bytes(25), 26, 0, HAVE_IHDR, true),
        Known::Fdat => spec_row(Max::Limit, 4, HAVE_IDAT, HAVE_IHDR, true),
        Known::Offs => spec_row(Max::Bytes(9), 9, HAVE_IDAT, HAVE_IHDR, false),
        Known::Pcal => spec_row(Max::NoCheck, 14, HAVE_IDAT, HAVE_IHDR, false),
        Known::Scal => spec_row(Max::Limit, 4, HAVE_IDAT, HAVE_IHDR, false),
    }
}

/// A supported chunk's row can be met: its greatest length is at least its
/// least, it needs IHDR or is IHDR, and no position bit it must come after
/// is one it must come before.
pub open spec fn spec_row_satisfiable(k: Known, s: Spec) -> bool {
    (s.max matches Max::Bytes(n) ==> s.min <= n)
        && s.before & s.after == 0
        && (k != Known::Ihdr ==> s.before & HAVE_IHDR == 0)
}

fn row(max: Max, min: u32, before: u32, after: u32, multiple: bool) -> (r: Spec)
    ensures
        r == spec_row(max, min, before, after, multiple),
{
    Spec { max, min, before, after, multiple }
}

/// The table. Chunks with no supported handler have no use for it.
pub fn spec(k: Known) -> (r: Spec)
    ensures
        r == spec_table(k),
        spec_supported(k) ==> spec_row_satisfiable(k, r),
{
    let r = match k {
        Known::Ihdr => row(Max::Bytes(13), 13, HAVE_IHDR, 0, false),
        Known::Plte => row(Max::NoCheck, 0, 0, HAVE_IHDR, true),
        Known::Idat => row(Max::NoCheck, 0, AFTER_IDAT, HAVE_IHDR, true),
        Known::Iend => row(Max::NoCheck, 0, 0, AFTER_IDAT, false),
        Known::Trns => row(Max::Bytes(256), 0, HAVE_IDAT, HAVE_IHDR, false),
        Known::Chrm => row(Max::Bytes(32), 32, COL, HAVE_IHDR, false),
        Known::Gama => row(Max::Bytes(4), 4, COL, HAVE_IHDR, false),
        Known::Iccp => row(Max::NoCheck, LK_MIN, COL, HAVE_IHDR, false),
        Known::Sbit => row(Max::Bytes(4), 1, COL, HAVE_IHDR, false),
        Known::Srgb => row(Max::Bytes(1), 1, COL, HAVE_IHDR, false),
        Known::Cicp => row(Max::Bytes(4), 4, COL, HAVE_IHDR, false),
        Known::Mdcv => row(Max::Bytes(24), 24, COL, HAVE_IHDR, false),
        Known::Exif => row(Max::Limit, 4, 0, HAVE_IHDR, false),
        Known::Clli => row(Max::Bytes(8), 8, COL, HAVE_IHDR, false),
        Known::Text => row(Max::NoCheck, 2, 0, HAVE_IHDR, true),
        Known::Ztxt => row(Max::Limit, LK_MIN, 0, HAVE_IHDR, true),
        Known::Itxt => row(Max::NoCheck, 6, 0, HAVE_IHDR, true),
        Known::Bkgd => row(Max::Bytes(6), 1, HAVE_IDAT, HAVE_IHDR, false),
        Known::Hist => row(Max::Bytes(1024), 0, HAVE_IDAT, HAVE_PLTE, false),
        Known::Phys => row(Max::Bytes(9), 9, HAVE_IDAT, HAVE_IHDR, false),
        Known::Splt => row(Max::NoCheck, 3, HAVE_IDAT, HAVE_IHDR, true),
        Known::Time => row(Max::Bytes(7), 7, 0, HAVE_IHDR, false),
        Known::Actl => row(Max::Bytes(8), 8, HAVE_IDAT, HAVE_IHDR, false),
        Known::Fctl => row(Max::Bytes(25), 26, 0, HAVE_IHDR, true),
        Known::Fdat => row(Max::Limit, 4, HAVE_IDAT, HAVE_IHDR, true),
        Known::Offs => row(Max::Bytes(9), 9, HAVE_IDAT, HAVE_IHDR, false),
        Known::Pcal => row(Max::NoCheck, 14, HAVE_IDAT, HAVE_IHDR, false),
        Known::Scal => row(Max::Limit, 4, HAVE_IDAT, HAVE_IHDR, false),
    };
    proof {
        assert(COL == 0x06u32) by (compute_only);
        assert(LK_MIN == 14) by (compute_only);
        assert(0x06u32 & 0x01u32 == 0) by (bit_vector);
        assert(0x04u32 & 0x01u32 == 0) by (bit_vector);
        assert(0x04u32 & 0x02u32 == 0) by (bit_vector);
        assert(0x08u32 & 0x01u32 == 0) by (bit_vector);
        assert(0x01u32 & 0u32 == 0) by (bit_vector);
        assert(0u32 & 0x01u32 == 0) by (bit_vector);
        assert(0u32 & 0x08u32 == 0) by (bit_vector);
    }
    r
}

/// Why `png_handle_chunk` refuses a chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    OutOfPlace,
    Duplicate,
    TooShort,
    /// Longer than the memory limit (`png_chunk_max`).
    OverLimit,
    TooLong,
}

/// What `png_handle_chunk` decides before a handler runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// Run the handler.
    Handle,
    /// The stream does not start with IHDR: an error, even for an
    /// ancillary chunk.
    MissingIhdr,
    /// The chunk breaks a rule: a critical chunk is an error, an ancillary
    /// one a benign error and is skipped.
    Refuse(Reason),
}

/// `png_handle_chunk`'s checks, in upstream's order: IHDR first, the
/// position, duplicates, the least length, the greatest.
pub open spec fn spec_check(k: Known, mode: u32, seen: Seen, length: u32, chunk_max: u64) -> Verdict {
    let s = spec_table(k);
    if k != Known::Ihdr && mode & HAVE_IHDR == 0 {
        Verdict::MissingIhdr
    } else if mode & s.before != 0 || mode & s.after != s.after {
        Verdict::Refuse(Reason::OutOfPlace)
    } else if !s.multiple && seen.spec_has(k) {
        Verdict::Refuse(Reason::Duplicate)
    } else if length < s.min {
        Verdict::Refuse(Reason::TooShort)
    } else {
        match s.max {
            Max::NoCheck => Verdict::Handle,
            Max::Limit => if length as u64 <= chunk_max {
                Verdict::Handle
            } else {
                Verdict::Refuse(Reason::OverLimit)
            },
            Max::Bytes(n) => if length <= n {
                Verdict::Handle
            } else {
                Verdict::Refuse(Reason::TooLong)
            },
        }
    }
}

/// Every rule a chunk must meet before its handler runs: IHDR has been
/// read (or this is IHDR), the chunk comes before the `before` bits and
/// after the `after` bits, it has not been seen unless it may repeat, and
/// its length is at least the least and at most the greatest, the memory
/// limit where the table says so.
pub open spec fn spec_admits(k: Known, mode: u32, seen: Seen, length: u32, chunk_max: u64) -> bool {
    let s = spec_table(k);
    (k == Known::Ihdr || mode & HAVE_IHDR != 0) && mode & s.before == 0 && mode & s.after == s.after
        && (s.multiple || !seen.spec_has(k)) && s.min <= length && match s.max {
        Max::NoCheck => true,
        Max::Limit => length as u64 <= chunk_max,
        Max::Bytes(n) => length <= n,
    }
}

/// The checks of `png_handle_chunk`, in upstream's order: IHDR first, the
/// position, duplicates, the least length, the greatest. The handler runs
/// exactly when every rule holds.
///
/// `mode` is `png_struct::mode`, `chunk_max` is `png_chunk_max`.
pub fn check(k: Known, mode: u32, seen: Seen, length: u32, chunk_max: u64) -> (r: Verdict)
    ensures
        r == spec_check(k, mode, seen, length, chunk_max),
        (r == Verdict::Handle) == spec_admits(k, mode, seen, length, chunk_max),
{
    let spec = spec(k);
    if !matches!(k, Known::Ihdr) && mode & HAVE_IHDR == 0 {
        return Verdict::MissingIhdr;
    }
    if mode & spec.before != 0 || mode & spec.after != spec.after {
        return Verdict::Refuse(Reason::OutOfPlace);
    }
    if !spec.multiple && seen.has(k) {
        return Verdict::Refuse(Reason::Duplicate);
    }
    if length < spec.min {
        return Verdict::Refuse(Reason::TooShort);
    }
    match spec.max {
        Max::NoCheck => Verdict::Handle,
        Max::Limit => if length as u64 <= chunk_max {
            Verdict::Handle
        } else {
            Verdict::Refuse(Reason::OverLimit)
        },
        Max::Bytes(n) => if length <= n {
            Verdict::Handle
        } else {
            Verdict::Refuse(Reason::TooLong)
        },
    }
}

/// `png_handle_result_code`: how a handler fared. The order matters:
/// `Saved` and above count the chunk as seen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Handled {
    /// A bad CRC, a known chunk in a bad format, or too long.
    Error,
    /// Not kept in the unknown-chunk list.
    Discarded,
    /// Kept in the unknown-chunk list.
    Saved,
    /// Known, supported and handled without error.
    Ok,
}

impl Handled {
    /// Whether the chunk counts as seen (`handled >= handled_saved`).
    pub fn counts_as_seen(self) -> (r: bool)
        ensures
            r == (self == Handled::Saved || self == Handled::Ok),
    {
        match self {
            Handled::Saved | Handled::Ok => true,
            Handled::Error | Handled::Discarded => false,
        }
    }
}

} // verus!

verus! {

/// Whether an IDAT of `length` bytes after the image data is one too many
/// ("Too many IDATs found", pngrutil.c and pngread.c): a non-empty one
/// before the compressed stream ended (`zstream_ended`), or any after
/// another chunk (`PNG_HAVE_CHUNK_AFTER_IDAT` in `mode`).
///
/// Verified (verus/theorems/FV2.md): exactly that, for every input.
pub fn too_many_idats(length: u32, zstream_ended: bool, mode: u32) -> (r: bool)
    ensures
        r == ((length > 0 && !zstream_ended) || mode & HAVE_CHUNK_AFTER_IDAT != 0),
{
    (length > 0 && !zstream_ended) || mode & HAVE_CHUNK_AFTER_IDAT != 0
}

/// Why `png_handle_PLTE` refuses a PLTE chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PlteRead {
    /// A second PLTE.
    Duplicate,
    /// After IDAT, or after tRNS or bKGD in a non-palette image.
    OutOfPlace,
    /// In a grayscale image.
    Grayscale,
    /// Longer than 256 entries, or not whole entries.
    Invalid,
}

/// `png_handle_PLTE`'s checks, in upstream's order (pngrutil.c): a PLTE
/// already read (`PNG_HAVE_PLTE` in `mode`), the image data begun
/// (`PNG_HAVE_IDAT`), a colour type without colour (bit 2 clear), a
/// `length` over 768 bytes or not a multiple of 3, and a non-palette image
/// that already had tRNS or bKGD (`seen_trns_or_bkgd`). `None` accepts it.
///
/// Verified (verus/theorems/PG1.md): exactly that, for every input.
pub fn plte_read_check(mode: u32, color_type: u8, length: u32, seen_trns_or_bkgd: bool) -> (r:
    Option<PlteRead>)
    ensures
        r == if mode & 0x02 != 0 {
            Some(PlteRead::Duplicate)
        } else if mode & 0x04 != 0 {
            Some(PlteRead::OutOfPlace)
        } else if color_type & 2 == 0 {
            Some(PlteRead::Grayscale)
        } else if length > 768 || length % 3 != 0 {
            Some(PlteRead::Invalid)
        } else if color_type != 3 && seen_trns_or_bkgd {
            Some(PlteRead::OutOfPlace)
        } else {
            None
        },
{
    if mode & HAVE_PLTE != 0 {
        Some(PlteRead::Duplicate)
    } else if mode & HAVE_IDAT != 0 {
        Some(PlteRead::OutOfPlace)
    } else if color_type & 2 == 0 {
        Some(PlteRead::Grayscale)
    } else if length > 3 * 256 || !length.is_multiple_of(3) {
        Some(PlteRead::Invalid)
    } else if color_type != 3 && seen_trns_or_bkgd {
        Some(PlteRead::OutOfPlace)
    } else {
        None
    }
}

/// What the first IDAT finds (`png_read_info`, pngread.c, and
/// `png_push_read_chunk`, pngpread.c).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdatGate {
    /// The image data may start.
    Start,
    /// "Missing IHDR before IDAT": an error.
    MissingIhdr,
    /// "Missing PLTE before IDAT": an error.
    MissingPlte,
    /// "Too many IDATs found": a benign error, after another chunk ended
    /// the image data (`PNG_AFTER_IDAT`).
    TooMany,
}

/// The first-IDAT gate, in upstream's order, for `mode` (`png_struct::mode`)
/// and the image's `color_type`: no IHDR read, a palette image (colour type
/// 3) without PLTE, the image data ended by another chunk.
///
/// Verified (verus/theorems/PG1.md): exactly that, for every input.
pub fn idat_gate(mode: u32, color_type: u8) -> (r: IdatGate)
    ensures
        r == if mode & 0x01 == 0 {
            IdatGate::MissingIhdr
        } else if color_type == 3 && mode & 0x02 == 0 {
            IdatGate::MissingPlte
        } else if mode & 0x08 != 0 {
            IdatGate::TooMany
        } else {
            IdatGate::Start
        },
{
    if mode & HAVE_IHDR == 0 {
        IdatGate::MissingIhdr
    } else if color_type == 3 && mode & HAVE_PLTE == 0 {
        IdatGate::MissingPlte
    } else if mode & AFTER_IDAT != 0 {
        IdatGate::TooMany
    } else {
        IdatGate::Start
    }
}

/// Whether the progressive reader passes over an IDAT of `length` bytes
/// at once (`png_push_read_chunk`): an empty one that continues the image
/// data, with IDAT seen (`PNG_HAVE_IDAT`) and no other chunk since
/// (`PNG_HAVE_CHUNK_AFTER_IDAT` clear).
///
/// Verified (verus/theorems/PG1.md): exactly that, for every input.
pub fn push_idat_continues(mode: u32, length: u32) -> (r: bool)
    ensures
        r == (mode & 0x04 != 0 && mode & 0x2000 == 0 && length == 0),
{
    mode & HAVE_IDAT != 0 && mode & HAVE_CHUNK_AFTER_IDAT == 0 && length == 0
}

} // verus!

impl Reason {
    /// The message upstream gives for it.
    pub fn text(self) -> &'static CStr {
        match self {
            Reason::OutOfPlace => c"out of place",
            Reason::Duplicate => c"duplicate",
            Reason::TooShort => c"too short",
            Reason::OverLimit => c"length exceeds libpng limit",
            Reason::TooLong => c"too long",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `png_handle_PLTE`'s refusal chain and the first-IDAT gates, as the
    /// fence wrote them before PG1, with pngpriv.h's mode bits.
    #[test]
    fn plte_and_idat_gates_are_the_fences() {
        assert_eq!(
            (HAVE_IHDR, HAVE_PLTE, HAVE_IDAT, AFTER_IDAT),
            (0x01, 0x02, 0x04, 0x08)
        );
        assert_eq!(HAVE_CHUNK_AFTER_IDAT, 0x2000);
        let modes = [
            0u32,
            0x01,
            0x02,
            0x03,
            0x04,
            0x05,
            0x07,
            0x08,
            0x09,
            0x0b,
            0x0d,
            0x0f,
            0x2000,
            0x2005,
            0x2007,
            0x200f,
            0x10,
            0xffff_ffff,
        ];
        for mode in modes {
            for color_type in [0u8, 2, 3, 4, 6, 7, 1, 255] {
                for length in [0u32, 1, 2, 3, 4, 765, 766, 768, 769, 771, u32::MAX] {
                    for seen in [false, true] {
                        let want = if mode & HAVE_PLTE != 0 {
                            Some(PlteRead::Duplicate)
                        } else if mode & HAVE_IDAT != 0 {
                            Some(PlteRead::OutOfPlace)
                        } else if color_type & 2 == 0 {
                            Some(PlteRead::Grayscale)
                        } else if length > 3 * 256 || !length.is_multiple_of(3) {
                            Some(PlteRead::Invalid)
                        } else if color_type != 3 && seen {
                            Some(PlteRead::OutOfPlace)
                        } else {
                            None
                        };
                        assert_eq!(
                            plte_read_check(mode, color_type, length, seen),
                            want,
                            "{mode:#x} {color_type} {length} {seen}"
                        );
                    }
                    let skip =
                        mode & HAVE_IDAT != 0 && mode & HAVE_CHUNK_AFTER_IDAT == 0 && length == 0;
                    assert_eq!(push_idat_continues(mode, length), skip);
                }
                let want = if mode & HAVE_IHDR == 0 {
                    IdatGate::MissingIhdr
                } else if color_type == 3 && mode & HAVE_PLTE == 0 {
                    IdatGate::MissingPlte
                } else if mode & AFTER_IDAT != 0 {
                    IdatGate::TooMany
                } else {
                    IdatGate::Start
                };
                assert_eq!(idat_gate(mode, color_type), want, "{mode:#x} {color_type}");
            }
        }
    }

    #[test]
    fn too_many_idats_is_upstreams_test() {
        // pngrutil.c: `(length > 0 && !(png_ptr->flags &
        // PNG_FLAG_ZSTREAM_ENDED)) || (png_ptr->mode &
        // PNG_HAVE_CHUNK_AFTER_IDAT) != 0`.
        for length in [0u32, 1, 2, 0x7fff_ffff, u32::MAX] {
            for ended in [false, true] {
                for mode in [0u32, 0x08, 0x1fff, 0x2000, 0x200c, 0xdfff, u32::MAX] {
                    let want = (length > 0 && !ended) || mode & 0x2000 != 0;
                    assert_eq!(
                        too_many_idats(length, ended, mode),
                        want,
                        "{length} {ended} {mode:#x}"
                    );
                }
            }
        }
    }

    const MAX: u64 = 8_000_000;

    const ALL: [Known; 28] = [
        Known::Ihdr,
        Known::Plte,
        Known::Idat,
        Known::Iend,
        Known::Actl,
        Known::Bkgd,
        Known::Chrm,
        Known::Cicp,
        Known::Clli,
        Known::Exif,
        Known::Fctl,
        Known::Fdat,
        Known::Gama,
        Known::Hist,
        Known::Iccp,
        Known::Itxt,
        Known::Mdcv,
        Known::Offs,
        Known::Pcal,
        Known::Phys,
        Known::Sbit,
        Known::Scal,
        Known::Splt,
        Known::Srgb,
        Known::Text,
        Known::Time,
        Known::Trns,
        Known::Ztxt,
    ];

    const NAMES: [&[u8; 4]; 28] = [
        b"IHDR", b"PLTE", b"IDAT", b"IEND", b"acTL", b"bKGD", b"cHRM", b"cICP", b"cLLI", b"eXIf",
        b"fcTL", b"fdAT", b"gAMA", b"hIST", b"iCCP", b"iTXt", b"mDCV", b"oFFs", b"pCAL", b"pHYs",
        b"sBIT", b"sCAL", b"sPLT", b"sRGB", b"tEXt", b"tIME", b"tRNS", b"zTXt",
    ];

    fn refuse(r: Reason) -> Verdict {
        Verdict::Refuse(r)
    }

    #[test]
    fn every_name_round_trips() {
        assert_eq!(ALL.len(), 28);
        for ((i, k), name) in (0u32..).zip(ALL).zip(NAMES) {
            assert_eq!(&k.name(), name, "{k:?}");
            assert_eq!(Known::from_name(k.name()), Some(k));
            assert_eq!(Known::at(i), k);
            assert_eq!(k.index(), i);
        }
        assert_eq!(Known::from_name(*b"vpAg"), None);
        assert_eq!(Known::from_name(*b"ihdr"), None);
    }

    #[test]
    fn the_animation_chunks_are_known_but_not_supported() {
        for k in ALL {
            let animation = matches!(k, Known::Actl | Known::Fctl | Known::Fdat);
            assert_eq!(k.supported(), !animation, "{k:?}");
        }
    }

    #[test]
    fn seen_tracks_each_chunk_separately() {
        assert_eq!(Seen::empty(), Seen::default());
        let mut s = Seen::empty();
        for k in ALL {
            assert!(!s.has(k));
        }
        s.add(Known::Gama);
        s.add(Known::Time);
        for k in ALL {
            assert_eq!(s.has(k), matches!(k, Known::Gama | Known::Time), "{k:?}");
        }
    }

    #[test]
    fn reasons_carry_upstreams_messages() {
        assert_eq!(Reason::OutOfPlace.text(), c"out of place");
        assert_eq!(Reason::Duplicate.text(), c"duplicate");
        assert_eq!(Reason::TooShort.text(), c"too short");
        assert_eq!(Reason::OverLimit.text(), c"length exceeds libpng limit");
        assert_eq!(Reason::TooLong.text(), c"too long");
    }

    #[test]
    fn a_stream_must_start_with_ihdr() {
        assert_eq!(
            check(Known::Gama, 0, Seen::default(), 4, MAX),
            Verdict::MissingIhdr
        );
        assert_eq!(
            check(Known::Text, 0, Seen::default(), 4, MAX),
            Verdict::MissingIhdr
        );
        assert_eq!(
            check(Known::Ihdr, 0, Seen::default(), 13, MAX),
            Verdict::Handle
        );
    }

    #[test]
    fn position_rules() {
        let seen = Seen::default();
        // IHDR twice is out of place, not a duplicate.
        assert_eq!(
            check(Known::Ihdr, HAVE_IHDR, seen, 13, MAX),
            refuse(Reason::OutOfPlace)
        );
        // The decoding chunks come before PLTE and IDAT.
        assert_eq!(check(Known::Gama, HAVE_IHDR, seen, 4, MAX), Verdict::Handle);
        for late in [HAVE_PLTE, HAVE_IDAT] {
            assert_eq!(
                check(Known::Gama, HAVE_IHDR | late, seen, 4, MAX),
                refuse(Reason::OutOfPlace)
            );
        }
        // tRNS and bKGD come before IDAT only.
        assert_eq!(
            check(Known::Trns, HAVE_IHDR | HAVE_PLTE, seen, 1, MAX),
            Verdict::Handle
        );
        assert_eq!(
            check(Known::Trns, HAVE_IHDR | HAVE_IDAT, seen, 1, MAX),
            refuse(Reason::OutOfPlace)
        );
        // hIST needs a palette before it.
        assert_eq!(
            check(Known::Hist, HAVE_IHDR, seen, 2, MAX),
            refuse(Reason::OutOfPlace)
        );
        assert_eq!(
            check(Known::Hist, HAVE_IHDR | HAVE_PLTE, seen, 2, MAX),
            Verdict::Handle
        );
        // IEND only after the image data.
        assert_eq!(
            check(Known::Iend, HAVE_IHDR, seen, 0, MAX),
            refuse(Reason::OutOfPlace)
        );
        assert_eq!(
            check(Known::Iend, HAVE_IHDR | AFTER_IDAT, seen, 0, MAX),
            Verdict::Handle
        );
        // IDAT is out of place once the data has ended.
        assert_eq!(
            check(Known::Idat, HAVE_IHDR | AFTER_IDAT, seen, 5, MAX),
            refuse(Reason::OutOfPlace)
        );
    }

    #[test]
    fn duplicates_are_refused_unless_the_chunk_may_repeat() {
        let mut seen = Seen::default();
        seen.add(Known::Gama);
        seen.add(Known::Text);
        seen.add(Known::Plte);
        assert_eq!(
            check(Known::Gama, HAVE_IHDR, seen, 4, MAX),
            refuse(Reason::Duplicate)
        );
        assert_eq!(check(Known::Text, HAVE_IHDR, seen, 4, MAX), Verdict::Handle);
        assert_eq!(check(Known::Plte, HAVE_IHDR, seen, 3, MAX), Verdict::Handle);
    }

    #[test]
    fn lengths_are_checked_in_order() {
        let seen = Seen::default();
        let m = HAVE_IHDR;
        assert_eq!(
            check(Known::Gama, m, seen, 3, MAX),
            refuse(Reason::TooShort)
        );
        assert_eq!(check(Known::Gama, m, seen, 5, MAX), refuse(Reason::TooLong));
        assert_eq!(check(Known::Gama, m, seen, 4, MAX), Verdict::Handle);
        assert_eq!(
            check(Known::Chrm, m, seen, 31, MAX),
            refuse(Reason::TooShort)
        );
        // sBIT is 1 to 4 bytes here; the handler checks the count.
        for n in 1..=4 {
            assert_eq!(check(Known::Sbit, m, seen, n, MAX), Verdict::Handle);
        }
        assert_eq!(
            check(Known::Sbit, m, seen, 0, MAX),
            refuse(Reason::TooShort)
        );
        assert_eq!(
            check(Known::Trns, m, seen, 257, MAX),
            refuse(Reason::TooLong)
        );
        assert_eq!(
            check(Known::Hist, m | HAVE_PLTE, seen, 1025, MAX),
            refuse(Reason::TooLong)
        );
        // iCCP needs a keyword and a stream.
        assert_eq!(
            check(Known::Iccp, m, seen, 13, MAX),
            refuse(Reason::TooShort)
        );
        assert_eq!(check(Known::Iccp, m, seen, 14, MAX), Verdict::Handle);
    }

    #[test]
    fn the_memory_limit_applies_to_the_chunks_that_ask_for_it() {
        let seen = Seen::default();
        let m = HAVE_IHDR;
        assert_eq!(check(Known::Exif, m, seen, 1000, 1000), Verdict::Handle);
        assert_eq!(
            check(Known::Exif, m, seen, 1001, 1000),
            refuse(Reason::OverLimit)
        );
        assert_eq!(
            check(Known::Ztxt, m, seen, 20, 19),
            refuse(Reason::OverLimit)
        );
        // tEXt and iCCP are not limited here.
        assert_eq!(check(Known::Text, m, seen, 5000, 10), Verdict::Handle);
        assert_eq!(check(Known::Iccp, m, seen, 5000, 10), Verdict::Handle);
    }

    #[test]
    fn the_table_keeps_upstreams_constants() {
        assert_eq!(COL, HAVE_PLTE | HAVE_IDAT);
        assert_eq!(LK_MIN, 14);
        assert_eq!(spec(Known::Iccp).min, LK_MIN);
        assert_eq!(spec(Known::Gama).before, COL);
    }

    #[test]
    fn handled_results_order_and_seen() {
        assert!(Handled::Error < Handled::Discarded);
        assert!(Handled::Discarded < Handled::Saved);
        assert!(Handled::Saved < Handled::Ok);
        for h in [
            Handled::Error,
            Handled::Discarded,
            Handled::Saved,
            Handled::Ok,
        ] {
            assert_eq!(h.counts_as_seen(), h >= Handled::Saved, "{h:?}");
        }
    }
}
