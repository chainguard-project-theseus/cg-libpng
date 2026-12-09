//! Chunk data the application reads back as C arrays: text, suggested
//! palettes and unknown chunks, and the policy for keeping unknown chunks.
//!
//! The C structures keep their layout. Each holds raw pointers into storage
//! the info owns, so the application can read them through `png_get_*`.
//! Creating those pointers is safe; the fence is what hands them out.
//!
//! Upstream: `png_set_text_2`, `png_set_sPLT`, `png_set_unknown_chunks` and
//! `png_set_keep_unknown_chunks` in pngset.c, `png_free_data` in png.c.

use std::ffi::{c_char, c_int};

use vstd::prelude::*;

/// The allocator refused, or a count would overflow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OutOfMemory;

verus! {

/// A block of `len` items the fence allocated through the hooks: a pointer
/// the core never reads or writes through. NULL means none.
pub struct Raw<T> {
    pub ptr: *mut T,
    pub len: usize,
}

impl<T> Clone for Raw<T> {
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        *self
    }
}

impl<T> Copy for Raw<T> {

}

impl<T> Default for Raw<T> {
    /// No block: NULL, of no items.
    fn default() -> (r: Self)
        ensures
            r.ptr == core::ptr::null_mut::<T>(),
            r.len == 0,
    {
        Raw { ptr: core::ptr::null_mut(), len: 0 }
    }
}

/// The arrays `p` names, by address: none for NULL, else its one.
pub open spec fn spec_one<T>(p: *mut T) -> Set<usize> {
    if p@.addr == 0 {
        Set::empty()
    } else {
        set![p@.addr]
    }
}

/// Whether `p` is NULL: its address is 0.
#[allow(clippy::cmp_null)]  // vstd specifies `null_mut`, not `is_null`
fn is_none<T>(p: *mut T) -> (r: bool)
    ensures
        r == (p@.addr == 0),
{
    p == core::ptr::null_mut()
}

/// A table of C structs the fence allocated through the hooks and fills
/// (design 5.5, stage 3). The core never reads or writes through its
/// pointers: it keeps the counts and decides which array goes where, and
/// the fence allocates, copies, writes and frees as each method says.
///
/// Three slots may hold an array. `ptr` is the live one, with room for
/// `cap` entries of which the first `len` are set. `retired` is the array
/// a reallocation moved the entries out of; it stays alive until the
/// setter finishes, as upstream defers freeing the old array (pngset.c,
/// "getter-to-setter aliasing"). `stale` is an array an earlier call
/// retired and a raise kept from being freed: it lives until the next call
/// is done copying, because the entries that call copies may be read from
/// it.
///
/// Verified (verus/theorems/TS1.md): the type invariant (`len <= cap`, a
/// NULL live array has no room, and the arrays held are distinct) holds of
/// every table, and each method's `ensures` says which arrays it holds
/// after: `install` adds the fresh array and gives back at most one it
/// held, each `take_*` gives back one it held, and nothing else changes
/// them. So every array the table is given is given back to be freed
/// exactly once, and only an index below `len` is an entry.
pub struct Table<T> {
    ptr: *mut T,
    len: usize,
    cap: usize,
    retired: *mut T,
    stale: *mut T,
}

/// What `Table::install` moved: the copy the fence makes into the new
/// array, and the array it frees after it.
pub struct Moved<T> {
    /// The array the entries are copied out of: the live one before, NULL
    /// when there was none.
    pub from: *mut T,
    /// How many entries to copy: the table's count, at most the new room.
    pub copy: usize,
    /// The array to free once the copy is done: NULL, or the one two
    /// reallocations back that a raise kept.
    pub free: *mut T,
}

impl<T> Default for Table<T> {
    /// No table: every array NULL, no entries, no room.
    fn default() -> (r: Self)
        ensures
            r.wf(),
            r.spec_ptr()@.addr == 0 && r.spec_retired()@.addr == 0 && r.spec_stale()@.addr == 0,
            r.spec_len() == 0 && r.spec_cap() == 0,
            r.held() == Set::<usize>::empty(),
    {
        let r = Table {
            ptr: core::ptr::null_mut(),
            len: 0,
            cap: 0,
            retired: core::ptr::null_mut(),
            stale: core::ptr::null_mut(),
        };
        proof {
            assert(r.held() =~= Set::<usize>::empty());
        }
        r
    }
}

impl<T> Table<T> {
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        self.wf()
    }

    /// The live array.
    pub closed spec fn spec_ptr(&self) -> *mut T {
        self.ptr
    }

    /// The entries set.
    pub closed spec fn spec_len(&self) -> usize {
        self.len
    }

    /// The entries the live array has room for.
    pub closed spec fn spec_cap(&self) -> usize {
        self.cap
    }

    /// The array the last reallocation moved the entries out of.
    pub closed spec fn spec_retired(&self) -> *mut T {
        self.retired
    }

    /// The array an earlier reallocation retired, kept by a raise.
    pub closed spec fn spec_stale(&self) -> *mut T {
        self.stale
    }

    /// The invariant: the count is within the room, a NULL live array has
    /// no room, and no two slots hold the same array.
    pub open spec fn wf(&self) -> bool {
        &&& self.spec_len() <= self.spec_cap()
        &&& self.spec_ptr()@.addr == 0 ==> self.spec_cap() == 0
        &&& self.spec_ptr()@.addr != 0 ==> self.spec_ptr()@.addr != self.spec_retired()@.addr
            && self.spec_ptr()@.addr != self.spec_stale()@.addr
        &&& self.spec_retired()@.addr != 0 ==> self.spec_retired()@.addr
            != self.spec_stale()@.addr
    }

    /// The arrays the table holds, by address.
    pub open spec fn held(&self) -> Set<usize> {
        spec_one(self.spec_ptr()) + spec_one(self.spec_retired()) + spec_one(self.spec_stale())
    }

    /// The live array.
    pub fn ptr(&self) -> (r: *mut T)
        ensures
            r == self.spec_ptr(),
    {
        self.ptr
    }

    /// The entries the table holds.
    pub fn len(&self) -> (r: usize)
        ensures
            r == self.spec_len(),
            r <= self.spec_cap(),
    {
        proof {
            use_type_invariant(self);
        }
        self.len
    }

    /// The entries the live array has room for.
    pub fn cap(&self) -> (r: usize)
        ensures
            r == self.spec_cap(),
    {
        self.cap
    }

    /// The array the last reallocation retired, NULL once it is freed.
    pub fn retired(&self) -> (r: *mut T)
        ensures
            r == self.spec_retired(),
    {
        self.retired
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> (r: bool)
        ensures
            r == (self.spec_len() == 0),
    {
        self.len == 0
    }

    /// Whether entry `i` is one the table holds: below the count, so in the
    /// live array's room, which is not NULL.
    pub fn has(&self, i: usize) -> (r: bool)
        ensures
            r == (i < self.spec_len()),
            r ==> i < self.spec_cap() && self.spec_ptr()@.addr != 0,
    {
        proof {
            use_type_invariant(self);
        }
        i < self.len
    }

    /// Make `new`, an array of room for `cap` entries, the live one, keeping
    /// the count. The live array before becomes `retired`; a `retired` array
    /// still held (a raise kept it from `finish`) moves to `stale`, and the
    /// one in `stale` then is given back to free. None, with nothing
    /// changed, when `new` is NULL or `cap` is below the count. The fence
    /// copies `copy` entries from `from` into `new`, then frees `free`.
    ///
    /// Premise: `new` is a block the allocator just made, so the table
    /// does not hold it.
    pub fn install(&mut self, new: *mut T, cap: usize) -> (r: Option<Moved<T>>)
        requires
            !old(self).held().contains(new@.addr),
        ensures
            final(self).wf(),
            r is None <==> (new@.addr == 0 || cap < old(self).spec_len()),
            r is None ==> *final(self) == *old(self),
            r matches Some(m) ==> {
                &&& m.from == old(self).spec_ptr()
                &&& m.copy == old(self).spec_len() && m.copy <= cap
                &&& m.from@.addr == 0 ==> m.copy == 0
                &&& final(self).spec_ptr() == new && final(self).spec_cap() == cap
                &&& final(self).spec_len() == old(self).spec_len()
                &&& final(self).spec_retired() == old(self).spec_ptr()
                &&& if old(self).spec_retired()@.addr == 0 {
                    final(self).spec_stale() == old(self).spec_stale() && m.free@.addr == 0
                } else {
                    final(self).spec_stale() == old(self).spec_retired() && m.free
                        == old(self).spec_stale()
                }
                &&& final(self).held() == old(self).held().remove(m.free@.addr).insert(new@.addr)
                &&& m.free@.addr != 0 ==> old(self).held().contains(m.free@.addr)
                    && !final(self).held().contains(m.free@.addr)
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        if is_none(new) || cap < self.len {
            return None;
        }
        let (stale, free) = if is_none(self.retired) {
            (self.stale, core::ptr::null_mut())
        } else {
            (self.retired, self.stale)
        };
        let m = Moved { from: self.ptr, copy: self.len, free };
        let ghost before = *self;
        *self = Table { ptr: new, len: self.len, cap, retired: self.ptr, stale };
        proof {
            assert(self.held() =~= before.held().remove(free@.addr).insert(new@.addr));
        }
        Some(m)
    }

    /// Room for one more entry: its index, the count before, when the
    /// count is below the room, and the count grows by one; else None and
    /// nothing changes. The fence writes the entry at that index of the
    /// live array, which is not NULL. The arrays held stay as they were.
    pub fn push(&mut self) -> (r: Option<usize>)
        ensures
            final(self).wf(),
            r == if old(self).spec_len() < old(self).spec_cap() {
                Some(old(self).spec_len())
            } else {
                None::<usize>
            },
            r is None ==> *final(self) == *old(self),
            r is Some ==> final(self).spec_len() == old(self).spec_len() + 1
                && old(self).spec_ptr()@.addr != 0,
            final(self).spec_ptr() == old(self).spec_ptr(),
            final(self).spec_cap() == old(self).spec_cap(),
            final(self).spec_retired() == old(self).spec_retired(),
            final(self).spec_stale() == old(self).spec_stale(),
    {
        proof {
            use_type_invariant(&*self);
        }
        if self.len < self.cap {
            let at = self.len;
            self.len = at + 1;
            Some(at)
        } else {
            None
        }
    }

    /// Give back `retired` to free, taken out of its slot (NULL when it
    /// holds none). The other slots and the counts stay.
    pub fn take_retired(&mut self) -> (r: *mut T)
        ensures
            final(self).wf(),
            r == old(self).spec_retired(),
            final(self).spec_retired()@.addr == 0,
            final(self).spec_ptr() == old(self).spec_ptr(),
            final(self).spec_stale() == old(self).spec_stale(),
            final(self).spec_len() == old(self).spec_len(),
            final(self).spec_cap() == old(self).spec_cap(),
            final(self).held() == old(self).held().remove(r@.addr),
            r@.addr != 0 ==> old(self).held().contains(r@.addr),
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = *self;
        let r = self.retired;
        self.retired = core::ptr::null_mut();
        proof {
            assert(self.held() =~= before.held().remove(r@.addr));
        }
        r
    }

    /// Give back `stale` to free, taken out of its slot (NULL when it holds
    /// none). The other slots and the counts stay.
    pub fn take_stale(&mut self) -> (r: *mut T)
        ensures
            final(self).wf(),
            r == old(self).spec_stale(),
            final(self).spec_stale()@.addr == 0,
            final(self).spec_ptr() == old(self).spec_ptr(),
            final(self).spec_retired() == old(self).spec_retired(),
            final(self).spec_len() == old(self).spec_len(),
            final(self).spec_cap() == old(self).spec_cap(),
            final(self).held() == old(self).held().remove(r@.addr),
            r@.addr != 0 ==> old(self).held().contains(r@.addr),
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = *self;
        let r = self.stale;
        self.stale = core::ptr::null_mut();
        proof {
            assert(self.held() =~= before.held().remove(r@.addr));
        }
        r
    }

    /// Give back the live array to free, taken out of its slot (NULL when
    /// it holds none), with the count and the room 0. The other slots stay.
    pub fn take_live(&mut self) -> (r: *mut T)
        ensures
            final(self).wf(),
            r == old(self).spec_ptr(),
            final(self).spec_ptr()@.addr == 0,
            final(self).spec_len() == 0 && final(self).spec_cap() == 0,
            final(self).spec_retired() == old(self).spec_retired(),
            final(self).spec_stale() == old(self).spec_stale(),
            final(self).held() == old(self).held().remove(r@.addr),
            r@.addr != 0 ==> old(self).held().contains(r@.addr),
    {
        proof {
            use_type_invariant(&*self);
        }
        let ghost before = *self;
        let r = self.ptr;
        *self = Table {
            ptr: core::ptr::null_mut(),
            len: 0,
            cap: 0,
            retired: self.retired,
            stale: self.stale,
        };
        proof {
            assert(self.held() =~= before.held().remove(r@.addr));
        }
        r
    }
}

/// The bytes of an array of `cap` entries of `elem` bytes each: None when
/// the product overflows.
///
/// Verified (verus/theorems/TS1.md): the exact product, refused exactly
/// when it is above `usize::MAX`.
pub fn array_bytes(cap: usize, elem: usize) -> (r: Option<usize>)
    ensures
        r == if cap * elem <= usize::MAX {
            Some((cap * elem) as usize)
        } else {
            None::<usize>
        },
{
    cap.checked_mul(elem)
}

impl<T> Raw<T> {
    /// Whether the block is NULL: none.
    ///
    /// Verified (verus/theorems/SM1.md): exactly when the pointer's address
    /// is 0.
    #[allow(clippy::cmp_null)]  // vstd specifies `null_mut`, not `is_null`
    pub fn is_null(&self) -> (r: bool)
        ensures
            r == (self.ptr@.addr == 0),
    {
        self.ptr == core::ptr::null_mut()
    }
}

} // verus!

impl<T> Raw<T> {
    pub const NONE: Raw<T> = Raw {
        ptr: std::ptr::null_mut(),
        len: 0,
    };
}

impl<T> std::fmt::Debug for Raw<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Raw({} items)",
            if self.ptr.is_null() { 0 } else { self.len }
        )
    }
}

impl<T> std::fmt::Debug for Table<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Table({} of {})", self.len, self.cap)
    }
}

verus! {

/// The count a C structure reports for `len` items: `len`, or `INT_MAX`
/// when there are more.
///
/// Verified (verus/theorems/SA1.md): `min(len, i32::MAX)` for every `len`.
pub fn c_count(len: usize) -> (r: i32)
    ensures
        0 <= r,
        r as int == if len <= i32::MAX {
            len as int
        } else {
            i32::MAX as int
        },
{
    i32::try_from(len).ok().unwrap_or(i32::MAX)
}

/// The number of items a setter reads from the caller's array of `n`:
/// none unless `n` is positive.
///
/// Verified (verus/theorems/SA1.md): `n` when it is positive, else 0.
pub fn entry_count(n: i32) -> (r: usize)
    ensures
        r as int == if n > 0 {
            n as int
        } else {
            0
        },
        r <= i32::MAX,
{
    usize::try_from(n).ok().unwrap_or(0)
}

/// What `png_free_data` frees in an array of `len` entries for `num`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FreeSlot {
    /// `num` is -1: every entry, and the array.
    All,
    /// Entry `i`'s data.
    One(usize),
    /// `num` names no entry: nothing.
    Nothing,
}

/// `png_free_data`'s choice for `num` in an array of `len` entries.
/// Upstream frees entry `num` for any `num` but -1, unchecked; an entry
/// outside the array frees nothing here.
///
/// Verified (verus/theorems/SA1.md), for every `num` and `len`: `All`
/// exactly when `num` is -1; `One(i)` exactly when `0 <= num < len`, with
/// `i == num`; else `Nothing`. So every entry freed is inside the array.
pub fn free_slot(num: i32, len: usize) -> (r: FreeSlot)
    ensures
        (r == FreeSlot::All) == (num == -1),
        (r is One) == (0 <= num && num < len),
        r matches FreeSlot::One(i) ==> i == num && i < len,
{
    if num == -1 {
        return FreeSlot::All;
    }
    match usize::try_from(num) {
        Ok(i) if i < len => FreeSlot::One(i),
        _ => FreeSlot::Nothing,
    }
}

} // verus!

// ------------------------------------------------------------------ text

verus! {

/// `png_text`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Text {
    pub compression: c_int,
    /// The padding after `compression`: always 0, so the bytes a C caller reads through `png_get_text` are defined.
    pub pad: [u8; 4],
    pub key: *mut c_char,
    pub text: *mut c_char,
    pub text_length: usize,
    pub itxt_length: usize,
    pub lang: *mut c_char,
    pub lang_key: *mut c_char,
}

impl Text {
    /// An entry with no strings: every pointer NULL, every length 0.
    fn empty() -> (r: Text)
        ensures
            r.compression == 0 && r.text_length == 0 && r.itxt_length == 0,
            r.key == core::ptr::null_mut::<c_char>() && r.text == core::ptr::null_mut::<c_char>(),
            r.lang == core::ptr::null_mut::<c_char>() && r.lang_key == core::ptr::null_mut::<
                c_char,
            >(),
    {
        Text {
            compression: 0,
            pad: [0; 4],
            key: core::ptr::null_mut(),
            text: core::ptr::null_mut(),
            text_length: 0,
            itxt_length: 0,
            lang: core::ptr::null_mut(),
            lang_key: core::ptr::null_mut(),
        }
    }
}

} // verus!

verus! {

pub const TEXT_COMPRESSION_NONE: i32 = -1;
pub const ITXT_COMPRESSION_NONE: i32 = 1;

/// `x` clamped to the `i32` range, as `i32::saturating_sub` gives it.
pub open spec fn spec_sat_i32(x: int) -> int {
    if x < i32::MIN {
        i32::MIN as int
    } else if x > i32::MAX {
        i32::MAX as int
    } else {
        x
    }
}

/// What `TextStore::reserve` does for `n` more entries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextGrow {
    /// The array has room: nothing to do.
    Room,
    /// Reallocate to this many entries.
    Grow(i32),
    /// Too many entries.
    TooMany,
}

/// `png_set_text_2`'s growth rule (pngset.c) for `have` entries in an
/// array of `max_text`: room when `n <= max_text - have`; else refused
/// when `have + n` overflows an `int`; else the capacity becomes
/// `(have + n + 8) & ~7`, or `INT_MAX` from `INT_MAX - 8`. An entry count
/// that is not an `int` is refused, as the port's `try_from` does.
pub open spec fn spec_text_grow(have: int, max_text: int, n: int) -> TextGrow {
    if have > i32::MAX {
        TextGrow::TooMany
    } else if n <= spec_sat_i32(max_text - have) {
        TextGrow::Room
    } else if have + n > i32::MAX {
        TextGrow::TooMany
    } else if have + n < i32::MAX - 8 {
        TextGrow::Grow(((have + n + 8) as i32) & !7i32)
    } else {
        TextGrow::Grow(i32::MAX)
    }
}

/// An `i32` with its low three bits cleared is the multiple of 8 at or
/// below it.
proof fn lemma_round_down_8_i32(t: i32)
    ensures
        t & !7i32 <= t,
        t <= (t & !7i32) + 7,
        (t & !7i32) % 8 == 0,
{
    assert(t & !7i32 <= t) by (bit_vector);
    assert(t - (t & !7i32) <= 7) by (bit_vector);
    assert((t & !7i32) % 8 == 0) by (bit_vector);
}

/// `TextStore::reserve`'s decision for `have` entries, a capacity of
/// `max_text` and `n` more.
///
/// Verified (verus/theorems/SG1.md): `spec_text_grow` for every input.
/// Room exactly when `n <= max_text -sat have`; refused exactly when
/// `have` or `have + n` is above `i32::MAX`; a capacity it grows to is at
/// least `have + n`, and either a multiple of 8 at most 8 above it or
/// `i32::MAX` with `have + n` within 8 of it; nothing overflows.
pub fn text_grow(have: usize, max_text: i32, n: i32) -> (r: TextGrow)
    ensures
        r == spec_text_grow(have as int, max_text as int, n as int),
        (r == TextGrow::Room) == (have <= i32::MAX && n <= spec_sat_i32(max_text - have)),
        (r == TextGrow::TooMany) == (have > i32::MAX || (n > spec_sat_i32(max_text - have)
            && have + n > i32::MAX)),
        r matches TextGrow::Grow(max) ==> have + n <= max && (if max == i32::MAX {
            have + n >= i32::MAX - 8
        } else {
            max % 8 == 0 && max <= have + n + 8 && have + n < max
        }),
        r matches TextGrow::Grow(max) ==> n > 0 ==> max > have,
{
    let have = match i32::try_from(have) {
        Ok(have) => have,
        Err(_) => return TextGrow::TooMany,
    };
    // `have` is not negative, so only a negative `max_text` can take the
    // difference out of range, below.
    let room = max_text.checked_sub(have).unwrap_or(i32::MIN);
    if n <= room {
        return TextGrow::Room;
    }
    if n > i32::MAX - have {
        return TextGrow::TooMany;
    }
    let max = have + n;
    if max < i32::MAX - 8 {
        proof {
            lemma_round_down_8_i32((max + 8) as i32);
        }
        TextGrow::Grow((max + 8) & !7)
    } else {
        TextGrow::Grow(i32::MAX)
    }
}

/// Where an entry's strings start in its buffer, `key\0 [lang\0
/// lang_key\0] text\0`, and the buffer's size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TextLayout {
    /// The bytes `build_text` reserves: every length plus 4, as upstream's
    /// `png_set_text_2` allocates.
    pub size: usize,
    /// The bytes the entry fills: the size, less the language strings and
    /// their NULs when it is not iTXt.
    pub len: usize,
    pub lang: usize,
    pub lang_key: usize,
    pub text: usize,
}

/// `build_text`'s and `TextStore::push`'s arithmetic for strings of these
/// lengths. `None` when the size overflows a `usize`.
///
/// Verified (verus/theorems/SG1.md): `Some` exactly when `key + lang +
/// lang_key + text + 4` fits a `usize`, with `size` that sum; the key
/// starts at 0, and each string that follows starts one past the previous
/// one's NUL; each string and its NUL lie within `len`, the text's NUL
/// being the last byte, and `len <= size`; nothing overflows.
pub fn text_layout(key: usize, lang: usize, lang_key: usize, text: usize, itxt: bool) -> (r:
    Option<TextLayout>)
    ensures
        r.is_some() == (key + lang + lang_key + text + 4 <= usize::MAX),
        r matches Some(l) ==> {
            &&& l.size == key + lang + lang_key + text + 4
            &&& l.len <= l.size
            &&& l.text + text + 1 == l.len
            &&& if itxt {
                &&& l.lang == key + 1
                &&& l.lang_key == l.lang + lang + 1
                &&& l.text == l.lang_key + lang_key + 1
            } else {
                l.text == key + 1
            }
        },
{
    let size = key.checked_add(text)?.checked_add(lang)?.checked_add(lang_key)?.checked_add(4)?;
    let lang_at = key + 1;
    let lang_key_at = lang_at + lang + 1;
    let text_at = if itxt {
        lang_key_at + lang_key + 1
    } else {
        key + 1
    };
    Some(TextLayout {
        size,
        len: text_at + text + 1,
        lang: lang_at,
        lang_key: lang_key_at,
        text: text_at,
    })
}

/// What `text_layout` promises for strings of these lengths.
pub open spec fn spec_text_layout(
    l: TextLayout,
    key: int,
    lang: int,
    lang_key: int,
    text: int,
    itxt: bool,
) -> bool {
    &&& l.size == key + lang + lang_key + text + 4
    &&& l.len <= l.size
    &&& l.text + text + 1 == l.len
    &&& if itxt {
        &&& l.lang == key + 1
        &&& l.lang_key == l.lang + lang + 1
        &&& l.text == l.lang_key + lang_key + 1
    } else {
        l.text == key + 1
    }
}

/// An entry's strings in its block: `key\0 [lang\0 lang_key\0] text\0`.
pub open spec fn spec_text_bytes(
    key: Seq<u8>,
    lang: Seq<u8>,
    lang_key: Seq<u8>,
    text: Seq<u8>,
    itxt: bool,
) -> Seq<u8> {
    if itxt {
        key + seq![0u8] + lang + seq![0u8] + lang_key + seq![0u8] + text + seq![0u8]
    } else {
        key + seq![0u8] + text + seq![0u8]
    }
}

/// The compression an entry is stored with: `compression`, but
/// uncompressed (of its kind) when the text is empty.
///
/// Verified (verus/theorems/SG2.md): `ITXT_COMPRESSION_NONE` for empty
/// iTXt text (`compression` above 0), `TEXT_COMPRESSION_NONE` for other
/// empty text, else `compression`.
pub fn text_compression(compression: i32, text_empty: bool) -> (r: i32)
    ensures
        r == if !text_empty {
            compression
        } else if compression > 0 {
            ITXT_COMPRESSION_NONE
        } else {
            TEXT_COMPRESSION_NONE
        },
{
    if !text_empty {
        compression
    } else if compression > 0 {
        ITXT_COMPRESSION_NONE
    } else {
        TEXT_COMPRESSION_NONE
    }
}

/// Write an entry's strings into the block the fence allocated for it (of
/// `layout.size` bytes or more), at the offsets `text_layout` gave for
/// their lengths. The language strings are written only for iTXt.
///
/// Verified (verus/theorems/SG2.md): the first `layout.len` bytes are
/// `spec_text_bytes`, upstream's layout, and nothing past them is written.
pub fn fill_text(
    layout: &TextLayout,
    out: &mut [u8],
    key: &[u8],
    lang: &[u8],
    lang_key: &[u8],
    text: &[u8],
    itxt: bool,
)
    requires
        spec_text_layout(
            *layout,
            key@.len() as int,
            if itxt {
                lang@.len() as int
            } else {
                0
            },
            if itxt {
                lang_key@.len() as int
            } else {
                0
            },
            text@.len() as int,
            itxt,
        ),
        layout.len <= old(out)@.len(),
    ensures
        final(out)@.len() == old(out)@.len(),
        final(out)@.subrange(0, layout.len as int) == spec_text_bytes(
            key@,
            lang@,
            lang_key@,
            text@,
            itxt,
        ),
        forall|j: int|
            layout.len <= j < old(out)@.len() ==> #[trigger] final(out)@[j] == old(out)@[j],
{
    let ghost o = out@;
    let _olen = out.len();
    crate::wchunk::put_bytes(out, 0, key);
    crate::wchunk::put_byte(out, key.len(), 0);
    let at = if itxt {
        crate::wchunk::put_bytes(out, layout.lang, lang);
        crate::wchunk::put_byte(out, layout.lang + lang.len(), 0);
        crate::wchunk::put_bytes(out, layout.lang_key, lang_key);
        crate::wchunk::put_byte(out, layout.lang_key + lang_key.len(), 0);
        layout.text
    } else {
        layout.text
    };
    let ghost before_text = out@;
    crate::wchunk::put_bytes(out, at, text);
    crate::wchunk::put_byte(out, at + text.len(), 0);
    proof {
        assert(out@.subrange(0, layout.len as int) =~= spec_text_bytes(
            key@,
            lang@,
            lang_key@,
            text@,
            itxt,
        ));
    }
}

} // verus!

/// The `Text` for an entry whose block, filled by `fill_text` with
/// `layout`, starts at `base`: the key, text and (for iTXt) language
/// strings point into it, and the lengths are upstream's (`text_length`
/// for tEXt and zTXt, `itxt_length` for iTXt).
pub fn text_entry(layout: &TextLayout, compression: i32, text_len: usize, base: *mut u8) -> Text {
    let at = |off: usize| -> *mut c_char { base.wrapping_add(off).cast::<c_char>() };
    // iTXt's compressions are 1 and 2, tEXt's -1 and zTXt's 0.
    let itxt = compression > 0;
    let mut t = Text::empty();
    t.compression = compression;
    t.key = at(0);
    t.text = at(layout.text);
    if itxt {
        t.lang = at(layout.lang);
        t.lang_key = at(layout.lang_key);
        t.itxt_length = text_len;
    } else {
        t.text_length = text_len;
    }
    t
}

/// `PNG_TEXT_COMPRESSION_LAST`.
pub const TEXT_COMPRESSION_LAST: i32 = 3;

verus! {

/// `png_sPLT_entry`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SpltEntry {
    pub red: u16,
    pub green: u16,
    pub blue: u16,
    pub alpha: u16,
    pub frequency: u16,
}

} // verus!

verus! {

/// `png_sPLT_t`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Splt {
    pub name: *mut c_char,
    pub depth: u8,
    /// The padding after `depth`: always 0, so the bytes a C caller reads through `png_get_sPLT` are defined.
    pub pad_depth: [u8; 7],
    pub entries: *mut SpltEntry,
    pub nentries: i32,
    /// The padding after `nentries`: always 0.
    pub pad_end: [u8; 4],
}

} // verus!

// The layouts of `png_text` and `png_sPLT_t` on the 64-bit targets cg-libpng supports: no byte of either is left to the compiler's padding, and a 32-bit build stops here, as it does at `png_unknown_chunk`.
const _: () = assert!(
    std::mem::size_of::<Text>() == 56,
    "the png_text padding is the 64-bit layout"
);
const _: () = assert!(
    std::mem::size_of::<Splt>() == 32,
    "the png_sPLT_t padding is the 64-bit layout"
);

verus! {

/// The capacity `SpltStore::reserve` and `UnknownStore::reserve` reallocate
/// to for `add` more items after `have`. `None` when that is above
/// `i32::MAX`, the largest count the C structures report.
///
/// Verified (verus/theorems/SG1.md): `Some(have + add)` exactly when
/// `have + add <= i32::MAX`, for every input, with no overflow.
pub fn array_total(have: usize, add: usize) -> (r: Option<usize>)
    ensures
        r.is_some() == (have + add <= i32::MAX),
        r matches Some(total) ==> total == have + add,
{
    let total = have.checked_add(add)?;
    if i32::try_from(total).is_err() {
        None
    } else {
        Some(total)
    }
}

/// `sizeof (png_sPLT_entry)`.
pub const SPLT_ENTRY_BYTES: usize = 10;

/// What `png_set_sPLT` makes of a palette's `nentries`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpltTable {
    /// Not positive: upstream's `png_malloc_array` fails with "internal
    /// error: array alloc".
    Internal,
    /// More bytes than a `size_t` holds: the allocation fails.
    TooBig,
    /// Copy this many entries.
    Entries(usize),
}

/// `png_malloc_array`'s checks on a palette's `nentries`, as
/// `png_set_sPLT` calls it.
///
/// Verified (verus/theorems/SA1.md), for every `nentries`: `Internal`
/// exactly when it is not positive; `TooBig` exactly when its table's
/// bytes overflow a `usize`; otherwise `Entries(nentries)`, whose table
/// of `nentries * SPLT_ENTRY_BYTES` bytes fits a `usize`.
pub fn splt_table(nentries: i32) -> (r: SpltTable)
    ensures
        (r == SpltTable::Internal) == (nentries <= 0),
        (r == SpltTable::TooBig) == (nentries > 0 && nentries * SPLT_ENTRY_BYTES > usize::MAX),
        r matches SpltTable::Entries(n) ==> n == nentries && n * SPLT_ENTRY_BYTES <= usize::MAX,
{
    let n = entry_count(nentries);
    if n == 0 {
        return SpltTable::Internal;
    }
    if n > usize::MAX / SPLT_ENTRY_BYTES {
        return SpltTable::TooBig;
    }
    SpltTable::Entries(n)
}

} // verus!

const _: () = assert!(std::mem::size_of::<SpltEntry>() == SPLT_ENTRY_BYTES);

verus! {

/// `png_unknown_chunk`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct UnknownChunk {
    pub name: [u8; 5],
    /// The padding after `name`: always 0, so the bytes a C caller reads (the read user chunk callback) are defined.
    pub pad_name: [u8; 3],
    pub data: *mut u8,
    pub size: usize,
    pub location: u8,
    /// The padding after `location`: always 0.
    pub pad_end: [u8; 7],
}

} // verus!

// The layout of `png_unknown_chunk` on the 64-bit targets cg-libpng supports (docs/design.md, support scope): no byte of it is left to the compiler's padding, and a 32-bit build stops here.
const _: () = assert!(
    std::mem::size_of::<UnknownChunk>() == 32,
    "the png_unknown_chunk padding is the 64-bit layout"
);

verus! {

pub const HAVE_IHDR: i32 = 0x01;
pub const HAVE_PLTE: i32 = 0x02;
pub const AFTER_IDAT: i32 = 0x08;

/// `check_location` (pngset.c) after its mask: of the three locations in
/// `location`, the highest, as upstream's loop clearing the lowest set bit
/// until one is left leaves it; 0 when none is set.
pub open spec fn spec_single_location(location: i32) -> i32 {
    let loc = location & (HAVE_IHDR | HAVE_PLTE | AFTER_IDAT);
    if loc & AFTER_IDAT != 0 {
        AFTER_IDAT
    } else if loc & HAVE_PLTE != 0 {
        HAVE_PLTE
    } else if loc & HAVE_IHDR != 0 {
        HAVE_IHDR
    } else {
        0
    }
}

/// The one place an unknown chunk is stored at when the application names
/// several: the highest of the three locations in `location`, as upstream
/// reduces a mask by clearing its lowest bit until one is left. 0 when none
/// of the three is set.
///
/// Verified (verus/theorems/SG1.md): `spec_single_location` for every
/// input; 0 exactly when none of the three bits is set, else one of them,
/// set in `location`, with no higher one set.
#[allow(clippy::cast_sign_loss, clippy::cast_possible_wrap)]  // casts of values in 0..=11
pub fn single_location(location: i32) -> (r: i32)
    ensures
        r == spec_single_location(location),
        (r == 0) == (location & (HAVE_IHDR | HAVE_PLTE | AFTER_IDAT) == 0),
        r != 0 ==> (r == HAVE_IHDR || r == HAVE_PLTE || r == AFTER_IDAT) && location & r == r
            && location & (HAVE_IHDR | HAVE_PLTE | AFTER_IDAT) < 2 * r,
{
    proof {
        lemma_location_mask(location);
    }
    let loc = (location & (HAVE_IHDR | HAVE_PLTE | AFTER_IDAT)) as u32;
    if loc == 0 {
        0
    } else {
        let z = loc.leading_zeros();
        proof {
            vstd::std_specs::bits::axiom_u32_leading_zeros(loc);
            lemma_highest_location(loc, z);
        }
        (1u32 << (31 - z)) as i32
    }
}

/// `location & 11` as a `u32`, and its three bits.
proof fn lemma_location_mask(location: i32)
    ensures
        HAVE_IHDR | HAVE_PLTE | AFTER_IDAT == 11i32,
        0 <= location & 11i32 <= 11,
        ((location & 11i32) as u32) & !11u32 == 0,
        ((location & 11i32) == 0) == (location & 11i32 & 8i32 == 0 && location & 11i32 & 2i32 == 0
            && location & 11i32 & 1i32 == 0),
        (((location & 11i32) as u32) & 8u32 != 0) == (location & 11i32 & 8i32 != 0),
        (((location & 11i32) as u32) & 2u32 != 0) == (location & 11i32 & 2i32 != 0),
        (((location & 11i32) as u32) & 1u32 != 0) == (location & 11i32 & 1i32 != 0),
        (location & 11i32 & 8i32 != 0) == (location & 8i32 == 8i32),
        (location & 11i32 & 2i32 != 0) == (location & 2i32 == 2i32),
        (location & 11i32 & 1i32 != 0) == (location & 1i32 == 1i32),
{
    assert(1i32 | 2i32 | 8i32 == 11i32) by (bit_vector);
    assert(0 <= location & 11i32 <= 11) by (bit_vector);
    assert(((location & 11i32) as u32) & !11u32 == 0) by (bit_vector);
    assert(((location & 11i32) == 0) == (location & 11i32 & 8i32 == 0 && location & 11i32 & 2i32
        == 0 && location & 11i32 & 1i32 == 0)) by (bit_vector);
    assert((((location & 11i32) as u32) & 8u32 != 0) == (location & 11i32 & 8i32 != 0))
        by (bit_vector);
    assert((((location & 11i32) as u32) & 2u32 != 0) == (location & 11i32 & 2i32 != 0))
        by (bit_vector);
    assert((((location & 11i32) as u32) & 1u32 != 0) == (location & 11i32 & 1i32 != 0))
        by (bit_vector);
    assert((location & 11i32 & 8i32 != 0) == (location & 8i32 == 8i32)) by (bit_vector);
    assert((location & 11i32 & 2i32 != 0) == (location & 2i32 == 2i32)) by (bit_vector);
    assert((location & 11i32 & 1i32 != 0) == (location & 1i32 == 1i32)) by (bit_vector);
}

/// The bit `u32::leading_zeros` finds in a nonzero `loc` with no bit but
/// 1, 2 and 8 set is the highest of them that is set.
proof fn lemma_highest_location(loc: u32, z: u32)
    requires
        loc != 0,
        loc & !11u32 == 0,
        z < 32,
        (loc >> sub(31u32, z)) & 1u32 != 0u32,
        loc >> sub(32u32, z) == 0,
    ensures
        ({
            let b = 1u32 << sub(31u32, z);
            &&& b == 8u32 <==> loc & 8u32 != 0
            &&& b == 2u32 <==> loc & 8u32 == 0 && loc & 2u32 != 0
            &&& b == 1u32 <==> loc & 8u32 == 0 && loc & 2u32 == 0 && loc & 1u32 != 0
            &&& b == 1u32 || b == 2u32 || b == 8u32
            &&& loc < 2 * b
        }),
{
    assert({
        let b = 1u32 << sub(31u32, z);
        &&& b == 8u32 <==> loc & 8u32 != 0
        &&& b == 2u32 <==> loc & 8u32 == 0 && loc & 2u32 != 0
        &&& b == 1u32 <==> loc & 8u32 == 0 && loc & 2u32 == 0 && loc & 1u32 != 0
        &&& b == 1u32 || b == 2u32 || b == 8u32
        &&& loc < 2u32 * b
    }) by (bit_vector)
        requires
            loc != 0,
            loc & !11u32 == 0,
            z < 32,
            (loc >> sub(31u32, z)) & 1u32 != 0u32,
            loc >> sub(32u32, z) == 0,
    ;
}

/// A stored chunk's `name`: the four bytes and a NUL.
///
/// Verified (verus/theorems/SA1.md): `name` followed by 0.
pub fn chunk_name(name: [u8; 4]) -> (r: [u8; 5])
    ensures
        r@ == name@.push(0),
{
    let r = [name[0], name[1], name[2], name[3], 0];
    assert(r@ =~= name@.push(0));
    r
}

} // verus!

verus! {

/// `check_location` (pngset.c): where `png_set_unknown_chunks` stores a
/// chunk the application placed at `location`, on a struct that reads
/// (`is_read`) or writes, in `mode`. Returns whether upstream warns "now
/// expects a valid location", and the location as a `png_byte`; 0 is
/// upstream's "invalid location" error.
///
/// Verified (verus/theorems/UL1.md): it warns exactly when `location`
/// names none of the three places and the struct writes; the location is
/// then `single_location` of the mode's three bits, and otherwise
/// `single_location(location)`.
#[allow(clippy::cast_possible_wrap, clippy::cast_sign_loss, clippy::cast_possible_truncation)]  // values in 0..=11
pub fn unknown_location(location: i32, is_read: bool, mode: u32) -> (r: (bool, u8))
    ensures
        r.0 == (spec_single_location(location) == 0 && !is_read),
        r.1 as i32 == (if r.0 {
            spec_single_location((mode & 0x0b) as i32)
        } else {
            spec_single_location(location)
        }),
{
    let named = single_location(location);
    if named == 0 && !is_read {
        let here = mode & 0x0b;
        assert(here <= 11) by (bit_vector)
            requires
                here == mode & 0x0bu32,
        ;
        let loc = single_location(here as i32);
        (true, loc as u8)
    } else {
        (false, named as u8)
    }
}

} // verus!

verus! {

pub const HANDLE_CHUNK_LAST: i32 = 4;
/// `UINT_MAX / 5`: the most entries upstream's list of 5-byte entries
/// holds.
pub const KEEP_LIST_MAX: usize = 858_993_459;
/// The number of chunks `HANDLED_CHUNKS` names.
pub const HANDLED_COUNT: usize = 21;

/// What `png_set_keep_unknown_chunks` does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeepVerdict {
    /// "invalid keep": nothing changes.
    BadKeep,
    /// A count of 0: the default is set, the list is left alone.
    Default,
    /// A positive count with no list: "no chunk list".
    NoList,
    /// The list would pass `UINT_MAX / 5` entries: "too many chunks".
    TooMany,
    /// Apply the setting to this many names: the handled chunks for a
    /// negative count, else the caller's.
    Apply(usize),
}

/// `png_set_keep_unknown_chunks`' checks (pngset.c), in its order, for a
/// list that holds `old` entries: `keep` in `0..PNG_HANDLE_CHUNK_LAST`; a
/// count of 0 sets only the default; a positive count needs a list; the
/// new names and the old entries together at most `UINT_MAX / 5`. A
/// negative count names the handled chunks. The default is set, whatever
/// follows, when `keep` is valid and the count is not positive.
pub open spec fn spec_keep_verdict(keep: i32, num: i32, has_list: bool, old: nat) -> KeepVerdict {
    if keep < 0 || keep >= HANDLE_CHUNK_LAST {
        KeepVerdict::BadKeep
    } else if num == 0 {
        KeepVerdict::Default
    } else if num > 0 && !has_list {
        KeepVerdict::NoList
    } else {
        let n: nat = if num < 0 {
            HANDLED_COUNT as nat
        } else {
            num as nat
        };
        if n + old > KEEP_LIST_MAX {
            KeepVerdict::TooMany
        } else {
            KeepVerdict::Apply(n as usize)
        }
    }
}

/// `png_set_keep_unknown_chunks`' verdict.
///
/// Verified (verus/theorems/SA1.md), for every input:
/// `spec_keep_verdict`; the names applied and the old entries together
/// are at most `UINT_MAX / 5`, so the list's 5-byte entries, and the
/// offset of each caller's name, fit a `u32` with no overflow.
pub fn keep_verdict(keep: i32, num: i32, has_list: bool, old: usize) -> (r: KeepVerdict)
    ensures
        r == spec_keep_verdict(keep, num, has_list, old as nat),
        r matches KeepVerdict::Apply(n) ==> (n + old) * 5 <= u32::MAX && (num > 0 ==> n == num)
            && (num < 0 ==> n == HANDLED_COUNT),
{
    if !(0..HANDLE_CHUNK_LAST).contains(&keep) {
        return KeepVerdict::BadKeep;
    }
    if num == 0 {
        return KeepVerdict::Default;
    }
    if num > 0 && !has_list {
        return KeepVerdict::NoList;
    }
    let n = if num < 0 {
        HANDLED_COUNT
    } else {
        entry_count(num)
    };
    if old > KEEP_LIST_MAX || n > KEEP_LIST_MAX - old {
        return KeepVerdict::TooMany;
    }
    KeepVerdict::Apply(n)
}

} // verus!

/// The chunks `png_set_keep_unknown_chunks(.., -1)` names: the ones libpng
/// handles itself.
pub const HANDLED_CHUNKS: [[u8; 4]; HANDLED_COUNT] = [
    *b"bKGD", *b"cHRM", *b"cICP", *b"cLLI", *b"eXIf", *b"gAMA", *b"hIST", *b"iCCP", *b"iTXt",
    *b"mDCV", *b"oFFs", *b"pCAL", *b"pHYs", *b"sBIT", *b"sCAL", *b"sPLT", *b"sTER", *b"sRGB",
    *b"tEXt", *b"tIME", *b"zTXt",
];

/// What the application asked for unknown chunks: a default and a list of
/// chunks with a setting of their own. The list is a block the fence
/// allocated: `count` records of five bytes, a chunk name and its setting,
/// as upstream's `chunk_list` holds them. The core never reads it; the
/// fence checks a call with `keep_verdict`.
#[derive(Debug, Default)]
pub struct KeepPolicy {
    pub default: i32,
    pub list: Raw<u8>,
    pub count: usize,
}

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// The strings of an entry read back through its `Text`, from a block
    /// filled as the fence will fill it.
    fn laid_out(
        compression: i32,
        key: &[u8],
        lang: &[u8],
        lang_key: &[u8],
        text: &[u8],
    ) -> (Text, Vec<u8>) {
        let itxt = compression > 0;
        let (lang, lang_key) = if itxt {
            (lang, lang_key)
        } else {
            (&[][..], &[][..])
        };
        let layout = text_layout(key.len(), lang.len(), lang_key.len(), text.len(), itxt).unwrap();
        let mut block = vec![0xaau8; layout.size];
        fill_text(&layout, &mut block, key, lang, lang_key, text, itxt);
        let compression = text_compression(compression, text.is_empty());
        let t = text_entry(&layout, compression, text.len(), block.as_mut_ptr());
        (t, block)
    }

    #[test]
    fn a_plain_text_entry_fills_upstreams_block() {
        let (t, block) = laid_out(-1, b"Title", b"x", b"y", b"hello");
        assert_eq!(t.compression, -1);
        // Upstream allocates every length plus 4, and fills key\0text\0.
        assert_eq!(block.len(), "Title".len() + "hello".len() + 4);
        assert_eq!(&block[..12], b"Title\0hello\0");
        assert_eq!(&block[12..], [0xaa, 0xaa]);
        assert_eq!(str_in(&block, t.key), "Title");
        assert_eq!(str_in(&block, t.text), "hello");
        assert_eq!((t.text_length, t.itxt_length), (5, 0));
        assert!(t.lang.is_null() && t.lang_key.is_null());
    }

    #[test]
    fn an_itxt_block_keeps_language_and_translated_keyword() {
        let (t, block) = laid_out(2, b"Title", b"fr", b"Titre", b"bonjour");
        assert_eq!(t.compression, 2);
        assert_eq!(block, b"Title\0fr\0Titre\0bonjour\0");
        assert_eq!(str_in(&block, t.lang), "fr");
        assert_eq!(str_in(&block, t.lang_key), "Titre");
        assert_eq!(str_in(&block, t.text), "bonjour");
        assert_eq!((t.text_length, t.itxt_length), (0, 7));
    }

    #[test]
    fn empty_strings_fill_a_block_of_nuls() {
        let (t, block) = laid_out(2, b"", b"", b"", b"");
        assert_eq!(block, [0u8; 4]);
        assert_eq!(t.compression, ITXT_COMPRESSION_NONE);
        assert_eq!((t.text_length, t.itxt_length), (0, 0));
    }

    #[test]
    fn an_empty_text_block_is_stored_uncompressed() {
        for (given, stored) in [(0, -1), (-1, -1), (1, 1), (2, 1)] {
            let (t, _) = laid_out(given, b"k", b"", b"", b"");
            assert_eq!(t.compression, stored, "{given}");
        }
        assert_eq!(text_compression(2, false), 2);
    }

    /// The NUL-terminated string at `p`, which must point into `buf`.
    fn str_in(buf: &[u8], p: *mut c_char) -> String {
        let off = (p as usize)
            .checked_sub(buf.as_ptr() as usize)
            .expect("pointer below buffer");
        assert!(off < buf.len(), "pointer past the buffer");
        let end = buf[off..].iter().position(|b| *b == 0).expect("no NUL");
        String::from_utf8_lossy(&buf[off..off + end]).into_owned()
    }

    #[test]
    fn several_locations_reduce_to_the_highest() {
        assert_eq!(single_location(0), 0);
        assert_eq!(single_location(0x04), 0); // HAVE_IDAT is not a location
        assert_eq!(single_location(HAVE_IHDR), HAVE_IHDR);
        assert_eq!(single_location(HAVE_IHDR | HAVE_PLTE), HAVE_PLTE);
        assert_eq!(single_location(HAVE_PLTE | AFTER_IDAT), AFTER_IDAT);
        assert_eq!(single_location(0xff), AFTER_IDAT);
        assert_eq!(single_location(AFTER_IDAT | 0x04), AFTER_IDAT);
    }

    /// `i32::MAX` as a count.
    const I32_MAX_COUNT: usize = 0x7fff_ffff;

    /// `png_set_text_2`'s growth rule in plain Rust, with `saturating_sub`
    /// and `try_from`, an oracle for `text_grow`.
    fn reserve_rule(have: usize, max_text: i32, n: i32) -> TextGrow {
        let Ok(have) = i32::try_from(have) else {
            return TextGrow::TooMany;
        };
        if n <= max_text.saturating_sub(have) {
            return TextGrow::Room;
        }
        if n > i32::MAX - have {
            return TextGrow::TooMany;
        }
        let max = have + n;
        TextGrow::Grow(if max < i32::MAX - 8 {
            (max + 8) & !7
        } else {
            i32::MAX
        })
    }

    #[test]
    fn text_growth_at_the_boundaries() {
        let m = i32::MAX;
        let cases = [
            // Room up to `max_text - have`, growth one past it.
            (5, 16, 11, TextGrow::Room),
            (5, 16, 12, TextGrow::Grow(24)),
            // A count that is a multiple of 8 grows to the next one.
            (0, 0, 8, TextGrow::Grow(16)),
            (0, 0, 1, TextGrow::Grow(8)),
            // `n` at `i32::MAX - have` is the last count that fits.
            (5, 0, m - 5, TextGrow::Grow(m)),
            (5, 0, m - 4, TextGrow::TooMany),
            (0, 0, m, TextGrow::Grow(m)),
            // Rounding stops below `i32::MAX - 8`.
            (0, 0, m - 9, TextGrow::Grow(m - 7)),
            (0, 0, m - 8, TextGrow::Grow(m)),
            (1, 0, m - 10, TextGrow::Grow(m - 7)),
            // A full array at `i32::MAX` has no room and cannot grow.
            (I32_MAX_COUNT, m, 1, TextGrow::TooMany),
            (I32_MAX_COUNT, m, 0, TextGrow::Room),
            // A negative difference saturates as `saturating_sub` does.
            (1, i32::MIN, i32::MIN, TextGrow::Room),
        ];
        for (have, max_text, n, want) in cases {
            assert_eq!(text_grow(have, max_text, n), want, "{have} {max_text} {n}");
            assert_eq!(
                reserve_rule(have, max_text, n),
                want,
                "{have} {max_text} {n}"
            );
        }
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn text_growth_refuses_a_count_above_i32() {
        let have = I32_MAX_COUNT + 1;
        assert_eq!(text_grow(have, i32::MAX, 1), TextGrow::TooMany);
        assert_eq!(text_grow(have, i32::MAX, -1), TextGrow::TooMany);
    }

    #[test]
    fn text_growth_matches_the_c_rule() {
        let m = i32::MAX;
        let edges = [
            i32::MIN,
            i32::MIN + 1,
            -9,
            -8,
            -1,
            0,
            1,
            7,
            8,
            9,
            m - 9,
            m - 8,
            m - 1,
            m,
        ];
        for have in [
            0usize,
            1,
            7,
            8,
            9,
            I32_MAX_COUNT - 9,
            I32_MAX_COUNT - 8,
            I32_MAX_COUNT,
        ] {
            for max_text in edges {
                for n in edges {
                    assert_eq!(
                        text_grow(have, max_text, n),
                        reserve_rule(have, max_text, n),
                        "{have} {max_text} {n}"
                    );
                }
            }
        }
    }

    #[test]
    fn text_layout_offsets_and_sizes() {
        let plain = text_layout(5, 0, 0, 3, false).unwrap();
        assert_eq!((plain.size, plain.len, plain.text), (12, 10, 6));
        let itxt = text_layout(5, 2, 4, 3, true).unwrap();
        assert_eq!(
            (itxt.size, itxt.len, itxt.lang, itxt.lang_key, itxt.text),
            (18, 18, 6, 9, 14)
        );
        // Empty strings: four NULs.
        let empty = text_layout(0, 0, 0, 0, true).unwrap();
        assert_eq!(
            (
                empty.size,
                empty.len,
                empty.lang,
                empty.lang_key,
                empty.text
            ),
            (4, 4, 1, 2, 3)
        );
        let empty = text_layout(0, 0, 0, 0, false).unwrap();
        assert_eq!((empty.size, empty.len, empty.text), (4, 2, 1));
        // The largest size that fits, and one past it.
        assert_eq!(
            text_layout(usize::MAX - 4, 0, 0, 0, false).map(|l| l.size),
            Some(usize::MAX)
        );
        assert_eq!(text_layout(usize::MAX - 3, 0, 0, 0, false), None);
        assert_eq!(
            text_layout(1, 1, 1, usize::MAX - 7, true).map(|l| l.size),
            Some(usize::MAX)
        );
        assert_eq!(text_layout(1, 1, 1, usize::MAX - 6, true), None);
        assert_eq!(text_layout(usize::MAX, usize::MAX, 0, 0, true), None);
    }

    #[test]
    fn array_totals_stop_at_i32_max() {
        let m = I32_MAX_COUNT;
        assert_eq!(array_total(0, 0), Some(0));
        assert_eq!(array_total(m - 1, 1), Some(m));
        assert_eq!(array_total(m, 1), None);
        assert_eq!(array_total(1, m), None);
        assert_eq!(array_total(usize::MAX, 1), None);
        assert_eq!(array_total(usize::MAX, usize::MAX), None);
    }

    #[test]
    fn single_location_matches_the_highest_bit() {
        let mask = HAVE_IHDR | HAVE_PLTE | AFTER_IDAT;
        let mut values: Vec<i32> = (-256..=256).collect();
        values.extend([i32::MIN, i32::MIN + 1, i32::MAX - 1, i32::MAX]);
        for location in values {
            let want = (location & mask).checked_ilog2().map_or(0, |bit| 1 << bit);
            assert_eq!(single_location(location), want, "{location}");
        }
    }

    /// pngset.c's `check_location`, as upstream writes it: the mask, the
    /// fallback to the mode on a write struct with its warning, then the
    /// loop clearing the lowest bit.
    #[test]
    fn unknown_location_is_check_location() {
        let upstream = |location: i32, is_read: bool, mode: u32| {
            let mask = HAVE_IHDR | HAVE_PLTE | AFTER_IDAT;
            let mut loc = location & mask;
            let mut warn = false;
            if loc == 0 && !is_read {
                warn = true;
                loc = i32::try_from(mode & 0x0b).unwrap();
            }
            while loc != loc.isolate_lowest_one() {
                loc &= !loc.isolate_lowest_one();
            }
            (warn, u8::try_from(loc).unwrap())
        };
        for location in (-20..=20).chain([i32::MIN, i32::MAX, 0x100, 0x104]) {
            for is_read in [false, true] {
                for mode in (0..=16).chain([0x2000, 0x200b, u32::MAX]) {
                    assert_eq!(
                        unknown_location(location, is_read, mode),
                        upstream(location, is_read, mode),
                        "{location} {is_read} {mode}"
                    );
                }
            }
        }
    }

    #[test]
    fn keep_verdict_follows_upstreams_order_and_limit() {
        let max = KEEP_LIST_MAX;
        let n = |v: i32| usize::try_from(v).unwrap();
        let cases = [
            // An invalid keep is refused before anything else.
            (-1, 0, false, 0, KeepVerdict::BadKeep),
            (4, -1, false, max, KeepVerdict::BadKeep),
            (i32::MIN, 1, true, 0, KeepVerdict::BadKeep),
            (0, 0, false, max, KeepVerdict::Default),
            (3, 0, true, 0, KeepVerdict::Default),
            (1, 1, false, 0, KeepVerdict::NoList),
            (1, i32::MAX, false, max, KeepVerdict::NoList),
            (1, -1, false, 0, KeepVerdict::Apply(HANDLED_COUNT)),
            (
                1,
                i32::MIN,
                false,
                max - 21,
                KeepVerdict::Apply(HANDLED_COUNT),
            ),
            (1, -1, false, max - 20, KeepVerdict::TooMany),
            (1, 1, true, 0, KeepVerdict::Apply(1)),
            (2, 858_993_459, true, 0, KeepVerdict::Apply(max)),
            (2, 858_993_460, true, 0, KeepVerdict::TooMany),
            (2, i32::MAX, true, 0, KeepVerdict::TooMany),
            (2, 5, true, max - 5, KeepVerdict::Apply(5)),
            (2, 5, true, max - 4, KeepVerdict::TooMany),
            (2, 1, true, usize::MAX, KeepVerdict::TooMany),
        ];
        for (keep, num, has_list, old, want) in cases {
            let got = keep_verdict(keep, num, has_list, old);
            assert_eq!(got, want, "{keep} {num} {has_list} {old}");
            if let KeepVerdict::Apply(applied) = got {
                assert!((applied + old) * 5 <= 0xffff_ffff);
                if num > 0 {
                    assert_eq!(applied, n(num));
                }
            }
        }
        assert_eq!(max * 5, 0xffff_ffff);
    }

    #[test]
    fn counts_and_slots_at_their_edges() {
        let m = I32_MAX_COUNT;
        assert_eq!(c_count(0), 0);
        assert_eq!(c_count(1), 1);
        assert_eq!(c_count(m), i32::MAX);
        assert_eq!(c_count(m + 1), i32::MAX);
        assert_eq!(c_count(usize::MAX), i32::MAX);
        for (n, want) in [(i32::MIN, 0), (-1, 0), (0, 0), (1, 1), (i32::MAX, m)] {
            assert_eq!(entry_count(n), want, "{n}");
        }
        for (num, len, want) in [
            (-1, 0, FreeSlot::All),
            (-1, 5, FreeSlot::All),
            (-2, 5, FreeSlot::Nothing),
            (i32::MIN, 5, FreeSlot::Nothing),
            (0, 5, FreeSlot::One(0)),
            (4, 5, FreeSlot::One(4)),
            (5, 5, FreeSlot::Nothing),
            (0, 0, FreeSlot::Nothing),
            (i32::MAX, m, FreeSlot::Nothing),
            (i32::MAX, m + 1, FreeSlot::One(m)),
        ] {
            assert_eq!(free_slot(num, len), want, "{num} {len}");
        }
        assert_eq!(splt_table(i32::MIN), SpltTable::Internal);
        assert_eq!(splt_table(-1), SpltTable::Internal);
        assert_eq!(splt_table(0), SpltTable::Internal);
        assert_eq!(splt_table(1), SpltTable::Entries(1));
        #[cfg(target_pointer_width = "64")]
        assert_eq!(splt_table(i32::MAX), SpltTable::Entries(m));
        assert_eq!(chunk_name(*b"vpAg"), *b"vpAg\0");
    }

    /// The fence's slots before TS1, as `tables.rs` moved them: the oracle
    /// `Table` is checked against.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    struct Slots {
        ptr: usize,
        len: usize,
        cap: usize,
        retired: usize,
        stale: usize,
    }

    impl Slots {
        fn of(t: &Table<u8>) -> Slots {
            Slots {
                ptr: t.ptr() as usize,
                len: t.len(),
                cap: t.cap(),
                retired: t.retired() as usize,
                stale: t.stale as usize,
            }
        }

        /// The old `grow` after its allocation: the array it freed.
        fn grow(&mut self, new: usize, cap: usize) -> usize {
            let older = if self.retired == 0 {
                0
            } else {
                std::mem::replace(&mut self.stale, self.retired)
            };
            self.retired = self.ptr;
            self.ptr = new;
            self.cap = cap;
            older
        }

        /// The old `finish`: retired, then stale.
        fn finish(&mut self) -> [usize; 2] {
            [
                std::mem::take(&mut self.retired),
                std::mem::take(&mut self.stale),
            ]
        }

        /// The old free of the whole table: live, retired, stale.
        fn free_all(&mut self) -> [usize; 3] {
            let ptr = std::mem::take(&mut self.ptr);
            self.len = 0;
            self.cap = 0;
            let [retired, stale] = self.finish();
            [ptr, retired, stale]
        }
    }

    /// Frees the fence would make, by address, with NULL dropped.
    fn freed(ledger: &mut Vec<usize>, made: &[usize], a: *mut u8) {
        let a = a as usize;
        if a != 0 {
            assert!(made.contains(&a), "{a:#x} was never made");
            assert!(!ledger.contains(&a), "{a:#x} freed twice");
            ledger.push(a);
        }
    }

    #[test]
    fn a_tables_arrays_are_each_given_back_once_as_the_fence_moved_them() {
        // Addresses only: nothing is read or written through them.
        let mut arena = vec![0u8; 4096];
        let base = arena.as_mut_ptr();
        let mut next = 0usize;
        let mut seed = 0x2545_f491_u32;
        let mut roll = |n: u32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
            (seed >> 16) % n
        };
        // Grows that gave back an array two raises old.
        let mut two_back = 0;
        for _run in 0..40 {
            let mut t = Table::<u8>::default();
            let mut old = Slots::default();
            let (mut made, mut ledger) = (Vec::new(), Vec::new());
            for _ in 0..60 {
                match roll(5) {
                    // A grow: the fresh block, room for up to 3 more.
                    0 | 1 => {
                        next += 1;
                        let new = base.wrapping_add(next % 4096);
                        made.push(new as usize);
                        let cap = t.len() + roll(4) as usize;
                        let m = t.install(new, cap).expect("a fresh block and room");
                        assert_eq!((m.from as usize, m.copy), (old.ptr, old.len));
                        assert!(m.copy <= cap);
                        let older = old.grow(new as usize, cap);
                        assert_eq!(m.free as usize, older);
                        two_back += usize::from(!m.free.is_null());
                        freed(&mut ledger, &made, m.free);
                    }
                    2 => {
                        let at = t.push();
                        if old.len < old.cap {
                            assert_eq!(at, Some(old.len));
                            old.len += 1;
                        } else {
                            assert_eq!(at, None);
                        }
                    }
                    // A finish; a raise before it is a run without one,
                    // and a `free_fn` that raises on the first array stops
                    // it there, with `stale` still held.
                    3 if roll(3) == 0 => {
                        let a = std::mem::take(&mut old.retired);
                        let r = t.take_retired();
                        assert_eq!(r as usize, a);
                        freed(&mut ledger, &made, r);
                    }
                    3 => {
                        let [a, b] = old.finish();
                        let r = t.take_retired();
                        assert_eq!(r as usize, a);
                        freed(&mut ledger, &made, r);
                        let r = t.take_stale();
                        assert_eq!(r as usize, b);
                        freed(&mut ledger, &made, r);
                    }
                    _ => {
                        if roll(4) == 0 {
                            let [a, b, c] = old.free_all();
                            for (r, a) in [(t.take_live(), a), (t.take_retired(), b)] {
                                assert_eq!(r as usize, a);
                                freed(&mut ledger, &made, r);
                            }
                            let r = t.take_stale();
                            assert_eq!(r as usize, c);
                            freed(&mut ledger, &made, r);
                        }
                    }
                }
                assert_eq!(Slots::of(&t), old);
                assert!(t.len() <= t.cap());
                assert!((0..t.len() + 2).all(|i| t.has(i) == (i < t.len())));
            }
            // The destroy: every array made is given back exactly once.
            freed(&mut ledger, &made, t.take_live());
            freed(&mut ledger, &made, t.take_retired());
            freed(&mut ledger, &made, t.take_stale());
            assert!(t.take_live().is_null() && t.take_retired().is_null());
            assert!(t.take_stale().is_null() && t.is_empty() && t.cap() == 0);
            ledger.sort_unstable();
            made.sort_unstable();
            assert_eq!(ledger, made);
        }
        assert!(two_back > 0, "no grow gave back a stale array");
        drop(arena);
    }

    #[test]
    fn a_table_refuses_a_null_array_or_less_room_than_its_count() {
        let mut arena = [0u8; 4];
        let base = arena.as_mut_ptr();
        let mut t = Table::<u8>::default();
        assert!(t.install(std::ptr::null_mut(), 4).is_none());
        assert_eq!(t.push(), None);
        let m = t.install(base, 2).unwrap();
        assert!(m.from.is_null() && m.copy == 0 && m.free.is_null());
        assert_eq!((t.push(), t.push(), t.push()), (Some(0), Some(1), None));
        assert!(t.install(base.wrapping_add(1), 1).is_none());
        assert_eq!((t.ptr(), t.len(), t.cap()), (base, 2, 2));
        assert!(t.has(1) && !t.has(2));
        assert_eq!(array_bytes(usize::MAX, 2), None);
        assert_eq!(array_bytes(usize::MAX / 7, 7), Some(usize::MAX / 7 * 7));
        assert_eq!(array_bytes(0, usize::MAX), Some(0));
    }
}
