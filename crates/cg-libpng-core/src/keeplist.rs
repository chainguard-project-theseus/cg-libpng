//! The records of the unknown-chunk keep list: five bytes each, a chunk
//! name and its setting, in one flat block as upstream's `chunk_list` is.
//! Upstream: `add_one_chunk` and the removal of default entries in
//! `png_set_keep_unknown_chunks` (pngset.c), and the search of
//! `png_handle_as_unknown` (png.c).
//!
//! Every function in this file is verified (verus/theorems/KL1.md and
//! KM1.md). The fence allocates the block, copies the old records into it
//! and hands over the caller's names as a slice; `merge` does the rest.

use vstd::prelude::*;

verus! {

/// The bytes of one record: the four bytes of a chunk name, then its
/// setting.
pub const RECORD: usize = 5;

/// The records of a list of `len` bytes that a search of `count` records
/// looks at: `count`, but no more than the whole records the bytes hold.
pub open spec fn spec_searched(len: int, count: int) -> int {
    if count <= len / 5 {
        count
    } else {
        len / 5
    }
}

/// Whether record `i` of `list` names `name`.
pub open spec fn spec_names(list: Seq<u8>, i: int, name: [u8; 4]) -> bool {
    list[5 * i] == name@[0] && list[5 * i + 1] == name@[1] && list[5 * i + 2] == name@[2]
        && list[5 * i + 3] == name@[3]
}

/// The first record from `i` to `n` (not included) that names `name`.
pub open spec fn spec_find_from(list: Seq<u8>, i: int, n: int, name: [u8; 4]) -> Option<int>
    decreases n - i,
{
    if i < 0 || i >= n {
        None
    } else if spec_names(list, i, name) {
        Some(i)
    } else {
        spec_find_from(list, i + 1, n, name)
    }
}

/// The first record `find` returns lies in the range and names `name`, and
/// no record before it does.
pub proof fn lemma_find_from(list: Seq<u8>, i: int, n: int, name: [u8; 4])
    requires
        0 <= i,
    ensures
        spec_find_from(list, i, n, name) matches Some(k) ==> i <= k < n && spec_names(list, k, name),
        spec_find_from(list, i, n, name) is None ==> forall|j: int|
            i <= j < n ==> !#[trigger] spec_names(list, j, name),
    decreases n - i,
{
    if i < n && !spec_names(list, i, name) {
        lemma_find_from(list, i + 1, n, name);
    }
}

/// The first of the first `count` records of `list` that names `name`
/// (records past the end of `list` are not searched).
///
/// Verified (verus/theorems/KL1.md): exactly `spec_find_from` over
/// `spec_searched` records.
#[inline]
pub fn find(list: &[u8], count: usize, name: [u8; 4]) -> (r: Option<usize>)
    ensures
        r is None <==> spec_find_from(
            list@,
            0,
            spec_searched(list@.len() as int, count as int),
            name,
        ) is None,
        r matches Some(i) ==> spec_find_from(
            list@,
            0,
            spec_searched(list@.len() as int, count as int),
            name,
        ) == Some(i as int),
        r matches Some(i) ==> i < count && 5 * i + 5 <= list@.len(),
{
    let whole = list.len() / RECORD;
    let n = if count <= whole {
        count
    } else {
        whole
    };
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == spec_searched(list@.len() as int, count as int),
            5 * n <= list@.len(),
            spec_find_from(list@, 0, n as int, name) == spec_find_from(list@, i as int, n as int, name),
        decreases n - i,
    {
        let at = 5 * i;
        if list[at] == name[0] && list[at + 1] == name[1] && list[at + 2] == name[2] && list[at
            + 3] == name[3] {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The setting of the first record among the first `count` that names
/// `name`, if one does: what `png_handle_as_unknown` finds.
///
/// Verified (verus/theorems/KL1.md): the setting byte of `find`'s record,
/// or `None` when `find` finds none.
#[inline]
pub fn setting_of(list: &[u8], count: usize, name: [u8; 4]) -> (r: Option<u8>)
    ensures
        r is None <==> spec_find_from(
            list@,
            0,
            spec_searched(list@.len() as int, count as int),
            name,
        ) is None,
        r matches Some(s) ==> (spec_find_from(
            list@,
            0,
            spec_searched(list@.len() as int, count as int),
            name,
        ) matches Some(i) && s == list@[5 * i + 4]),
{
    let found = find(list, count, name);
    match found {
        Some(i) => {
            assert(i < count);
            assert(5 * i + 5 <= list@.len());
            assert(list@.len() == list.len());
            let at = 5 * i;
            proof {
                lemma_find_from(list@, 0, spec_searched(list@.len() as int, count as int), name);
            }
            Some(list[at + 4])
        },
        None => None,
    }
}

/// `add_one_chunk`: the first `count` records with `name` set to
/// `setting`. A record that names it gets the setting; with none, a
/// setting other than the default (0) is appended as record `count`, and
/// the default is not.
///
/// Verified (verus/theorems/KL1.md): exactly that, with every other byte of
/// `list` unchanged, and the count of records it returns.
pub fn apply(list: &mut [u8], count: usize, name: [u8; 4], setting: u8) -> (r: usize)
    requires
        5 * count <= old(list)@.len(),
        setting != 0 ==> 5 * (count + 1) <= old(list)@.len(),
    ensures
        final(list)@.len() == old(list)@.len(),
        spec_find_from(old(list)@, 0, count as int, name) matches Some(i) ==> r == count
            && final(list)@ == old(list)@.update(5 * i + 4, setting),
        spec_find_from(old(list)@, 0, count as int, name) is None && setting != 0 ==> r == count
            + 1 && final(list)@ == old(list)@.update(5 * count, name@[0]).update(
            5 * count + 1,
            name@[1],
        ).update(5 * count + 2, name@[2]).update(5 * count + 3, name@[3]).update(
            5 * count + 4,
            setting,
        ),
        spec_find_from(old(list)@, 0, count as int, name) is None && setting == 0 ==> r == count
            && final(list)@ == old(list)@,
{
    assert(spec_searched(list@.len() as int, count as int) == count as int);
    match find(list, count, name) {
        Some(i) => {
            proof {
                lemma_find_from(list@, 0, count as int, name);
            }
            assert(list@.len() == list.len());
            let at = 5 * i;
            list[at + 4] = setting;
            count
        },
        None => {
            if setting == 0 {
                return count;
            }
            let at = 5 * count;
            list[at] = name[0];
            list[at + 1] = name[1];
            list[at + 2] = name[2];
            list[at + 3] = name[3];
            list[at + 4] = setting;
            count + 1
        },
    }
}

/// How many of the first `n` records of `list` have a setting other than
/// the default (0).
pub open spec fn spec_kept(list: Seq<u8>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        spec_kept(list, n - 1) + if list[5 * (n - 1) + 4] != 0 {
            1int
        } else {
            0int
        }
    }
}

/// `spec_kept` grows with `n`, by at most one a record.
pub proof fn lemma_kept_mono(list: Seq<u8>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        spec_kept(list, a) <= spec_kept(list, b),
        spec_kept(list, b) - spec_kept(list, a) <= b - a,
    decreases b - a,
{
    if a < b {
        lemma_kept_mono(list, a, b - 1);
    }
}

/// The removal of default entries in `png_set_keep_unknown_chunks`: the
/// first `count` records whose setting is not 0 move to the front, in
/// order, and the result is how many there are.
///
/// Verified (verus/theorems/KL1.md): the result is `spec_kept`; record `i`
/// kept lands at record `spec_kept(old, i)`, the number kept before it;
/// every byte from the result's records on is unchanged.
pub fn compact(list: &mut [u8], count: usize) -> (r: usize)
    requires
        5 * count <= old(list)@.len(),
    ensures
        final(list)@.len() == old(list)@.len(),
        r == spec_kept(old(list)@, count as int),
        r <= count,
        forall|i: int, b: int|
            0 <= i < count && old(list)@[5 * i + 4] != 0 && 0 <= b < 5 ==> final(list)@[5
                * spec_kept(old(list)@, i) + b] == #[trigger] old(list)@[5 * i + b],
        forall|j: int| 5 * r <= j < old(list)@.len() ==> #[trigger] final(list)@[j] == old(list)@[j],
{
    let ghost orig = list@;
    assert(list@.len() == list.len());
    let mut kept: usize = 0;
    let mut i: usize = 0;
    while i < count
        invariant
            i <= count,
            5 * count <= orig.len(),
            orig.len() <= usize::MAX,
            list@.len() == orig.len(),
            kept == spec_kept(orig, i as int),
            kept <= i,
            forall|j: int| 5 * kept <= j < orig.len() ==> #[trigger] list@[j] == orig[j],
            forall|k: int, b: int|
                0 <= k < i && orig[5 * k + 4] != 0 && 0 <= b < 5 ==> list@[5 * spec_kept(orig, k)
                    + b] == #[trigger] orig[5 * k + b],
        decreases count - i,
    {
        let at = 5 * i;
        proof {
            lemma_kept_mono(orig, i as int, i as int + 1);
        }
        if list[at + 4] != 0 {
            let dst = 5 * kept;
            let ghost before = list@;
            list.copy_within(at..at + 5, dst);
            proof {
                assert forall|k: int, b: int|
                    0 <= k < i + 1 && orig[5 * k + 4] != 0 && 0 <= b < 5 implies list@[5
                        * spec_kept(orig, k) + b] == #[trigger] orig[5 * k + b] by {
                    if k < i {
                        lemma_kept_mono(orig, k + 1, i as int);
                        lemma_kept_mono(orig, 0, k);
                        assert(spec_kept(orig, k + 1) == spec_kept(orig, k) + 1);
                        assert(before[5 * spec_kept(orig, k) + b] == orig[5 * k + b]);
                        assert(5 * spec_kept(orig, k) + b < dst);
                        assert(list@[5 * spec_kept(orig, k) + b] == before[5 * spec_kept(orig, k)
                            + b]);
                    } else {
                        assert(k == i);
                        assert(before[at + b] == orig[at + b]);
                        assert(list@[dst + b] == before[at + b]);
                    }
                }
                assert forall|j: int| 5 * (kept + 1) <= j < orig.len() implies #[trigger] list@[j]
                    == orig[j] by {
                    assert(list@[j] == before[j]);
                }
            }
            kept += 1;
        }
        i += 1;
    }
    kept
}

/// The bytes of a list of `old + given` records, when that fits a `usize`.
///
/// Verified (verus/theorems/KM1.md): exactly `(old + given) * 5` when it
/// fits, else `None`.
pub fn list_bytes(old: usize, given: usize) -> (r: Option<usize>)
    ensures
        r == if (old + given) * 5 <= usize::MAX {
            Some(((old + given) * 5) as usize)
        } else {
            None::<usize>
        },
{
    match old.checked_add(given) {
        Some(n) => n.checked_mul(RECORD),
        None => None,
    }
}

/// Whether a merge of `given` names into the first `count` records of a
/// list of `len` bytes has its room: the records are in the list, and a
/// setting other than the default has a record free for each name.
pub open spec fn spec_merge_fits(len: int, count: int, given: int, setting: u8) -> bool {
    count <= len / 5 && (setting == 0 || given <= len / 5 - count)
}

/// `png_set_keep_unknown_chunks`' loop: each of `given` names, name `i` the
/// four bytes at `names[i * stride..]`, set to `setting` in the first
/// `count` records of `list` (`apply`), then the default records removed
/// (`compact`). The result is the count of records left.
///
/// Verified (verus/theorems/KM1.md), for every argument: `apply`'s and
/// `compact`'s `requires` hold at each call; the list keeps its length;
/// the records left fit it, are at most `count + given`, and at most
/// `count` for the default. Without the room (`spec_merge_fits`) nothing
/// changes and the result is `count` clamped to the whole records. A name
/// that runs past `names` ends the names.
pub fn merge(
    list: &mut [u8],
    count: usize,
    names: &[u8],
    stride: usize,
    given: usize,
    setting: u8,
) -> (r: usize)
    ensures
        final(list)@.len() == old(list)@.len(),
        5 * r <= old(list)@.len(),
        spec_merge_fits(old(list)@.len() as int, count as int, given as int, setting) ==> r
            <= count + given && (setting == 0 ==> r <= count),
        !spec_merge_fits(old(list)@.len() as int, count as int, given as int, setting) ==> final(list)@
            == old(list)@ && r == spec_searched(old(list)@.len() as int, count as int),
{
    let whole = list.len() / RECORD;
    if count > whole || (setting != 0 && given > whole - count) {
        return if count < whole {
            count
        } else {
            whole
        };
    }
    let ghost len = list@.len();
    let mut c = count;
    let mut i: usize = 0;
    let mut at: usize = 0;
    while i < given
        invariant
            list@.len() == len,
            whole == len / 5,
            count <= whole,
            setting != 0 ==> given <= whole - count,
            i <= given,
            count <= c <= count + i,
            setting == 0 ==> c == count,
        decreases given - i,
    {
        if at > names.len() || names.len() - at < 4 {
            break;
        }
        let name = [names[at], names[at + 1], names[at + 2], names[at + 3]];
        c = apply(list, c, name, setting);
        i += 1;
        match at.checked_add(stride) {
            Some(n) => at = n,
            None => break,
        }
    }
    compact(list, c)
}

} // verus!

#[cfg(test)]
#[allow(clippy::disallowed_types)]
mod tests {
    use super::*;

    fn list(records: &[(&[u8; 4], u8)], room: usize) -> Vec<u8> {
        let mut v: Vec<u8> = records
            .iter()
            .flat_map(|(n, s)| [n[0], n[1], n[2], n[3], *s])
            .collect();
        v.resize(v.len() + room * RECORD, 0xee);
        v
    }

    #[test]
    fn find_takes_the_first_record_in_range() {
        let l = list(&[(b"vpAg", 1), (b"sTER", 2), (b"vpAg", 3)], 0);
        assert_eq!(find(&l, 3, *b"vpAg"), Some(0));
        assert_eq!(find(&l, 3, *b"sTER"), Some(1));
        assert_eq!(find(&l, 1, *b"sTER"), None);
        assert_eq!(find(&l, 3, *b"vpAh"), None);
        assert_eq!(find(&l, 3, *b"wpAg"), None);
        assert_eq!(find(&l, 3, *b"vqAg"), None);
        assert_eq!(find(&l, 3, *b"vpBg"), None);
        // A count beyond the block searches only its whole records.
        assert_eq!(find(&l, 99, *b"sTER"), Some(1));
        assert_eq!(find(&l[..9], 99, *b"sTER"), None);
        assert_eq!(find(&[], 4, *b"IDAT"), None);
    }

    #[test]
    fn setting_of_reads_the_found_record() {
        let l = list(&[(b"vpAg", 1), (b"sTER", 2)], 0);
        assert_eq!(setting_of(&l, 2, *b"sTER"), Some(2));
        assert_eq!(setting_of(&l, 2, *b"vpAg"), Some(1));
        assert_eq!(setting_of(&l, 1, *b"sTER"), None);
    }

    #[test]
    fn apply_sets_appends_or_leaves_alone() {
        let mut l = list(&[(b"vpAg", 1), (b"sTER", 2)], 1);
        assert_eq!(apply(&mut l, 2, *b"sTER", 3), 2);
        assert_eq!(l, list(&[(b"vpAg", 1), (b"sTER", 3)], 1));
        assert_eq!(apply(&mut l, 2, *b"vpAg", 0), 2);
        assert_eq!(l, list(&[(b"vpAg", 0), (b"sTER", 3)], 1));
        assert_eq!(apply(&mut l, 2, *b"IDAT", 0), 2);
        assert_eq!(l, list(&[(b"vpAg", 0), (b"sTER", 3)], 1));
        assert_eq!(apply(&mut l, 2, *b"IDAT", 2), 3);
        assert_eq!(l, list(&[(b"vpAg", 0), (b"sTER", 3), (b"IDAT", 2)], 0));
    }

    #[test]
    fn compact_keeps_the_set_records_in_order() {
        let mut l = list(&[(b"aaaa", 0), (b"bbbb", 1), (b"cccc", 0), (b"dddd", 3)], 0);
        assert_eq!(compact(&mut l, 4), 2);
        assert_eq!(&l[..10], &list(&[(b"bbbb", 1), (b"dddd", 3)], 0)[..]);
        assert_eq!(&l[10..], &list(&[(b"cccc", 0), (b"dddd", 3)], 0)[..]);

        let mut l = list(&[(b"aaaa", 2), (b"bbbb", 1)], 1);
        let before = l.clone();
        assert_eq!(compact(&mut l, 2), 2);
        assert_eq!(l, before);

        let mut l = list(&[(b"aaaa", 0), (b"bbbb", 0)], 0);
        assert_eq!(compact(&mut l, 2), 0);
        assert_eq!(compact(&mut l, 0), 0);
        // Records past `count` are not looked at.
        let mut l = list(&[(b"aaaa", 0), (b"bbbb", 1)], 0);
        assert_eq!(compact(&mut l, 1), 0);
        assert_eq!(l, list(&[(b"aaaa", 0), (b"bbbb", 1)], 0));
    }

    /// The fence's earlier loop in `png_set_keep_unknown_chunks`.
    fn earlier(list: &mut [u8], count: usize, names: &[[u8; 4]], setting: u8) -> usize {
        let mut count = count;
        for name in names {
            count = apply(list, count, *name, setting);
        }
        compact(list, count)
    }

    #[test]
    fn merge_is_the_fences_loop() {
        let olds: [&[(&[u8; 4], u8)]; 4] = [
            &[],
            &[(b"aaaa", 1)],
            &[(b"aaaa", 2), (b"bbbb", 0), (b"cccc", 3)],
            &[(b"bbbb", 0), (b"dddd", 1)],
        ];
        let given: [&[[u8; 4]]; 4] = [
            &[],
            &[*b"aaaa"],
            &[*b"bbbb", *b"eeee", *b"bbbb"],
            &[*b"cccc", *b"aaaa", *b"ffff", *b"dddd", *b"gggg"],
        ];
        for old in olds {
            for names in given {
                for setting in 0..4u8 {
                    for stride in [4, 5] {
                        // As the fence passes them: records of `stride`
                        // bytes, the last one's fifth byte not there.
                        let mut flat = Vec::new();
                        for n in names {
                            flat.extend_from_slice(n);
                            flat.resize(flat.len() + stride - 4, 0x55);
                        }
                        flat.truncate(flat.len().saturating_sub(stride - 4));
                        let room = if setting == 0 { 0 } else { names.len() };
                        let mut want = list(old, room);
                        let mut got = want.clone();
                        let n = earlier(&mut want, old.len(), names, setting);
                        let r = merge(&mut got, old.len(), &flat, stride, names.len(), setting);
                        assert_eq!((r, &got), (n, &want));
                    }
                }
            }
        }
        // The handled table, flattened.
        let names: [[u8; 4]; 3] = [*b"bKGD", *b"cHRM", *b"zTXt"];
        let mut want = list(&[(b"cHRM", 0)], 3);
        let mut got = want.clone();
        let n = earlier(&mut want, 1, &names, 2);
        assert_eq!(merge(&mut got, 1, names.as_flattened(), 4, 3, 2), n);
        assert_eq!(got, want);
    }

    #[test]
    fn merge_without_room_changes_nothing() {
        let names = *b"aaaa";
        // No record free for a setting other than the default.
        let mut l = list(&[(b"bbbb", 1)], 0);
        let before = l.clone();
        assert_eq!(merge(&mut l, 1, &names, 5, 1, 1), 1);
        assert_eq!(l, before);
        // A count past the whole records: clamped, nothing changes.
        let mut l = list(&[(b"bbbb", 0)], 0);
        let before = l.clone();
        assert_eq!(merge(&mut l, 3, &names, 5, 1, 0), 1);
        assert_eq!(l, before);
        // Names that run out end the names; what was applied stays.
        let mut l = list(&[], 2);
        assert_eq!(merge(&mut l, 0, b"aaaabb", 5, 2, 1), 1);
        assert_eq!(&l[..5], b"aaaa\x01");
    }

    #[test]
    fn list_bytes_is_checked() {
        assert_eq!(list_bytes(0, 0), Some(0));
        assert_eq!(list_bytes(3, 4), Some(35));
        assert_eq!(list_bytes(usize::MAX / 5, 0), Some(usize::MAX / 5 * 5));
        assert_eq!(list_bytes(usize::MAX / 5, 1), None);
        assert_eq!(list_bytes(usize::MAX, 1), None);
    }
}
