//! `png_convert_to_rfc1123_buffer`: a `png_time` as an RFC 1123 date, in
//! the 29-byte buffer upstream fills. Upstream: png.c.
//!
//! `rfc1123` is verified (verus/theorems/TB1.md): it refuses exactly the
//! times libpng refuses, and otherwise writes exactly the text libpng
//! writes, with the month table indexed in bounds (CVE-2015-7981).

use crate::info::Time;
use vstd::prelude::*;

verus! {

/// The decimal digits of `n`, with no leading zero.
pub open spec fn spec_decimal(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(48 + n) as u8]
    } else {
        spec_decimal(n / 10).push((48 + n % 10) as u8)
    }
}

/// `n`, below 100, as two digits (`%02d`).
pub open spec fn spec_two(n: nat) -> Seq<u8> {
    seq![(48 + n / 10) as u8, (48 + n % 10) as u8]
}

/// libpng's `short_months` entry for month `m`, 1 to 12.
pub open spec fn spec_month_name(m: int) -> Seq<u8> {
    if m == 1 {
        seq![74u8, 97, 110]  // Jan
    } else if m == 2 {
        seq![70u8, 101, 98]  // Feb
    } else if m == 3 {
        seq![77u8, 97, 114]  // Mar
    } else if m == 4 {
        seq![65u8, 112, 114]  // Apr
    } else if m == 5 {
        seq![77u8, 97, 121]  // May
    } else if m == 6 {
        seq![74u8, 117, 110]  // Jun
    } else if m == 7 {
        seq![74u8, 117, 108]  // Jul
    } else if m == 8 {
        seq![65u8, 117, 103]  // Aug
    } else if m == 9 {
        seq![83u8, 101, 112]  // Sep
    } else if m == 10 {
        seq![79u8, 99, 116]  // Oct
    } else if m == 11 {
        seq![78u8, 111, 118]  // Nov
    } else {
        seq![68u8, 101, 99]  // Dec
    }
}

/// The times `png_convert_to_rfc1123_buffer` formats; it refuses the rest.
pub open spec fn spec_expressible(t: Time) -> bool {
    t.year <= 9999 && 1 <= t.month <= 12 && 1 <= t.day <= 31 && t.hour <= 23 && t.minute
        <= 59 && t.second <= 60
}

/// The text libpng writes: `"%d %s %d %02d:%02d:%02d +0000"` of the day,
/// the month's name, the year, the hour, the minute and the second.
pub open spec fn spec_rfc1123(t: Time) -> Seq<u8> {
    spec_decimal(t.day as nat) + seq![32u8] + spec_month_name(t.month as int) + seq![32u8]
        + spec_decimal(t.year as nat) + seq![32u8] + spec_two(t.hour as nat) + seq![58u8]
        + spec_two(t.minute as nat) + seq![58u8] + spec_two(t.second as nat) + seq![
        32u8,
        43,
        48,
        48,
        48,
        48,
    ]
}

proof fn lemma_decimal_len(n: nat)
    requires
        n <= 9999,
    ensures
        1 <= spec_decimal(n).len() <= 4,
        n < 100 ==> spec_decimal(n).len() <= 2,
{
    reveal_with_fuel(spec_decimal, 5);
}

/// `short_months[month - 1]`.
fn short_month(month: u8) -> (r: [u8; 3])
    requires
        1 <= month <= 12,
    ensures
        r@ == spec_month_name(month as int),
{
    let names: [[u8; 3]; 12] = [
        [74, 97, 110],
        [70, 101, 98],
        [77, 97, 114],
        [65, 112, 114],
        [77, 97, 121],
        [74, 117, 110],
        [74, 117, 108],
        [65, 117, 103],
        [83, 101, 112],
        [79, 99, 116],
        [78, 111, 118],
        [68, 101, 99],
    ];
    let r = names[(month - 1) as usize];
    assert(r@ =~= spec_month_name(month as int));
    r
}

/// The digits of `n` in the first bytes of a 4-byte array, and how many.
fn decimal(n: u16) -> (r: ([u8; 4], usize))
    requires
        n <= 9999,
    ensures
        1 <= r.1 <= 4,
        r.1 as int == spec_decimal(n as nat).len(),
        r.0@.subrange(0, r.1 as int) == spec_decimal(n as nat),
{
    proof {
        reveal_with_fuel(spec_decimal, 5);
    }
    let d0 = (n % 10) as u8;
    let d1 = (n / 10 % 10) as u8;
    let d2 = (n / 100 % 10) as u8;
    let d3 = (n / 1000) as u8;
    if n < 10 {
        let r = [48 + d0, 0, 0, 0];
        assert(r@.subrange(0, 1) =~= spec_decimal(n as nat));
        (r, 1)
    } else if n < 100 {
        let r = [48 + d1, 48 + d0, 0, 0];
        assert(r@.subrange(0, 2) =~= spec_decimal(n as nat));
        (r, 2)
    } else if n < 1000 {
        let r = [48 + d2, 48 + d1, 48 + d0, 0];
        assert(r@.subrange(0, 3) =~= spec_decimal(n as nat));
        (r, 3)
    } else {
        let r = [48 + d3, 48 + d2, 48 + d1, 48 + d0];
        assert(r@.subrange(0, 4) =~= spec_decimal(n as nat));
        (r, 4)
    }
}

/// Writes the first `len` bytes of `src` at `pos`, after the text
/// `prefix` already there; the buffer past them stays zero.
fn put<const N: usize>(
    out: &mut [u8; 29],
    pos: usize,
    src: &[u8; N],
    len: usize,
    Ghost(prefix): Ghost<Seq<u8>>,
) -> (end: usize)
    requires
        len <= N,
        pos + len <= 29,
        old(out)@.subrange(0, pos as int) == prefix,
        forall|k: int| pos <= k < 29 ==> old(out)@[k] == 0,
    ensures
        end == pos + len,
        final(out)@.subrange(0, end as int) == prefix + src@.subrange(0, len as int),
        forall|k: int| end <= k < 29 ==> final(out)@[k] == 0,
{
    let end = pos + len;
    let ghost before = out@;
    let from: &[u8] = src;
    let to: &mut [u8] = out;
    to[pos..end].copy_from_slice(&from[..len]);
    proof {
        let after = out@;
        assert forall|k: int| 0 <= k < pos implies #[trigger] after[k] == before[k] by {
            assert(after.subrange(0, pos as int)[k] == after[k]);
            assert(before.subrange(0, pos as int)[k] == before[k]);
        }
        assert forall|k: int| pos <= k < end implies #[trigger] after[k] == src@[k - pos] by {
            assert(after.subrange(pos as int, end as int)[k - pos] == after[k]);
        }
        assert forall|k: int| end <= k < 29 implies #[trigger] after[k] == 0 by {
            assert(after.subrange(end as int, 29)[k - end] == after[k]);
            assert(before.subrange(end as int, 29)[k - end] == before[k]);
        }
        assert(after.subrange(0, end as int) =~= prefix + src@.subrange(0, len as int));
    }
    end
}

/// `day month year hh:mm:ss +0000`, NUL-terminated in a 29-byte buffer, or
/// None for a time RFC 1123 cannot express (year over 9999, or a field out
/// of range). The day and the year are not padded.
pub fn rfc1123(t: &Time) -> (r: Option<[u8; 29]>)
    ensures
        r.is_some() == spec_expressible(*t),
        r matches Some(out) ==> {
            let s = spec_rfc1123(*t);
            &&& s.len() <= 26
            &&& out@.subrange(0, s.len() as int) == s
            &&& forall|k: int| s.len() <= k < 29 ==> out@[k] == 0
        },
{
    if t.year > 9999 || t.month == 0 || t.month > 12 || t.day == 0 || t.day > 31 || t.hour > 23
        || t.minute > 59 || t.second > 60 {
        return None;
    }
    proof {
        lemma_decimal_len(t.day as nat);
        lemma_decimal_len(t.year as nat);
    }
    let mut out = [0u8; 29];
    let space = [32u8];
    let colon = [58u8];
    let ghost s0 = Seq::<u8>::empty();
    assert(out@.subrange(0, 0) =~= s0);
    let (day, n) = decimal(t.day as u16);
    let pos = put(&mut out, 0, &day, n, Ghost(s0));
    let ghost s1 = s0 + day@.subrange(0, n as int);
    let pos = put(&mut out, pos, &space, 1, Ghost(s1));
    let ghost s2 = s1 + space@.subrange(0, 1);
    let month = short_month(t.month);
    let pos = put(&mut out, pos, &month, 3, Ghost(s2));
    let ghost s3 = s2 + month@.subrange(0, 3);
    let pos = put(&mut out, pos, &space, 1, Ghost(s3));
    let ghost s4 = s3 + space@.subrange(0, 1);
    let (year, n) = decimal(t.year);
    let pos = put(&mut out, pos, &year, n, Ghost(s4));
    let ghost s5 = s4 + year@.subrange(0, n as int);
    let hour = [48 + t.hour / 10, 48 + t.hour % 10];
    let minute = [48 + t.minute / 10, 48 + t.minute % 10];
    let second = [48 + t.second / 10, 48 + t.second % 10];
    let pos = put(&mut out, pos, &space, 1, Ghost(s5));
    let ghost s6 = s5 + space@.subrange(0, 1);
    let pos = put(&mut out, pos, &hour, 2, Ghost(s6));
    let ghost s7 = s6 + hour@.subrange(0, 2);
    let pos = put(&mut out, pos, &colon, 1, Ghost(s7));
    let ghost s8 = s7 + colon@.subrange(0, 1);
    let pos = put(&mut out, pos, &minute, 2, Ghost(s8));
    let ghost s9 = s8 + minute@.subrange(0, 2);
    let pos = put(&mut out, pos, &colon, 1, Ghost(s9));
    let ghost s10 = s9 + colon@.subrange(0, 1);
    let pos = put(&mut out, pos, &second, 2, Ghost(s10));
    let ghost s11 = s10 + second@.subrange(0, 2);
    let tail = [32u8, 43, 48, 48, 48, 48];
    put(&mut out, pos, &tail, 6, Ghost(s11));
    proof {
        let s12 = s11 + tail@.subrange(0, 6);
        assert(space@.subrange(0, 1) =~= seq![32u8]);
        assert(colon@.subrange(0, 1) =~= seq![58u8]);
        assert(month@.subrange(0, 3) =~= spec_month_name(t.month as int));
        assert(hour@.subrange(0, 2) =~= spec_two(t.hour as nat));
        assert(minute@.subrange(0, 2) =~= spec_two(t.minute as nat));
        assert(second@.subrange(0, 2) =~= spec_two(t.second as nat));
        assert(tail@.subrange(0, 6) =~= seq![32u8, 43, 48, 48, 48, 48]);
        assert(s12 =~= spec_rfc1123(*t));
    }
    Some(out)
}

/// The low 8 bits of `x`, as C's conversion to `png_byte` gives them.
fn low8(x: i64) -> (r: u8)
    ensures
        r as i64 == x & 0xff,
{
    let b = x & 0xff;
    assert(0 <= b <= 0xff) by (bit_vector)
        requires
            b == x & 0xff,
    ;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 255
    let r = b as u8;
    r
}

/// The low 16 bits of `x`, as C's conversion to `png_uint_16` gives them.
fn low16(x: i64) -> (r: u16)
    ensures
        r as i64 == x & 0xffff,
{
    let b = x & 0xffff;
    assert(0 <= b <= 0xffff) by (bit_vector)
        requires
            b == x & 0xffff,
    ;
    #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]  // 0 to 65,535
    let r = b as u16;
    r
}

/// The `png_time` `png_convert_from_struct_tm` makes of a C `struct tm`'s
/// first six fields: the year is `tm_year + 1900` and the month
/// `tm_mon + 1`, and each field is cut to its type's width, as upstream's
/// `(png_uint_16)` and `(png_byte)` casts cut it (the low bits of the two's
/// complement value).
///
/// Verified (verus/theorems/TM1.md): exactly that, for every argument.
pub fn from_tm(sec: i32, min: i32, hour: i32, mday: i32, mon: i32, year: i32) -> (r: Time)
    ensures
        r.year as i64 == (year as i64 + 1900) as i64 & 0xffff,
        r.month as i64 == (mon as i64 + 1) as i64 & 0xff,
        r.day as i64 == mday as i64 & 0xff,
        r.hour as i64 == hour as i64 & 0xff,
        r.minute as i64 == min as i64 & 0xff,
        r.second as i64 == sec as i64 & 0xff,
{
    Time {
        pad: 0,
        year: low16(year as i64 + 1900),
        month: low8(mon as i64 + 1),
        day: low8(mday as i64),
        hour: low8(hour as i64),
        minute: low8(min as i64),
        second: low8(sec as i64),
    }
}

} // verus!
#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    fn text(t: Time) -> Option<String> {
        rfc1123(&t).map(|b| {
            let end = b.iter().position(|c| *c == 0).unwrap();
            String::from_utf8(b[..end].to_vec()).unwrap()
        })
    }

    fn at(year: u16, month: u8, day: u8, hour: u8, minute: u8, second: u8) -> Time {
        Time {
            pad: 0,
            year,
            month,
            day,
            hour,
            minute,
            second,
        }
    }

    #[test]
    fn a_date_is_formatted_without_padding_the_day() {
        assert_eq!(
            text(at(2026, 11, 4, 23, 59, 60)).unwrap(),
            "4 Nov 2026 23:59:60 +0000"
        );
        assert_eq!(
            text(at(1999, 1, 31, 0, 0, 0)).unwrap(),
            "31 Jan 1999 00:00:00 +0000"
        );
        assert_eq!(
            text(at(5, 12, 9, 1, 2, 3)).unwrap(),
            "9 Dec 5 01:02:03 +0000"
        );
    }

    #[test]
    fn the_longest_date_fits_with_its_nul() {
        let b = rfc1123(&at(9999, 12, 31, 23, 59, 60)).unwrap();
        assert_eq!(&b[..26], b"31 Dec 9999 23:59:60 +0000");
        assert_eq!(&b[26..], &[0, 0, 0]);
    }

    #[test]
    fn times_it_cannot_express_are_refused() {
        let ok = at(2026, 11, 4, 12, 0, 0);
        assert!(rfc1123(&ok).is_some());
        for bad in [
            Time { year: 10_000, ..ok },
            Time { month: 0, ..ok },
            Time { month: 13, ..ok },
            Time { day: 0, ..ok },
            Time { day: 32, ..ok },
            Time { hour: 24, ..ok },
            Time { minute: 60, ..ok },
            Time { second: 61, ..ok },
        ] {
            assert_eq!(rfc1123(&bad), None, "{bad:?}");
        }
    }

    // CVE-2015-7981: libpng before 1.6.19 indexed its month table with an
    // unchecked tIME month, so 0 and 13 read outside it.
    #[test]
    fn from_tm_offsets_the_year_and_month_and_keeps_the_low_bits() {
        assert_eq!(
            from_tm(59, 30, 12, 31, 11, 126),
            at(2026, 12, 31, 12, 30, 59)
        );
        // C's casts keep the low bits of the two's complement value.
        let t = from_tm(-1, 256, 257, -256, -2, -1901);
        assert_eq!(t, at(0xffff, 0xff, 0, 1, 0, 0xff));
        let t = from_tm(i32::MAX, i32::MIN, 0, 0, i32::MAX, i32::MAX);
        // 0x7fff_ffff + 1900 is 0x8000_076b; 0x7fff_ffff + 1 is 0x8000_0000.
        assert_eq!((t.year, t.month), (0x076b, 0));
        assert_eq!((t.minute, t.second), (0, 0xff));
        assert_eq!(from_tm(0, 0, 0, 0, 0, 65536 - 1900).year, 0);
    }

    #[test]
    fn cve_2015_7981_months_outside_the_table_are_refused() {
        for month in [0, 13, 255] {
            assert_eq!(rfc1123(&at(2015, month, 1, 0, 0, 0)), None, "{month}");
        }
    }

    // The format! text the function wrote before it was verified, as an
    // oracle over every month, day and hour and a spread of the rest.
    #[test]
    fn matches_the_format_text() {
        const MONTHS: [&str; 12] = [
            "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
        ];
        for year in [0u16, 7, 42, 999, 1000, 2026, 9999] {
            for month in 1..=12u8 {
                for day in 1..=31u8 {
                    for hour in 0..=23u8 {
                        for (minute, second) in [(0u8, 0u8), (5, 9), (59, 60), (30, 45)] {
                            let want = format!(
                                "{} {} {} {:02}:{:02}:{:02} +0000",
                                day,
                                MONTHS[usize::from(month) - 1],
                                year,
                                hour,
                                minute,
                                second
                            );
                            let got = text(at(year, month, day, hour, minute, second)).unwrap();
                            assert_eq!(got, want);
                        }
                    }
                }
            }
        }
    }
}
