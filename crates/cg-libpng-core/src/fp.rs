//! Floating-point values written as text: the checker for the pCAL and sCAL
//! strings, the formatter behind `png_set_sCAL`, and the fixed-point
//! formatter behind `png_set_sCAL_fixed`.
//!
//! Both are ports of upstream's, step for step, because the text they
//! produce ends up in files and in what `png_get_sCAL_s` returns.
//!
//! Upstream: `png_check_fp_number`, `png_check_fp_string`, `png_pow10` and
//! `png_ascii_from_fp` and `png_ascii_from_fixed` in png.c.
//!
//! The checker (`check_number`, `is_positive`, `check_string`) is verified
//! (verus/theorems/SC1.md), and so is `ascii_from_fixed`
//! (verus/theorems/FX1.md).

use vstd::prelude::*;

use crate::fixed::Fixed;
#[cfg(verus_keep_ghost)]
use crate::time::spec_decimal;

verus! {

pub const STATE: u32 = 3;
pub const INTEGER: u32 = 0;
pub const FRACTION: u32 = 1;
pub const EXPONENT: u32 = 2;
pub const SAW_SIGN: u32 = 4;
pub const SAW_DIGIT: u32 = 8;
pub const SAW_DOT: u32 = 16;
pub const SAW_E: u32 = 32;
pub const SAW_ANY: u32 = 60;
pub const WAS_VALID: u32 = 64;
pub const NEGATIVE: u32 = 128;
pub const NONZERO: u32 = 256;
pub const STICKY: u32 = 448;

/// How far `check_number` got.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Scan {
    /// The `PNG_FP_*` state bits.
    pub state: u32,
    /// The index of the first byte that is not part of the number.
    pub at: usize,
}

impl Scan {
    /// A digit was seen: the text so far is a valid number.
    pub open spec fn spec_is_number(self) -> bool {
        self.state & SAW_DIGIT != 0
    }

    /// A digit was seen: the text so far is a valid number.
    pub fn is_number(&self) -> (r: bool)
        ensures
            r == self.spec_is_number(),
    {
        self.state & SAW_DIGIT != 0
    }
}

/// What `png_check_fp_number` makes of a byte: its `PNG_FP_*` kind, or 0
/// for a byte that cannot be part of a number.
pub open spec fn spec_kind(c: u8) -> u32 {
    if c == 43 {
        SAW_SIGN
    } else if c == 45 {
        (SAW_SIGN + NEGATIVE) as u32
    } else if c == 46 {
        SAW_DOT
    } else if c == 48 {
        SAW_DIGIT
    } else if 49 <= c <= 57 {
        (SAW_DIGIT + NONZERO) as u32
    } else if c == 69 || c == 101 {
        SAW_E
    } else {
        0
    }
}

/// One step of `png_check_fp_number`'s state machine: the state after a
/// byte of `kind`, or `None` where the number ends before it.
pub open spec fn spec_step(state: u32, kind: u32) -> Option<u32> {
    let x = (state & STATE) + (kind & SAW_ANY);
    if x == INTEGER + SAW_SIGN {
        if state & SAW_ANY != 0 {
            None
        } else {
            Some(state | kind)
        }
    } else if x == INTEGER + SAW_DOT {
        if state & SAW_DOT != 0 {
            None
        } else if state & SAW_DIGIT != 0 {
            Some(state | kind)
        } else {
            Some((FRACTION | kind) | (state & STICKY))
        }
    } else if x == INTEGER + SAW_DIGIT {
        let s = if state & SAW_DOT != 0 {
            (FRACTION | SAW_DOT) | (state & STICKY)
        } else {
            state
        };
        Some(s | kind | WAS_VALID)
    } else if x == INTEGER + SAW_E || x == FRACTION + SAW_E {
        if state & SAW_DIGIT == 0 {
            None
        } else {
            Some(EXPONENT | (state & STICKY))
        }
    } else if x == FRACTION + SAW_DIGIT {
        Some(state | kind | WAS_VALID)
    } else if x == EXPONENT + SAW_SIGN {
        if state & SAW_ANY != 0 {
            None
        } else {
            Some(state | SAW_SIGN)
        }
    } else if x == EXPONENT + SAW_DIGIT {
        Some(state | SAW_DIGIT | WAS_VALID)
    } else {
        None
    }
}

/// `png_check_fp_number` over `t[..end]` from byte `i` in `state`: the
/// state and the index where the number ends.
pub open spec fn spec_scan(t: Seq<u8>, end: int, state: u32, i: int) -> (u32, int)
    decreases end - i,
{
    if i >= end || i < 0 || i >= t.len() || spec_kind(t[i]) == 0 {
        (state, i)
    } else {
        match spec_step(state, spec_kind(t[i])) {
            None => (state, i),
            Some(s) => spec_scan(t, end, s, i + 1),
        }
    }
}

/// Where the scan stops: at or after its start and at most `end`, unless
/// it starts past `end`.
proof fn lemma_scan_bounds(t: Seq<u8>, end: int, state: u32, i: int)
    ensures
        i <= spec_scan(t, end, state, i).1,
        i <= end ==> spec_scan(t, end, state, i).1 <= end,
        i >= end ==> spec_scan(t, end, state, i).1 == i,
    decreases end - i,
{
    if i < end && 0 <= i < t.len() && spec_kind(t[i]) != 0 {
        if let Some(s) = spec_step(state, spec_kind(t[i])) {
            lemma_scan_bounds(t, end, s, i + 1);
        }
    }
}

/// `spec_kind`.
const fn kind(c: u8) -> (r: u32)
    ensures
        r == spec_kind(c),
{
    if c == b'+' {
        SAW_SIGN
    } else if c == b'-' {
        SAW_SIGN + NEGATIVE
    } else if c == b'.' {
        SAW_DOT
    } else if c == b'0' {
        SAW_DIGIT
    } else if b'1' <= c && c <= b'9' {
        SAW_DIGIT + NONZERO
    } else if c == b'E' || c == b'e' {
        SAW_E
    } else {
        0
    }
}

/// `spec_step`: the `switch` in `png_check_fp_number`.
fn step(state: u32, kind: u32) -> (r: Option<u32>)
    ensures
        r == spec_step(state, kind),
{
    assert(state & 3u32 <= 3u32) by (bit_vector);
    assert(kind & 60u32 <= 60u32) by (bit_vector);
    let x = (state & STATE) + (kind & SAW_ANY);
    if x == INTEGER + SAW_SIGN {
        if state & SAW_ANY != 0 {
            None
        } else {
            Some(state | kind)
        }
    } else if x == INTEGER + SAW_DOT {
        if state & SAW_DOT != 0 {
            None
        } else if state & SAW_DIGIT != 0 {
            Some(state | kind)
        } else {
            Some((FRACTION | kind) | (state & STICKY))
        }
    } else if x == INTEGER + SAW_DIGIT {
        let s = if state & SAW_DOT != 0 {
            (FRACTION | SAW_DOT) | (state & STICKY)
        } else {
            state
        };
        Some(s | kind | WAS_VALID)
    } else if x == INTEGER + SAW_E || x == FRACTION + SAW_E {
        if state & SAW_DIGIT == 0 {
            None
        } else {
            Some(EXPONENT | (state & STICKY))
        }
    } else if x == FRACTION + SAW_DIGIT {
        Some(state | kind | WAS_VALID)
    } else if x == EXPONENT + SAW_SIGN {
        if state & SAW_ANY != 0 {
            None
        } else {
            Some(state | SAW_SIGN)
        }
    } else if x == EXPONENT + SAW_DIGIT {
        Some(state | SAW_DIGIT | WAS_VALID)
    } else {
        None
    }
}

/// `png_check_fp_number`: scan as much of `text[..end]` as is a number,
/// continuing from `scan`.
pub fn check_number(text: &[u8], end: usize, scan: Scan) -> (r: Scan)
    requires
        end <= text.len(),
    ensures
        (r.state, r.at as int) == spec_scan(text@, end as int, scan.state, scan.at as int),
        scan.at <= r.at,
        scan.at <= end ==> r.at <= end,
        scan.at >= end ==> r.at == scan.at,
{
    proof {
        lemma_scan_bounds(text@, end as int, scan.state, scan.at as int);
    }
    let mut state = scan.state;
    let mut i = scan.at;
    let mut going = true;
    while going && i < end
        invariant
            end <= text.len(),
            spec_scan(text@, end as int, scan.state, scan.at as int) == if going {
                spec_scan(text@, end as int, state, i as int)
            } else {
                (state, i as int)
            },
        decreases end - i + if going {
            1int
        } else {
            0int
        },
    {
        let k = kind(text[i]);
        if k == 0 {
            going = false;
        } else {
            match step(state, k) {
                Some(s) => {
                    state = s;
                    i += 1;
                },
                None => {
                    going = false;
                },
            }
        }
    }
    Scan { state, at: i }
}

/// `PNG_FP_IS_POSITIVE`: the scanned number is greater than zero.
pub open spec fn spec_is_positive(state: u32) -> bool {
    state & (SAW_DIGIT | NEGATIVE | NONZERO) == (SAW_DIGIT | NONZERO)
}

/// `PNG_FP_IS_POSITIVE`: the scanned number is greater than zero.
pub fn is_positive(state: u32) -> (r: bool)
    ensures
        r == spec_is_positive(state),
{
    state & (SAW_DIGIT | NEGATIVE | NONZERO) == (SAW_DIGIT | NONZERO)
}

/// `png_check_fp_string`: the whole of `text` (up to a NUL) is a number.
/// The state is never 0 when it is.
pub fn check_string(text: &[u8]) -> (r: Option<u32>)
    ensures
        ({
            let (s, at) = spec_scan(text@, text.len() as int, 0, 0);
            r == if s & SAW_DIGIT != 0 && (at == text.len() || text@[at] == 0) {
                Some(s)
            } else {
                None::<u32>
            }
        }),
        r matches Some(s) ==> s != 0,
{
    let scan = check_number(text, text.len(), Scan { state: 0, at: 0 });
    proof {
        let s = scan.state;
        assert(s & 8u32 != 0 ==> s != 0) by (bit_vector);
    }
    if scan.is_number() && (scan.at == text.len() || text[scan.at] == 0) {
        Some(scan.state)
    } else {
        None
    }
}

/// `png_ascii_from_fixed`'s text of the five fraction digits of `fr`
/// (`0 < fr < 100000`), with the trailing zeros dropped.
pub open spec fn spec_frac_digits(fr: nat) -> Seq<u8> {
    let d = seq![
        (48 + fr / 10000 % 10) as u8,
        (48 + fr / 1000 % 10) as u8,
        (48 + fr / 100 % 10) as u8,
        (48 + fr / 10 % 10) as u8,
        (48 + fr % 10) as u8,
    ];
    let keep: int = if fr % 10 != 0 {
        5
    } else if fr % 100 != 0 {
        4
    } else if fr % 1000 != 0 {
        3
    } else if fr % 10000 != 0 {
        2
    } else {
        1
    };
    d.subrange(0, keep)
}

/// `png_ascii_from_fixed`'s text of `fp`, a value scaled by 100,000: a
/// minus sign for a negative value, the integer part (none when it is 0),
/// then a point and the fraction without trailing zeros (none when it is
/// 0); "0" for 0.
pub open spec fn spec_fixed_text(fp: i32) -> Seq<u8> {
    let num: nat = if fp < 0 {
        (-(fp as int)) as nat
    } else {
        fp as nat
    };
    let sign = if fp < 0 {
        seq![45u8]
    } else {
        Seq::<u8>::empty()
    };
    if num == 0 {
        seq![48u8]
    } else {
        sign + (if num / 100000 == 0 {
            Seq::<u8>::empty()
        } else {
            spec_decimal(num / 100000)
        }) + (if num % 100000 == 0 {
            Seq::<u8>::empty()
        } else {
            seq![46u8] + spec_frac_digits(num % 100000)
        })
    }
}

/// The digits of `n` (at most 99999) in the first bytes of a 5-byte array,
/// and how many.
///
/// Its own solver instance: the order the crate root declares its modules in moved its rlimit share from 21.4% to 76.4% (review of PR #199, notes on 610871a, point 8).
#[verifier::spinoff_prover]
#[allow(clippy::cast_possible_truncation)]  // each digit is below 10
fn decimal5(n: u32) -> (r: ([u8; 5], usize))
    requires
        n <= 99999,
    ensures
        1 <= r.1 <= 5,
        r.0@.subrange(0, r.1 as int) == spec_decimal(n as nat),
{
    proof {
        reveal_with_fuel(spec_decimal, 6);
    }
    let d0 = (n % 10) as u8;
    let d1 = (n / 10 % 10) as u8;
    let d2 = (n / 100 % 10) as u8;
    let d3 = (n / 1000 % 10) as u8;
    let d4 = (n / 10000) as u8;
    if n < 10 {
        let r = [48 + d0, 0, 0, 0, 0];
        assert(r@.subrange(0, 1) =~= spec_decimal(n as nat));
        (r, 1)
    } else if n < 100 {
        let r = [48 + d1, 48 + d0, 0, 0, 0];
        assert(r@.subrange(0, 2) =~= spec_decimal(n as nat));
        (r, 2)
    } else if n < 1000 {
        let r = [48 + d2, 48 + d1, 48 + d0, 0, 0];
        assert(r@.subrange(0, 3) =~= spec_decimal(n as nat));
        (r, 3)
    } else if n < 10000 {
        let r = [48 + d3, 48 + d2, 48 + d1, 48 + d0, 0];
        assert(r@.subrange(0, 4) =~= spec_decimal(n as nat));
        (r, 4)
    } else {
        let r = [48 + d4, 48 + d3, 48 + d2, 48 + d1, 48 + d0];
        assert(r@.subrange(0, 5) =~= spec_decimal(n as nat));
        (r, 5)
    }
}

/// `png_ascii_from_fixed`: a fixed-point value (scaled by 100,000) as text,
/// without a trailing NUL.
///
/// Verified (verus/theorems/FX1.md): the text is `spec_fixed_text(fp)`
/// for every `fp`. Upstream builds the digits low first and
/// counts the leading fraction zeros; this builds the integer part and the
/// fraction separately, and a test compares the two over the `i32` range.
#[allow(clippy::cast_sign_loss, clippy::cast_possible_truncation)]  // casts of non-negative values; digits below 10
pub fn ascii_from_fixed(fp: i32) -> (r: Fixed<16>)
    ensures
        r@ == spec_fixed_text(fp),
{
    let mut out = Fixed::<16>::new();
    let num: u32 = if fp < 0 {
        if fp == i32::MIN {
            0x8000_0000
        } else {
            (-fp) as u32
        }
    } else {
        fp as u32
    };
    if num == 0 {
        out.push(48);
        proof {
            assert(out@ =~= seq![48u8]);
        }
        return out;
    }
    if fp < 0 {
        out.push(45);
    }
    let ghost sign = out@;
    let ip = num / 100000;
    let fr = num % 100000;
    if ip != 0 {
        let (digits, n) = decimal5(ip);
        out.extend_from_slice(vstd::slice::slice_subrange(digits.as_slice(), 0, n));
    }
    let ghost int_part = out@;
    proof {
        assert(int_part =~= sign + (if ip == 0 {
            Seq::<u8>::empty()
        } else {
            spec_decimal(ip as nat)
        }));
    }
    if fr != 0 {
        let d: [u8; 6] = [
            46,
            48 + (fr / 10000 % 10) as u8,
            48 + (fr / 1000 % 10) as u8,
            48 + (fr / 100 % 10) as u8,
            48 + (fr / 10 % 10) as u8,
            48 + (fr % 10) as u8,
        ];
        let keep: usize = if !fr.is_multiple_of(10) {
            6
        } else if !fr.is_multiple_of(100) {
            5
        } else if !fr.is_multiple_of(1000) {
            4
        } else if !fr.is_multiple_of(10000) {
            3
        } else {
            2
        };
        out.extend_from_slice(vstd::slice::slice_subrange(d.as_slice(), 0, keep));
        proof {
            assert(d@.subrange(0, keep as int) =~= seq![46u8] + spec_frac_digits(fr as nat));
        }
    }
    proof {
        assert(out@ =~= spec_fixed_text(fp));
    }
    out
}

} // verus!

/// `PNG_sCAL_PRECISION`: the significant digits of a formatted sCAL value.
const SCAL_PRECISION: u32 = 5;
const DBL_MIN_10_EXP: i32 = -307;

/// `frexp`: the exponent `e` with `x = m * 2^e`, `m` in `[0.5, 1)`. `x` is
/// a normal positive number (the caller checks `x >= f64::MIN_POSITIVE`).
fn frexp_exponent(x: f64) -> i32 {
    let bits = x.to_bits();
    let biased = i32::try_from((bits >> 52) & 0x7ff).unwrap_or(0);
    biased - 1022
}

/// `png_pow10`: an accurate power of ten from an integral exponent.
fn pow10(power: i32) -> f64 {
    let mut power = power;
    let mut recip = false;
    let mut d = 1.0_f64;
    if power < 0 {
        if power < DBL_MIN_10_EXP {
            return 0.0;
        }
        recip = true;
        power = -power;
    }
    if power > 0 {
        let mut mult = 10.0_f64;
        loop {
            if power & 1 != 0 {
                d *= mult;
            }
            mult *= mult;
            power >>= 1;
            if power <= 0 {
                break;
            }
        }
        if recip {
            d = 1.0 / d;
        }
    }
    d
}

/// `png_ascii_from_fp` as `png_set_sCAL` calls it: `fp` with
/// `PNG_sCAL_PRECISION` significant digits, without a trailing NUL.
///
/// Upstream's buffer-size check cannot fail for that precision in the
/// buffer `png_set_sCAL` passes, so it has no counterpart here. NaN and
/// values below `f64::MIN_POSITIVE` give "0", infinity gives "inf" (which
/// `check_string` then rejects).
#[allow(clippy::too_many_lines, clippy::many_single_char_names)]
pub fn ascii_from_fp(fp: f64) -> Fixed<32> {
    let precision = SCAL_PRECISION;
    let mut out = Fixed::<32>::new();
    let mut fp = fp;
    if fp < 0.0 {
        fp = -fp;
        out.push(b'-');
    }
    if (f64::MIN_POSITIVE..=f64::MAX).contains(&fp) {
        let mut exp_b10 = (frexp_exponent(fp) * 77) >> 8;
        let mut base = pow10(exp_b10);
        while base < f64::MIN_POSITIVE || base < fp {
            let test = pow10(exp_b10 + 1);
            if test <= f64::MAX {
                exp_b10 += 1;
                base = test;
            } else {
                break;
            }
        }
        fp /= base;
        while fp >= 1.0 {
            fp /= 10.0;
            exp_b10 += 1;
        }
        let mut czero: u32;
        if (-2..0).contains(&exp_b10) {
            czero = exp_b10.unsigned_abs();
            exp_b10 = 0;
        } else {
            czero = 0;
        }
        let mut clead = czero;
        let mut cdigits: u32 = 0;
        // Rounding carries step back over bytes already written, so the pop
        // finds one; 0 is only a placeholder for a case that cannot occur.
        let back = |out: &mut Fixed<32>| out.pop().unwrap_or(0);
        loop {
            fp *= 10.0;
            let mut d: f64;
            if cdigits + czero + 1 < precision + clead {
                d = fp.trunc();
                fp -= d;
            } else {
                d = (fp + 0.5).floor();
                if d > 9.0 {
                    if czero > 0 {
                        czero -= 1;
                        d = 1.0;
                        if cdigits == 0 {
                            clead = clead.wrapping_sub(1);
                        }
                    } else {
                        while cdigits > 0 && d > 9.0 {
                            let mut ch = i32::from(back(&mut out));
                            if exp_b10 != -1 {
                                exp_b10 += 1;
                            } else if ch == 46 {
                                ch = i32::from(back(&mut out));
                                exp_b10 = 1;
                            }
                            cdigits -= 1;
                            d = f64::from(ch - 47);
                        }
                        if d > 9.0 {
                            if exp_b10 == -1 {
                                let ch = back(&mut out);
                                if ch == 46 {
                                    exp_b10 = 1;
                                }
                            } else {
                                exp_b10 += 1;
                            }
                            d = 1.0;
                        }
                    }
                }
                fp = 0.0;
            }
            if d == 0.0 {
                czero += 1;
                if cdigits == 0 {
                    clead += 1;
                }
            } else {
                cdigits = cdigits.wrapping_add(czero.wrapping_sub(clead));
                clead = 0;
                while czero > 0 {
                    if exp_b10 != -1 {
                        if exp_b10 == 0 {
                            out.push(b'.');
                        }
                        exp_b10 -= 1;
                    }
                    out.push(b'0');
                    czero -= 1;
                }
                if exp_b10 != -1 {
                    if exp_b10 == 0 {
                        out.push(b'.');
                    }
                    exp_b10 -= 1;
                }
                #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
                out.push(b'0' + d as u8);
                cdigits += 1;
            }
            if !(cdigits + czero < precision + clead && fp > f64::MIN_POSITIVE) {
                break;
            }
        }
        if (-1..=2).contains(&exp_b10) {
            while exp_b10 > 0 {
                out.push(b'0');
                exp_b10 -= 1;
            }
            return out;
        }
        out.push(b'E');
        if exp_b10 < 0 {
            out.push(b'-');
        }
        let mut digits = [0u8; 10];
        let mut n = 0;
        let mut v = exp_b10.unsigned_abs();
        loop {
            digits[n] = b'0' + u8::try_from(v % 10).unwrap_or(0);
            n += 1;
            v /= 10;
            if v == 0 {
                break;
            }
        }
        while n > 0 {
            n -= 1;
            out.push(digits[n]);
        }
        return out;
    }
    if fp.is_nan() || fp < f64::MIN_POSITIVE {
        out.push(b'0');
        return out;
    }
    out.extend_from_slice(b"inf");
    out
}

/// `atof` for a string `check_string` accepted: the value, or 0 for text
/// that is not a number.
pub fn atof(text: &[u8]) -> f64 {
    let end = text.iter().position(|&b| b == 0).unwrap_or(text.len());
    std::str::from_utf8(&text[..end])
        .ok()
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.0)
}

#[cfg(test)]
#[allow(clippy::disallowed_macros, clippy::disallowed_types)]
mod tests {
    use super::*;

    /// Pairs produced by Wolfi's libpng 1.6.59 (`png_set_sCAL`, then
    /// `png_get_sCAL_s`): the bits of the value and the text it stored.
    const REFERENCE: &[(u64, &str)] = &[
        (0x3ff0000000000000, "1"),
        (0x3fe0000000000000, ".5"),
        (0x4000000000000000, "2"),
        (0x4024000000000000, "10"),
        (0x4059000000000000, "100"),
        (0x408f400000000000, "1E3"),
        (0x40c81c8000000000, "12345"),
        (0x40fe240000000000, "123460"),
        (0x3fb999999999999a, ".1"),
        (0x3f847ae147ae147b, ".01"),
        (0x3f50624dd2f1a9fc, ".001"),
        (0x3f1a36e2eb1c432d, "1E-4"),
        (0x3ee4f8b588e368f1, "1E-5"),
        (0x3eb0c6f7a0b5ed8d, "1E-6"),
        (0x40f869f000000000, "99999"),
        (0x412e847e00000000, "1E6"),
        (0x4023fffeb074a772, "10"),
        (0x3feffffde7210be9, "1"),
        (0x3fb99997ec1a6fee, ".1"),
        (0x4202a05f20000000, "1E10"),
        (0x54b249ad2594c37d, "1E100"),
        (0x7e37e43c8800759c, "1E300"),
        (0x01a56e1fc2f8f359, "1E-300"),
        (0x7fefffffffffffff, "17977E304"),
        (0x0010000000000000, "22251E-312"),
        (0x0000000000000001, "0"),
        (0x400921fb54442d11, "3.1416"),
        (0x40f0000000000000, "65536"),
        (0x40effff000000000, "65536"),
        (0x3fd3333333333333, ".3"),
        (0x4039666666666666, "25.4"),
        (0x4341c37937e08000, "1E16"),
    ];

    fn text(v: f64) -> String {
        String::from_utf8(ascii_from_fp(v).to_vec()).unwrap()
    }

    #[test]
    fn formats_as_the_reference_does() {
        for &(bits, want) in REFERENCE {
            assert_eq!(text(f64::from_bits(bits)), want, "{bits:016x}");
        }
    }

    #[test]
    fn nan_is_zero_and_infinity_is_not_a_number() {
        assert_eq!(text(f64::NAN), "0");
        assert_eq!(text(f64::INFINITY), "inf");
        assert!(check_string(b"inf").is_none());
    }

    #[test]
    fn checks_strings_as_the_reference_does() {
        for ok in [
            "1", "-1", "+.5", "1.", ".5", "1e5", "1.5E-3", "0", "-0.0e+0",
        ] {
            assert!(check_string(ok.as_bytes()).is_some(), "{ok}");
        }
        for bad in [
            "", ".", "e5", "1e", "1e+", "--1", "1 ", "x", "1.2.3", "+", "1e5.5",
        ] {
            assert!(check_string(bad.as_bytes()).is_none(), "{bad}");
        }
    }

    #[test]
    fn positive_means_a_non_zero_number_without_a_minus() {
        let state = |t: &str| check_number(t.as_bytes(), t.len(), Scan { state: 0, at: 0 }).state;
        for yes in ["1", "+1", "0.5", "1e-3", "10"] {
            assert!(is_positive(state(yes)), "{yes}");
        }
        for no in ["0", "-1", "-0.5", "0.0", "-0"] {
            assert!(!is_positive(state(no)), "{no}");
        }
    }

    #[test]
    fn a_string_ends_at_its_nul() {
        assert!(check_string(b"12\0junk").is_some());
        assert!(check_string(b"12x\0").is_none());
    }

    #[test]
    fn atof_reads_what_the_check_accepts() {
        assert_eq!(atof(b"1.\0"), 1.0);
        assert_eq!(atof(b".5"), 0.5);
        assert_eq!(atof(b"+1e2"), 100.0);
        assert_eq!(atof(b"1E-4\0"), 1e-4);
        assert_eq!(atof(b"x"), 0.0);
    }

    #[test]
    fn fixed_point_text() {
        let text = |v: i32| String::from_utf8(ascii_from_fixed(v).to_vec()).unwrap();
        assert_eq!(text(0), "0");
        assert_eq!(text(100_000), "1");
        assert_eq!(text(150_000), "1.5");
        // Upstream writes no zero before the point.
        assert_eq!(text(1), ".00001");
        assert_eq!(text(-1), "-.00001");
        assert_eq!(text(12_345), ".12345");
        assert_eq!(text(10_000), ".1");
        assert_eq!(text(2_147_483_647), "21474.83647");
        assert_eq!(text(-250_000), "-2.5");
        assert_eq!(text(i32::MIN), "-21474.83648");
    }

    /// `png_ascii_from_fixed` (png.c), step for step.
    fn upstream_fixed(fp: i32) -> Vec<u8> {
        let mut out = Vec::new();
        let num0 = if fp < 0 {
            out.push(b'-');
            fp.unsigned_abs()
        } else {
            fp.unsigned_abs()
        };
        let mut num = num0;
        let mut ndigits = 0usize;
        let mut first = 16usize;
        let mut digits = [0u8; 10];
        while num != 0 {
            let tmp = num / 10;
            num -= tmp * 10;
            digits[ndigits] = b'0' + u8::try_from(num).unwrap();
            ndigits += 1;
            if first == 16 && num > 0 {
                first = ndigits;
            }
            num = tmp;
        }
        if ndigits > 0 {
            while ndigits > 5 {
                ndigits -= 1;
                out.push(digits[ndigits]);
            }
            if first <= 5 {
                out.push(b'.');
                let mut i = 5;
                while ndigits < i {
                    out.push(b'0');
                    i -= 1;
                }
                while ndigits >= first {
                    ndigits -= 1;
                    out.push(digits[ndigits]);
                }
            }
        } else {
            out.push(b'0');
        }
        out
    }

    #[test]
    fn fixed_point_text_is_upstreams() {
        let mut values = vec![
            0,
            1,
            -1,
            9,
            10,
            99_999,
            100_000,
            100_001,
            i32::MAX,
            i32::MIN,
        ];
        for k in 0..6 {
            let p = 10i32.pow(k);
            values.extend([p, -p, p - 1, 1 - p, p + 1, 5 * p, -7 * p]);
        }
        let mut v = i32::MIN;
        while let Some(next) = v.checked_add(65_521) {
            values.push(v);
            v = next;
        }
        for v in values {
            assert_eq!(ascii_from_fixed(v).to_vec(), upstream_fixed(v), "{v}");
        }
    }
}
