//! How a CRC error in a chunk is handled: the policy `png_set_crc_action`
//! sets. Upstream: pngrtran.c.
//!
//! `apply_critical` and `apply_ancillary` are verified
//! (verus/theorems/CA1.md). `calculates`, `check_rules` and `warns`, the
//! policy each chunk read follows (upstream: `png_calculate_crc` in png.c,
//! `png_crc_error` and `png_crc_finish_critical` in pngrutil.c), are
//! verified too (verus/theorems/CR1.md).

use vstd::prelude::*;

use crate::chunk::is_ancillary;

verus! {

/// What to do on a bad CRC in a critical chunk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Critical {
    /// Error and quit (the default).
    #[default]
    Error,
    /// Warn and use the data.
    WarnUse,
    /// Use the data without a warning.
    QuietUse,
}

/// What to do on a bad CRC in an ancillary chunk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Ancillary {
    /// Warn and discard the chunk (the default).
    #[default]
    WarnDiscard,
    /// Warn and use the data.
    WarnUse,
    /// Use the data without a warning.
    QuietUse,
    /// Error and quit, without a warning first.
    ErrorQuit,
}

/// `PNG_CRC_*`, the values of the C constants.
const ERROR_QUIT: i32 = 1;
const WARN_DISCARD: i32 = 2;
const WARN_USE: i32 = 3;
const QUIET_USE: i32 = 4;
const NO_CHANGE: i32 = 5;

/// libpng's `png_set_crc_action` for critical chunks (pngrtran.c), over
/// png.h's values: `PNG_CRC_NO_CHANGE` (5) keeps the setting,
/// `PNG_CRC_WARN_USE` (3) and `PNG_CRC_QUIET_USE` (4) set theirs,
/// `PNG_CRC_WARN_DISCARD` (2) is refused with a warning and errors, and
/// every other value errors.
pub open spec fn spec_critical(current: Critical, action: i32) -> (Critical, bool) {
    if action == 5 {
        (current, false)
    } else if action == 3 {
        (Critical::WarnUse, false)
    } else if action == 4 {
        (Critical::QuietUse, false)
    } else if action == 2 {
        (Critical::Error, true)
    } else {
        (Critical::Error, false)
    }
}

/// libpng's `png_set_crc_action` for ancillary chunks: `PNG_CRC_NO_CHANGE`
/// (5) keeps the setting, `PNG_CRC_WARN_USE` (3), `PNG_CRC_QUIET_USE` (4)
/// and `PNG_CRC_ERROR_QUIT` (1) set theirs, and every other value warns
/// and discards.
pub open spec fn spec_ancillary(current: Ancillary, action: i32) -> Ancillary {
    if action == 5 {
        current
    } else if action == 3 {
        Ancillary::WarnUse
    } else if action == 4 {
        Ancillary::QuietUse
    } else if action == 1 {
        Ancillary::ErrorQuit
    } else {
        Ancillary::WarnDiscard
    }
}

/// The critical setting after `action`, and whether the call warns that
/// critical data cannot be discarded.
pub fn apply_critical(current: Critical, action: i32) -> (r: (Critical, bool))
    ensures
        r == spec_critical(current, action),
{
    match action {
        NO_CHANGE => (current, false),
        WARN_USE => (Critical::WarnUse, false),
        QUIET_USE => (Critical::QuietUse, false),
        WARN_DISCARD => (Critical::Error, true),
        // ERROR_QUIT, DEFAULT and anything else.
        _ => (Critical::Error, false),
    }
}

/// The ancillary setting after `action`.
pub fn apply_ancillary(current: Ancillary, action: i32) -> (r: Ancillary)
    ensures
        r == spec_ancillary(current, action),
{
    match action {
        NO_CHANGE => current,
        WARN_USE => Ancillary::WarnUse,
        QUIET_USE => Ancillary::QuietUse,
        ERROR_QUIT => Ancillary::ErrorQuit,
        // WARN_DISCARD, DEFAULT and anything else.
        _ => Ancillary::WarnDiscard,
    }
}

/// The `PNG_FLAG_CRC_CRITICAL_*` bits (pngpriv.h) `png_set_crc_action`
/// leaves for a critical setting: none for `Error`, `CRITICAL_USE`
/// (0x0400) for `WarnUse`, `CRITICAL_USE | CRITICAL_IGNORE` (0x0c00) for
/// `QuietUse`.
pub open spec fn spec_critical_bits(c: Critical) -> u32 {
    match c {
        Critical::Error => 0,
        Critical::WarnUse => 0x0400,
        Critical::QuietUse => 0x0c00,
    }
}

/// The `PNG_FLAG_CRC_ANCILLARY_*` bits it leaves for an ancillary setting:
/// none for `WarnDiscard`, `ANCILLARY_USE` (0x0100) for `WarnUse`,
/// `ANCILLARY_USE | ANCILLARY_NOWARN` (0x0300) for `QuietUse`,
/// `ANCILLARY_NOWARN` (0x0200) for `ErrorQuit`.
pub open spec fn spec_ancillary_bits(a: Ancillary) -> u32 {
    match a {
        Ancillary::WarnDiscard => 0,
        Ancillary::WarnUse => 0x0100,
        Ancillary::QuietUse => 0x0300,
        Ancillary::ErrorQuit => 0x0200,
    }
}

/// `png_ptr->flags`, as far as the CRC tests read it.
pub open spec fn spec_flags(c: Critical, a: Ancillary) -> u32 {
    spec_critical_bits(c) | spec_ancillary_bits(a)
}

/// `PNG_CHUNK_ANCILLARY(c)`: `1 & (c >> 29)`.
pub open spec fn spec_chunk_ancillary(chunk_name: u32) -> bool {
    1u32 & (chunk_name >> 29u32) != 0
}

/// The `need_crc` test of `png_calculate_crc` and `png_crc_error`: by the
/// ancillary rules, unless `(flags & ANCILLARY_MASK) == (USE | NOWARN)`;
/// else unless `flags & CRITICAL_IGNORE`.
pub open spec fn spec_need_crc(ancillary_rules: bool, flags: u32) -> bool {
    if ancillary_rules {
        flags & 0x0300 != 0x0300
    } else {
        flags & 0x0800 == 0
    }
}

/// `png_crc_finish_critical`'s `handle_as_ancillary` after its downgrade:
/// cleared when `flags & CRITICAL_IGNORE`.
pub open spec fn spec_as_ancillary(handle_as_ancillary: bool, flags: u32) -> bool {
    handle_as_ancillary && flags & 0x0800 == 0
}

/// `png_crc_finish_critical`'s test on a bad CRC: a warning when
/// `handle_as_ancillary || PNG_CHUNK_ANCILLARY(chunk_name) ?
/// !(flags & ANCILLARY_NOWARN) : (flags & CRITICAL_USE)`, else an error.
pub open spec fn spec_warns(chunk_name: u32, handle_as_ancillary: bool, flags: u32) -> bool {
    if handle_as_ancillary || spec_chunk_ancillary(chunk_name) {
        flags & 0x0200 == 0
    } else {
        flags & 0x0400 != 0
    }
}

/// What `png_crc_finish_critical` does with a chunk whose CRC is bad, in
/// the settings' own terms.
pub enum Outcome {
    /// The CRC is not compared: no message, and the chunk is not bad.
    Unchecked,
    /// `png_chunk_warning(png_ptr, "CRC error")`.
    Warn,
    /// `png_chunk_error(png_ptr, "CRC error")`.
    Error,
}

/// The table the flag tests make, in the settings' terms: a chunk that is
/// ancillary, or critical and handled as ancillary when its CRC was
/// calculated, follows the ancillary setting (`QuietUse` unchecked,
/// `ErrorQuit` an error, the others a warning); any other critical chunk
/// follows the critical setting (`QuietUse` unchecked, `WarnUse` a
/// warning, `Error` an error).
pub open spec fn spec_outcome(
    chunk_ancillary: bool,
    handle_as_ancillary: bool,
    c: Critical,
    a: Ancillary,
) -> Outcome {
    if chunk_ancillary || (handle_as_ancillary && c != Critical::QuietUse) {
        match a {
            Ancillary::QuietUse => Outcome::Unchecked,
            Ancillary::ErrorQuit => Outcome::Error,
            _ => Outcome::Warn,
        }
    } else {
        match c {
            Critical::QuietUse => Outcome::Unchecked,
            Critical::WarnUse => Outcome::Warn,
            Critical::Error => Outcome::Error,
        }
    }
}

proof fn lemma_bits(cb: u32, ab: u32)
    requires
        cb == 0 || cb == 0x0400 || cb == 0x0c00,
        ab == 0 || ab == 0x0100 || ab == 0x0300 || ab == 0x0200,
    ensures
        ((cb | ab) & 0x0300 == 0x0300) == (ab == 0x0300),
        ((cb | ab) & 0x0800 == 0) == (cb != 0x0c00),
        ((cb | ab) & 0x0200 == 0) == (ab == 0 || ab == 0x0100),
        ((cb | ab) & 0x0400 != 0) == (cb != 0),
{
    assert(((cb | ab) & 0x0300 == 0x0300) == (ab == 0x0300) && ((cb | ab) & 0x0800 == 0) == (cb
        != 0x0c00) && ((cb | ab) & 0x0200 == 0) == (ab == 0 || ab == 0x0100) && ((cb | ab)
        & 0x0400 != 0) == (cb != 0)) by (bit_vector)
        requires
            cb == 0 || cb == 0x0400 || cb == 0x0c00,
            ab == 0 || ab == 0x0100 || ab == 0x0300 || ab == 0x0200,
    ;
}

/// Each flag test as a test of the settings.
proof fn lemma_flags(c: Critical, a: Ancillary)
    ensures
        (spec_flags(c, a) & 0x0300 == 0x0300) == (a == Ancillary::QuietUse),
        (spec_flags(c, a) & 0x0800 == 0) == (c != Critical::QuietUse),
        (spec_flags(c, a) & 0x0200 == 0) == (a == Ancillary::WarnDiscard || a
            == Ancillary::WarnUse),
        (spec_flags(c, a) & 0x0400 != 0) == (c != Critical::Error),
{
    lemma_bits(spec_critical_bits(c), spec_ancillary_bits(a));
}

/// The flag tests make `spec_outcome`'s table, for every chunk and
/// setting; and a CRC that is compared was calculated.
pub proof fn lemma_policy(chunk_name: u32, handle_as_ancillary: bool, c: Critical, a: Ancillary)
    ensures
        ({
            let f = spec_flags(c, a);
            let h = spec_as_ancillary(handle_as_ancillary, f);
            let anc = spec_chunk_ancillary(chunk_name);
            &&& spec_outcome(anc, handle_as_ancillary, c, a) == if !spec_need_crc(h || anc, f) {
                Outcome::Unchecked
            } else if spec_warns(chunk_name, h, f) {
                Outcome::Warn
            } else {
                Outcome::Error
            }
            &&& spec_need_crc(h || anc, f) ==> spec_need_crc(anc, f)
        }),
{
    lemma_flags(c, a);
}

/// `need_crc` by the settings.
fn need_crc(ancillary_rules: bool, critical: Critical, ancillary: Ancillary) -> (r: bool)
    ensures
        r == spec_need_crc(ancillary_rules, spec_flags(critical, ancillary)),
{
    proof {
        lemma_flags(critical, ancillary);
    }
    if ancillary_rules {
        !matches!(ancillary, Ancillary::QuietUse)
    } else {
        !matches!(critical, Critical::QuietUse)
    }
}

/// `png_calculate_crc`'s test: whether the bytes of the chunk named
/// `chunk_name` go through its CRC.
pub fn calculates(chunk_name: u32, critical: Critical, ancillary: Ancillary) -> (r: bool)
    ensures
        r == spec_need_crc(spec_chunk_ancillary(chunk_name), spec_flags(critical, ancillary)),
{
    let anc = is_ancillary(chunk_name);
    assert((chunk_name >> 24u32) & 0x20u32 != 0 <==> 1u32 & (chunk_name >> 29u32) != 0)
        by (bit_vector);
    need_crc(anc, critical, ancillary)
}

/// `png_crc_finish_critical`'s tests before it reads the stored CRC:
/// `handle_as_ancillary` after the downgrade, and `png_crc_error`'s test of
/// whether the stored CRC is compared.
pub fn check_rules(
    chunk_name: u32,
    handle_as_ancillary: bool,
    critical: Critical,
    ancillary: Ancillary,
) -> (r: (bool, bool))
    ensures
        r.0 == spec_as_ancillary(handle_as_ancillary, spec_flags(critical, ancillary)),
        r.1 == spec_need_crc(
            r.0 || spec_chunk_ancillary(chunk_name),
            spec_flags(critical, ancillary),
        ),
{
    proof {
        lemma_flags(critical, ancillary);
    }
    let handle = handle_as_ancillary && !matches!(critical, Critical::QuietUse);
    let anc = is_ancillary(chunk_name);
    assert((chunk_name >> 24u32) & 0x20u32 != 0 <==> 1u32 & (chunk_name >> 29u32) != 0)
        by (bit_vector);
    (handle, need_crc(handle || anc, critical, ancillary))
}

/// `png_crc_finish_critical`'s test after a bad CRC: a warning (true) or a
/// chunk error, with `handle_as_ancillary` as `check_rules` gave it.
pub fn warns(
    chunk_name: u32,
    handle_as_ancillary: bool,
    critical: Critical,
    ancillary: Ancillary,
) -> (r: bool)
    ensures
        r == spec_warns(chunk_name, handle_as_ancillary, spec_flags(critical, ancillary)),
{
    proof {
        lemma_flags(critical, ancillary);
    }
    let anc = is_ancillary(chunk_name);
    assert((chunk_name >> 24u32) & 0x20u32 != 0 <==> 1u32 & (chunk_name >> 29u32) != 0)
        by (bit_vector);
    if handle_as_ancillary || anc {
        matches!(ancillary, Ancillary::WarnDiscard | Ancillary::WarnUse)
    } else {
        matches!(critical, Critical::WarnUse | Critical::QuietUse)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const CRITICALS: [Critical; 3] = [Critical::Error, Critical::WarnUse, Critical::QuietUse];
    const ANCILLARIES: [Ancillary; 4] = [
        Ancillary::WarnDiscard,
        Ancillary::WarnUse,
        Ancillary::QuietUse,
        Ancillary::ErrorQuit,
    ];

    /// The flags upstream's `png_set_crc_action` leaves, from the actions
    /// that give each setting (pngrtran.c's two switches).
    fn flags(c: Critical, a: Ancillary) -> u32 {
        let mut f = 0u32;
        match c {
            Critical::Error => {}
            Critical::WarnUse => f |= 0x0400,
            Critical::QuietUse => f |= 0x0400 | 0x0800,
        }
        match a {
            Ancillary::WarnDiscard => {}
            Ancillary::WarnUse => f |= 0x0100,
            Ancillary::QuietUse => f |= 0x0100 | 0x0200,
            Ancillary::ErrorQuit => f |= 0x0200,
        }
        f
    }

    fn png_chunk_ancillary(c: u32) -> bool {
        1 & (c >> 29) != 0
    }

    /// pngrutil.c's `png_crc_error` test, and png.c's `png_calculate_crc`.
    fn need_crc_c(ancillary: bool, f: u32) -> bool {
        if ancillary {
            f & 0x0300 != 0x0300
        } else {
            f & 0x0800 == 0
        }
    }

    #[test]
    fn the_crc_policy_is_upstreams_in_every_setting() {
        let names = [
            *b"tEXt",
            *b"PLTE",
            *b"IEND",
            *b"zzzz",
            *b"ZZZZ",
            [0x20, 0, 0, 0],
            [0; 4],
        ];
        for name in names {
            let n = u32::from_be_bytes(name);
            for c in CRITICALS {
                for a in ANCILLARIES {
                    let f = flags(c, a);
                    assert_eq!(calculates(n, c, a), need_crc_c(png_chunk_ancillary(n), f));
                    for h in [false, true] {
                        // png_crc_finish_critical, then png_crc_error.
                        let mut handle = h;
                        if handle && f & 0x0800 != 0 {
                            handle = false;
                        }
                        let checked = need_crc_c(handle || png_chunk_ancillary(n), f);
                        assert_eq!(check_rules(n, h, c, a), (handle, checked));
                        let warn = if handle || png_chunk_ancillary(n) {
                            f & 0x0200 == 0
                        } else {
                            f & 0x0400 != 0
                        };
                        assert_eq!(warns(n, handle, c, a), warn);
                        // A CRC compared is one calculated.
                        assert!(!checked || calculates(n, c, a));
                    }
                }
            }
        }
    }

    #[test]
    fn the_crc_policy_table() {
        let text = u32::from_be_bytes(*b"tEXt");
        let plte = u32::from_be_bytes(*b"PLTE");
        // (chunk, as ancillary, critical, ancillary) -> checked, warns.
        let outcome = |n, h, c, a| {
            let (h, checked) = check_rules(n, h, c, a);
            match (checked, warns(n, h, c, a)) {
                (false, _) => "unchecked",
                (true, true) => "warn",
                (true, false) => "error",
            }
        };
        for c in CRITICALS {
            for h in [false, true] {
                assert_eq!(outcome(text, h, c, Ancillary::QuietUse), "unchecked");
                assert_eq!(outcome(text, h, c, Ancillary::ErrorQuit), "error");
                assert_eq!(outcome(text, h, c, Ancillary::WarnDiscard), "warn");
                assert_eq!(outcome(text, h, c, Ancillary::WarnUse), "warn");
            }
        }
        for a in ANCILLARIES {
            assert_eq!(outcome(plte, false, Critical::QuietUse, a), "unchecked");
            assert_eq!(outcome(plte, false, Critical::WarnUse, a), "warn");
            assert_eq!(outcome(plte, false, Critical::Error, a), "error");
            // Handled as ancillary only when its CRC was calculated.
            assert_eq!(outcome(plte, true, Critical::QuietUse, a), "unchecked");
            for c in [Critical::Error, Critical::WarnUse] {
                assert_eq!(outcome(plte, true, c, a), outcome(text, false, c, a));
            }
        }
    }

    #[test]
    fn critical_actions() {
        for current in [Critical::Error, Critical::WarnUse, Critical::QuietUse] {
            assert_eq!(apply_critical(current, 5), (current, false));
        }
        assert_eq!(
            apply_critical(Critical::Error, 3),
            (Critical::WarnUse, false)
        );
        assert_eq!(
            apply_critical(Critical::Error, 4),
            (Critical::QuietUse, false)
        );
        assert_eq!(
            apply_critical(Critical::QuietUse, 2),
            (Critical::Error, true)
        );
        assert_eq!(
            apply_critical(Critical::QuietUse, 1),
            (Critical::Error, false)
        );
        assert_eq!(
            apply_critical(Critical::QuietUse, 0),
            (Critical::Error, false)
        );
        assert_eq!(
            apply_critical(Critical::QuietUse, 99),
            (Critical::Error, false)
        );
    }

    #[test]
    fn ancillary_actions() {
        for current in [Ancillary::WarnDiscard, Ancillary::QuietUse] {
            assert_eq!(apply_ancillary(current, 5), current);
        }
        assert_eq!(
            apply_ancillary(Ancillary::WarnDiscard, 3),
            Ancillary::WarnUse
        );
        assert_eq!(
            apply_ancillary(Ancillary::WarnDiscard, 4),
            Ancillary::QuietUse
        );
        assert_eq!(
            apply_ancillary(Ancillary::WarnDiscard, 1),
            Ancillary::ErrorQuit
        );
        assert_eq!(
            apply_ancillary(Ancillary::QuietUse, 2),
            Ancillary::WarnDiscard
        );
        assert_eq!(
            apply_ancillary(Ancillary::QuietUse, 0),
            Ancillary::WarnDiscard
        );
        assert_eq!(
            apply_ancillary(Ancillary::QuietUse, -7),
            Ancillary::WarnDiscard
        );
    }
}
