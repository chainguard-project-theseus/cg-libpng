//! `guard`: no panic unwinds into C (design.md section 6, rule 2).

use std::panic::{AssertUnwindSafe, catch_unwind};

/// Run `f`; a panic aborts the process. Upstream has no way to report an
/// internal fault to the application, and unwinding into a C caller is
/// undefined behaviour.
///
/// Every entry point that runs Rust logic wraps it in `guard`, and calls
/// `png_error` or `png_longjmp` only after `guard` returns, so no frame
/// the jump skips holds a value that needs dropping (design.md 4.3).
pub(crate) fn guard<R>(f: impl FnOnce() -> R) -> R {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(r) => r,
        Err(_) => std::process::abort(),
    }
}
