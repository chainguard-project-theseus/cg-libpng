//! Build the C shims, the simplified API's setjmp (csrc/safe_execute.c, design 5.3) and the calls into application code (csrc/call_out.c, design 5.2), with the system C compiler, into a static library rustc links in. No build dependency: `cc` (or $CC) and `ar` (or $AR) are in the development environment (build-base, binutils). $CFLAGS is passed after the flags below, so a distribution's hardening flags reach the shim. Each variable is looked up for the target first, as the `cc` crate does: CC_<target>, CC_<target with underscores>, TARGET_CC, then CC.

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn run(cmd: &mut Command) -> Result<(), String> {
    let status = cmd
        .status()
        .map_err(|e| format!("cannot run {cmd:?}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{cmd:?} failed: {status}"))
    }
}

/// The value of `name` for the target being built: `name_<target>`, then with the target's dashes as underscores, `TARGET_<name>`, then `name`.
fn target_var(name: &str, target: &str) -> Option<String> {
    [
        format!("{name}_{target}"),
        format!("{name}_{}", target.replace('-', "_")),
        format!("TARGET_{name}"),
        name.to_string(),
    ]
    .into_iter()
    .find_map(|var| {
        println!("cargo:rerun-if-env-changed={var}");
        env::var(var).ok()
    })
}

fn main() -> Result<(), String> {
    let target = env::var("TARGET").map_err(|_| "TARGET is not set")?;
    let out = PathBuf::from(env::var_os("OUT_DIR").ok_or("OUT_DIR is not set")?);
    let lib = out.join("libpngrs_shim.a");
    let cc = target_var("CC", &target).unwrap_or_else(|| "cc".into());
    let ar = target_var("AR", &target).unwrap_or_else(|| "ar".into());
    let cflags = target_var("CFLAGS", &target).unwrap_or_default();
    // call_out.c calls the application's callbacks through png.h's types (design 5.2): the repository's headers, upstream's unchanged.
    let manifest =
        PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").ok_or("CARGO_MANIFEST_DIR is not set")?);
    let include = manifest.join("../../include");
    println!("cargo:rerun-if-changed={}", include.display());
    // call_out.c makes every call into application code: no unwind tables and no sibling calls, so its frames stop any unwind before a Rust frame (design 5.2). They come after $CFLAGS, so a distribution's flags cannot turn them back.
    let units: [(&str, &[&str]); 2] = [
        ("safe_execute", &[]),
        (
            "call_out",
            &[
                "-fno-exceptions",
                "-fno-asynchronous-unwind-tables",
                "-fno-unwind-tables",
                "-fno-optimize-sibling-calls",
            ],
        ),
    ];
    let mut objs = Vec::new();
    for (name, flags) in units {
        let src = format!("csrc/{name}.c");
        println!("cargo:rerun-if-changed={src}");
        let obj = out.join(format!("{name}.o"));
        run(Command::new(&cc)
            .args(["-c", "-O2", "-fPIC", "-Wall", "-Werror"])
            .arg("-I")
            .arg(&include)
            .args(cflags.split_whitespace())
            .args(flags)
            .arg("-o")
            .arg(&obj)
            .arg(&src))?;
        objs.push(obj);
    }
    let _ = std::fs::remove_file(&lib);
    run(Command::new(&ar).arg("crs").arg(&lib).args(&objs))?;
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=pngrs_shim");
    Ok(())
}
