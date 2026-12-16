# Fuzzing cg-libpng

Fuzz targets for cg-libpng, built with libFuzzer on the stable
toolchain. There is no cargo-fuzz and no nightly: `ci/fuzz.sh` passes
the SanitizerCoverage flags that cargo-fuzz would. It
needs cargo and a C++ compiler, on Linux.

```sh
# Run a target for 600 seconds
sh ci/fuzz.sh run chunks 600

# Run every target
sh ci/fuzz.sh run all 600
```

## Targets

| Target | What it tests |
|--------|--------------|
| `chunks` | The core's chunk framing with arbitrary bytes: the sequence of chunks is clean, ends in an error or the end of the input, and accounts for bytes of the input |

A target is a file `fuzz/fuzz_targets/<name>.rs` (cargo-fuzz's layout) and
a `[[bin]]` of the same name in `fuzz/Cargo.toml`, a workspace of its own
(`[workspace]`) whose `Cargo.lock` is committed. `ci/fuzz.sh` takes its
targets from that directory, so there is no list to add a new one to.
`ci/fuzz.sh check` runs rustfmt and clippy `-D warnings` over the crate,
which the lint check does not see, and fuzz-replay runs it first.

## Seed corpus

`ci/fuzz.sh run` starts each target from upstream's PNG files, which
`tests/upstream/src/contrib` holds (`pngsuite`, `testpngs` and its
`crashers`, `png-3` and `badpal` directories). They are read-only seeds;
the fuzzer writes what it finds to `fuzz/corpus/<target>/`, which git
ignores.

## Regression files

Regression files live in `fuzz/regressions/<target>/`. They are replayed
on every PR by the fuzz-replay CI check. A file anywhere else under
`fuzz/regressions/` (one level up, or deeper) fails that check, since it
would never be replayed; `README` files are ignored.

## A crash workflow

1. `ci/fuzz.sh run` prints each crashing input as base64, with the
   command that replays it, and keeps the file under
   `target/fuzz/artifacts/<target>/`
2. Create regression file: `fuzz/regressions/<target>/<name>`
3. File an issue citing the file and the panic
4. Land the regression file **with the fix**, not before
5. Replay runs on every PR (fuzz-replay check)

## Reproducing

```sh
# Build fuzz targets
sh ci/fuzz.sh build

# Reproduce from an artifact
target/fuzz/<host>/release/<target> <artifact>
```

## Differential fuzzing

The differential target feeds the same input to cg-libpng and Wolfi's libpng and fails on any input where their results differ, unless a documented ABI entry names the difference. It is not part of the public copy of this directory.

## CI integration

`make fuzz` runs the fuzzer for `FUZZ_SECONDS` (default 600).
`make fuzz-replay` replays all regression files.
`make fuzz-diff` and the on-request `fuzz-diff` check run the differential target.
