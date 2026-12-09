# Benchmarks

Performance benchmarks comparing cg-libpng against libpng
1.6.59.

## Goals

1. **No regression**: cg-libpng should not be significantly slower than
   libpng for common operations.
2. **Measure what matters**: benchmark the operations that consumers
   actually use, not synthetic micro-benchmarks.
3. **Reproducible**: reportable benchmarks run on VMs of fixed machine
   types (`make bench-vm`), for consistent hardware and environment.

## Benchmark suites

Every port has the consumer suite. It is the one that decides release
readiness:

| Suite | What it measures | How to run |
|-------|-----------------|------------|
| `consumers` | Wolfi programs that use libpng, on their critical paths, timed on Wolfi's libpng and on cg-libpng, with identical output required ([`consumers/README.md`](consumers/README.md)) | `make bench-vm PROJECT=<gcp-project>` |

A port adds its own suites beside it, for the library's internals and to
explain a consumer number (`bench/<suite>/run.sh`, run with
`make bench NAME=<suite>`). cg-libpng has two suites of its own:

| suite | what it measures | how to run |
|-------|------------------|------------|
| `rows` | `png_read_row` (`bench/rows/rr.c`: 512x512 images, plain and Adam7, into rows and display rows) and `png_write_row` with all five filters (`bench/rows/rw.c`: 1024x512 images, RGB, RGBA, 16-bit, palette and gray, stored and at level 1), the port against Wolfi's libpng on the same image bytes: medians of alternating runs, and the cycles ratio where `perf` is installed; differing decoded rows or written bytes fail it | `make bench NAME=rows` |
| `unkchunks` | `png_read_info` with unknown chunks kept and the chunk limit lifted (`bench/unkchunks/gen.c`: 1x1 gray images with 64 chunks of 256 KiB, 2000 of 100 B and one of 16 MiB), the port against Wolfi's libpng on the same bytes: medians of alternating runs, the speed ratio (Wolfi's time over the port's) with the range of the per-pair ratios; stored chunks that hash differently on the two libraries fail it. `bench/unkchunks/cg.sh` counts the same reads under callgrind | `make bench NAME=unkchunks` |

## Running

`bench/run.sh` is the port's own runner: it builds what it measures,
times cg-libpng against Wolfi's libpng, and fails where the two
libraries' outputs differ. `make bench` runs it on this machine
(through `ci/bench.sh`), and so does the on-request `bench` CI check on
amd64 and arm64 (label a pull request `ci/run:bench`). Both print SKIP
until `bench/run.sh` exists. `make bench NAME=<suite>` runs
`bench/<suite>/run.sh` instead (`ci/bench.sh --suite <suite>`).

Reportable numbers come from `make bench-vm PROJECT=<gcp-project>`
(`ci/bench-vm.sh`): a `c4a-standard-16` and a `c4-standard-16` spot VM,
created for the run in the GCP project given and deleted after it (on an
interrupt too), with the scorecard over both. `make bench` and the
on-request check run on machines whose CPU they do not choose, so their
numbers are not reportable: use them to see that a benchmark runs.

```sh
# The port's own runner
make bench

# The consumer suite, reportable: a c4a and a c4 spot VM, then the scorecard
make bench-vm PROJECT=<gcp-project>
make bench-vm PROJECT=<gcp-project> ARGS="--only mytool --reps 9"

# The port's own bench/run.sh on the same VMs
make bench-vm PROJECT=<gcp-project> NAME=none

# Any suite, on this machine: not reportable
make bench NAME=consumers ARGS="--only mytool --reps 1"
```

## Micro-benchmarks

Proof pull requests that change a hot loop measure it before and after
with a micro-benchmark beside the code. These are not part of
`make bench`; they time one function of cg-libpng, not cg-libpng
against libpng.

| example | measures |
|---|---|
| `crates/cg-libpng-core/examples/unfilter_bench.rs` | `filter::unfilter`: each row filter, rows of 64 B, 1 KiB and 12 KiB, 1, 3, 4 and 8 bytes per pixel |
| `crates/cg-libpng-core/examples/wfilter_bench.rs` | `wfilter::find_filter` with all five filters: palette, RGB, RGBA and 16-bit RGB rows of 64 B, 1 KiB and 12 KiB |

```sh
cargo run --release -p cg-libpng-core --example unfilter_bench
cargo run --release -p cg-libpng-core --example wfilter_bench
```

To compare two revisions, build the example in a worktree of each and
run the two binaries in turn, several times, on the same machine. Take
each case's best, and treat moves of a few percent in code that did not
change as noise.

## Profiling

```sh
# perf is available on Wolfi
apk add perf

# Record a profile
perf record --call-graph dwarf <benchmark command>

# View the profile
perf report
```

## Regression bars

None yet.
