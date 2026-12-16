# Consumer workloads

Programs that Wolfi users run, timed on Wolfi's libpng (the
reference) and on cg-libpng (the port). Each workload runs the Wolfi
program unchanged, once against the system libpng16.so.16 and once with
`LD_LIBRARY_PATH` pointing at a directory holding only the port's library.
The numbers are what swapping the library would change for that program.

These numbers decide release readiness: the consumers are the Wolfi
programs that many users run with libpng on their critical path, and
`scorecard.sh` gives the verdict.

```sh
make bench-vm PROJECT=<gcp-project>                           # reportable: c4a and c4 spot VMs, scorecard
make bench NAME=consumers ARGS="--only <workload> --reps 1"   # a quick look on this machine
make bench NAME=consumers ARGS=--selftest                     # the harness's own checks
```

## How a run works

1. **The swap is shown.** Before timing, a workload calls `prove` on its
   program. With `LD_LIBRARY_PATH`, the loader must initialize libpng16.so.16
   from the port's directory and nowhere else; without it, from Wolfi's
   copy. `prove` reads `LD_DEBUG=libs`, so a library opened with `dlopen`
   counts too. `measure` and `report` refuse to run in a workload where
   `prove` has not passed, so a program that never loads the port (an
   RPATH, a static copy) cannot report a speed. A checkout whose path has
   a colon, a semicolon or a `$`, which `LD_LIBRARY_PATH` cannot carry, is
   refused by `ci/bench.sh` before the build, so no workload starts from one.
2. **The answers must agree.** Each case first runs once on each library.
   The two outputs and exit codes must be byte-identical, or the run stops
   with `MISMATCH <workload> <case>`. Every timed run must give that output
   again. A speed number for a wrong answer is never reported.
3. **Timing.** Each library gets `--reps` timed runs (5 by default). The
   libraries take turns, and the one that goes first swaps every rep. The
   check runs warm the page cache. The median wall time is reported, and
   so is each library's median peak memory over the same runs ("Peak
   memory" below).

`run.sh` then prints a report (`consumers-<arch>.txt`), writes one TSV line
per case (`consumers-<arch>.tsv`: workload, case, unit, reference, port,
speed-up, output, then every repetition's sample on the reference and on
the port, comma-separated, for the scorecard's interval, then each
library's median peak RSS in KiB) and a scorecard for this architecture
(`scorecard-<arch>.md`), all under `target/remote-out/bench/consumers/`.
`make bench-vm` brings each VM's copy back to
`target/vm-out/<run>/<arch>/consumers/`.
The speed-up is the port's over the reference: above 1 means the port is
faster.

| argument | default | effect |
|---|---|---|
| `--only W[,W...]` | all | the workloads to run |
| `--reps N` | `5` | timed runs per library and case |
| `--perturb` | off | change the port's output before comparing, so the run must fail with `MISMATCH` |
| `--selftest` | | the harness's negative checks, on planted workloads, with a copy of the system's libc as the planted library; builds only `peakrss.c`, so it needs `cc` |
| `--NAME VALUE` | | exported to the workloads as `CB_NAME` (for example `--duration 10s` as `CB_DURATION`) |

## Writing a workload

A workload is three things, named after the program:

```
bench/consumers/
├── <name>.sh        sources lib.sh, proves the swap, measures its cases
└── <name>/
    ├── packages     the Wolfi packages it needs, one per line
    └── ...          its inputs: patterns, configs, generators
```

`run.sh` finds every `<name>.sh` here (except its own `lib.sh`, `run.sh`,
`scorecard.sh` and `noise.sh`), so there is no list to edit. A run
installs the missing packages with `apk` as root.

A command-line program, timed per case:

```sh
# bench/consumers/mytool.sh: mytool's search over a generated log.
. "$CB_DIR/lib.sh"
log=$CB_WORK/log
[ -f "$log" ] || awk -f "$CB_DIR/mytool/genlog.awk" > "$log"
prove mytool --version
measure mytool literal  mytool --count 'ERROR' "$log"
measure mytool caseless mytool --count --ignore-case 'timeout|refused' "$log"
```

A server, measured in requests per second: start it on each library, run
the load generator for a fixed time, check that the responses are the
same on both libraries, and call `report` with the medians
(`report WORKLOAD CASE req/s REFERENCE PORT OUTPUT`). Any unit other than
`s`, `ms`, `us` or `ns` counts as "higher is better". To record peak
memory too, append `hwm PID` to one file per library before each
repetition stops the server, and pass the per-repetition sample files
and then those two files as arguments 7 to 10 (`report ... OUTPUT
REF_SAMPLES PORT_SAMPLES REF_RSS PORT_RSS`, one value per line).

Rules for every workload:

- **Prove the swap first.** Call `prove` on the program before any
  `measure` or `report`; both stop the workload without it.
- **Run Wolfi's own program.** Install the package Wolfi ships. Build from
  source only when Wolfi has no usable binary, and say why in the script.
- **Time the critical path.** A case exists because the program spends
  real time in libpng there, on work users do: per request, per
  file, per line, per lookup. Say in the table below why each case is that
  program's critical path.
- **Fixed inputs.** Generate inputs with a fixed seed so the bytes are the
  same on every machine, and pin every download with `fetch URL SHA256`
  (list `curl` in `packages`). Take its path in an assignment of its own,
  `data=$(fetch URL SHA256)`, never inside another command's arguments: a
  shell stops at a failed command substitution only in an assignment.
  Inside `measure`'s arguments the program would run on an empty argument;
  `measure` refuses that, and `run.sh` fails a workload that went on after
  a function of `lib.sh` stopped (its `die`), so a workload cannot catch
  such a failure and fall back to something else.
- **Compare answers that would show a bug.** Counts alone can hide a wrong
  match; print what the program decided (labels, routes, alerts, hashes of
  the output).
- **Size.** About 1 to 5 seconds per timed run on the reference, and the
  whole workload under about 5 minutes at `--reps 5`.

## Peak memory

Each case also records peak resident memory (RSS) on each library, from
the timed runs themselves. `measure` runs each timed command under
`peakrss.c`, which reports the largest `ru_maxrss` of the command and
the processes it waited for; its fork and exec cost both libraries
alike. A server workload that calls `report` itself reads `hwm PID`
before it stops the server: the largest `VmHWM` among the server's
processes, which counts the library's shared pages once. It keeps one
file per library, one KiB value per repetition, and passes them to
`report` as arguments 9 and 10 (see the server recipe above). TSV columns 10
and 11 hold each library's median in KiB (`-` when a workload passes no
samples), the report shows the port's ratio, and the scorecard has a
peak memory table per architecture: each library's median in MiB and
the port's over the reference's, rounded up (above 1 uses more).

Memory has no bar yet, so it changes no verdict.

## Workloads

| workload | program | cases | why it is the critical path |
|---|---|---|---|
| `imagemagick` | Wolfi's ImageMagick (`imagemagick-7`), `magick` | `magick IN pam:OUT` (`<input>-pam`, 6 times per run) and `magick IN png:OUT` (`<input>-png`, twice per run) for four 2048x2048 inputs that `magick` encodes on Wolfi's libpng from the pixels of `imagemagick/genimg.awk` (integer arithmetic and a fixed seed: the same pixels on every machine): `rgb` (8-bit RGB), `rgba`, `rgb16` (16-bit RGB) and `adam7` (8-bit RGB, interlaced). Each case prints the SHA-256 of the file written. | Converting a PNG reads every row through libpng's reader, and writing a PNG sends every row through its writer. In profiling runs, `perf` puts 4.2% to 22.5% of a case's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 41% to 73%, `libMagickCore` 3.7% to 31.6%. A palette input is left out: in profiling it spent 0.0% of its samples in libpng on x86_64. |
| `graphicsmagick` | Wolfi's GraphicsMagick (`graphicsmagick`, Q16), `gm convert` | `gm convert IN pam:OUT` (`<input>-pam`, 6 times per run) and `gm convert IN png:OUT` (`<input>-png`, once per run) for `imagemagick`'s four inputs, made by `gm` on Wolfi's libpng from the same pixels (`imagemagick/genimg.awk`). Each case prints the SHA-256 of the file written. | As for `imagemagick`: every row is read through libpng's reader, and written through its writer for PNG. Wolfi builds GraphicsMagick with modules, so libpng comes in with the PNG coder (`coders/png.so`, opened with `dlopen`). In profiling runs, `perf` puts 5.9% to 24.4% of a case's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 50.6% to 84.8%, `libGraphicsMagick` 0.6% to 8.8%. A palette input is left out: in profiling it spent 0.0% of its samples in libpng on x86_64. |
| `pngcrush` | Wolfi's `pngcrush` | `pngcrush -s -m 1 IN OUT`, 3 times per run (twice for `rgb16`), on `imagemagick`'s four inputs (`imagemagick/inputs.sh`): `rgb`, `rgba`, `rgb16` and `adam7`. Each case prints the SHA-256 of the file written. | pngcrush reads every row of the image through libpng and writes it again with the filter and zlib settings of method 1. In profiling runs, `perf` puts 2.4% to 9.7% of a case's samples in `libpng16.so.16` on x86_64 and 1.3% to 6.5% on aarch64, the most on `adam7`, and 87% to 96% in zlib. A palette input is left out: in profiling it spent 0.0% of its samples in libpng on x86_64. |
| `php-gd` | Wolfi's `php-8.5` with `php-8.5-gd`, `php -n -d extension=gd` | `php-gd/roundtrip.php IN OUT`, one process per run: `imagecreatefrompng`, `imagesavealpha`, `imagepng` with gd's defaults, on `imagemagick`'s four inputs (`imagemagick/inputs.sh`). Each case prints the image's size and the SHA-256 of the PNG written. | The per-request image path of a PHP service: decode an uploaded PNG and encode it again. PHP's gd extension links libpng itself (`gd.so`, `NEEDED libpng16.so.16`). In profiling runs, `perf` puts 8.3% to 18.9% of a case's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 77% to 90%, `gd.so` 0.7% to 1.8%. A palette input is left out: in profiling it spent 0.0% of its samples in libpng on x86_64. |
| `vips` | Wolfi's libvips (`libvips`, 8.19), `vips copy` | `vips copy IN OUT.v`, 8 times per run: libvips's PNG loader decoding `imagemagick`'s four inputs (`imagemagick/inputs.sh`) into its own format. Each case prints the SHA-256 of the decoded image. | Thumbnailing and image services built on libvips load every PNG through libpng (`libvips.so.42`, `NEEDED libpng16.so.16`). In profiling runs, `perf` puts 4.1% to 22.6% of a decode's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 49% to 67%. `vips pngsave` is not timed: libpng had 0.0% to 0.24% of its samples, zlib 87% to 93%, below 1%: a path where the library takes 1% of the time cannot show a regression, so it is left out. A palette input is left out: in profiling it spent 0.1% of its samples in libpng on x86_64. |
| `cairo` | Wolfi's `rsvg-convert` (librsvg 2.63.4 on cairo 1.18.6) | `rsvg-convert -w 2048 -h 2048 cairo/chart.svg -o OUT`, 8 times per run: `alpha` on no background (RGBA PNG) and `opaque` with `-b white` (RGB PNG). `cairo/chart.svg` is a fixed SVG with a gradient. Each case prints the SHA-256 of the PNG written. | cairo writes every PNG it saves through libpng (`libcairo.so.2`, `NEEDED libpng16.so.16`), which makes this the write path of every program that renders to PNG through cairo. In profiling runs, `perf` puts 24% to 48% of a render's samples in `libpng16.so.16` (x86_64 and aarch64), nearly all of it in `png_write_find_filter`, with zlib at 31% to 47% and libcairo at 10% to 23%. |
| `gstreamer` | Wolfi's GStreamer 1.28 (`gstreamer-1.28`, `gst-plugins-base-1.28`, `gst-plugins-good-1.28`), `gst-launch-1.0` | On `imagemagick`'s `rgb`, `rgba` and `adam7` inputs (`imagemagick/inputs.sh`): `<input>-dec`, `filesrc ! pngdec ! filesink` of the decoded frame (6 times per run), and `<input>-png`, `filesrc ! pngdec ! videoconvert ! pngenc ! filesink` (twice per run). Each case prints the SHA-256 of what the pipeline wrote. | `pngdec` feeds libpng's progressive reader (`png_process_data`), the reader of every GStreamer pipeline that takes PNG frames; `pngenc` writes through libpng. In profiling runs, `perf` puts 4.1% to 24.0% of a decode's samples in `libpng16.so.16` (x86_64 and aarch64) and 1.4% to 7.9% of a transcode's, where zlib takes 80% to 90%. A palette input is left out: in profiling it spent 0.3% to 0.5% of its samples in libpng. The 16-bit input is left out too: pngdec makes a 32 MB ARGB64 frame of it, and that path's time was bimodal on the c4a VM with the same library on both sides. |
| `rrdtool` | Wolfi's `rrdtool` | `rrdtool graph OUT --start 1000000000 --end 1000036000 -w 1600 -h 800`, 8 times per run, from an rrd of 10 hours of one-minute samples (`rrdtool/series.awk`, a fixed seed): `line` (`LINE1`) and `area` (a translucent `AREA` under a `LINE2`), with `TZ=UTC`. Each case prints the SHA-256 of the PNG. | Every graph rrdtool draws, for the monitoring front ends built on it, is a PNG that librrd renders with cairo and cairo writes with libpng (`libcairo.so.2`, `NEEDED libpng16.so.16`). In profiling runs, `perf` puts 7.9% to 16.5% of a graph's samples in `libpng16.so.16` (x86_64 and aarch64), libcairo 48% to 63%, zlib 17% to 22%. |
| `jp2a` | Wolfi's `jp2a` 1.3.3 | `jp2a --width=160 IN`, 10 times per run, on `imagemagick`'s four inputs (`imagemagick/inputs.sh`). Each case prints the SHA-256 of the art. | jp2a reads the whole image through libpng (`NEEDED libpng16.so.16`) and then scales it to a few columns, so its time is the decode's. In profiling runs, `perf` puts 7.3% to 24.7% of a run's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 52% to 79%, jp2a 5% to 10%. A palette input is left out, as in the other workloads, whose palette inputs spent 0.0% to 0.5% of their samples in libpng in profiling; jp2a's was not measured. |
| `gd` | Wolfi's libgd tools (`gd`, libgd 3.0.11) | On `imagemagick`'s four inputs (`imagemagick/inputs.sh`): `<input>-dec`, `pngtogd IN OUT` (8 times per run), and `<input>-png`, `webpng -i y` on a fresh copy of the input (twice per run). Wolfi's libgd has GD image support disabled, so `pngtogd` writes nothing and its case compares only exit statuses and messages; the `-png` case prints the SHA-256 of the PNG written. | libgd reads every PNG it opens through libpng (`libgd.so.3`, `NEEDED libpng16.so.16`), and `webpng` writes it back. In profiling runs, `perf` puts 6.7% to 23.2% of a case's samples in `libpng16.so.16` (x86_64 and aarch64), zlib 55% to 80%, libgd 1% to 7%. A palette input is left out: in profiling it spent 0.0% of its samples in libpng. |
| `webp` | Wolfi's libwebp tools (`libwebp-tools`, 1.6.0) | `cwebp -lossless IN -o OUT.webp`, then `dwebp OUT.webp -o OUT.png`, once per run, on `imagemagick`'s four inputs (`imagemagick/inputs.sh`) and `pal`, a 256-colour input that `magick -colors 256` makes from `rgb`. Each case prints the SHA-256 of the WebP and of the PNG. | Converting a PNG to WebP reads it through libpng, and converting back writes one (`cwebp` and `dwebp` both have `NEEDED libpng16.so.16`). In profiling runs, `perf` puts 3.6% to 8.2% of a conversion's samples in `libpng16.so.16` (x86_64 and aarch64), libwebp 60% to 72%, zlib 21% to 34%. |
| `avif` | Wolfi's libavif tools (`libavif-apps`, libavif 1.4.2 with aom 3.15.3 and dav1d 1.5.5) | `avifenc -q 100 -s 10 -j 1 IN OUT.avif`, then `avifdec -j 1 OUT.avif OUT.png`, once per run, on `imagemagick`'s four inputs (`imagemagick/inputs.sh`). Each case prints the SHA-256 of the AVIF and of the PNG. | Converting a PNG to AVIF reads it through libpng, and converting back writes one (`avifenc` and `avifdec` both have `NEEDED libpng16.so.16`; libavif itself does not). In profiling runs, `perf` puts 5.1% to 7.1% of a conversion's samples in `libpng16.so.16` (x86_64 and aarch64), with aom 32% to 36%, dav1d 23% to 34% and zlib 22% to 26%. |
| `pngfix` | Wolfi's `pngfix` (`libpng-utils`) | `pngfix --out=OUT IN`, twice per run, on `imagemagick`'s Adam7-interlaced input (`imagemagick/inputs.sh`, case `adam7`). The case prints the SHA-256 of the file written. | pngfix reads a PNG through libpng and writes it again (`NEEDED libpng16.so.16`). In profiling runs, `perf` puts 3.6% (x86_64) and 1.5% (aarch64) of its samples in `libpng16.so.16` on `adam7`, with zlib at 58% to 69% and pngfix itself at 21% to 22%. On the other three inputs libpng had 0.6% to 1.5%, about the 1% at which a path cannot show a regression, so they are not timed. |
| `openjpeg` | Wolfi's OpenJPEG tools (`openjpeg-tools`, libopenjp2 2.5.4) | `opj_compress -i IN -o OUT.jp2`, then `opj_decompress -i OUT.jp2 -o OUT.png`, once per run, on `imagemagick`'s four inputs (`imagemagick/inputs.sh`). Each case prints the SHA-256 of the JP2 and of the PNG. | Converting a PNG to JPEG 2000 reads it through libpng, and converting back writes one (`opj_compress` and `opj_decompress` both have `NEEDED libpng16.so.16`). In profiling runs, `perf` puts 3.5% to 4.9% of a conversion's samples in `libpng16.so.16` (x86_64 and aarch64), with libopenjp2 at 77% to 80% and zlib at 15% to 17%. |

## Consumer benchmark scorecard

`scorecard.sh` turns the results of each architecture into a verdict per
case, against this bar:

| ratio (port over reference) | verdict |
|---|---|
| 0.95x or better | pass |
| 0.90x to 0.95x, listed in `exceptions.txt` with an open issue | exception |
| below 0.90x, or 0.90x to 0.95x without an exception | block |

The target is 1.00x or better, with a margin over the run's noise. A
median alone cannot show that margin: the same case can read 0.99x in one
run and 1.00x in the next. So each row also gives a 95% interval on the
ratio, from the samples of every repetition. The interval is a bootstrap:
the scorecard redraws each library's samples, with replacement, 2,000
times, takes the ratio of the redrawn medians each time, and keeps the
middle 95% of those ratios. Its seed is fixed, so the same results always
give the same interval, on any awk. Against the target and a noise band
(`--band`, 5% by default, the VMs' noise as a null run measured it;
see "Measuring the noise band" below):

| the 95% interval | target |
|---|---|
| wholly above 1.00x by more than the band | met |
| wholly within the band around 1.00x | within noise |
| wholly below 1.00x by more than the band | below |
| none of these | unclear: this run cannot tell |

Only `met` shows a case faster with a margin. A case short of the target
does not hold the release, but it is work to do; the release verdict
above uses the median ratio. Results from before the samples were kept
(no TSV columns 8 and 9) get no interval, and their target is `met` or
`below` by the median alone.

```sh
sh bench/consumers/scorecard.sh \
  target/vm-out/<run>/arm64/consumers/consumers-aarch64.tsv \
  target/vm-out/<run>/amd64/consumers/consumers-x86_64.tsv
```

`make bench-vm` runs it for you and writes `target/vm-out/<run>/scorecard.md`.

It prints a Markdown scorecard and exits 0 only when no case blocks and
every architecture has results. It also names exceptions whose case now
passes (remove them) and exceptions for cases that no longer exist.
`--pass`, `--floor`, `--target`, `--band` and `--arches` change the bar and the architectures for
an experiment; a release uses the defaults.

## Measuring the noise band

The band is the run-to-run noise of the bench VMs. A null run measures it:
`run.sh --null` times Wolfi's library against a copy of itself, loaded
from its own directory as the port would be, so every case should read
1.00x and what it reads instead is noise. `noise.sh` takes a null run's
results and prints, per architecture, the widest distance of any case's
95% interval from 1.00x: the smallest band at which every case reads
"within noise".

```sh
make bench-vm PROJECT=<gcp-project> ARGS=--null
sh bench/consumers/noise.sh \
  target/vm-out/<run>/arm64/consumers/consumers-aarch64.tsv \
  target/vm-out/<run>/amd64/consumers/consumers-x86_64.tsv
```

The 5% default comes from the null runs of 2026-12-03: 64 cases on each
VM, the widest 3% from 1.00x on the c4a (aarch64) and 5% on the c4
(x86_64). Run it again when the workloads or the VMs change.

## Baseline

Two full runs on the bench VMs (`make bench-vm`), on main `ba53715` (the tree the release is tagged from), all 14 workloads, `--reps 5`, a 5% band, each scored on its own and never combined, and one re-run of two workloads on an aarch64 VM. All VMs were spot VMs in us-central1-a, never preempted, with kernel 7.0.0-1021-gcp:

- **aarch64:** `c4a-standard-16`, Arm Neoverse-V2 (part `0xd4f`);
- **x86_64:** `c4-standard-16`, Intel Xeon Platinum 8581C.

The header of every run, including the 15-repetition one, reads `nproc 16` and `reference: Wolfi's libpng16.so.16 (libpng16-16-1.6.59-r3)`.

| run | aarch64 | x86_64 | scorecard |
|---|---|---|---|
| `20261216-161434-ba53715` | 61 pass, 3 exceptions | 64 pass | READY |
| `20261216-163846-ba53715` | 60 pass, 3 exceptions, 1 block | 64 pass | NOT READY |

The runs differ on one case: aarch64 `gstreamer rgba-dec`, 0.9544 (0.94x to 0.98x, a pass) in the first run and 0.9452 (0.91x to 0.97x, a block) in the second. A case near a threshold is timed again with more repetitions, and a verdict that flips on a re-run is reported as both runs. A third measurement of that case, on an aarch64 VM with `--only gstreamer,jp2a --reps 15` (`ci/bench-vm.sh --arches arm64`, run `20261216-170826-ba53715`, READY), reads 0.9531 (0.94x to 0.97x, a pass), with the other five `gstreamer` cases passing or in their exception. The case passes at 15 reps; the second run's block stays recorded as that run's verdict. `exceptions.txt` is unchanged.

The three aarch64 exceptions, all decodes that the aarch64 reader (no SIMD unfilter or CRC yet) holds back, stay between 0.90x and 0.95x in all three measurements (`gd rgba-dec` is not in the 15-repetition run), so none is stale:

| case | first run | second run | 15 repetitions |
|---|---:|---:|---:|
| gd `rgba-dec` | 0.9401 | 0.9434 | not run |
| gstreamer `adam7-dec` | 0.9497 | 0.9436 | 0.9452 |
| jp2a `rgba` | 0.9429 | 0.9428 | 0.9445 |

Every other case passes in both runs. The lowest x86_64 ratio is `vips rgb16`: 0.9650 and 0.9641, a pass in both, with an interval of 0.96x to 0.97x in the first run and 0.95x to 0.98x in the second. The fastest on both architectures is `cairo alpha`, 1.33x to 1.34x on aarch64 and 1.28x to 1.29x on x86_64.

Peak memory (the port's median over the reference's, from each run's peak memory tables) is at most 1.05x on aarch64 and 1.06x on x86_64, except `jp2a rgb` and `rgba` on aarch64: `rgb` reads 1.03x to 1.25x across the three measurements and `rgba` 0.88x to 1.25x. The `jp2a` peak read about 8.7 MiB or about 10.4 MiB for the same case on either library from one measurement to the next, so its ratio swings between measurements of the same tree.
