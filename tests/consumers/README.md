# Consumer tests

Real Wolfi programs that link `libpng16.so.16` run a fixed workload against cg-libpng and, side by side, against Wolfi's libpng, and must write the same bytes. `ci/consumers.sh` runs them (`make consumers`, `make consumers NAME=<name>`, and the `consumers` check on every pull request and push, on both arches).

## Consumer test script pattern

Each consumer is a directory with a `run.sh`:

```
tests/consumers/
├── README.md             # this file
├── common/workload.sh    # the workload every consumer here runs
└── <name>/
    ├── run.sh            # the consumer's ELF files and its commands
    ├── oracle-call       # asks for the oracle call (below)
    └── expected-failures # the inputs that may differ (optional, below)
```

`ci/consumers.sh` runs the `run.sh` of every directory here, or of the one named (`make consumers NAME=<name>`). There is no list to add a consumer to, and a directory without a `run.sh` fails the check instead of being skipped. A consumer is not named `fence`: its work directory would be the fence's.

A `run.sh` runs under `sh -eu`, in its own directory, so a step that fails ends the consumer as failed. Its environment has:

- `CONSUMER_RUN`: which call this is, `oracle` or `fenced`;
- `CONSUMER_WORK`: the consumer's work directory, `consumers/<name>` under the target directory, which its calls share;
- `LD_LIBRARY_PATH` (in the fenced call) and `LIB_DIR`: the directory with cg-libpng's libpng16.so.16. The variable cannot carry a colon or a semicolon in a directory's name, and the loader replaces some words after a `$`, so the driver fails before the build when that directory's path has any of the three;
- `INCLUDE_DIR`: `include/`;
- `REPO_ROOT`: the repository.

`ci/lib.sh` (`pass`, `fail`, `skip`, the library's names) takes the repository to be the directory above the script's own, which a `run.sh` is not, so a `run.sh` names it first:

```sh
LIB_REPO_ROOT=$REPO_ROOT
. "$REPO_ROOT/ci/lib.sh"
```

### One call or two

Every `run.sh` gets the fenced call (`CONSUMER_RUN=fenced`): inside the fence, with `LD_LIBRARY_PATH` on cg-libpng's library. A consumer passes when that call ends with status 0 and no process tripped the fence.

A consumer whose directory holds a file named `oracle-call` gets the oracle call first (`CONSUMER_RUN=oracle`): outside the fence, where Wolfi's libpng is not a tripwire, with `LD_LIBRARY_PATH` unset, so the suite runs on the original library. That tells a failure of cg-libpng's from one of the suite or the environment. A failed oracle call fails the consumer and the fenced call is not made. The oracle call fetches and builds what both calls need, and leaves it, with its results, in `CONSUMER_WORK` for the fenced call.

### A consumer that cannot run

A `run.sh` that cannot run its suite here (no interpreter, no package) writes its reason to `$CONSUMER_WORK/skipped` and ends with status 0, in either call. `ci/consumers.sh` prints `SKIP consumer <name> <reason>` and makes no further call. A `SKIP` line the `run.sh` prints itself is not enough: without the record, status 0 is a pass.

`CONSUMERS_REQUIRED` names the consumers that must run: `all`, or their names separated by blanks. The consumers check sets it to `all`, since the check installs every consumer itself: there a skip fails the consumer. Unset, as in a local run where a package may be missing, a skip stands. A name that is no consumer, or a value that names none, fails before anything is built.

## The workload

Every consumer here but five (`cairo`, `ghostscript`, `poppler`, `qrencode` and `rrdtool`, which write PNG and do not read it, and run on SVGs, PDFs, text files and data series kept in the tree: "Adding a consumer") runs `common/workload.sh` on the vendored PNG corpus: every `.png` under `tests/upstream/src/contrib/pngsuite` and `.../testpngs`, 199 files, crashers and bad palettes included. For each file the consumer runs its own commands in a directory of its own, and keeps each command's output (`ID.log`), its exit status (`ID.rc`) and the files it wrote. Three runs differ only in `LD_LIBRARY_PATH`:

| run | call | library | must |
|---|---|---|---|
| `oracle` | oracle | Wolfi's `/usr/lib/libpng16.so.16` | succeed on at least one command |
| `oracle-again` | oracle | the same | write the oracle's bytes: the workload is deterministic |
| `port` | fenced | cg-libpng's `libpng16.so.16` (`LIB_DIR`) | write the oracle's bytes, except for the inputs `<name>/expected-failures` lists |

A command that fails in the oracle run (a crasher the consumer rejects) is part of the workload: the port run must fail it the same way, with the same output.

Each run proves which library it loaded: it runs under `LD_DEBUG=files`, and every process that loaded `libpng16.so.16` must have initialized the library under test, and at least one must have. Each ELF file a consumer names must need `libpng16.so.16` (`NEEDED`), which the fence relies on (below).

Wolfi links with `BIND_NOW`, so a consumer that imports a libpng function cg-libpng does not export cannot start against it. Until it can, its fenced call leaves a skip record with how many functions are missing and the first ones; the oracle call still runs. The port run starts on its own once the last one is exported. A consumer that is not installed leaves a skip record in its oracle call.

## The fence

A consumer test counts only if the consumer ran on cg-libpng's library. `LD_LIBRARY_PATH` does not make it so. Wolfi's libpng is installed in the same environment, because the consumers depend on it, and a process with a cleaned environment, an `RPATH` ahead of `LD_LIBRARY_PATH` or a path of its own loads the original and passes.

So each `run.sh` runs inside a fence (`ci/fence.sh`): a namespace in which Wolfi's library, at the path it is installed under, is replaced by a tripwire. A process that loads it is recorded and stopped before its `main` runs, and the consumer fails on the record, whatever its test runner made of the dead child. Before the consumers run, the fence is proved once: a program that needs libpng16.so.16, started inside it with an empty environment (but for `PWD`), has to trip.

The fence needs `bwrap` (the `bubblewrap` package, 0.5.0 or later, for `--clearenv`) and Wolfi's library. The consumers check sets `FENCE_REQUIRED=1`, so it fails without them. Elsewhere `ci/consumers.sh` prints `SKIP consumers-fence` and runs the consumers unfenced; such a run does not prove which library was loaded. The fence works in a CI check's VM, as root, on x86_64 and aarch64; in an unprivileged container `bwrap` cannot make its namespace, and the run is one without a fence.

The fence hides paths, not contents. A consumer that bundles its own copy of libpng, or links it statically from somewhere else, is not caught. `common/workload.sh` rules that out before the runs: the file that makes the calls into libpng must need the shared library (`readelf -d <file>` lists `NEEDED` libpng16.so.16). That is the consumer's binary when it links the library itself; when it reaches the library through a library of its own (a tool that needs `libfoo.so`, which needs libpng16.so.16), it is asked of that library.

## Consumers

The first five are the largest PNG users in Wolfi that run from the command line; the others follow them. Each is pinned in the dev environment to the release Wolfi ships:

| Consumer | Package | Commands per input | libpng functions imported | Status |
|---|---|---|---|---|
| `pngfix` | libpng-utils | `pngfix --out=out.png in.png` | 15 | Pass |
| `pngcrush` | pngcrush | `pngcrush -s -m 1 in.png out.png` | 92 | Pass, three inputs listed (ABI-017) |
| `gd` | gd | `pngtogd` (Wolfi's libgd has no GD or GD2 support, so it writes an empty file), then `webpng -d -l` (what libgd decoded, and the palette), `webpng -a` (every pixel that is not opaque) and `webpng -i y`, which writes the decoded image back to PNG through libgd's encoder | 33 | Pass |
| `graphicsmagick` | graphicsmagick | `gm convert` to PAM and to PNG | 67 | Pass |
| `imagemagick` | imagemagick-7 | `magick` to PAM and to PNG, without date and time chunks | 77 | Pass |
| `php-gd` | php-8.5-gd | `php` with `imagecreatefrompng`, then `imagepng` with alpha saved | 35 | Pass |
| `vips` | libvips | `vips copy` to a `.v` file, `vips pngsave` of it, and `vipsheader -a` of the PNG, with the process id and the time removed from the output | 49 | Pass |
| `webp` | libwebp-tools | `cwebp -lossless -metadata all` of each input, then `dwebp` of its output | 38 | Pass |
| `cairo` | rsvg-convert | `rsvg-convert` of an SVG to PNG at 64, 1024 and 256 pixels, the last on a background colour; cairo writes the PNG (libcairo links libpng, rsvg-convert does not) | 33 | Pass |
| `ghostscript` | ghostscript | `gs` of a PDF to one PNG per page, with the devices png16m (at 72 and 300 dpi), pngalpha, png256, pnggray and png48 | 20 | Pass |
| `poppler` | poppler-utils | `pdftoppm -png` of ghostscript's PDFs, one PNG per page: RGB at 72 and 300 dpi, `-gray` and `-mono`; libpoppler writes the PNG (libpoppler links libpng, pdftoppm does not) | 32 | Pass |
| `avif` | libavif-apps | `avifenc -q 100 -s 10 -j 1` of each input, then `avifdec -j 1` of its output to PNG | 47 | Pass |
| `heif` | libheif | `heif-enc -L` (lossless) of each input, then `heif-dec` of its output to PNG | 38 | Pass |
| `gstreamer` | gst-plugins-good-1.28 | `gst-launch-1.0 filesrc ! pngdec ! videoconvert ! pngenc ! filesink`: pngdec reads through `png_process_data`, the progressive reader; libgstpng writes the PNG (libgstpng links libpng, gst-launch-1.0 does not) | 31 | Pass |
| `openjpeg` | openjpeg-tools | `opj_compress` of each input to JP2, with the encode time removed from its output, then `opj_decompress -quiet` of the JP2 to PNG | 25 | Pass |
| `jp2a` | jp2a | `jp2a --width=80` of each input, as text and with `--colors --color-depth=24` (each character's RGB colour); the output is the command's log | 27 | Pass |
| `tesseract` | tesseract, tesseract-eng | `tesseract in.png stdout --psm 6 quiet` on one thread (`OMP_THREAD_LIMIT=1`): libtesseract decodes the PNG, and the text it reads is the command's log | 40 | Pass |
| `qrencode` | qrencode | `qrencode -r` of each text file of its own to a PNG QR code: at two sizes, at level H without margin, in 8-bit mode, and as PNG32 with translucent colours | 12 | Pass |
| `rrdtool` | rrdtool | `rrdtool graph` of a series of its own, loaded into an rrd from a fixed start, in UTC: a line, a translucent area and a small graph without axes; libcairo writes the PNG (librrd draws through libcairo; both link libpng, rrdtool does not) | 36 | Pass |

The programs come from the installed packages and the corpus from the tree, so a run downloads nothing but crates. One run of all nineteen took 519 s in a VM on 2026-12-02, and another 1387 s; runs of nine to eighteen took from 244 s to 922 s in other VMs that day, so the time depends on the machine.

## Expected failures

`tests/consumers/<name>/expected-failures` lists, one per line, an input (its path under `tests/upstream/src/contrib`, or under the consumer's `inputs/` for a consumer with inputs of its own) whose files may differ under cg-libpng, and the reason: an `ABI-nnn` entry (`docs/abi/ABI-nnn.md`) with status active, or `TODO(#n)`, checked as `ci/conformance.sh` checks `tests/upstream/deviations.txt` (one helper, `reason_problem` in `ci/lib.sh`), in the oracle call before anything runs. The list is strict both ways: an input that differs and is not listed fails the check, and so does a listed input that no longer differs. A new entry needs the active ABI entry the same change adds, which a maintainer approves.

The `port-run` check (`ci/consumers-port-test.sh`) holds the workload's checks through `ci/consumers.sh` in a planted tree, with a stand-in port, a copy of Wolfi's library: an unlisted difference, a stale entry and each kind of bad reason fail, and a listed difference passes. The `consumers-tests` lint check (`ci/consumers-test.sh`) holds the driver's contract on toy consumers.

## Adding a consumer

Add a directory `tests/consumers/<name>/` with an empty `oracle-call` and a `run.sh` that sources `ci/lib.sh` and `common/workload.sh`, defines `elves` (the ELF files that import libpng, whose imports decide whether the port run can start) and `work` (the commands for one input, each through `cmd ID PROGRAM ARGS...`), and calls `consumer_run`; and add its package to the dev environment, pinned. A command whose output holds a time, a path outside its directory or anything else that changes between runs fails the `oracle-again` comparison: turn that off with the program's own options (pngcrush's `-s`, ImageMagick's `png:exclude-chunks=date,time`).

A consumer that writes PNG and does not read it (cairo, through `rsvg-convert`, renders SVG; ghostscript and poppler render PDF; qrencode encodes text; rrdtool graphs a series) cannot take the corpus as its input. Its `run.sh` sets `input_dir` (`$PWD/inputs`, a directory of its own, or another consumer's: poppler renders ghostscript's PDFs) and `input_ext` (`svg`) before `consumer_run`: the inputs are then the files of that directory with that extension, each is `in.<ext>` in the directory `work` runs in, and `expected-failures` names them by their path under `inputs/`: only an input can be named (an entry for another file, of another extension, fails before anything runs), and an input's name has only letters, digits, `.`, `_`, `-` and `/` in it. `input_dir` and `input_ext` are cleared when `common/workload.sh` is sourced, so the environment cannot set them. `ci/consumers-port-test.sh` holds this with toy consumers: the inputs it runs and the files of another extension it leaves out, an entry that is no input, a name with a character outside that set (a blank, a glob character, a `#`, a newline), `input_dir` without `input_ext`, a directory without files, and the variables in the environment of a corpus consumer.
