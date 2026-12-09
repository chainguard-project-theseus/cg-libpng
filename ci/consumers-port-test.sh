#!/bin/sh
# ci/consumers-port-test.sh: holds the port run of tests/consumers/common/
# workload.sh (its comparison with the oracle, its expected-failures checks,
# its skip record and its load proof) through ci/consumers.sh, with a
# stand-in port in place of cg-libpng.
#
# The tree is planted: ci/consumers.sh, ci/fence.sh and ci/lib.sh,
# tests/consumers/common/ and pngfix's run.sh and oracle-call, the corpus
# by a link, a target directory outside the tree (CARGO_TARGET_DIR), and a
# scripts/build.sh that builds nothing but copies the stand-in port
# (STANDIN, a directory) where cg-libpng's library would be. The stand-ins:
# a copy of Wolfi's libpng16.so.16, so the port run loads it, imports
# nothing it lacks, and runs. pngfix runs on three corpus files
# (CONSUMERS_INPUTS), with its expected-failures written for each case.
# The cases:
#   same        the copy, no list: PASS, 0 inputs differ;
#   stale       the copy, one input listed: FAIL, listed but the same bytes;
#   unlisted    the copy with libpng's "out of place" message changed to
#               "out of placX", so pngfix's report on huge_iCCP_chunk.png
#               (IEND: out of place) differs and nothing else does: FAIL,
#               that input differs unlisted, and the log shows the
#               differing line of pngfix's report;
#   listed      that copy, huge_iCCP_chunk.png listed under ABI-001: PASS,
#               1 input differs as listed;
#   reasons     entries citing ABI-999999 (not in the ledger), ABI-002
#               (planned, not active), ABI-12x, TODO(#5)junk, no reason,
#               and a file outside the corpus: each FAILs, before any run;
#   unterminated  the changed copy with huge_iCCP_chunk.png listed with no
#               reason on a last line without a newline: FAILs as having
#               no reason, before any run;
#   wrongload   the copy with its ELF header's e_machine zeroed: nm still
#               reads its exports, so the port run starts, but the loader
#               passes over it and loads Wolfi's /usr/lib/libpng16.so.16,
#               so the run compares Wolfi's library with itself. Inside
#               the fence that library is the tripwire, which must FAIL
#               it; outside, the load proof must, naming the library each
#               process initialized;
#   skipped     a stand-in that exports nothing, so pngfix imports what it
#               lacks: its fenced call leaves a skip record, SKIP, and the
#               run passes; with CONSUMERS_REQUIRED=all, or pngfix, it
#               FAILs;
#   tripped     a stand-in whose libpng16.so.16 is a link to Wolfi's, so
#               the port run loads Wolfi's library through the stand-in's
#               path: inside the fence that is the tripwire, and the run
#               must FAIL naming the process. Where the fence cannot be
#               built it FAILs with FENCE_REQUIRED=1, which the port-run
#               check sets, and prints SKIP elsewhere.
# A consumer with inputs of its own (input_dir and input_ext, which
# common/workload.sh documents) is held by pngfix on two PNG files in its
# own inputs/, one under a subdirectory, with no CONSUMERS_INPUTS:
#   own         the copy: it runs on those two files and not the corpus
#               (2 processes), PASS, 0 inputs differ;
#   own-stale   the copy, sub/two.png listed: FAIL, listed but the same
#               bytes, the input named by its path under inputs/;
#   own-corpus  a corpus file listed that is not an input of its own: FAIL,
#               before any run;
#   own-noext   input_dir set and not input_ext: FAIL before any run;
#   own-empty   an input_dir with no .png file: FAIL before any run;
#   own-ext     inputs/readme.txt, which the .png inputs leave out, listed:
#               FAIL, not an input, before any run;
#   own-blank   an input named "two panels.png": FAIL before any run;
#   own-glob    an input named "[i]nputs.png", which as a pattern would
#               match another file: FAIL before any run;
#   own-bracket an input named "panel].png": FAIL before any run, naming
#               the characters a name may have;
#   own-hash    an input named "#hash.png", which expected-failures could
#               not list (a comment): FAIL before any run;
#   own-newline an input named "one.png<newline>two.png": FAIL before any
#               run (as two lines of the list it would have run both
#               inputs twice);
#   envleak     pngfix, a corpus consumer, with input_dir and input_ext in
#               its environment: PASS on the corpus files, as without them;
#   allpass-fail all_must_pass=yes, and sub/two.png's command runs a
#               program that does not exist (exit 127) in every run: FAIL,
#               naming sub/two.png/fix (exit 127);
#   allpass-off the same without all_must_pass: PASS, the runs comparing
#               equal (what all_must_pass is for);
#   cmd-blank   a command whose ID is "fix 0" (a blank in it), then a good
#               one: FAIL, the ID refused, before its tally line could shift
#               the status, although the good command loads the library;
#   allpass-ok  all_must_pass=yes, every command succeeding and writing
#               options.rc ("mode=fast"), a file whose name ends as a
#               status's does: PASS.
# The oracle-again check (two runs on Wolfi's library differ) has no case:
# it needs a workload whose output varies between runs, and pngfix's is
# fixed. The driver's own contract (the calls, CONSUMERS_REQUIRED, the
# refusals) is ci/consumers-test.sh's.
# The reasons are checked against a planted ledger (ABI_LEDGER) with
# ABI-001 active and ABI-002 planned, so entries docs/abi/ gains or
# retires later do not change these cases.
# The port-run check (.chainguard/ci/consumers.yaml) runs it.
set -eu

. "$(dirname "$0")/lib.sh"

fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT

mkdir "$fixture/abi"
printf '%s\n' '### ABI-001: stand-in active entry' '' '- **Status:** active' >"$fixture/abi/ABI-001.md"
printf '%s\n' '### ABI-002: stand-in planned entry' '' '- **Status:** planned' >"$fixture/abi/ABI-002.md"
export ABI_LEDGER="$fixture/abi"

# The planted tree.
plant=$fixture/tree
mkdir -p "$plant/ci" "$plant/scripts" "$plant/include" "$plant/tests/consumers" "$plant/tests/upstream/src"
cp "$REPO_ROOT/ci/consumers.sh" "$REPO_ROOT/ci/fence.sh" "$REPO_ROOT/ci/lib.sh" "$plant/ci/"
cp -R "$REPO_ROOT/tests/consumers/common" "$plant/tests/consumers/"
mkdir "$plant/tests/consumers/pngfix"
cp "$REPO_ROOT/tests/consumers/pngfix/run.sh" "$REPO_ROOT/tests/consumers/pngfix/oracle-call" \
  "$plant/tests/consumers/pngfix/"
ln -s "$REPO_ROOT/tests/upstream/src/contrib" "$plant/tests/upstream/src/contrib"
cat >"$plant/scripts/build.sh" <<'EOF'
#!/bin/sh
set -eu
. "$(dirname "$0")/../ci/lib.sh"
rm -rf "$RELEASE_DIR"
mkdir -p "$RELEASE_DIR"
cp -P "$STANDIN"/* "$RELEASE_DIR/"
EOF

lib=$(readlink -f /usr/lib/$SONAME)
mkdir -p "$fixture/copy" "$fixture/changed" "$fixture/wrong" "$fixture/empty" "$fixture/aswolfi"
# A library with the SONAME and no exports.
cc -shared -o "$fixture/empty/$SONAME" -Wl,-soname,"$SONAME" -x c /dev/null
# Wolfi's library itself, through the stand-in's directory.
ln -s "$lib" "$fixture/aswolfi/$SONAME"
for d in copy changed wrong; do
  cp "$lib" "$fixture/$d/"
  ln -s "${lib##*/}" "$fixture/$d/$SONAME"
done
# e_machine (two bytes at offset 18) zeroed: the loader refuses the file
# for this host and takes the next libpng16.so.16 on its path.
printf '\000\000' | dd of="$fixture/wrong/${lib##*/}" bs=1 seek=18 conv=notrunc 2>/dev/null
# Each "out of place" in the changed copy ends in X instead of e.
offsets=$(grep -obUaF 'out of place' "$lib" | cut -d: -f1)
[ -n "$offsets" ] || { fail "no \"out of place\" in $lib: the unlisted case has no difference to find"; exit 1; }
for o in $offsets; do
  printf X | dd of="$fixture/changed/${lib##*/}" bs=1 seek=$((o + 11)) conv=notrunc 2>/dev/null
done

differs=testpngs/crashers/huge_iCCP_chunk.png
inputs="pngsuite/basn0g01.png pngsuite/basn2c08.png $differs"

# run CASE STANDIN LIST [VAR=VALUE...]: the planted ci/consumers.sh pngfix
# with the stand-in STANDIN, LIST as pngfix's expected-failures (none when
# empty, the file the caller wrote when -) and each VAR=VALUE in its environment, its target directory
# $fixture/CASE.target; its output in $fixture/CASE.out, its status in $rc.
# CONSUMERS_REQUIRED and FENCE_REQUIRED come only from VAR=VALUE.
run() {
  _c=$1 _p=$2
  if [ "$3" != - ]; then
    rm -f "$plant/tests/consumers/pngfix/expected-failures"
  fi
  [ -z "$3" ] || [ "$3" = - ] || printf '%s\n' "$3" >"$plant/tests/consumers/pngfix/expected-failures"
  shift 3
  rc=0
  (
    unset CONSUMERS_REQUIRED FENCE_REQUIRED
    env STANDIN="$_p" CONSUMERS_INPUTS="$inputs" CARGO_TARGET_DIR="$fixture/$_c.target" "$@" \
      sh "$plant/ci/consumers.sh" pngfix
  ) >"$fixture/$_c.out" 2>&1 </dev/null || rc=$?
}

# expect CASE STATUS TEXT...: the run of CASE exited STATUS (0 or nonzero)
# and printed each TEXT.
expect() {
  _case=$1
  _want=$2
  shift 2
  _ok=yes
  case $_want in
    0) [ "$rc" -eq 0 ] || _ok= ;;
    *) [ "$rc" -ne 0 ] || _ok= ;;
  esac
  for t in "$@"; do
    grep -qF -- "$t" "$fixture/$_case.out" || { _ok=; info "$_case: missing: $t"; }
  done
  if [ -n "$_ok" ]; then
    pass "consumers $_case"
  else
    fail "consumers $_case (status $rc):"
    sed 's/^/  | /' "$fixture/$_case.out"
  fi
}

# no_run CASE: the run of CASE ran no workload.
no_run() {
  if [ -e "$fixture/$1.target/consumers/pngfix/oracle.tally" ]; then
    fail "consumers $1: the workload ran despite invalid entries"
  fi
}

run same "$fixture/copy" ""
expect same 0 "pngfix (port): 3 processes loaded $fixture/same.target/release/${lib##*/}" \
  "PASS consumer pngfix against cg-libpng" "0 inputs differ as listed" "PASS consumer pngfix"

run stale "$fixture/copy" "pngsuite/basn0g01.png TODO(#52)"
expect stale 1 "FAIL consumer pngfix: listed but the same bytes" "  pngsuite/basn0g01.png"

run unlisted "$fixture/changed" ""
expect unlisted 1 "FAIL consumer pngfix: differs under cg-libpng, unlisted" "  $differs" \
  "IEND:_out_of_placX"
if grep -qF "  pngsuite/" "$fixture/unlisted.out"; then
  fail "consumers unlisted: an input that does not differ was reported"
fi

run listed "$fixture/changed" "$differs ABI-001: the stand-in's changed message"
expect listed 0 "PASS consumer pngfix against cg-libpng" "1 inputs differ as listed"

run reasons "$fixture/copy" "pngsuite/basn0g01.png ABI-999999
pngsuite/basn2c08.png ABI-002
$differs ABI-12x
pngsuite/basn0g01.png TODO(#5)junk
pngsuite/basn2c08.png
pngsuite/no-such-file.png TODO(#52)"
expect reasons 1 "ABI-999999 is not in docs/abi/ (no docs/abi/ABI-999999.md)" \
  "ABI-002 is not active in docs/abi/ABI-002.md" \
  "unrecognized reason format (ABI-nnn or TODO(#n)): ABI-12x" \
  "unrecognized reason format (ABI-nnn or TODO(#n)): TODO(#5)junk" \
  "pngsuite/basn2c08.png has no reason" \
  "pngsuite/no-such-file.png is not a corpus file" \
  "FAIL consumer pngfix: its oracle call, on Wolfi's libpng (exit 1)"
no_run reasons

# The same check on a last line with no newline, which `read` alone skips.
printf '%s' "$differs" >"$plant/tests/consumers/pngfix/expected-failures"
run unterminated "$fixture/changed" -
expect unterminated 1 "$differs has no reason"
no_run unterminated

# Inside the fence the loader's fallback is the tripwire, which the driver
# reports; outside, the load proof fails it.
run wrongload "$fixture/wrong" ""
if grep -qF "PASS inside the fence" "$fixture/wrongload.out"; then
  expect wrongload 1 "FAIL consumer pngfix: a process loaded Wolfi's libpng, not cg-libpng's library:"
else
  expect wrongload 1 "FAIL consumer pngfix could not run against the port library" \
    "pngfix (port): not $fixture/wrongload.target/release/${lib##*/}: /usr/lib/$SONAME"
fi

run skipped "$fixture/empty" ""
expect skipped 0 "SKIP consumer pngfix imports" "PASS consumer pngfix against Wolfi's library"
run skipped-all "$fixture/empty" "" CONSUMERS_REQUIRED=all
expect skipped-all 1 "FAIL consumer pngfix: SKIP where the check installs it: imports"
run skipped-named "$fixture/empty" "" CONSUMERS_REQUIRED=pngfix
expect skipped-named 1 "FAIL consumer pngfix: SKIP where the check installs it: imports"

run tripped "$fixture/aswolfi" ""
if grep -qF "PASS inside the fence" "$fixture/tripped.out"; then
  expect tripped 1 "FAIL consumer pngfix: a process loaded Wolfi's libpng, not cg-libpng's library:" \
    "exe /usr/bin/pngfix"
elif [ "${FENCE_REQUIRED:-0}" = 1 ]; then
  fail "consumers tripped: no fence, with FENCE_REQUIRED=1:"
  sed 's/^/  | /' "$fixture/tripped.out"
else
  skip consumers-tripped "no fence here: $(grep -F 'SKIP consumers-fence' "$fixture/tripped.out" | head -n 1)"
fi

# Consumers with inputs of their own: pngfix on PNG files in inputs/.
own_plant() {
  _n=$1
  mkdir -p "$plant/tests/consumers/$_n/inputs/sub"
  : >"$plant/tests/consumers/$_n/oracle-call"
  cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/$_n/inputs/one.png"
  cp "$corpus_dir/pngsuite/basn2c08.png" "$plant/tests/consumers/$_n/inputs/sub/two.png"
  echo "not an input: its extension is not png" >"$plant/tests/consumers/$_n/inputs/readme.txt"
  cat >"$plant/tests/consumers/$_n/run.sh" <<EOF2
#!/bin/sh
LIB_REPO_ROOT=\$REPO_ROOT
. "\$REPO_ROOT/ci/lib.sh"
. "\$REPO_ROOT/tests/consumers/common/workload.sh"
${2:-input_dir=\$PWD/inputs}
${3:-input_ext=png}
elves() { echo /usr/bin/pngfix; }
work() { cmd fix pngfix --out=out.png in.png; }
consumer_run
EOF2
}
corpus_dir=$REPO_ROOT/tests/upstream/src/contrib
own_plant own
own_plant own-noext 'input_dir=$PWD/inputs' ':'
own_plant own-empty 'input_dir=$PWD/empty' 'input_ext=png'
mkdir "$plant/tests/consumers/own-empty/empty"
own_plant own-blank
cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/own-blank/inputs/two panels.png"
own_plant own-glob
cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/own-glob/inputs/[i]nputs.png"
own_plant own-bracket
cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/own-bracket/inputs/panel].png"
own_plant own-hash
cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/own-hash/inputs/#hash.png"
own_plant own-newline
nl='
'
cp "$corpus_dir/pngsuite/basn0g01.png" "$plant/tests/consumers/own-newline/inputs/one.png${nl}two.png"

# allpass_plant NAME SETTING: a consumer with inputs of its own whose
# command for sub/two.png runs a program that does not exist, unless NAME
# is allpass-ok, with SETTING (all_must_pass=yes, or :) before
# consumer_run.
allpass_plant() {
  own_plant "$1"
  _work='work() { cmd fix pngfix --out=out.png in.png; echo mode=fast > options.rc; }'
  [ "$1" = allpass-ok ] ||
    _work='work() { case $PWD in */sub/two.png) cmd fix ./no-such-test ;; *) cmd fix pngfix --out=out.png in.png ;; esac; }'
  sed -i -e "s|^work() .*|$_work|" -e "s|^consumer_run\$|$2\nconsumer_run|" \
    "$plant/tests/consumers/$1/run.sh"
}
allpass_plant allpass-fail all_must_pass=yes
allpass_plant allpass-off :
allpass_plant allpass-ok all_must_pass=yes
own_plant cmd-blank
sed -i 's|^work() .*|work() { cmd "fix 0" pngfix --out=out.png in.png; cmd fix pngfix --out=out.png in.png; }|' \
  "$plant/tests/consumers/cmd-blank/run.sh"

# run_own CASE NAME: the planted ci/consumers.sh NAME with the copy as the
# stand-in port, its output in $fixture/CASE.out, its status in $rc.
run_own() {
  rc=0
  (
    unset CONSUMERS_REQUIRED FENCE_REQUIRED
    env STANDIN="$fixture/copy" CARGO_TARGET_DIR="$fixture/$1.target" \
      sh "$plant/ci/consumers.sh" "$2"
  ) >"$fixture/$1.out" 2>&1 </dev/null || rc=$?
}

run_own own own
expect own 0 "inputs: 2 .png files under tests/consumers/own/inputs" \
  "own (port): 2 processes loaded $fixture/own.target/release/${lib##*/}" \
  "PASS consumer own against cg-libpng" "0 inputs differ as listed"

printf '%s\n' "sub/two.png TODO(#52)" >"$plant/tests/consumers/own/expected-failures"
run_own own-stale own
expect own-stale 1 "FAIL consumer own: listed but the same bytes" "  sub/two.png"

printf '%s\n' "pngsuite/basn0g01.png TODO(#52)" >"$plant/tests/consumers/own/expected-failures"
run_own own-corpus own
expect own-corpus 1 "pngsuite/basn0g01.png is not an input of the consumer" \
  "FAIL consumer own: its oracle call, on Wolfi's libpng (exit 1)"
if [ -e "$fixture/own-corpus.target/consumers/own/oracle.tally" ]; then
  fail "consumers own-corpus: the workload ran despite an entry that is no input"
fi
rm -f "$plant/tests/consumers/own/expected-failures"

printf '%s\n' "readme.txt TODO(#52)" >"$plant/tests/consumers/own/expected-failures"
run_own own-ext own
expect own-ext 1 "readme.txt is not an input of the consumer" \
  "FAIL consumer own: its oracle call, on Wolfi's libpng (exit 1)"
if [ -e "$fixture/own-ext.target/consumers/own/oracle.tally" ]; then
  fail "consumers own-ext: the workload ran despite an entry that is no input"
fi
rm -f "$plant/tests/consumers/own/expected-failures"

run_own own-blank own-blank
expect own-blank 1 "an input's name has a character outside letters, digits, . _ - and /: ./two panels.png" \
  "FAIL consumer own-blank: its oracle call, on Wolfi's libpng (exit 1)"

run_own own-glob own-glob
expect own-glob 1 "an input's name has a character outside letters, digits, . _ - and /: ./[i]nputs.png" \
  "FAIL consumer own-glob: its oracle call, on Wolfi's libpng (exit 1)"

run_own own-bracket own-bracket
expect own-bracket 1 "an input's name has a character outside letters, digits, . _ - and /: ./panel].png" \
  "FAIL consumer own-bracket: its oracle call, on Wolfi's libpng (exit 1)"

run_own own-hash own-hash
expect own-hash 1 "an input's name has a character outside letters, digits, . _ - and /: ./#hash.png" \
  "FAIL consumer own-hash: its oracle call, on Wolfi's libpng (exit 1)"

run_own own-newline own-newline
expect own-newline 1 "an input's name has a character outside letters, digits, . _ - and /: ./one.png" \
  "FAIL consumer own-newline: its oracle call, on Wolfi's libpng (exit 1)"
for _c in own-bracket own-hash own-newline; do
  if [ -e "$fixture/$_c.target/consumers/$_c/oracle.tally" ]; then
    fail "consumers $_c: the workload ran despite a name outside the allowed set"
  fi
done

run_own own-noext own-noext
expect own-noext 1 "own-noext sets input_dir and not input_ext" \
  "FAIL consumer own-noext: its oracle call, on Wolfi's libpng (exit 1)"

run_own own-empty own-empty
expect own-empty 1 "no .png files under $plant/tests/consumers/own-empty/empty" \
  "FAIL consumer own-empty: its oracle call, on Wolfi's libpng (exit 1)"

run_own allpass-fail allpass-fail
expect allpass-fail 1 "FAIL consumer allpass-fail: every command must succeed against the oracle library (all_must_pass), and these did not:" \
  "  sub/two.png/fix (exit 127)"
run_own allpass-off allpass-off
expect allpass-off 0 "PASS consumer allpass-off"
run_own allpass-ok allpass-ok
expect allpass-ok 0 "PASS consumer allpass-ok"
run_own cmd-blank cmd-blank
expect cmd-blank 1 "cmd refused a command:" \
  "one.png: the ID 'fix 0' is not one word: the run's tally holds ID STATUS INPUT"

# The variables are not the environment's: pngfix, a corpus consumer, still
# runs on its corpus files.
run envleak "$fixture/copy" "" input_dir="$fixture" input_ext=svg
expect envleak 0 "corpus: 3 PNG files under tests/upstream/src/contrib" \
  "PASS consumer pngfix against cg-libpng" "0 inputs differ as listed"

finish
