#!/bin/sh
# tests/consumers/common/workload.sh: the workload every consumer here runs,
# sourced by its run.sh after ci/lib.sh (tests/consumers/README.md).
#
# The workload is the vendored PNG corpus (tests/upstream/src/contrib/
# pngsuite and testpngs, crashers and bad palettes included), except for a
# consumer that sets inputs of its own, below: the consumer
# runs its own commands on every file, in a directory of its own, and keeps
# what each command wrote, its output and its exit status. Three runs differ
# only in LD_LIBRARY_PATH:
#
#   oracle        Wolfi's libpng16.so.16 (REFERENCE_LIB, else /usr/lib's);
#   oracle-again  the same, a second time: its files must be byte for byte
#                 the oracle's, or the workload is not deterministic and no
#                 comparison with it means anything;
#   port          cg-libpng's library (LIB_DIR): its files must be byte for
#                 byte the oracle's, except for the inputs the consumer's
#                 expected-failures file lists, each with a reason
#                 ci/lib.sh's reason_problem accepts (an active ABI-nnn
#                 entry, docs/abi/ABI-nnn.md, or TODO(#n)); a new entry
#                 needs the active ABI entry the same change adds, which a
#                 maintainer approves (.chainguard/review-prompt.md).
#
# The two oracle runs are the oracle call (CONSUMER_RUN=oracle, outside the
# fence), and the port run the fenced call (CONSUMER_RUN=fenced, inside it),
# which ci/consumers.sh makes; they share CONSUMER_WORK. Every run proves
# which library it loaded: it runs under LD_DEBUG=files, every process in it
# that loaded libpng16.so.16 must have initialized the library under test,
# and at least one process must have loaded it. A run in which no command
# succeeded fails: the consumer did nothing there. Each ELF file the
# consumer names must need libpng16.so.16 (NEEDED), so a consumer with a
# copy of libpng of its own, which the fence does not hide, fails.
#
# The port run needs every libpng function the consumer imports. Wolfi links
# with BIND_NOW, so a consumer that imports one cg-libpng does not export yet
# cannot start: its fenced call leaves a skip record with how many are
# missing and the first ones, and runs once they are all exported. A
# consumer that is not installed leaves one in its oracle call.
#
# A run.sh defines, then calls consumer_run:
#   elves  the consumer's ELF files that import libpng, one per line;
#   work   its commands for one input, in.png (in.EXT for a consumer with
#          inputs of its own, below) in the current directory, each
#          through `cmd ID PROGRAM ARGS...`.
# A consumer that writes PNG and does not read it (a renderer) cannot take the
# corpus as its input. It sets two variables before it calls consumer_run:
#   input_dir  the directory of its inputs, kept in the consumer's own
#              directory (tests/consumers/<name>/inputs), or another
#              consumer's, to render the same inputs;
#   input_ext  their extension, without the dot: each input is in.EXT in the
#              directory work runs in.
# The inputs are then the files of input_dir with that extension, and
# expected-failures names them by their path under input_dir: only an input
# can be named, and an input's name has only letters, digits, ., _, - and /
# in it (the inputs are a list split on blanks and expanded as patterns, and
# expected-failures a list of blank-separated fields, with # for comments).
#
# A consumer that runs a test suite (tests/consumer-suites/) sets
# all_must_pass=yes: every command must succeed in the oracle runs, so a
# test that was not built (exit 127), or that fails on Wolfi's libpng too,
# fails the consumer instead of comparing equal; the port run is then held
# to the oracle's results, a test that fails only there a difference.
#
# ci/consumers-port-test.sh, which holds these checks with a stand-in port,
# sets CONSUMERS_INPUTS, the corpus files to run in place of all of them,
# which a run of the check leaves unset.

# The consumer: its directory, where ci/consumers.sh runs its run.sh.
consumer=${PWD##*/}
# The consumer's own inputs (above), and all_must_pass (below), set by its
# run.sh after it sources this file: cleared here so that they cannot come
# from the environment.
input_dir=
input_ext=
all_must_pass=
listed=$PWD/expected-failures
work=$CONSUMER_WORK
corpus="$REPO_ROOT/tests/upstream/src/contrib"
ref_lib=${REFERENCE_LIB:-/usr/lib/$SONAME}
# Seconds one command may take.
CONSUMER_TIMEOUT=${CONSUMER_TIMEOUT:-60}

# imports_of FILE...: the png_* functions the ELF files import.
imports_of() {
  for _f in "$@"; do
    readelf -W --dyn-syms "$_f" | awk '$7 == "UND" && $8 ~ /^png_/ { sub(/@.*/, "", $8); print $8 }'
  done | sort -u
}

# cmd ID PROGRAM ARGS...: run one command of the workload, its output in
# ID.log and its status in ID.rc, and count it in the run's tally, one
# line "ID STATUS INPUT" (run_case's input, $_in), so an ID is one word:
# one that is empty or has a blank in it would shift the fields, and is
# refused, in $tally.refused, which fails the run (run_case: a failed
# command does not stop work, which runs where errexit is off). Its
# processes write their LD_DEBUG files under a prefix of its own, so no two
# commands share one.
cmd() {
  _id=$1
  shift
  case $_id in
    '' | *[[:space:]]*)
      echo "$_in: the ID '$_id' is not one word: the run's tally holds ID STATUS INPUT" >>"$tally.refused"
      return 1 ;;
  esac
  _rc=0
  LD_DEBUG_OUTPUT=$LD_DEBUG_OUTPUT.$_id timeout "$CONSUMER_TIMEOUT" "$@" >"$_id.log" 2>&1 || _rc=$?
  echo "$_rc" >"$_id.rc"
  echo "$_id $_rc $_in" >>"$tally"
}

# run_case VARIANT LIBDIR: run the workload on every input, with LIBDIR
# first on the library path, into $work/VARIANT, and prove the library each
# process loaded. The status is nonzero only if the run itself or its proof
# failed.
run_case() {
  _out=$work/$1
  _ld=$work/$1.ld
  rm -rf "$_out" "$_ld"
  mkdir -p "$_out" "$_ld"
  tally=$work/$1.tally
  : >"$tally"
  rm -f "$tally.refused"
  _want=$(readlink -f "$2/$SONAME")
  _n=0
  for _in in $inputs; do
    _n=$((_n + 1))
    mkdir -p "$_out/$_in"
    cp "$input_dir/$_in" "$_out/$_in/in.$input_ext"
    (cd "$_out/$_in" && export LD_LIBRARY_PATH="$2" LD_DEBUG=files LD_DEBUG_OUTPUT="$_ld/f.$_n" && work)
    rm -f "$_out/$_in/in.$input_ext"
  done
  # A command cmd refused: no tally line, no status, in every run alike.
  if [ -s "$tally.refused" ]; then
    echo "$consumer ($1): cmd refused a command:" >&2
    sed 's/^/  /' "$tally.refused" >&2
    return 1
  fi
  # Every process that loaded libpng16.so.16 initialized it, from the
  # library under test.
  _loaded=0
  _wrong=
  for _l in "$_ld"/f.*; do
    [ -e "$_l" ] || continue
    grep -q "file=$SONAME " "$_l" || continue
    _loaded=$((_loaded + 1))
    grep -q "calling init: .*/$SONAME" "$_l" || _wrong="$_wrong no-init:${_l##*/}"
    sed -n "s|.*calling init: \(.*/$SONAME\)\$|\1|p" "$_l" >"$_ld/init.txt"
    while IFS= read -r _p; do
      [ "$(readlink -f "$_p")" = "$_want" ] || _wrong="$_wrong $_p"
    done <"$_ld/init.txt"
  done
  rm -rf "$_ld"
  [ "$_loaded" -gt 0 ] || { echo "$consumer ($1): no process loaded $SONAME" >&2; return 1; }
  [ -z "$_wrong" ] || { echo "$consumer ($1): not $_want:$(echo "$_wrong" | tr ' ' '\n' | sort -u | head -n 5 | tr '\n' ' ')" >&2; return 1; }
  echo "$_loaded processes loaded $_want" >"$work/$1.proof"
}

# run_variant VARIANT LIBDIR: run_case, and fail the consumer when the run
# or its proof failed or no command in it succeeded.
run_variant() {
  set +e
  (set -e; run_case "$1" "$2") 2>"$work/$1.log"
  _rc=$?
  set -e
  if [ "$_rc" -ne 0 ]; then
    fail "consumer $consumer could not run against the $1 library (${work#"$TARGET_DIR"/}/$1.log under the target directory):"
    tail -n 20 "$work/$1.log" | sed 's/^/  | /'
    return 1
  fi
  if ! awk '$2 == 0 { found = 1 } END { exit !found }' "$work/$1.tally"; then
    fail "consumer $consumer: no command succeeded against the $1 library"
    return 1
  fi
  if [ "$all_must_pass" = yes ] && [ "$CONSUMER_RUN" = oracle ]; then
    # INPUT/ID (exit N) for each command whose status is not 0, from the
    # statuses cmd counted, not from the files the commands wrote.
    _failed=$(awk '$2 != 0 { print $3 "/" $1 " (exit " $2 ")" }' "$work/$1.tally" | sort)
    if [ -n "$_failed" ]; then
      fail "consumer $consumer: every command must succeed against the $1 library (all_must_pass), and these did not:"
      printf '%s\n' "$_failed" | sed 's/^/  /'
      return 1
    fi
  fi
  info "$consumer ($1): $(cat "$work/$1.proof"); $(counts_of "$1")"
}

# counts_of VARIANT: "C commands, S succeeded, F failed".
counts_of() {
  awk '{ n++ } $2 == 0 { s++ } END { printf "%d commands, %d succeeded, %d failed", n, s, n - s }' "$work/$1.tally"
}

# differing A B: the inputs for which some file (a command's output, its
# status, or a file it wrote) differs between runs A and B, or exists in
# one only.
differing() {
  (cd "$work/$1" && find . -type f) >"$work/$1.files"
  (cd "$work/$2" && find . -type f) >"$work/$2.files"
  sort -u "$work/$1.files" "$work/$2.files" | while IFS= read -r _p; do
    cmp -s "$work/$1/$_p" "$work/$2/$_p" || echo "$_p"
  done | sed 's|^\./||; s|/[^/]*$||' | sort -u
}

# show_differences A B INPUT: for the log, what differs for INPUT between
# runs A and B: a command's output or status as a diff, a file it wrote as
# both sizes and the first differing bytes.
show_differences() {
  _a=$work/$1/$3
  _b=$work/$2/$3
  echo "  $3:"
  { ls "$_a"; ls "$_b"; } 2>/dev/null | sort -u | while IFS= read -r _f; do
    ! cmp -s "$_a/$_f" "$_b/$_f" || continue
    case $_f in
      *.log | *.rc) diff "$_a/$_f" "$_b/$_f" | head -n 10 | sed "s|^|    $_f: |" ;;
      *)
        echo "    $_f: $( (wc -c <"$_a/$_f") 2>/dev/null || echo absent) bytes under $1, $( (wc -c <"$_b/$_f") 2>/dev/null || echo absent) under $2; first differing bytes (offset, octal $1, octal $2):"
        cmp -l "$_a/$_f" "$_b/$_f" 2>&1 | head -n 5 | sed 's/^/      /'
        ;;
    esac
  done
}

# check_listed: each expected-failures entry is an input of the consumer and
# a reason reason_problem accepts, checked before anything runs.
check_listed() {
  [ -f "$listed" ] || return 0
  # || [ -n "$_input" ]: a last line without a newline is checked too.
  while read -r _input _reason || [ -n "$_input" ]; do
    case $_input in '' | '#'*) continue ;; esac
    if [ "$input_dir" = "$corpus" ]; then
      [ -f "$corpus/$_input" ] ||
        fail "${listed#"$REPO_ROOT"/}: $_input is not a corpus file"
    else
      printf '%s\n' "$inputs" | grep -qxF -- "$_input" ||
        fail "${listed#"$REPO_ROOT"/}: $_input is not an input of the consumer"
    fi
    if [ -z "$_reason" ]; then
      fail "${listed#"$REPO_ROOT"/}: $_input has no reason"
    else
      _problem=$(reason_problem "$_reason")
      [ -z "$_problem" ] || fail "${listed#"$REPO_ROOT"/}: $_input: $_problem"
    fi
  done <"$listed"
}

# check_needed ELF...: each ELF file needs libpng16.so.16.
check_needed() {
  for _e in "$@"; do
    needed_of "$_e" | grep -qxF "$SONAME" ||
      fail "consumer $consumer: $_e does not need $SONAME, so the fence cannot tell which libpng it calls"
  done
}

# skip_with REASON: leave the skip record, and end the call.
skip_with() {
  echo "$1" >"$work/skipped"
  exit 0
}

# The oracle call: the two runs on Wolfi's library, which must match.
consumer_oracle() {
  [ -e "$ref_lib" ] || { fail "$ref_lib not installed (libpng): no oracle"; exit 1; }
  check_listed
  finish || exit 1
  rm -rf "$work/oracle" "$work/oracle-again" "$work/port"
  elves=$(elves 2>/dev/null || true)
  [ -n "$elves" ] || skip_with "not installed (its elves found nothing)"
  # shellcheck disable=SC2086 # one ELF file per word, no blanks in the paths
  check_needed $elves
  finish || exit 1
  for _v in oracle oracle-again; do
    run_variant "$_v" "${ref_lib%/*}" || exit 1
  done
  _noise=$(differing oracle oracle-again)
  if [ -n "$_noise" ]; then
    fail "consumer $consumer: two runs against Wolfi's library differ, so the workload is not deterministic:"
    printf '%s\n' "$_noise" | head -n 10 | sed 's/^/  /'
    exit 1
  fi
  pass "consumer $consumer against Wolfi's library: $(counts_of oracle), the same bytes in both runs"
}

# The fenced call: the port run, against the oracle's.
consumer_fenced() {
  elves=$(elves 2>/dev/null || true)
  [ -n "$elves" ] || skip_with "not installed (its elves found nothing)"
  [ -f "$work/oracle.tally" ] || { fail "consumer $consumer: no oracle run in ${work#"$TARGET_DIR"/} (its directory needs an oracle-call file)"; exit 1; }
  # shellcheck disable=SC2086 # one ELF file per word, no blanks in the paths
  _missing=$(only_in "$(imports_of $elves)" "$(exports_of "$LIB_DIR/$SONAME")")
  if [ -n "$_missing" ]; then
    skip_with "imports $(printf '%s\n' "$_missing" | grep -c .) functions cg-libpng does not export yet (first: $(printf '%s\n' "$_missing" | head -n 3 | tr '\n' ' '))"
  fi
  run_variant port "$LIB_DIR" || exit 1
  _want=$( [ -f "$listed" ] && awk 'NF && $1 !~ /^#/ { print $1 }' "$listed" | sort -u || true)
  _got=$(differing oracle port)
  _regressions=$(only_in "$_got" "$_want")
  _stale=$(only_in "$_want" "$_got")
  if [ -n "$_regressions" ]; then
    fail "consumer $consumer: differs under cg-libpng, unlisted (inputs):"
    printf '%s\n' "$_regressions" | sed 's/^/  /'
    echo "the first three, oracle against port:"
    printf '%s\n' "$_regressions" | head -n 3 | while IFS= read -r _i; do
      show_differences oracle port "$_i"
    done
  fi
  if [ -n "$_stale" ]; then
    fail "consumer $consumer: listed but the same bytes (remove from ${listed#"$REPO_ROOT"/}):"
    printf '%s\n' "$_stale" | sed 's/^/  /'
  fi
  [ -n "$_regressions$_stale" ] || pass "consumer $consumer against cg-libpng: $(counts_of port), $(printf '%s\n' "$_got" | grep -c . || true) inputs differ as listed"
}

# consumer_run: the call ci/consumers.sh makes (CONSUMER_RUN), then finish.
consumer_run() {
  # The corpus, unless the consumer names inputs of its own; CONSUMERS_INPUTS
  # (above) replaces the corpus files only.
  if [ -z "${input_dir:-}" ]; then
    input_dir=$corpus
    input_ext=png
    inputs=${CONSUMERS_INPUTS:-$(cd "$corpus" && find pngsuite testpngs -type f -name '*.png' | sort)}
    [ -n "$inputs" ] || { fail "no PNG files under $corpus"; exit 1; }
    info "corpus: $(echo "$inputs" | wc -w) PNG files under tests/upstream/src/contrib"
  else
    [ -n "${input_ext:-}" ] || { fail "$consumer sets input_dir and not input_ext"; exit 1; }
    # An input's name is a word of a list that is split on blanks and
    # expanded as patterns, and a field of expected-failures, where # begins a
    # comment: so find itself, before the list is built, reports any file whose
    # path has a character outside a small set (a newline in a name is one
    # result here and two lines in the list).
    _odd=$(cd "$input_dir" && LC_ALL=C find . -type f -name "*.$input_ext" -path '*[!A-Za-z0-9._/-]*')
    [ -z "$_odd" ] || { fail "an input's name has a character outside letters, digits, . _ - and /: $(printf '%s' "$_odd" | head -n 1)"; exit 1; }
    inputs=$(cd "$input_dir" && find . -type f -name "*.$input_ext" | sed 's|^\./||' | sort)
    [ -n "$inputs" ] || { fail "no .$input_ext files under $input_dir"; exit 1; }
    info "inputs: $(echo "$inputs" | wc -w) .$input_ext files under ${input_dir#"$REPO_ROOT"/}"
  fi
  case ${CONSUMER_RUN:-} in
    oracle) consumer_oracle ;;
    fenced) consumer_fenced ;;
    *) fail "CONSUMER_RUN is '${CONSUMER_RUN:-}', not oracle or fenced (ci/consumers.sh makes the calls)"; exit 1 ;;
  esac
  finish
}
