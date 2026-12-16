#!/bin/sh
# ci/consumers.sh [name|all]: run consumer test suites against cg-libpng.
#
# A consumer is a downstream package that links libpng. We build and
# test it against cg-libpng's library to verify real-world compatibility.
# Each one is a directory tests/consumers/<name>/ with a run.sh
# (tests/consumers/README.md), or of the tree CONSUMERS_DIR names
# (tests/consumer-suites/, whose consumers build an upstream test suite:
# tests/consumer-suites/README.md). The consumers are those directories, so
# there is no list to keep here, and a directory without a run.sh fails
# instead of never running. A consumer's work directory is consumers/<name>
# under the target directory (consumer-suites/<name> for that tree), beside
# the fence's (consumers/fence), so no consumer of tests/consumers/ is named
# fence.
#
# A run.sh runs under `sh -eu`, in its directory, with CONSUMER_WORK, its
# work directory, and REPO_ROOT, the repository; it may source ci/lib.sh
# once it has set LIB_REPO_ROOT to REPO_ROOT. It is called once or twice:
#   - the oracle call (CONSUMER_RUN=oracle), made only for a consumer whose
#     directory holds a file named oracle-call: outside the fence, with
#     LD_LIBRARY_PATH unset, so the suite runs on Wolfi's libpng, which
#     tells a failure of cg-libpng's from one of the suite or the
#     environment. A failure here fails the consumer, and the fenced call
#     is not made;
#   - the fenced call (CONSUMER_RUN=fenced), for every consumer, with
#     LD_LIBRARY_PATH on cg-libpng's library (LIB_DIR; INCLUDE_DIR is
#     include/), inside the fence (ci/fence.sh): Wolfi's libpng is a
#     tripwire there, so a process that loads the original instead stops,
#     is recorded, and fails its consumer.
# The two calls share CONSUMER_WORK, where the first leaves what the second
# needs. A consumer passes when its fenced call ends with status 0 and no
# process tripped. REFERENCE_LIB names Wolfi's library when it is not
# /usr/lib/libpng16.so.16; a relative name is taken from the directory the
# driver is started in.
#
# A run.sh that cannot run its suite here (no interpreter, no package)
# writes its reason to $CONSUMER_WORK/skipped and ends with status 0, in
# either call: this prints SKIP consumer <name> <reason>, and makes no
# further call. A SKIP line the run.sh prints itself is not a skip: without
# the record, status 0 is a pass. CONSUMERS_REQUIRED names the consumers
# that must run: all, or their names with blanks between them. The check
# definition sets it to all, since the check installs every consumer
# itself: there the skip of a required consumer is a failure. Unset, as in
# a local run, nothing is required and a SKIP stands. A name
# that is no consumer, and a value that names none (empty, blanks alone),
# fail before anything is built.
#
# Where the fence cannot be built (no bubblewrap, no reference library) a
# run does not prove which library was loaded: that fails with
# FENCE_REQUIRED=1, which the check definition sets, and prints SKIP for the
# fence elsewhere.
#
# A release directory whose path has a colon, a semicolon or a $ (in
# CARGO_TARGET_DIR, or in the checkout's path) fails before anything is
# built: LD_LIBRARY_PATH cannot carry it, and the fenced call would not run
# on cg-libpng's library.
#
# ci/consumers-test.sh holds this file to toy consumers in a planted tree.
#
# Customize: nothing here. Add consumers under tests/consumers/.
set -eu

. "$(dirname "$0")/lib.sh"

if [ "$TEMPLATE_MODE" -eq 1 ]; then
  skip consumers "template mode, no consumers to test"
  exit 0
fi

# shellcheck source=ci/fence.sh
. "$(dirname "$0")/fence.sh"

name="${1:-all}"

# The tree of consumers: tests/consumers/, or the directory of the
# repository CONSUMERS_DIR names (tests/consumer-suites/ for the consumers
# that build an upstream test suite, tests/consumer-suites/README.md). Each
# tree has its own work directories, $TARGET_DIR/<the tree's last
# component>/<name>, so a name may be in both.
consumers_rel=${CONSUMERS_DIR-tests/consumers}
problem=$(consumers_dir_problem "$consumers_rel")
if [ -n "$problem" ]; then
  fail "CONSUMERS_DIR is '$consumers_rel': $problem"
  finish
  exit 1
fi
consumers_rel=${consumers_rel%/}
consumers_dir="$REPO_ROOT/$consumers_rel"
work_root=$TARGET_DIR/${consumers_rel##*/}
lib_dir="$RELEASE_DIR"
ref_lib=${REFERENCE_LIB:-/usr/lib/$SONAME}
# A relative REFERENCE_LIB is relative to the directory the driver is
# started in, and is named from the root from here on: each run.sh is
# called in its own directory, where the same words would be another
# file's, and the fence would hide nothing there.
case $ref_lib in
  /*) ;;
  *) ref_lib=$PWD/$ref_lib ;;
esac
REFERENCE_LIB=$ref_lib
export REFERENCE_LIB

# The consumers: each directory of the tree with a run.sh. A
# directory without one would be a consumer that never runs; common/ is for
# the files consumers share.
CONSUMERS=""
for dir in "$consumers_dir"/*/; do
  [ -d "$dir" ] || continue
  c=$(basename "$dir")
  case $c in
    *[!A-Za-z0-9._+-]*)
      fail "$consumers_rel/$c: a consumer's name is made of letters, digits and . _ + -"
      continue ;;
    fence)
      if [ "$work_root" = "$TARGET_DIR/consumers" ]; then
        fail "$consumers_rel/$c: the name is taken: consumers/fence under the target directory is the fence's"
        continue
      fi ;;
  esac
  if [ -f "$dir/run.sh" ]; then
    CONSUMERS="$CONSUMERS $c"
  elif [ "$c" != common ]; then
    fail "$consumers_rel/$c has no run.sh, so it would never run"
  fi
done
CONSUMERS=${CONSUMERS# }

has_consumer() {
  for _c in $CONSUMERS; do
    [ "$_c" = "$1" ] && return 0
  done
  return 1
}

# The consumers that must run (CONSUMERS_REQUIRED). all requires every
# consumer there is, none where there is none. A name that is no consumer
# fails, and so does a value that names none: a mistyped value must not
# leave a consumer optional.
required=
if [ -n "${CONSUMERS_REQUIRED+set}" ]; then
  case $CONSUMERS_REQUIRED in
    all) required=$CONSUMERS ;;
    *)
      named=0
      for c in $CONSUMERS_REQUIRED; do
        named=$((named + 1))
        if has_consumer "$c"; then
          required="$required $c"
        else
          fail "CONSUMERS_REQUIRED names '$c', which is no consumer ($consumers_rel/ has: ${CONSUMERS:-none})"
        fi
      done
      if [ "$named" -eq 0 ]; then
        fail "CONSUMERS_REQUIRED is '$CONSUMERS_REQUIRED', which names no consumer: it is all or the consumers' names; unset, it requires none"
      fi
      ;;
  esac
fi

is_required() {
  for _c in $required; do
    [ "$_c" = "$1" ] && return 0
  done
  return 1
}

# The consumers to run: all of CONSUMERS, or the one named.
case "$name" in
  all) selected=$CONSUMERS ;;
  *)
    if ! has_consumer "$name"; then
      fail "unknown consumer '$name' ($consumers_rel/ has: ${CONSUMERS:-none})"
      exit 1
    fi
    selected=$name
    ;;
esac
finish || exit 1
if [ -z "$selected" ]; then
  skip consumers "no consumers in $consumers_rel/"
  exit 0
fi

# The fenced call names the release directory in LD_LIBRARY_PATH, where the
# loader ends an entry at a colon or a semicolon and reads a $ as the start
# of a word it replaces ($ORIGIN, $LIB, $PLATFORM). No entry can carry one
# of them, and a path with one would leave the consumers on another library
# or on Wolfi's, so such a path is refused before the build. The driver
# refuses every $, also one the loader would leave as it is. A newline in
# the path is shown as \n, so the FAIL line stays one line.
case $lib_dir in
  *[:\;\$]*)
    _rest=${lib_dir#"${lib_dir%%[:\;\$]*}"}
    _shown=$(printf '%s.' "$lib_dir" | awk '{ printf "%s%s", (NR > 1 ? "\\n" : ""), $0 }')
    fail "the release directory ${_shown%.} has a '${_rest%"${_rest#?}"}' in its path, which LD_LIBRARY_PATH cannot carry: the fenced call would not run on cg-libpng's library; give CARGO_TARGET_DIR, or the checkout, a path without a colon, a semicolon or a \$"
    exit 1
    ;;
esac

# The library, once; a failed build stops here with cargo's own error.
sh "$REPO_ROOT/scripts/build.sh"

# ------------------------------------------------------------------ fence
echo "=== Fence ==="
fence_dir="$TARGET_DIR/consumers/fence"
fenced=
why=$(fence_missing)
if [ -z "$why" ]; then
  if fence_build "$fence_dir"; then
    why=$(fence_probe "$fence_dir")
  else
    why="the tripwire for $ref_lib did not build"
  fi
fi
if [ -z "$why" ]; then
  fenced=yes
  pass "inside the fence, $ref_lib (Wolfi's libpng) is a tripwire"
elif [ "${FENCE_REQUIRED:-0}" = 1 ]; then
  fail "no fence: $why"
  exit 1
else
  skip consumers-fence "$why: the runs below do not prove which library was loaded"
fi

# -------------------------------------------------------------------- run
export LIB_DIR="$lib_dir"
export INCLUDE_DIR="$REPO_ROOT/include"

# skipped C: whether consumer C's call left a skip record; if so, its SKIP
# line, or a failure where C is required.
skipped() {
  [ -s "$CONSUMER_WORK/skipped" ] || return 1
  _why=$(cat "$CONSUMER_WORK/skipped")
  if is_required "$1"; then
    fail "consumer $1: SKIP where the check installs it: $_why"
  else
    skip "consumer $1" "$_why"
  fi
}

# Each call of a run.sh is a shell of its own under -e, so a failed step
# ends that call, and its cd stays its own.
for c in $selected; do
  echo "=== Consumer: $c ==="
  CONSUMER_WORK=$work_root/$c
  export CONSUMER_WORK
  mkdir -p "$CONSUMER_WORK"
  rm -f "$CONSUMER_WORK/skipped"

  # The oracle call, on Wolfi's library, for a consumer that asks for it.
  if [ -e "$consumers_dir/$c/oracle-call" ]; then
    rc=0
    (cd "$consumers_dir/$c" && unset LD_LIBRARY_PATH && CONSUMER_RUN=oracle sh -eu ./run.sh) || rc=$?
    if [ "$rc" -ne 0 ]; then
      fail "consumer $c: its oracle call, on Wolfi's libpng (exit $rc)"
      continue
    fi
    if skipped "$c"; then
      continue
    fi
  fi

  # The fenced call, on cg-libpng's library.
  rc=0
  if [ -n "$fenced" ]; then
    : > "$fence_dir/tripped"
    (cd "$consumers_dir/$c" && export CONSUMER_RUN=fenced LD_LIBRARY_PATH="$lib_dir" \
      && fence_exec "$fence_dir" sh -eu ./run.sh) || rc=$?
  else
    (cd "$consumers_dir/$c" && export CONSUMER_RUN=fenced LD_LIBRARY_PATH="$lib_dir" \
      && sh -eu ./run.sh) || rc=$?
  fi
  if [ -n "$fenced" ] && [ -s "$fence_dir/tripped" ]; then
    fail "consumer $c: a process loaded Wolfi's libpng, not cg-libpng's library:"
    sed 's/^/  /' "$fence_dir/tripped"
  elif [ "$rc" -ne 0 ]; then
    fail "consumer $c (exit $rc)"
  elif ! skipped "$c"; then
    pass "consumer $c"
  fi
done

finish
