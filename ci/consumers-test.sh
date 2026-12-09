#!/bin/sh
# ci/consumers-test.sh: fixture tests for ci/consumers.sh in port mode.
#
# Template mode returns from ci/consumers.sh before its first consumer, and
# a port's first consumer should not be the driver's first test. This
# script copies ci/consumers.sh and ci/fence.sh into a planted tree whose
# ci/lib.sh names an FFI crate and a SONAME (port mode), with a
# scripts/build.sh that builds nothing, a reference library of its own
# (REFERENCE_LIB) and a program that loads it, a target directory outside
# the tree (CARGO_TARGET_DIR), and toy consumers in tests/consumers/:
#
#   one          a run.sh written to one call: called once, as the fenced
#                call (CONSUMER_RUN=fenced), with CONSUMER_WORK and
#                LD_LIBRARY_PATH on LIB_DIR: PASS consumer one, also over a
#                skip record left in its work directory before the run;
#   two          has an oracle-call file: called twice, the oracle call
#                first, with LD_LIBRARY_PATH unset, outside the fence (it
#                runs the program that loads the reference library), and
#                what it leaves in CONSUMER_WORK is there for the fenced
#                call: PASS consumer two;
#   lib          sources ci/lib.sh with LIB_REPO_ROOT, which keeps
#                REPO_ROOT the repository's, and calls its pass;
#   skips        leaves a skip record: SKIP consumer skips <reason> and no
#                PASS; FAIL where CONSUMERS_REQUIRED is all or names it,
#                a SKIP still where it names another;
#   oracleskips  leaves a skip record in its oracle call: its SKIP line,
#                and no fenced call;
#   oraclefails  its oracle call ends with status 3: FAIL with that status,
#                and no fenced call;
#   fails        ends with status 4: FAIL with that status;
#   trips        starts the program that loads the reference library, with
#                an empty environment, ignores how it ends and ends with
#                status 0: FAIL with the record of that process. Only a
#                fence shows it: where none can be built here, this case is
#                a SKIP line, and a failure with FENCE_REQUIRED=1.
#
# And what the driver refuses before it builds anything: a directory named
# fence (the fence's work directory), a CONSUMERS_REQUIRED that names
# something else than a consumer, or names nothing (empty, blanks alone);
# while CONSUMERS_REQUIRED=all where there is no consumer is the SKIP of a
# tree with none. And CONSUMERS_DIR: a tree of its own
# (tests/consumer-suites/) runs its consumers and not those of
# tests/consumers/, in work directories of its own (consumer-suites/<name>
# under the target directory), where fence is a name like another; and a
# CONSUMERS_DIR that is empty, absolute, has a . or .. or an empty
# component in it or names no directory is refused before anything runs. And the fence taken away by a
# bwrap first on PATH that
# makes no namespace: FAIL no fence with FENCE_REQUIRED=1, else SKIP
# consumers-fence and the consumers run. And no target/ appears in the
# tree. And the consumers check's cmd (.chainguard/ci/consumers.yaml) sets
# FENCE_REQUIRED=1 and CONSUMERS_REQUIRED=all, and each that sets
# CONSUMERS_DIR names a tree ci/consumers.sh accepts (consumers_dir_problem
# in ci/lib.sh).
#
# The lint check consumers-tests and `make lint` run it.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

plant=$(mktemp -d)
elsewhere=$(mktemp -d)
trap 'rm -rf "$plant" "$elsewhere"' EXIT
toys=$plant/tests/consumers
work=$elsewhere/consumers
mkdir -p "$plant/ci" "$plant/scripts" "$plant/include" "$plant/ref" "$toys"
cp "$REPO_ROOT/ci/consumers.sh" "$REPO_ROOT/ci/fence.sh" "$plant/ci/"
# Port mode: an FFI crate and a SONAME that are not placeholders.
sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
  -e 's/^SONAME=.*/SONAME=libfixture.so.1/' "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"
printf '#!/bin/sh\nset -eu\n. "$(dirname "$0")/../ci/lib.sh"\nmkdir -p "$RELEASE_DIR"\n' \
  > "$plant/scripts/build.sh"

# The reference library, which the fence hides, and a program that needs
# it and finds it by its rpath.
echo 'int fixture_ping(void) { return 0; }' > "$plant/ref/fixture.c"
cc -shared -fPIC -Wl,-soname,libfixture.so.1 -o "$plant/ref/libfixture.so.1" "$plant/ref/fixture.c"
printf 'int fixture_ping(void);\nint main(void) { return fixture_ping(); }\n' > "$plant/ref/user.c"
cc -o "$plant/ref/user" "$plant/ref/user.c" -Wl,--no-as-needed "$plant/ref/libfixture.so.1" \
  -Wl,-rpath,"$plant/ref"

# toy NAME [oracle]: the toy consumer NAME, its run.sh from stdin; with
# oracle, an oracle-call file beside it.
toy() {
  mkdir -p "$toys/$1"
  cat > "$toys/$1/run.sh"
  [ "${2:-}" != oracle ] || : > "$toys/$1/oracle-call"
}

toy one <<'EOF'
echo "${CONSUMER_RUN:-unset}" >> "$CONSUMER_WORK/calls"
if [ "${CONSUMER_RUN:-}" != fenced ] || [ "${LD_LIBRARY_PATH:-}" != "$LIB_DIR" ]; then
  echo "one: CONSUMER_RUN is '${CONSUMER_RUN:-}', LD_LIBRARY_PATH '${LD_LIBRARY_PATH:-}'"
  exit 1
fi
EOF
toy two oracle <<'EOF'
echo "$CONSUMER_RUN" >> "$CONSUMER_WORK/calls"
case $CONSUMER_RUN in
  oracle)
    if [ -n "${LD_LIBRARY_PATH+set}" ]; then
      echo "two: LD_LIBRARY_PATH is set in the oracle call"
      exit 1
    fi
    "$FIXTURE_USER"
    echo handed > "$CONSUMER_WORK/handed"
    ;;
  *)
    if [ "${LD_LIBRARY_PATH:-}" != "$LIB_DIR" ] || [ ! -s "$CONSUMER_WORK/handed" ]; then
      echo "two: LD_LIBRARY_PATH is '${LD_LIBRARY_PATH:-}', or the oracle call left nothing"
      exit 1
    fi
    ;;
esac
EOF
toy lib <<'EOF'
want=$REPO_ROOT
LIB_REPO_ROOT=$REPO_ROOT
. "$REPO_ROOT/ci/lib.sh"
if [ "$REPO_ROOT" != "$want" ]; then
  echo "lib: ci/lib.sh took REPO_ROOT to be $REPO_ROOT, not $want"
  exit 1
fi
pass "lib: ci/lib.sh from a run.sh, SONAME $SONAME"
EOF
toy skips <<'EOF'
echo "its interpreter is not installed" > "$CONSUMER_WORK/skipped"
EOF
toy oracleskips oracle <<'EOF'
case $CONSUMER_RUN in
  oracle) echo "its package is not installed" > "$CONSUMER_WORK/skipped" ;;
  *) : > "$CONSUMER_WORK/fenced-ran" ;;
esac
EOF
toy oraclefails oracle <<'EOF'
case $CONSUMER_RUN in
  oracle) exit 3 ;;
  *) : > "$CONSUMER_WORK/fenced-ran" ;;
esac
EOF
toy fails <<'EOF'
exit 4
EOF
toy trips <<'EOF'
env -i "$FIXTURE_USER" || true
EOF
# shellcheck disable=SC2034 # read in the expect lines' eval
names="fails lib one oraclefails oracleskips skips trips two"

# drive RUN REQUIRED [ARG...]: the planted driver with ARGs, its output in
# $plant/RUN.out and its status in rc. REQUIRED is "-" for no
# CONSUMERS_REQUIRED, else "=" and its value. The driver starts with an
# LD_LIBRARY_PATH that names no directory, which the oracle call must not
# see. $fence_required is the FENCE_REQUIRED to give it, or empty for none;
# $first_on_path, when set, comes first on PATH.
fence_required='' first_on_path='' consumers_dir_env='' consumers_dir_set=''
drive() {
  _out=$plant/$1.out _required=$2
  shift 2
  rc=0
  (
    unset CONSUMERS_REQUIRED FENCE_REQUIRED CONSUMERS_DIR
    if [ -n "$consumers_dir_set" ]; then
      CONSUMERS_DIR=$consumers_dir_env
      export CONSUMERS_DIR
    fi
    CARGO_TARGET_DIR=$elsewhere REFERENCE_LIB=$plant/ref/libfixture.so.1
    FIXTURE_USER=$plant/ref/user LD_LIBRARY_PATH=$plant/no-such-directory
    export CARGO_TARGET_DIR REFERENCE_LIB FIXTURE_USER LD_LIBRARY_PATH
    if [ -n "$fence_required" ]; then
      FENCE_REQUIRED=$fence_required
      export FENCE_REQUIRED
    fi
    [ -z "$first_on_path" ] || PATH=$first_on_path:$PATH
    if [ "$_required" != - ]; then
      CONSUMERS_REQUIRED=${_required#=}
      export CONSUMERS_REQUIRED
    fi
    sh "$plant/ci/consumers.sh" "$@"
  ) > "$_out" 2>&1 < /dev/null || rc=$?
}

# expect WHAT COMMAND...: PASS WHAT if COMMAND succeeds, else FAIL WHAT.
expect() {
  _what=$1
  shift
  if "$@"; then
    pass "consumers driver: $_what"
  else
    fail "consumers driver: $_what"
  fi
}
# line RUN TEXT: RUN's output has the line TEXT. has RUN TEXT: a line of
# it holds TEXT. no_line RUN TEXT: none does. count RUN N TEXT: N of its
# lines start with TEXT.
line() { grep -qxF -e "$2" "$plant/$1.out"; }
has() { grep -qF -e "$2" "$plant/$1.out"; }
no_line() { ! has "$@"; }
count() { [ "$(grep -c -e "^$3" "$plant/$1.out" || true)" -eq "$2" ]; }

echo "=== ci/consumers.sh: refused before the build ==="
mkdir "$toys/fence"
cp "$toys/one/run.sh" "$toys/fence/run.sh"
drive taken - all
expect "a consumer named fence is refused, and nothing runs (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && line taken "FAIL tests/consumers/fence: the name is taken: consumers/fence under the target directory is the fence'"'"'s" && no_line taken "=== "'
rm -rf "$toys/fence"

drive required-name "=one nosuch" all
expect "CONSUMERS_REQUIRED naming no consumer is refused, and nothing runs (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && line required-name "FAIL CONSUMERS_REQUIRED names '"'"'nosuch'"'"', which is no consumer (tests/consumers/ has: $names)" && no_line required-name "=== "'
for v in "" "  "; do
  drive required-empty "=$v" all
  expect "CONSUMERS_REQUIRED='$v' is refused, and nothing runs (exit $rc)" \
    eval '[ "$rc" -eq 1 ] && line required-empty "FAIL CONSUMERS_REQUIRED is '"'"'$v'"'"', which names no consumer: it is all or the consumers'"'"' names; unset, it requires none" && no_line required-empty "=== "'
done

mv "$toys" "$plant/toys"
mkdir "$toys"
drive none =all all
expect "CONSUMERS_REQUIRED=all with no consumer: the SKIP of a tree with none (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && line none "SKIP consumers no consumers in tests/consumers/"'
rmdir "$toys"
mv "$plant/toys" "$toys"

echo "=== ci/consumers.sh: the toy consumers ==="
# Fresh work directories, but for a skip record left from an earlier run.
rm -rf "$work"
mkdir -p "$work/one"
echo "a stale record" > "$work/one/skipped"
drive all - all
fenced=
! has all "PASS inside the fence, $plant/ref/libfixture.so.1 " || fenced=yes
expect "the run fails on the toys that fail (exit $rc)" [ "$rc" -eq 1 ]
expect "one: called once, as the fenced call, and passes over a stale skip record" \
  eval 'line all "PASS consumer one" && [ "$(cat "$work/one/calls")" = fenced ]'
expect "two: the oracle call outside the fence, then the fenced call with what it left, and passes" \
  eval 'line all "PASS consumer two" && [ "$(cat "$work/two/calls" | tr "\n" " ")" = "oracle fenced " ]'
expect "lib: ci/lib.sh from a run.sh with LIB_REPO_ROOT keeps REPO_ROOT, and passes" \
  eval 'line all "PASS lib: ci/lib.sh from a run.sh, SONAME libfixture.so.1" && line all "PASS consumer lib"'
expect "skips: its skip record is SKIP consumer skips <reason>, not a PASS" \
  eval 'line all "SKIP consumer skips its interpreter is not installed" && no_line all "PASS consumer skips"'
expect "oracleskips: a skip record in the oracle call is a SKIP, and no fenced call is made" \
  eval 'line all "SKIP consumer oracleskips its package is not installed" && no_line all "PASS consumer oracleskips" && [ ! -e "$work/oracleskips/fenced-ran" ]'
expect "oraclefails: a failed oracle call fails with its status, and no fenced call is made" \
  eval 'has all "FAIL consumer oraclefails: its oracle call, on Wolfi" && has all "(exit 3)" && [ ! -e "$work/oraclefails/fenced-ran" ]'
expect "fails: FAIL consumer fails (exit 4)" line all "FAIL consumer fails (exit 4)"
expect "no target/ in the tree: the fence and the work directories are under CARGO_TARGET_DIR" \
  eval '[ ! -e "$plant/target" ] && [ -d "$work/one" ]'
if [ -n "$fenced" ]; then
  expect "the fence is under CARGO_TARGET_DIR" [ -d "$work/fence" ]
  expect "trips: a process that loads the reference library fails its consumer, with its record" \
    eval 'has all "FAIL consumer trips: a process loaded" && has all "exe $plant/ref/user"'
elif [ "${FENCE_REQUIRED:-0}" = 1 ]; then
  fail "consumers driver: no fence here, with FENCE_REQUIRED=1: $(grep '^SKIP consumers-fence' "$plant/all.out" || echo 'no SKIP line')"
else
  skip consumers-driver-fence "no fence here: the toy whose process loads the reference library was not run inside one"
fi

echo "=== ci/consumers.sh: CONSUMERS_REQUIRED ==="
drive required-all =all skips
expect "CONSUMERS_REQUIRED=all: a skip fails (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && line required-all "FAIL consumer skips: SKIP where the check installs it: its interpreter is not installed"'
drive required-oracle =all oracleskips
expect "CONSUMERS_REQUIRED=all: a skip in the oracle call fails (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && line required-oracle "FAIL consumer oracleskips: SKIP where the check installs it: its package is not installed"'
drive required-named "=one skips" skips
expect "CONSUMERS_REQUIRED naming it: a skip fails (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && line required-named "FAIL consumer skips: SKIP where the check installs it: its interpreter is not installed"'
drive required-other =one skips
expect "CONSUMERS_REQUIRED naming another: the SKIP stands (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && line required-other "SKIP consumer skips its interpreter is not installed" && no_line required-other FAIL'

echo "=== ci/consumers.sh: CONSUMERS_DIR ==="
suites=$plant/tests/consumer-suites
for s in suite fence; do
  mkdir -p "$suites/$s"
  printf 'echo "$CONSUMER_RUN" >> "$CONSUMER_WORK/calls"\n' > "$suites/$s/run.sh"
done
rm -rf "$elsewhere/consumer-suites"
consumers_dir_set=yes consumers_dir_env=tests/consumer-suites
drive suites =all all
expect "CONSUMERS_DIR=tests/consumer-suites: its consumers run, fence among them, and none of tests/consumers/ (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && line suites "PASS consumer suite" && line suites "PASS consumer fence" && count suites 2 "=== Consumer: " && no_line suites "=== Consumer: one ==="'
expect "CONSUMERS_DIR=tests/consumer-suites: its work directories are consumer-suites/<name> under the target directory" \
  eval '[ "$(cat "$elsewhere/consumer-suites/suite/calls")" = fenced ] && [ "$(cat "$elsewhere/consumer-suites/fence/calls")" = fenced ]'
for bad in '' /abs ../tests/consumers tests/../tests/consumers ./tests/consumers tests/consumer-suites// tests//consumer-suites tests/nosuch; do
  consumers_dir_env=$bad
  drive suites-bad - all
  # shellcheck disable=SC2034 # read in the expect line's eval
  case $bad in
    '') want="FAIL CONSUMERS_DIR is '': it is empty: unset, it is tests/consumers; set, it names a tree of consumers" ;;
    tests/nosuch) want="FAIL CONSUMERS_DIR is 'tests/nosuch': it is no directory of the repository" ;;
    *) want="FAIL CONSUMERS_DIR is '$bad': it names a directory of the repository, relative, without . or .. and without an empty component" ;;
  esac
  expect "CONSUMERS_DIR=$bad is refused, and nothing runs (exit $rc)" \
    eval '[ "$rc" -eq 1 ] && line suites-bad "$want" && no_line suites-bad "=== "'
done
consumers_dir_set='' consumers_dir_env=
rm -rf "$suites"

echo "=== ci/consumers.sh: no fence ==="
mkdir "$plant/no-bwrap"
printf '#!/bin/sh\necho "bwrap: a stand-in that makes no namespace" >&2\nexit 1\n' > "$plant/no-bwrap/bwrap"
chmod +x "$plant/no-bwrap/bwrap"
first_on_path=$plant/no-bwrap fence_required=1
drive no-fence-required - one
expect "no fence, FENCE_REQUIRED=1: FAIL no fence, and no consumer runs (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && grep -q "^FAIL no fence: " "$plant/no-fence-required.out" && no_line no-fence-required "=== Consumer: "'
fence_required=
drive no-fence - one
expect "no fence, FENCE_REQUIRED unset: SKIP consumers-fence, and the consumers run (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && grep -q "^SKIP consumers-fence " "$plant/no-fence.out" && line no-fence "PASS consumer one"'
first_on_path=

echo "=== .chainguard/ci/consumers.yaml ==="
# The public copy leaves .chainguard/ci out, and with it the check file.
if [ -d "$REPO_ROOT/.chainguard/ci" ]; then
  # Each cmd that runs ci/consumers.sh (one check, or one per consumer), and
  # at least one.
  cmds=$(grep -E '^[[:space:]]*cmd:.*ci/consumers\.sh' "$REPO_ROOT/.chainguard/ci/consumers.yaml" || true)
  bad=$(printf '%s\n' "$cmds" | grep -v -e 'FENCE_REQUIRED=1,.*CONSUMERS_REQUIRED=all,' -e 'CONSUMERS_REQUIRED=all,.*FENCE_REQUIRED=1,' || true)
  expect "each cmd that runs ci/consumers.sh sets FENCE_REQUIRED=1 and CONSUMERS_REQUIRED=all${bad:+, not:$bad}" \
    eval '[ -n "$cmds" ] && [ -z "$bad" ]'
  # The value of each CONSUMERS_DIR=, empty ones too, held to the driver's
  # rule (consumers_dir_problem in ci/lib.sh).
  wrong=
  while IFS= read -r c; do
    case $c in *CONSUMERS_DIR=*) ;; *) continue ;; esac
    t=$(printf '%s\n' "$c" | sed 's/.*CONSUMERS_DIR=\([^,]*\),.*/\1/')
    p=$(consumers_dir_problem "$t")
    [ -z "$p" ] || wrong="$wrong '$t' ($p)"
  done <<CMDS
$cmds
CMDS
  expect "each cmd that sets CONSUMERS_DIR names a tree ci/consumers.sh accepts${wrong:+, not:$wrong}" \
    eval '[ -z "$wrong" ]'
else
  skip consumers-yaml "no .chainguard/ci"
fi

if ! finish; then
  for f in "$plant"/*.out; do
    echo "--- ${f##*/}"
    sed 's/^/  /' "$f"
  done
fi
finish
