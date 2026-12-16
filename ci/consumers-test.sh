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
# And two and trips once more, where the reference library's directory has
# a space, a comma, a colon and a = in its name, and the target directory a
# space, a comma and a =, as both have under a TMPDIR of such a name (a
# colon there is refused, below): two's oracle call
# still runs the program on the library beside it, the fence still holds,
# and trips still fails with the program's record. And how REFERENCE_LIB
# names the library: through a link and a "..", and by a relative path,
# from the driver started in another directory than the consumer's and in
# the consumer's own, the fence holds and trips fails. And a bwrap that
# PATH names by a relative entry: the fence's probe runs through it. And
# an LD_PRELOAD of another copy of the library does not reach the probe:
# the fence holds.
#
# And what the driver refuses before it builds anything: a release
# directory whose path has a colon, a semicolon or a $, which
# LD_LIBRARY_PATH cannot carry; a directory named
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
# consumers-fence and the consumers run. And a bwrap that runs its command
# with nothing hidden: the fence's probe runs on the reference library,
# and that is FAIL no fence too. And no target/ appears in the tree. And
# the consumers check's cmd (.chainguard/ci/consumers.yaml) sets
# FENCE_REQUIRED=1 and CONSUMERS_REQUIRED=all, and each that sets
# CONSUMERS_DIR names a tree ci/consumers.sh accepts (consumers_dir_problem
# in ci/lib.sh).
#
# And the test itself, its cases alone (--cases-only), started in another
# directory under a relative TMPDIR, and again with the caller's
# LIB_REPO_ROOT, relative and through a symbolic link and a ..: it passes
# there as under an absolute TMPDIR and without the variable, and leaves
# nothing where it was started. And the test itself, whole, under an
# absolute LIB_REPO_ROOT that goes through a symbolic link and a .., and a
# relative TMPDIR: its own runs of itself start in another directory, and
# pass there. That run leaves this last case out (--no-whole), and the
# next one: the test's cases alone under a TMPDIR on a filesystem mounted
# noexec, where it stops before its first case.
#
# Where a program the test builds or plants in its scratch directories
# does not run, as on a filesystem mounted noexec, or a stand-in for bwrap
# is not the bwrap that sh finds on PATH, the test stops with a FAIL line
# that asks for another TMPDIR: another bwrap would answer in the
# stand-in's place. The cases of the two stand-ins that take the fence
# away pass only where the stand-in was called.
#
# The lint check consumers-tests and `make lint` run it.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"
# A LIB_REPO_ROOT names the tree from the directory the test was started
# in, and the runs of the test itself start in another one, with their $0
# under REPO_ROOT, from which their ci/lib.sh takes the tree. It is
# resolved as the kernel resolves it: through a symbolic link and a .. the
# shell's cd would take the text, and name another directory.
REPO_ROOT=$(cd -P "$REPO_ROOT" && pwd -P)

plant=$(mktemp -d)
elsewhere=$(mktemp -d)
stand_ins=$plant
# $noexec is the directory of the run on a filesystem mounted noexec, at
# the end: it is outside $plant.
noexec=
trap 'rm -rf "$plant" "$elsewhere" "$stand_ins"; [ -z "$noexec" ] || rm -rf "$noexec"' EXIT
# The two directories' paths as the kernel resolves them, whatever TMPDIR
# is, as ci/copy-tree-check.sh takes its scratch directory's. Absolute:
# the driver takes a relative target directory for one of the planted
# tree's, and some cases start it in another directory. Without a symbolic
# link or a .. in them: the shell's cd takes those by the text, which can
# name another directory than the one mktemp made.
case $plant in /*) ;; *) plant=./$plant ;; esac
plant=$(cd -P "$plant" && pwd -P)
case $elsewhere in /*) ;; *) elsewhere=./$elsewhere ;; esac
elsewhere=$(cd -P "$elsewhere" && pwd -P)
# The target directory lies there, and the driver refuses one whose path
# has a colon, a semicolon or a $: under a TMPDIR of such a name, it lies
# under /tmp instead, and where /tmp has no room for it either, no case
# can run, which the one FAIL line says.
case $elsewhere in
  *[:\;\$]*)
    rmdir "$elsewhere"
    if ! elsewhere=$(TMPDIR=/tmp mktemp -d 2>/dev/null); then
      elsewhere=
      fail "consumers driver: TMPDIR has a ':', a ';' or a \$ in its path, which the driver refuses for a target directory, and no directory could be made under /tmp instead: give TMPDIR a path without them"
      exit 1
    fi
    elsewhere=$(cd -P "$elsewhere" && pwd -P) ;;
esac
stand_ins=$plant
# Where the stand-ins for bwrap lie, which come first on PATH: in the
# plant, or, where the plant's name has a colon, as under a TMPDIR of such
# a name, in a directory under /tmp. A colon ends an entry of PATH, so no
# directory with one can be named there.
case $plant in
  *:*) stand_ins=$(TMPDIR=/tmp mktemp -d) ;;
esac
# Programs run from the three directories: the fixture's program and the
# fence's probe, which the test builds there, and the stand-ins for bwrap.
# On a filesystem mounted noexec, as hardened hosts mount /tmp, none does.
# busybox sh and dash then still name a stand-in for `command -v bwrap`,
# and leave the call to the next bwrap on PATH; bash names that one from
# the start. Either way the host's bubblewrap answers in the stand-in's
# place, and a case that plants one would pass on another cause. So
# the test stops here, before its first case, where a script started by its
# path in one of them does not run.
#
# shown PATH: PATH with each newline as \n, so that the FAIL line that
# names it stays one line, as ci/consumers.sh shows a release directory's.
shown() {
  _shown=$(printf '%s.' "$1" | awk '{ printf "%s%s", (NR > 1 ? "\\n" : ""), $0 }')
  printf '%s' "${_shown%.}"
}
for _dir in "$plant" "$elsewhere" "$stand_ins"; do
  printf '#!/bin/sh\n' > "$_dir/runs-here"
  chmod +x "$_dir/runs-here"
  _rc=0
  "$_dir/runs-here" > /dev/null 2>&1 < /dev/null || _rc=$?
  rm -f "$_dir/runs-here"
  if [ "$_rc" -ne 0 ]; then
    fail "consumers driver: a program in $(shown "$_dir") does not run when started by its path (exit $_rc; a filesystem mounted noexec?), so the fixture's programs and the stand-ins for bwrap would not either: give the test a TMPDIR whose programs can run"
    exit 1
  fi
done
toys=$plant/tests/consumers
work=$elsewhere/consumers
mkdir -p "$plant/ci" "$plant/scripts" "$plant/include" "$plant/ref" "$toys"
cp "$REPO_ROOT/ci/consumers.sh" "$REPO_ROOT/ci/fence.sh" "$plant/ci/"
# Port mode: an FFI crate and a SONAME that are not placeholders.
sed -e 's/^FFI_CRATE=.*/FFI_CRATE=fixture-capi/' \
  -e 's/^SONAME=.*/SONAME=libfixture.so.1/' "$REPO_ROOT/ci/lib.sh" > "$plant/ci/lib.sh"
printf '#!/bin/sh\nset -eu\n. "$(dirname "$0")/../ci/lib.sh"\nmkdir -p "$RELEASE_DIR"\n' \
  > "$plant/scripts/build.sh"

# reference DIR: in DIR, the reference library, which the fence hides, and
# a program that needs it. The program lies beside the library and finds
# it from its own place: its search path is $ORIGIN, where the loader puts
# the program's own directory. DIR's name is not written there, since not
# every name can be: a comma in it ends the -Wl option that carries it,
# and a colon ends the search path's entry.
reference() {
  mkdir -p "$1"
  echo 'int fixture_ping(void) { return 0; }' > "$1/fixture.c"
  cc -shared -fPIC -Wl,-soname,libfixture.so.1 -o "$1/libfixture.so.1" "$1/fixture.c"
  printf 'int fixture_ping(void);\nint main(void) { return fixture_ping(); }\n' > "$1/user.c"
  # shellcheck disable=SC2016 # $ORIGIN is the loader's
  cc -o "$1/user" "$1/user.c" -Wl,--no-as-needed "$1/libfixture.so.1" \
    -Xlinker -rpath -Xlinker '$ORIGIN'
}
reference "$plant/ref"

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
# env -i starts a shell that becomes the program, and not the program
# itself: env takes a path with a = for one more variable. The shell does
# not link the fixture library, so the record names the program.
toy trips <<'EOF'
rm -f "$CONSUMER_WORK/ref-seen"
[ -e "$REFERENCE_LIB" ] && echo seen > "$CONSUMER_WORK/ref-seen"
env -i /bin/sh -c 'exec "$0"' "$FIXTURE_USER" || true
EOF
# shellcheck disable=SC2034 # read in the expect lines' eval
names="fails lib one oraclefails oracleskips skips trips two"

# drive RUN REQUIRED [ARG...]: the planted driver with ARGs, its output in
# $plant/RUN.out and its status in rc. REQUIRED is "-" for no
# CONSUMERS_REQUIRED, else "=" and its value. The driver starts with an
# LD_LIBRARY_PATH that names no directory, which the oracle call must not
# see, and with LD_PRELOAD=$preload where that is set. $fence_required is
# the FENCE_REQUIRED to give it, or empty for none;
# $first_on_path, when set, comes first on PATH. $ref is the directory of
# the reference library and its program, and $target the target directory.
# $from, when set, is the directory the driver is started in, and $user
# the program, where it is not $ref/user.
fence_required='' first_on_path='' consumers_dir_env='' consumers_dir_set=''
from='' user='' preload='' ref=$plant/ref target=$elsewhere
drive() {
  _out=$plant/$1.out _required=$2
  shift 2
  rc=0
  (
    # The caller's LIB_REPO_ROOT would make the planted ci/lib.sh take the
    # directory it names, and not the plant, for the planted driver's tree.
    unset CONSUMERS_REQUIRED FENCE_REQUIRED CONSUMERS_DIR LIB_REPO_ROOT
    if [ -n "$consumers_dir_set" ]; then
      CONSUMERS_DIR=$consumers_dir_env
      export CONSUMERS_DIR
    fi
    CARGO_TARGET_DIR=$target REFERENCE_LIB=$ref/libfixture.so.1
    FIXTURE_USER=${user:-$ref/user} LD_LIBRARY_PATH=$plant/no-such-directory
    export CARGO_TARGET_DIR REFERENCE_LIB FIXTURE_USER LD_LIBRARY_PATH
    if [ -n "$preload" ]; then
      LD_PRELOAD=$preload
      export LD_PRELOAD
    fi
    if [ -n "$fence_required" ]; then
      FENCE_REQUIRED=$fence_required
      export FENCE_REQUIRED
    fi
    [ -z "$first_on_path" ] || PATH=$first_on_path:$PATH
    if [ "$_required" != - ]; then
      CONSUMERS_REQUIRED=${_required#=}
      export CONSUMERS_REQUIRED
    fi
    [ -z "$from" ] || cd "$from"
    sh "$plant/ci/consumers.sh" "$@"
  ) > "$_out" 2>&1 < /dev/null || rc=$?
}

# stand_in DIR STATUS [ARG...]: the test stops unless the stand-in bwrap in
# $stand_ins/DIR, started by its path with the ARGs, exits with STATUS, and
# is the bwrap that sh finds with $first_on_path first on PATH, from the
# directory the driver starts in ($from, else this one), as the driver's
# sh will look for it. sh names it as $first_on_path/bwrap, or, as
# bash does for a relative entry, with the working directory's path before
# that: what is compared is the directory that name leads to. Its record
# of calls is emptied afterwards.
stand_in() {
  _dir=$stand_ins/$1 _want=$2
  shift 2
  _got=0
  "$_dir/bwrap" "$@" > /dev/null 2>&1 < /dev/null || _got=$?
  : > "$_dir/calls"
  if [ "$_got" -ne "$_want" ]; then
    fail "consumers driver: the stand-in $(shown "$_dir")/bwrap does not run: exit $_got where $_want is expected (a filesystem mounted noexec?), so its case would get another bwrap: give the test a TMPDIR whose programs can run"
    exit 1
  fi
  _found=$(cd "${from:-.}" && PATH=$first_on_path:$PATH sh -c 'command -v bwrap') || _found=
  _where=
  case $_found in
    */bwrap) _where=$(cd "${from:-.}" && cd -P -- "${_found%/*}" 2> /dev/null && pwd -P) || _where= ;;
  esac
  if [ "$_where" != "$(cd -P -- "$_dir" && pwd -P)" ]; then
    fail "consumers driver: the stand-in $(shown "$_dir")/bwrap is not the bwrap that sh finds on PATH: [$(shown "$_found")]: give the test a TMPDIR whose programs can run"
    exit 1
  fi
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
# unfenced NAME RUN WHAT: WHAT is a case that only a fence shows, and none
# could be built here (RUN is the driver's run that says why): a failure
# with FENCE_REQUIRED=1, else SKIP NAME.
unfenced() {
  if [ "${FENCE_REQUIRED:-0}" = 1 ]; then
    fail "consumers driver: $3: no fence here, with FENCE_REQUIRED=1: $(grep '^SKIP consumers-fence' "$plant/$2.out" || echo 'no SKIP line')"
  else
    skip "$1" "no fence here: $3 was not checked"
  fi
}

echo "=== ci/consumers.sh: refused before the build ==="
# A colon, a semicolon or a $ in the release directory's path: the planted
# build.sh would make the directory, and does not run.
for ch in : ';' '$'; do
  target=$elsewhere/a${ch}b
  drive release-char - all
  # shellcheck disable=SC2034 # read in the expect line's eval
  want="FAIL the release directory $target/release has a '$ch' in its path, which LD_LIBRARY_PATH cannot carry"
  expect "a '$ch' in the release directory's path is refused, and nothing is built or run (exit $rc)" \
    eval '[ "$rc" -eq 1 ] && has release-char "$want" && count release-char 0 "=== " && [ ! -e "$target" ]'
done
# A newline before the colon: the FAIL line shows it as \n, and stays one.
target="$elsewhere/a
b:c"
drive release-newline - all
expect "a newline and a ':' in the release directory's path: one FAIL line, the newline shown as \\n (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && has release-newline "FAIL the release directory $elsewhere/a\\nb:c/release has a '"'"':'"'"' in its path" && count release-newline 1 "FAIL" && count release-newline 0 "=== " && [ ! -e "$target" ]'
target=$elsewhere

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

echo "=== ci/consumers.sh: names with a space, a comma, a colon and a = ==="
# The reference library's directory and the target directory, each with a
# name that an option of the linker or a search path would not carry as it
# is written, and that env would take for a variable; under a TMPDIR of
# such a name both have one. The program of two and trips lies in the
# first, and the fence's probe, which is linked against the library in the
# first, lies under the second.
odd='a b,c:d=e'
reference "$plant/$odd"
ref=$plant/$odd target=$elsewhere/'a b,c=e'
drive odd-two - two
expect "names with a space, a comma, a colon and a =: two's oracle call runs the program on the library beside it, and two passes (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && line odd-two "PASS consumer two" && [ "$(cat "$target/consumers/two/calls" | tr "\n" " ")" = "oracle fenced " ]'
if [ -n "$fenced" ]; then
  expect "names with a space, a comma, a colon and a =: the fence holds" \
    has odd-two "PASS inside the fence, $ref/libfixture.so.1 "
  drive odd-trips - trips
  expect "names with a space, a comma, a colon and a =: trips fails its consumer, with the record of the program" \
    eval 'has odd-trips "FAIL consumer trips: a process loaded" && has odd-trips "exe $ref/user"'
else
  unfenced consumers-driver-fence-names odd-two "the fence and trips, under names with a space, a comma, a colon and a ="
fi
target=$elsewhere

echo "=== ci/consumers.sh: how REFERENCE_LIB names the library ==="
# Through a link and a "..": the system follows the link before it goes
# up, so $plant/via/.. is $plant/ref, and not $plant, which the name's
# text alone would give. The fence's probe looks where the system does.
mkdir "$plant/ref/sub"
ln -s "$plant/ref/sub" "$plant/via"
ref=$plant/via/..
drive via - trips
if [ -n "$fenced" ]; then
  expect "REFERENCE_LIB through a link and a ..: the fence holds, and trips fails its consumer" \
    eval 'has via "PASS inside the fence, $ref/libfixture.so.1 " && has via "FAIL consumer trips: a process loaded"'
else
  unfenced consumers-driver-fence-link via "the fence and trips, for a REFERENCE_LIB through a link and a .."
fi
# By a relative path, here one with a space, a comma, a colon and a = in it,
# from the plant: each run.sh is called in its own directory, where the
# same words name no file. The driver names the library from the root, so
# the fence hides it in that call too.
ref=$odd user=$plant/$odd/user from=$plant
drive relative - trips
if [ -n "$fenced" ]; then
  expect "a relative REFERENCE_LIB, the driver started in another directory than the consumer's: the fence holds, and trips fails its consumer" \
    eval 'has relative "PASS inside the fence, /" && has relative "/$odd/libfixture.so.1 (Wolfi" && has relative "FAIL consumer trips: a process loaded"'
  expect "a relative REFERENCE_LIB, the driver started in another directory than the consumer's: the consumer's run.sh sees the library at the name it inherits" \
    eval '[ -e "$target/consumers/trips/ref-seen" ]'
else
  unfenced consumers-driver-fence-relative relative "the fence and trips, for a relative REFERENCE_LIB"
fi
# And from the consumer's own directory, where the words name the same
# file in the driver and in the run.sh.
ref=../../../ref user=$plant/ref/user from=$toys/trips
drive relative-own - trips
if [ -n "$fenced" ]; then
  expect "a relative REFERENCE_LIB, the driver started in the consumer's directory: the fence holds, and trips fails its consumer" \
    eval 'has relative-own "PASS inside the fence, /" && has relative-own "/../../../ref/libfixture.so.1 (Wolfi" && has relative-own "FAIL consumer trips: a process loaded"'
  expect "a relative REFERENCE_LIB, the driver started in the consumer's directory: the consumer's run.sh sees the library at the name it inherits" \
    eval '[ -e "$target/consumers/trips/ref-seen" ]'
else
  unfenced consumers-driver-fence-relative-own relative-own "the fence and trips, for a relative REFERENCE_LIB from the consumer's directory"
fi
ref=$plant/ref user='' from=''
# A bwrap that PATH names by a relative entry, from the directory the
# driver starts in: the fence's probe runs through it, found there as the
# driver's check for bwrap found it. It notes each call, then execs the
# real bwrap, whose absolute path it reads from the file real beside it.
if [ -n "$fenced" ]; then
  mkdir "$stand_ins/rel-bwrap"
  real=$(command -v bwrap)
  case $real in /*) ;; *) real=$PWD/$real ;; esac
  printf '%s\n' "$real" > "$stand_ins/rel-bwrap/real"
  printf '#!/bin/sh\nd=$(dirname "$0")\necho "$*" >> "$d/calls"\nexec "$(cat "$d/real")" "$@"\n' \
    > "$stand_ins/rel-bwrap/bwrap"
  chmod +x "$stand_ins/rel-bwrap/bwrap"
  first_on_path=rel-bwrap from=$stand_ins
  stand_in rel-bwrap 0 --version
  drive rel-bwrap - one
  expect "a bwrap that PATH names by a relative entry: the fence's probe runs through it, and the fence holds" \
    eval 'has rel-bwrap "PASS inside the fence, " && grep -q "/probe\$" "$stand_ins/rel-bwrap/calls"'
  first_on_path='' from=''
else
  unfenced consumers-driver-fence-relative-bwrap all "the fence's probe through a bwrap that PATH names by a relative entry"
fi
# The probe runs with its environment emptied: an LD_PRELOAD of another
# copy of the library, one the fence does not hide, does not reach it, and
# the probe still trips. With it, the loader would take that copy for the
# library the probe needs, and the probe would run. The copy lies in the
# plant and is named from there, other/libfixture.so.1, with the driver
# started in the plant: a colon or a blank ends an entry of LD_PRELOAD,
# and the plant's own name may have one. Where the loader still does not
# preload it, the case is a SKIP line with what the loader said.
if [ -n "$fenced" ]; then
  reference "$plant/other"
  preload=other/libfixture.so.1
  why=$(cd "$plant" && LD_PRELOAD=$preload "$plant/ref/user" 2>&1 > /dev/null) || why="exit $?: $why"
  if [ -n "$why" ]; then
    skip consumers-driver-fence-preload "the loader does not preload $plant/$preload: $why"
  else
    from=$plant
    drive preload - one
    expect "an LD_PRELOAD of another copy of the library does not reach the fence's probe, and the fence holds" \
      has preload "PASS inside the fence, "
    from=''
  fi
  preload=''
else
  unfenced consumers-driver-fence-preload all "the fence's probe under an LD_PRELOAD of another copy of the library"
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
mkdir "$stand_ins/no-bwrap"
# Each of the two stand-ins below notes its calls in the file calls beside
# it, and its cases pass only where it was called: where another bwrap
# answers, the driver would report no fence too, on another cause.
printf '#!/bin/sh\necho "$*" >> "$(dirname "$0")/calls"\necho "bwrap: a stand-in that makes no namespace" >&2\nexit 1\n' > "$stand_ins/no-bwrap/bwrap"
chmod +x "$stand_ins/no-bwrap/bwrap"
first_on_path=$stand_ins/no-bwrap fence_required=1
stand_in no-bwrap 1
drive no-fence-required - one
expect "no fence, FENCE_REQUIRED=1: FAIL no fence, the stand-in was called, and no consumer runs (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && grep -q "^FAIL no fence: " "$plant/no-fence-required.out" && [ -s "$stand_ins/no-bwrap/calls" ] && no_line no-fence-required "=== Consumer: "'
fence_required=
: > "$stand_ins/no-bwrap/calls"
drive no-fence - one
expect "no fence, FENCE_REQUIRED unset: SKIP consumers-fence, the stand-in was called, and the consumers run (exit $rc)" \
  eval '[ "$rc" -eq 0 ] && grep -q "^SKIP consumers-fence " "$plant/no-fence.out" && [ -s "$stand_ins/no-bwrap/calls" ] && line no-fence "PASS consumer one"'
# A bwrap that makes no namespace and runs its command as it is: a fence
# that hides nothing. The probe then runs on the reference library, which
# it finds through its link, and ends with status 0, not the tripwire's.
mkdir "$stand_ins/open-bwrap"
printf '#!/bin/sh\necho "$*" >> "$(dirname "$0")/calls"\nwhile [ "$1" != -- ]; do shift; done\nshift\nexec "$@"\n' > "$stand_ins/open-bwrap/bwrap"
chmod +x "$stand_ins/open-bwrap/bwrap"
first_on_path=$stand_ins/open-bwrap fence_required=1
stand_in open-bwrap 0 -- true
drive open-fence - one
expect "a fence that hides nothing, FENCE_REQUIRED=1: the stand-in was called, the probe runs on the reference library, FAIL no fence, and no consumer runs (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && [ -s "$stand_ins/open-bwrap/calls" ] && has open-fence "FAIL no fence: the fence did not stop a process with an empty environment from loading $plant/ref/libfixture.so.1: exit 0, not 86" && no_line open-fence "=== Consumer: "'
fence_required=
first_on_path=
# stand_in's two refusals, each in a subshell, where its exit ends only
# that run: a stand-in that does not exit with the status expected, and one
# that runs but is not the bwrap that sh finds, since another bwrap comes
# before it on PATH.
mkdir "$stand_ins/decoy"
printf '#!/bin/sh\necho "$*" >> "$(dirname "$0")/calls"\nexit 0\n' > "$stand_ins/decoy/bwrap"
chmod +x "$stand_ins/decoy/bwrap"
rc=0
(first_on_path=$stand_ins/no-bwrap && stand_in no-bwrap 0) > "$plant/stand-in-status.out" 2>&1 < /dev/null || rc=$?
expect "a stand-in that does not exit with the status expected stops the test, with one FAIL line (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && count stand-in-status 1 FAIL && has stand-in-status "$(shown "$stand_ins")/no-bwrap/bwrap does not run: exit 1 where 0 is expected"'
rc=0
(first_on_path=$stand_ins/decoy:$stand_ins/no-bwrap && stand_in no-bwrap 1) > "$plant/stand-in-path.out" 2>&1 < /dev/null || rc=$?
expect "a stand-in that sh does not find first on PATH stops the test, with one FAIL line that names the bwrap it finds (exit $rc)" \
  eval '[ "$rc" -eq 1 ] && count stand-in-path 1 FAIL && has stand-in-path "$(shown "$stand_ins")/no-bwrap/bwrap is not the bwrap that sh finds on PATH: [$(shown "$stand_ins")/decoy/bwrap]"'
# The record that the no-fence cases above rely on: where another bwrap
# comes first on PATH and answers, the stand-in notes no call, so a case
# that another bwrap answered fails on its empty record. The decoy
# notes its own calls, which shows that it answered.
: > "$stand_ins/no-bwrap/calls"
: > "$stand_ins/decoy/calls"
first_on_path=$stand_ins/decoy:$stand_ins/no-bwrap fence_required=1
drive decoy-answers - one
expect "another bwrap first on PATH answers: it notes its call, and the stand-in behind it notes none (exit $rc)" \
  eval '[ -s "$stand_ins/decoy/calls" ] && [ ! -s "$stand_ins/no-bwrap/calls" ]'
fence_required=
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

if [ "${1:-}" != --cases-only ]; then
  echo "=== ci/consumers-test.sh itself, under what a caller may have set ==="
  # under WHAT RUN ASSIGNMENT...: the test's cases alone, started in a
  # directory of the plant with the ASSIGNMENTs in its environment, their
  # output in $plant/RUN.out. Each run has this one's FENCE_REQUIRED, and
  # its own SKIP lines where no fence builds here. The caller's
  # LIB_REPO_ROOT reaches neither run, which would take a relative one from
  # the plant's directory; the ASSIGNMENTs give one where it is wanted.
  mkdir "$plant/caller"
  under() {
    _what=$1 _run=$2
    shift 2
    rc=0
    (cd "$plant/caller" && env -u LIB_REPO_ROOT "$@" sh "$REPO_ROOT/ci/consumers-test.sh" --cases-only) > "$plant/$_run.out" 2>&1 < /dev/null || rc=$?
    expect "the test itself, started under $_what: it passes, and leaves nothing where it was started (exit $rc)" \
      eval '[ "$rc" -eq 0 ] && has "$_run" "PASS consumers driver: " && ! grep -q "^FAIL" "$plant/$_run.out" && [ -z "$(ls -A "$plant/caller")" ]'
  }
  # mktemp then names the test's directories by relative paths.
  under "a relative TMPDIR" under TMPDIR=.
  # link/tree-ci/.. is this tree for the kernel, and for the shell's cd
  # link, whose ci is empty: a tree with nothing in it, where every shell's
  # cd finds a directory. In the plant itself, the planted ci would serve.
  mkdir -p "$plant/link/ci"
  ln -s "$REPO_ROOT/ci" "$plant/link/tree-ci"
  # It names this tree, which the test takes for its own, but the planted
  # driver's tree is the plant, whose ci/lib.sh would take it instead.
  # Relative, it names the tree from the directory the run starts in. The
  # TMPDIR is absolute: a relative one of the caller's would name nothing
  # in the plant's directory.
  under "the caller's LIB_REPO_ROOT" under-lib TMPDIR="$elsewhere" LIB_REPO_ROOT=../link/tree-ci/..
  # The test, whole, under an absolute LIB_REPO_ROOT through the link and a
  # relative TMPDIR. Its runs of itself start in a directory of its own
  # plant, from where the TMPDIR names nothing, and their ci/lib.sh takes
  # the tree from their $0.
  # It leaves this case out, which would start it again.
  if [ "${1:-}" != --no-whole ]; then
    mkdir -p "$plant/start/tmp"
    rc=0
    (cd "$plant/start" && env LIB_REPO_ROOT="$plant/link/tree-ci/.." TMPDIR=tmp sh "$REPO_ROOT/ci/consumers-test.sh" --no-whole) > "$plant/whole.out" 2>&1 < /dev/null || rc=$?
    expect "the test itself, whole, under an absolute LIB_REPO_ROOT through a link and a .., and TMPDIR=tmp: it passes, its runs of itself too, and it leaves nothing in tmp (exit $rc)" \
      eval '[ "$rc" -eq 0 ] && has whole "PASS consumers driver: the test itself, started under the caller'"'"'s LIB_REPO_ROOT" && ! grep -q "^FAIL" "$plant/whole.out" && [ -z "$(ls -A "$plant/start/tmp")" ]'
    # The test's cases alone, with TMPDIR on a filesystem mounted noexec
    # (noexec_dir, ci/lib.sh), where nothing it builds or plants runs: it
    # stops before its first case, with the one FAIL line that asks for
    # another TMPDIR, and leaves nothing there. The TMPDIR's name has
    # a newline, and after it what would read as a PASS line, which the
    # FAIL line shows as \n and keeps in that one line.
    # Under a TMPDIR whose path has a ':', a ';' or a $, the test puts its
    # target directory under /tmp instead, and for a ':' its stand-ins too,
    # and stops on another cause where /tmp has no room for them. Where /tmp
    # has room, the plant stays on the filesystem mounted noexec, and the
    # test stops there. Where it has none, that filesystem is left out of a
    # copy of /proc/mounts, and noexec_dir looks for the next one there.
    # Where none is left, the run is not made and a SKIP line says why.
    nx_mounts=$plant/mounts nx_tmp='' nx_why=''
    cat /proc/mounts > "$nx_mounts" 2> /dev/null || :
    while noexec=$(noexec_dir "$nx_mounts"); do
      case $noexec in
        *[:\;\$]*)
          if nx_probe=$(TMPDIR=/tmp mktemp -d 2> /dev/null); then
            rmdir "$nx_probe"
          else
            nx_why="each filesystem mounted noexec here that the test can write to has a ':', a ';' or a \$ in its path (the last: $(shown "${noexec%/*}")), under which the test would put its target directory under /tmp, and for a ':' its stand-ins too, and /tmp has no room for them"
            nx_at=${noexec%/*}
            rm -rf "$noexec"
            noexec=
            # /proc/mounts writes a space, a tab, a newline and a backslash
            # in a mount point as a backslash and three octal digits, which
            # noexec_dir decodes: so does dec, left to right, before the
            # comparison.
            nx_at=$nx_at awk '
              function dec(s, out, c) {
                out = ""
                while (match(s, /\\[0-7][0-7][0-7]/)) {
                  c = substr(s, RSTART + 1, 3)
                  out = out substr(s, 1, RSTART - 1) sprintf("%c", substr(c, 1, 1) * 64 + substr(c, 2, 1) * 8 + substr(c, 3, 1))
                  s = substr(s, RSTART + RLENGTH)
                }
                return out s
              }
              dec($2) != ENVIRON["nx_at"]' "$nx_mounts" > "$nx_mounts.next"
            if cmp -s "$nx_mounts" "$nx_mounts.next"; then
              break
            fi
            mv "$nx_mounts.next" "$nx_mounts"
            continue
          fi
          ;;
      esac
      nx_tmp="$noexec/a
PASS b"
      break
    done
    if [ -n "$nx_tmp" ]; then
      mkdir "$nx_tmp"
      rc=0
      (cd "$plant/caller" && env -u LIB_REPO_ROOT TMPDIR="$nx_tmp" sh "$REPO_ROOT/ci/consumers-test.sh" --cases-only) > "$plant/noexec.out" 2>&1 < /dev/null || rc=$?
      expect "the test itself, under a TMPDIR on a filesystem mounted noexec whose name has a newline: it stops before its first case, with one FAIL line that asks for another TMPDIR and shows the newline as \\n, and leaves nothing there (exit $rc)" \
        eval '[ "$rc" -eq 1 ] && count noexec 1 FAIL && count noexec 0 PASS && has noexec "/a\\nPASS b/" && has noexec "give the test a TMPDIR whose programs can run" && [ -z "$(ls -A "$nx_tmp")" ]'
    else
      noexec=
      skip consumers-test-noexec "${nx_why:-no filesystem mounted noexec here whose mount point the test can write to (/proc/mounts)}, so the run on one was not made"
    fi
  fi
fi

if ! finish; then
  for f in "$plant"/*.out; do
    echo "--- ${f##*/}"
    sed 's/^/  /' "$f"
  done
fi
finish
