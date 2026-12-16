#!/bin/sh
# ci/on-request-test.sh: fixture tests for the on-request and scheduled
# checks' scripts, ci/bench.sh, `ci/fuzz.sh diff` and `ci/fuzz.sh nightly`.
#
# Neither check runs on a pull request, and while cg-libpng has no
# bench/run.sh and no differential target both print SKIP, so their own
# runs prove nothing about the path a runner or a target takes. This
# script copies them into a planted tree and holds:
#   - ci/bench.sh prints SKIP with no bench/run.sh; with one, it runs it
#     with its own arguments and returns its status; `--suite SUITE` refuses
#     an unknown or malformed name, runs a --selftest without a build, and
#     otherwise builds and gives the suite a directory of only the library;
#     from a checkout whose path has a colon, a semicolon or a $, it fails
#     with one line (a newline in the path shown as \n), before the build
#     and the suite;
#   - `ci/fuzz.sh diff SECONDS` prints SKIP while fuzz/diff/fuzz_targets/
#     has no differential target (another target does not count, nor one
#     in fuzz/); with one, it checks fuzz/diff/Cargo.toml's crate, replays
#     fuzz/diff/regressions/, builds the target and runs its libFuzzer
#     binary for SECONDS (a fake cargo on PATH records the calls and
#     writes a binary that records its runs), fails when a run fails, and
#     refuses a missing or non-numeric SECONDS;
#   - `ci/fuzz.sh nightly SECONDS` prints SKIP with no target; with
#     several, it builds them all first, runs each for its share of what
#     the builds leave of SECONDS, fails when a run fails or the builds
#     take the whole budget, and refuses a missing or non-numeric SECONDS
#     (a fake clock on PATH answers `date +%s`, so the build time is
#     fixed: none, 30 s, or the whole budget);
#   - `ci/fuzz.sh replay`, with a target and no regression inputs, runs
#     the fuzz crate's rustfmt and clippy gate first: it fails when
#     rustfmt or clippy fails, and passes when both pass; a differential
#     target or input in fuzz/, which the public copy would publish, fails;
#   - ci/conformance-latest.sh (with a fake apk and a planted
#     ci/conformance.sh) refreshes Wolfi's index first, upgrades libpng
#     and libpng-dev from it and runs `ci/conformance.sh --reference`, and
#     a refresh that fails exits 1 with no upgrade and no run;
#   - ci/conformance.sh's shrink check, in a planted git repository (SKIP
#     without git): no change, a removed deviation line, and a new ABI
#     entry with a test citing it pass; a new test with no new entry, a
#     renamed entry, a deleted highest entry (also when the base has no
#     deviations.txt yet), a base blob git cannot read and a partial
#     clone that cannot fetch the base fail;
#   - the cases above, by this script started anew with a tripwire cargo,
#     rustc and apk behind its fakes on PATH. Under a relative TMPDIR they
#     pass: a plain name in a plain directory; that name and one that
#     begins with a hyphen and goes through a symbolic link and `..`, both
#     in a directory reached through a link to one with a colon in its
#     name; two that leave that directory, named with its colon, by `..`
#     and by a link; and one that leaves a directory with a percent sign
#     in its name by `..`. The script stops before its first case in the
#     directory with the colon, by its own name and with a TMPDIR that
#     stays there, since PATH cannot carry the colon; where sh does not
#     find the fakes that the shell the script runs in finds; under a
#     TMPDIR with a percent sign in its name, after which busybox sh and
#     dash read an option in an entry of PATH; and with TMPDIR on a
#     filesystem mounted noexec, where no fake can run. The tripwires are
#     never called. A SKIP line stands for a run that has no directory:
#     where the filesystem takes no colon or no percent sign in a name, or
#     does not follow symbolic links; where only a path with a colon or a
#     percent sign leads cd to this script's own directory, or is that
#     directory's own; and where no filesystem mounted noexec has a mount
#     point that the test can write to;
#   - the cases above, by this script started anew in a scratch caller's
#     repository under what a git hook's environment holds: a linked
#     worktree's GIT_DIR and GIT_INDEX_FILE, an absolute GIT_INDEX_FILE (as
#     under git commit -a), GIT_INDEX_FILE=.git/index (as under git commit
#     in a main checkout), a GIT_TEMPLATE_DIR whose pre-commit hook fails,
#     and the same hook by the user's git configuration and by a
#     GIT_CONFIG_GLOBAL, with an ignore file that ignores every file. Each
#     run passes and leaves that repository as it was; with an env, or a
#     sed, that fails, the run stops before its first case (SKIP without
#     git).
# The planted fuzz.sh is this one, with planted fuzz/fuzz_targets/.
# The lint check on-request-tests and `make lint` run it.
set -eu

. "$(dirname "$0")/lib.sh"

# No GIT_ variable of the caller's. Under a git hook GIT_DIR and
# GIT_INDEX_FILE name the caller's repository and index, where the shrink
# check's git init, add and commit would write (init marks that repository
# bare), and that commit would run the caller's hooks, this test again
# among them; GIT_TEMPLATE_DIR gives each planted repository hooks, which
# its commits would run. An env or a sed that fails lists nothing to clear,
# so the test stops there. sed reads env's lines as bytes (LC_ALL=C): in a UTF-8
# locale its . stops at a byte that is no UTF-8, and a name would come out
# with the rest of its value behind it. Nor the system's or the user's git
# configuration, whose init.templateDir or core.hooksPath would give the
# planted repositories hooks as well: GIT_CONFIG_GLOBAL=/dev/null stands in
# for a caller's GIT_CONFIG_GLOBAL, which the loop clears.
if ! caller_env=$(env) \
    || ! git_vars=$(printf '%s\n' "$caller_env" | LC_ALL=C sed -n 's/^\(GIT_[A-Za-z0-9_]*\)=.*/\1/p'); then
  fail "env and sed could not list the environment's GIT_ variables, so the caller's could not be cleared"
  exit 1
fi
for var in $git_vars; do unset "$var"; done
# Nor the user's default ignore file ($XDG_CONFIG_HOME/git/ignore, else
# ~/.config/git/ignore), which git reads without any configuration and
# which would keep files out of a git add.
GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.excludesFile GIT_CONFIG_VALUE_0=/dev/null
export GIT_CONFIG_NOSYSTEM GIT_CONFIG_GLOBAL GIT_CONFIG_COUNT GIT_CONFIG_KEY_0 GIT_CONFIG_VALUE_0

plant=$(mktemp -d)
# An absolute path, whatever TMPDIR is: the cases run in $plant, where a
# relative $plant/bin on PATH would name nothing, and the cargo, rustc and
# apk of the rest of PATH would answer. It stays the caller's path, with
# $PWD before a relative one and no symbolic link resolved: a link may
# stand for a directory whose own path has a colon in it, which PATH cannot
# carry.
case $plant in /*) ;; *) plant=$PWD/$plant ;; esac
noexec=
trap 'rm -rf "$plant"; [ -z "$noexec" ] || rm -rf "$noexec"' EXIT
# $dir is $plant as cd is to take it. A `..` in the caller's path may come
# after a link that mktemp followed, and cd drops both before it looks. So
# $dir is what cd makes of that path where that is the directory, which
# keeps the caller's other links, and else the directory's own path, $real.
real=$(cd -P "$plant" && pwd)
dir=$plant
case $plant/ in */../*) dir=$(cd "$plant" 2>/dev/null && pwd) || dir=$real ;; esac
# A colon or a percent sign in $plant: PATH cannot carry the first, and
# fake stops at the second. These are three names of one directory, and the
# caller's may have such a character where another has none: in $PWD, say,
# before a TMPDIR of `../scratch`, or of a link that leads out of it. So
# $dir is $real where $dir has one and $real has none, and then $plant is
# $dir where $plant has one and $dir has none, as ci/develop-run-check.sh
# has it.
case $dir in *[:%]*) case $real in *[:%]*) ;; *) dir=$real ;; esac ;; esac
case $plant in *[:%]*) case $dir in *[:%]*) ;; *) plant=$dir ;; esac ;; esac
mkdir -p "$plant/ci" "$plant/bin" "$plant/fuzz" "$plant/tmp"
# The scripts under test take their scratch files from TMPDIR, in the
# planted tree (ci/conformance.sh, with_list): one inside $plant, since a
# relative TMPDIR of the caller's would name no directory there.
TMPDIR=$plant/tmp
export TMPDIR
cp "$REPO_ROOT/ci/bench.sh" "$REPO_ROOT/ci/fuzz.sh" "$REPO_ROOT/ci/lib.sh" "$plant/ci/"
# ci/fuzz.sh's seed directories, empty.
for d in pngsuite testpngs testpngs/crashers testpngs/png-3 testpngs/badpal; do
  mkdir -p "$plant/tests/upstream/src/contrib/$d"
done

# plant_targets LIST: the planted fuzz/fuzz_targets/, one empty <name>.rs
# for each name of LIST.
plant_targets() {
  rm -rf "$plant/fuzz/fuzz_targets"
  mkdir -p "$plant/fuzz/fuzz_targets"
  for _t in $1; do
    : >"$plant/fuzz/fuzz_targets/$_t.rs"
  done
}

# A fake rustc that names the host, and a fake cargo: each call goes to
# $FAKE_LOG, and `cargo build ... --target HOST --bin NAME` writes
# $CARGO_TARGET_DIR/HOST/release/NAME, a binary that logs "run NAME ARGS"
# and exits FAKE_RC (0 by default); `cargo fmt` exits FAKE_FMT_RC and
# `cargo clippy` FAKE_CLIPPY_RC (0 by default).
cat > "$plant/bin/rustc" <<'EOF'
#!/bin/sh
echo "host: fake-host"
EOF
cat > "$plant/bin/cargo" <<'EOF'
#!/bin/sh
printf 'cargo %s\n' "$*" >> "$FAKE_LOG"
case $1 in
  fmt) exit "${FAKE_FMT_RC:-0}" ;;
  clippy) exit "${FAKE_CLIPPY_RC:-0}" ;;
esac
host= bin=
while [ $# -gt 0 ]; do
  case $1 in
    --target) host=$2; shift ;;
    --bin) bin=$2; shift ;;
  esac
  shift
done
[ -n "$bin" ] || exit 0
mkdir -p "$CARGO_TARGET_DIR/$host/release"
cat > "$CARGO_TARGET_DIR/$host/release/$bin" <<BIN
#!/bin/sh
printf 'run $bin %s\n' "\$*" >> "\$FAKE_LOG"
exit "\${FAKE_RC:-0}"
BIN
chmod +x "$CARGO_TARGET_DIR/$host/release/$bin"
EOF
chmod +x "$plant/bin/rustc" "$plant/bin/cargo"

# fake NAME: stop unless the fake NAME is what a case gets when it calls
# NAME. No other NAME may answer in its place: a real cargo would build,
# format and lint the fixture's fuzz crate, and a real apk would upgrade
# this host's packages.
#   - The fake runs when it is started by its path, which no shell looks up
#     on PATH. On a filesystem mounted noexec it does not, and there busybox
#     sh and dash still name it for `command -v`, and then leave the call
#     to the next NAME on PATH.
#   - $plant has no percent sign. After one in an entry of PATH, busybox
#     sh 1.38 and dash 0.5.13 read `builtin` and `func` as an option, and
#     then pass the entry over; to bash, and to the C library, by which env
#     starts sh, the percent sign is a part of the directory's name. A
#     case's calls go through more than one of these, and the next check
#     can ask only one. The stop is at any percent sign, on purpose, and
#     not only before those two words: what a shell reads after one is the
#     shell's own matter, and the test is not to depend on it.
#   - It is the NAME that sh finds on PATH in the planted tree: the cases
#     run there, each a script that sh runs. A $plant with a colon in it,
#     as it is where all three names of the directory have one, cannot be
#     an entry of PATH. sh is asked, and not the shell this
#     script runs in: it is sh that calls NAME, and what sh makes of PATH
#     and of its environment need not be what this shell makes of them.
fake() {
  FAKE_LOG=$plant/fake.log "$plant/bin/$1" --version >/dev/null 2>&1 </dev/null \
    || { fail "the fake $1 does not run from $plant/bin (a filesystem mounted noexec?): give the test a TMPDIR whose programs can run"; exit 1; }
  case $plant in
    *%*) fail "this test's directory has a percent sign in its path ($plant), after which busybox sh and dash read an option in an entry of PATH (%builtin, %func), so the test stops at any: give it a TMPDIR without one"; exit 1 ;;
  esac
  [ "$(cd "$dir" && PATH="$plant/bin:$PATH" sh -c 'command -v "$1"' sh "$1")" = "$plant/bin/$1" ] \
    || { fail "the fake $1 is not the $1 that sh finds on PATH in the planted tree"; exit 1; }
}
fake cargo
fake rustc


# A fake clock: `date +%s` prints the next of FAKE_CLOCK's values (seconds,
# separated by spaces; 1000 when unset), then repeats the last; clock()
# starts the sequence again. Any other date call goes to the real one.
real_date=$(command -v date)
cat > "$plant/bin/date" <<EOF
#!/bin/sh
[ "\$*" = +%s ] || exec "$real_date" "\$@"
n_file=\$(dirname "\$FAKE_LOG")/clock.n
n=\$(cat "\$n_file" 2>/dev/null || echo 0)
n=\$((n + 1))
echo "\$n" > "\$n_file"
i=0
for v in \${FAKE_CLOCK:-1000}; do
  i=\$((i + 1))
  [ "\$i" -lt "\$n" ] || break
done
echo "\$v"
EOF
chmod +x "$plant/bin/date"
clock() { rm -f "$plant/clock.n"; }

# expect NAME WANT-STATUS WANT-TEXT COMMAND...: COMMAND, run in the planted
# tree, exits WANT-STATUS (a number, or "nonzero") and prints WANT-TEXT
# (a fixed string; empty matches anything).
expect() {
  _name=$1 _status=$2 _text=$3
  shift 3
  _rc=0
  _out=$(cd "$dir" && FAKE_LOG="$plant/fake.log" PATH="$plant/bin:$PATH" "$@" 2>&1) || _rc=$?
  case $_status,$_rc in
    nonzero,0) _ok= ;;
    nonzero,*) _ok=yes ;;
    *) if [ "$_rc" = "$_status" ]; then _ok=yes; else _ok=; fi ;;
  esac
  if [ -n "$_ok" ] && [ -n "$_text" ] && ! printf '%s\n' "$_out" | grep -qF -- "$_text"; then
    _ok=
  fi
  if [ -n "$_ok" ]; then
    pass "$_name"
  else
    fail "$_name: got = exit $_rc, want = exit $_status printing '$_text'"
    printf '%s\n' "$_out" | sed 's/^/  /'
  fi
}

echo "=== ci/bench.sh ==="
expect "bench: no bench/run.sh prints SKIP" 0 "SKIP bench" sh ci/bench.sh
mkdir -p "$plant/bench"
cat > "$plant/bench/run.sh" <<'EOF'
#!/bin/sh
printf '%s|' "$@" > "$(dirname "$0")/args"
exit 3
EOF
expect "bench: runs bench/run.sh and returns its status" 3 "" sh ci/bench.sh a "b c"
if [ "$(cat "$plant/bench/args" 2>/dev/null)" = "a|b c|" ]; then
  pass "bench: passes its arguments to bench/run.sh"
else
  fail "bench: arguments: got = '$(cat "$plant/bench/args" 2>/dev/null)', want = 'a|b c|'"
fi
# A planted tree whose path has a ';' or a $ is refused before the suite
# is looked up (the checkouts below test that refusal).
case $dir in
  *[\;\$]*) expect "bench: an unknown suite fails, here on the refused path" 1 "LD_LIBRARY_PATH cannot carry" sh ci/bench.sh --suite nope ;;
  *) expect "bench: an unknown suite fails" 1 "unknown suite 'nope'" sh ci/bench.sh --suite nope ;;
esac
expect "bench: a suite name is one word" 1 "bad suite name '../x'" sh ci/bench.sh --suite ../x
# A suite that records its arguments and the library directory it was given;
# a fake build that writes the library it links.
mkdir -p "$plant/bench/demo" "$plant/scripts"
cat > "$plant/bench/demo/run.sh" <<'EOF'
#!/bin/sh
printf '%s|' "$@" > "$(dirname "$0")/args"
ls "${PORT_LIB:-/nonexistent}" > "$(dirname "$0")/lib" 2>/dev/null || :
EOF
cat > "$plant/scripts/build.sh" <<'EOF'
#!/bin/sh
. "$(dirname "$0")/../ci/lib.sh"
mkdir -p "$RELEASE_DIR" && : > "$RELEASE_DIR/$SONAME_FULL"
EOF
expect "bench: --suite --selftest runs without a build" 0 "" sh ci/bench.sh --suite demo --selftest x
if [ "$(cat "$plant/bench/demo/args")" = "--selftest|x|" ] && [ ! -s "$plant/bench/demo/lib" ]; then
  pass "bench: --selftest reaches the suite with its arguments and no library"
else
  fail "bench: --selftest: args '$(cat "$plant/bench/demo/args")', library '$(cat "$plant/bench/demo/lib")'"
fi
# ci/bench.sh refuses a checkout whose path has a colon, a ';' or a $
# (the cases below). The planted tree's path has one where TMPDIR's has
# (no colon: fake, above, stops at one), and the cases that need a path
# without them take $_root, the first that will do of $real, $dir and
# $plant, each as it is or without its `.` components (the same
# directory), else a directory of their own under /tmp, which the end of
# these cases removes. A path will do when it is absolute, has no `.` or
# `..` in it and none of those characters: ci/lib.sh's cd is logical and
# keeps such a path as it is written, also where it passes a link, so the
# path a copy below it names is the one it was made by. Without one, the
# cases cannot run, and say so.
usable_path() {
  case $1 in /*) ;; *) return 1 ;; esac
  case $1/ in */./* | */../*) return 1 ;; esac
  case $1 in *[:\;\$]*) return 1 ;; esac
}
# own_root BASE: a new directory under BASE, by the name mktemp gives it
# (not the path a link in BASE leads to), where that name will do.
own_root() {
  _or=$(TMPDIR=$1 mktemp -d 2>/dev/null) || return 1
  usable_path "$_or" || { rmdir -- "$_or"; return 1; }
  printf '%s\n' "$_or"
}
# pick_root PATH...: the first PATH that will do, as it is or without its
# `.` components.
pick_root() {
  for _r; do
    _np=$_r
    while :; do
      case $_np in
        */./*) _np=${_np%%/./*}/${_np#*/./} ;;
        */.) _np=${_np%/.} ;;
        *) break ;;
      esac
    done
    for _c in "$_r" "$_np"; do
      if usable_path "$_c"; then printf '%s\n' "$_c"; return 0; fi
    done
  done
  return 1
}
_own=''
_root=$(pick_root "$real" "$dir" "$plant") || _root=
if [ -z "$_root" ] && _own=$(own_root /tmp); then _root=$_own; fi
# own_root keeps the name through a link: under $_root, a link to a
# directory with a ';' in its path.
if [ -z "$_root" ]; then
  :
elif ! { mkdir -p "$_root/lt/a;b" && ln -s "$_root/lt/a;b" "$_root/lt/link"; } 2>/dev/null; then
  skip bench "the filesystem under $_root takes no directory with a ';' or no link to one, so own_root cannot be checked through a link"
else
  case $(own_root "$_root/lt/link") in
    "$_root/lt/link/"?*) pass "bench: a root under a link to a path with a ';' keeps the link's name" ;;
    *) fail "bench: own_root $_root/lt/link gave '$(own_root "$_root/lt/link")', want a directory under $_root/lt/link" ;;
  esac
  # A path whose own target has a ';' is passed over for the next one,
  # which will do once its `.` components are gone.
  _got=$(pick_root "$_root/lt/a;b" "$_root/lt/./link/.") || _got=
  if [ "$_got" = "$_root/lt/link" ]; then
    pass "bench: the root passes over a path with a ';' and drops the . components of the next"
  else
    fail "bench: pick_root gave '$_got', want '$_root/lt/link'"
  fi
fi
[ -z "$_root" ] || rm -rf "$_root/lt"
# --suite builds there and runs the suite: in the planted tree, else in a
# copy of it under $_root.
# The planted tree's own runs by the relative path, as the cases above,
# since a `..` in $plant may follow a link.
_st='' _stb=''
case $dir in
  *[\;\$]*)
    [ -z "$_root" ] || { mkdir -p "$_root/suite" && cp -R "$plant/ci" "$plant/bench" "$plant/scripts" "$_root/suite/" && _st=$_root/suite _stb=$_root/suite/ci/bench.sh; } ;;
  *) _st=$plant _stb=ci/bench.sh ;;
esac
if [ -z "$_st" ]; then
  skip bench "the planted tree's path has a ';' or a \$, which ci/bench.sh refuses, and no copy could be made under /tmp: give the test a TMPDIR without them"
else
  rm -f "$_st/bench/demo/args" "$_st/bench/demo/lib"
  expect "bench: --suite builds and runs the suite" 0 "" sh "$_stb" --suite demo --reps 2
  _want_lib=$(. "$plant/ci/lib.sh" && { echo "$SONAME_FULL"; echo "$LINK_NAMES"; } | sort -u | tr '\n' ' ')
  if [ "$(cat "$_st/bench/demo/args")" = "--reps|2|" ] &&
    [ "$(sort -u "$_st/bench/demo/lib" | tr '\n' ' ')" = "$_want_lib" ]; then
    pass "bench: --suite gives the suite its arguments and a directory of only the library"
  else
    fail "bench: --suite: args '$(cat "$_st/bench/demo/args")', library '$(tr '\n' ' ' < "$_st/bench/demo/lib")', want '$_want_lib'"
  fi
fi
# A checkout whose path LD_LIBRARY_PATH cannot carry: a copy of the planted
# tree under a directory with a colon, a semicolon, a $ the loader replaces
# ($LIB), a $ it keeps ($x), or a newline before a colon; and one whose
# name ends with a newline, after a colon, with no directory of that name
# without it. Each run fails with one line that names the path and its
# first such character, before the build (which leaves a mark) and before
# the suite (which records its arguments). ci/lib.sh's pwd drops the
# newline that ends a name; ci/bench.sh names the path with it. The
# copies lie under $_root, a path with no `..`, which ci/lib.sh's
# logical cd takes by the text, and with none of those characters, so
# that each copy's own is the one named.
_nl='
'
if [ -z "$_root" ]; then
  skip bench "TMPDIR's path has a colon, a ';' or a \$ and no directory could be made under /tmp, so the checkouts that ci/bench.sh refuses cannot be planted: give the test a TMPDIR without them"
fi
for _odd in c:d 'e;f' "g\$LIB" "h\$x" "i${_nl}j:k" "l:m/port${_nl}"; do
  [ -n "$_root" ] || break
  case $_odd in */port"$_nl") _co=$_root/odd/$_odd ;; *) _co=$_root/odd/$_odd/port ;; esac
  _named=$_co
  # The path ci/bench.sh names, with a newline shown as \n, and its first
  # colon, semicolon or $.
  _seen=$(printf '%s.' "$_named/target/bench/lib" | awk '{ printf "%s%s", (NR > 1 ? "\\n" : ""), $0 }')
  _seen=${_seen%.}
  _ch=$(printf '%s' "$_co" | tr -d '\n' | sed 's/^[^:;$]*\(.\).*/\1/')
  if ! mkdir -p "$_co/ci" "$_co/bench/demo" "$_co/scripts" 2>/dev/null; then
    skip bench "the filesystem takes no directory named $_seen"
    continue
  fi
  cp "$plant/ci/bench.sh" "$plant/ci/lib.sh" "$_co/ci/"
  cp "$plant/bench/demo/run.sh" "$_co/bench/demo/"
  cat > "$_co/scripts/build.sh" <<'EOF'
#!/bin/sh
: > "$(dirname "$0")/built"
EOF
  expect "bench: a checkout with $_seen is refused" 1 \
    "the port's directory $_seen has a '$_ch' in its path" \
    sh "$_co/ci/bench.sh" --suite demo --reps 2
  if [ "$(printf '%s\n' "$_out" | wc -l)" -eq 1 ] && [ ! -e "$_co/scripts/built" ] &&
    [ ! -e "$_co/bench/demo/args" ] && [ ! -e "$_co/target" ]; then
    pass "bench: the refusal of '$_seen' is one line, with no build and no suite run"
  else
    fail "bench: the refusal of '$_seen': $(printf '%s\n' "$_out" | wc -l) lines, build $([ -e "$_co/scripts/built" ] && echo ran || echo 'did not run'), suite $([ -e "$_co/bench/demo/args" ] && echo ran || echo 'did not run'), target/ $([ -e "$_co/target" ] && echo made || echo 'not made')"
  fi
done
[ -z "$_own" ] || rm -rf "$_own"

echo "=== ci/fuzz.sh diff ==="
plant_targets ""
expect "fuzz-diff: no fuzz target prints SKIP" 0 "SKIP fuzz-diff" sh ci/fuzz.sh diff 600
plant_targets "chunks"
expect "fuzz-diff: another target is not the differential one" 0 "SKIP fuzz-diff" sh ci/fuzz.sh diff 600
plant_targets "chunks differential"
expect "fuzz-diff: a differential target in fuzz/ is not the one in fuzz/diff/" 0 "SKIP fuzz-diff" sh ci/fuzz.sh diff 600
plant_targets "chunks"
mkdir -p "$plant/fuzz/diff/fuzz_targets" "$plant/fuzz/diff/regressions/differential"
: > "$plant/fuzz/diff/fuzz_targets/differential.rs"
: > "$plant/fuzz/diff/regressions/differential/seen"
: > "$plant/fake.log"
expect "fuzz-diff: runs the differential target" 0 "PASS fuzz differential, no findings in 600s" sh ci/fuzz.sh diff 600
if grep -q -- '^cargo fmt --manifest-path [^ ]*/fuzz/diff/Cargo.toml .*--check' "$plant/fake.log" &&
   grep -q -- '^cargo clippy --locked --manifest-path [^ ]*/fuzz/diff/Cargo.toml ' "$plant/fake.log" &&
   grep -q -- '^cargo build .*--manifest-path [^ ]*/fuzz/diff/Cargo.toml .* --bin differential' "$plant/fake.log" &&
   grep -q -- '^run differential [^ ]*/fuzz/diff/regressions/differential/seen' "$plant/fake.log" &&
   grep -q -- '^run differential -max_total_time=600 ' "$plant/fake.log"; then
  pass "fuzz-diff: checks and builds fuzz/diff/, replays its inputs and runs the differential target for SECONDS"
else
  fail "fuzz-diff: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = fmt and clippy of fuzz/diff/Cargo.toml, build ... --bin differential, run differential .../seen, run differential -max_total_time=600"
fi
expect "fuzz-diff: a failing replay fails" nonzero "FAIL replay differential/seen" env FAKE_RC=77 sh ci/fuzz.sh diff 600
if grep -q -- 'chunks' "$plant/fake.log"; then
  fail "fuzz-diff: built or ran chunks, which is not the differential target"
else
  pass "fuzz-diff: runs no other target"
fi
# Only the gate fails and the run passes, so the status can only come from
# the closing finish: a failed step does not stop the run, and it fails it.
: > "$plant/fake.log"
expect "fuzz-diff: a failing rustfmt fails" nonzero "FAIL fuzz rustfmt" env FAKE_FMT_RC=1 sh ci/fuzz.sh diff 600
if grep -q -- '^run differential -max_total_time=600' "$plant/fake.log"; then
  pass "fuzz-diff: the run goes on after a failed step"
else
  fail "fuzz-diff: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = run differential -max_total_time=600 after the failed rustfmt"
fi
expect "fuzz-diff: a crash fails" nonzero "FAIL fuzz differential" env FAKE_RC=77 sh ci/fuzz.sh diff 600
expect "fuzz-diff: no SECONDS is a usage error" 2 "Usage:" sh ci/fuzz.sh diff
expect "fuzz-diff: SECONDS must be a number" nonzero "must be a number" sh ci/fuzz.sh diff soon
rm -r "$plant/fuzz/diff"

echo "=== ci/fuzz.sh nightly ==="
plant_targets ""
expect "fuzz-nightly: no fuzz target prints SKIP" 0 "SKIP fuzz-nightly" sh ci/fuzz.sh nightly 2400
plant_targets "chunks differential other"
: > "$plant/fake.log"
clock
expect "fuzz-nightly: runs every target" 0 "PASS fuzz other, no findings in 800s" env FAKE_CLOCK="1000 1000" sh ci/fuzz.sh nightly 2400
for t in chunks differential other; do
  if grep -q -- "^run $t -max_total_time=800 " "$plant/fake.log"; then
    pass "fuzz-nightly: runs $t for its share, 2400/3 seconds"
  else
    fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = run $t -max_total_time=800"
  fi
done
if [ "$(grep -n '^cargo build .* --bin other$' "$plant/fake.log" | cut -d: -f1 | head -n 1)" -lt "$(grep -n '^run chunks ' "$plant/fake.log" | cut -d: -f1)" ] 2>/dev/null; then
  pass "fuzz-nightly: builds every target before the first run"
else
  fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = every cargo build before the first run"
fi
# Builds that take 30 s leave 2370 s: 790 for each of the three.
: > "$plant/fake.log"
clock
expect "fuzz-nightly: the build time comes off the budget" 0 "built in 30s; 3 target(s), 790s each of the 2370s left" env FAKE_CLOCK="1000 1030" sh ci/fuzz.sh nightly 2400
for t in chunks differential other; do
  if grep -q -- "^run $t -max_total_time=790 " "$plant/fake.log"; then
    pass "fuzz-nightly: runs $t for its share of what the builds leave"
  else
    fail "fuzz-nightly: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = run $t -max_total_time=790"
  fi
done
clock
expect "fuzz-nightly: a budget the builds use up fails" nonzero "took 2400s of the 2400s budget" env FAKE_CLOCK="1000 3400" sh ci/fuzz.sh nightly 2400
clock
expect "fuzz-nightly: a crash fails" nonzero "FAIL fuzz chunks" env FAKE_RC=77 sh ci/fuzz.sh nightly 2400
expect "fuzz-nightly: no SECONDS is a usage error" 2 "Usage:" sh ci/fuzz.sh nightly
expect "fuzz-nightly: SECONDS must be a number" nonzero "must be a number" sh ci/fuzz.sh nightly soon

# The fuzz crate's rustfmt and clippy gate, which replay runs first: the
# planted tree has a target and no fuzz/regressions/, so the gate alone
# decides the status.
echo "=== ci/fuzz.sh replay ==="
plant_targets "chunks"
expect "fuzz-replay: a rustfmt failure fails replay" nonzero "FAIL fuzz rustfmt" env FAKE_FMT_RC=1 sh ci/fuzz.sh replay
expect "fuzz-replay: a clippy failure fails replay" nonzero "FAIL fuzz clippy" env FAKE_CLIPPY_RC=101 sh ci/fuzz.sh replay
: > "$plant/fake.log"
expect "fuzz-replay: with rustfmt and clippy passing and no inputs, replay passes" 0 "SKIP fuzz-replay" sh ci/fuzz.sh replay
if grep -q -- '^cargo fmt .*--check' "$plant/fake.log" \
    && grep -q -- '^cargo clippy --locked .* -D warnings' "$plant/fake.log"; then
  pass "fuzz-replay: runs cargo fmt --check and cargo clippy --locked -D warnings"
else
  fail "fuzz-replay: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = cargo fmt ... --check, cargo clippy --locked ... -D warnings"
fi
: > "$plant/fuzz/fuzz_targets/differential.rs"
expect "fuzz-replay: a differential target in fuzz/ fails" nonzero "fuzz/fuzz_targets/differential.rs would be published" sh ci/fuzz.sh replay
rm "$plant/fuzz/fuzz_targets/differential.rs"
mkdir -p "$plant/fuzz/regressions/differential"
: > "$plant/fuzz/regressions/differential/seen"
expect "fuzz-replay: a differential input in fuzz/ fails" nonzero "fuzz/regressions/differential/ would be published" sh ci/fuzz.sh replay
rm -r "$plant/fuzz/regressions"

echo "=== ci/conformance-latest.sh ==="
# A planted ci/conformance.sh that logs its arguments, and a fake apk that
# logs its calls; `apk update` exits FAKE_UPDATE_RC (0 by default), as a
# failed index fetch does.
cp "$REPO_ROOT/ci/conformance-latest.sh" "$plant/ci/"
cat > "$plant/ci/conformance.sh" <<'EOF'
#!/bin/sh
printf 'conformance %s\n' "$*" >> "$FAKE_LOG"
EOF
cat > "$plant/bin/apk" <<'EOF'
#!/bin/sh
printf 'apk %s\n' "$*" >> "$FAKE_LOG"
case $1 in update) exit "${FAKE_UPDATE_RC:-0}" ;; esac
EOF
chmod +x "$plant/bin/apk"
fake apk
wolfi_repo='--repositories-file /dev/null --repository https://packages.wolfi.dev/os'
: > "$plant/fake.log"
expect "conformance-latest: refreshes, upgrades and runs the reference" 0 "" sh ci/conformance-latest.sh
if [ "$(sed -n 1p "$plant/fake.log")" = "apk update $wolfi_repo" ] \
    && grep -qx "apk add --upgrade $wolfi_repo libpng libpng-dev" "$plant/fake.log" \
    && [ "$(tail -n 1 "$plant/fake.log")" = "conformance --reference" ]; then
  pass "conformance-latest: refreshes Wolfi's index first, upgrades libpng and libpng-dev from it, then runs --reference"
else
  fail "conformance-latest: calls: got = $(paste -sd ';' - < "$plant/fake.log"), want = apk update $wolfi_repo, apk add --upgrade $wolfi_repo libpng libpng-dev, ..., conformance --reference"
fi
: > "$plant/fake.log"
expect "conformance-latest: an index it cannot fetch fails" 1 "could not fetch Wolfi's index" env FAKE_UPDATE_RC=2 sh ci/conformance-latest.sh
if grep -qE '^(apk add|conformance)' "$plant/fake.log"; then
  fail "conformance-latest: upgraded or ran after a failed refresh: $(paste -sd ';' - < "$plant/fake.log")"
else
  pass "conformance-latest: no upgrade and no run after a failed refresh"
fi
# A fake cc and apk for the shrink cases, which run where neither may be
# installed: the zlib and version probes print what a good image's would,
# apk names an owner for any path, and any other program fails to build,
# as with no compiler. For the probe cases, FAKE_CC_FAIL names a probe
# that fails to build, FAKE_ZLIB_RC is the zlib probe's status, an empty
# FAKE_ZLIB_OWNER makes apk find no owner, and FAKE_LIBRARY_VERSION is
# the version the library reports, and FAKE_LIBRARY_PATH the file the
# loader names for it (the -L directory's library when unset).
cat > "$plant/bin/cc" <<'EOF'
#!/bin/sh
out=
libdir=
soname=
while [ $# -gt 0 ]; do
  case $1 in
    -o) out=$2; shift ;;
    -L*) libdir=${1#-L} ;;
    -l:*) soname=${1#-l:} ;;
  esac
  shift
done
[ "${out##*/}" != "${FAKE_CC_FAIL:-}" ] || exit 1
case ${out##*/} in
  zlib) cat > "$out" <<'PROBE' ;;
#!/bin/sh
[ "${FAKE_ZLIB_RC:-0}" = 0 ] || exit "$FAKE_ZLIB_RC"
echo /usr/lib/libz.so.1 1.4 1.4
PROBE
  version) cat > "$out" <<PROBE ;;
#!/bin/sh
echo "\${FAKE_LIBRARY_PATH:-$libdir/$soname}"
echo "headers 1.6.59, library \${FAKE_LIBRARY_VERSION:-1.6.59}"
[ "\${FAKE_LIBRARY_VERSION:-1.6.59}" = 1.6.59 ]
PROBE
  *) exit 1 ;;
esac
chmod +x "$out"
EOF
cat > "$plant/bin/apk" <<'EOF'
#!/bin/sh
[ "$1 $2" = "info --who-owns" ] || exit 0
owner=${FAKE_ZLIB_OWNER-zlib-1.4-r0}
if [ -z "$owner" ]; then
  echo "ERROR: $3: Could not find owner package" >&2
  exit 1
fi
echo "$3 is owned by $owner"
EOF
chmod +x "$plant/bin/cc" "$plant/bin/apk"

echo "=== ci/conformance.sh shrink check ==="
# A git repository, $plant/shrink, whose base commit held ABI-001 to
# ABI-003 and listed two tests; the work tree runs the real
# ci/conformance.sh against that base. Its scripts/build.sh builds
# nothing, and each listed test is an upstream test script that fails
# (shrink_tests), so the ratchet holds and the shrink check alone decides
# the status.
sgit() { git -c user.name=fixture -c user.email=fixture@invalid -c commit.gpgsign=false "$@"; }
# shrink_tests DIR: DIR's tests/upstream/src/tests, a script that passes
# and one that fails for each test DIR's deviations.txt lists.
shrink_tests() {
  rm -rf "$1/tests/upstream/src/tests"
  mkdir -p "$1/tests/upstream/src/tests"
  printf 'exit 0\n' > "$1/tests/upstream/src/tests/t-pass"
  awk 'NF && $1 !~ /^#/ { print $1 }' "$1/tests/upstream/deviations.txt" | while read -r _t; do
    printf 'exit 1\n' > "$1/tests/upstream/src/tests/$_t"
  done
}
# shrink_tree: a fresh $plant/shrink; its base commit's sha in shrink_base.
shrink_tree() {
  _s=$plant/shrink
  rm -rf "$_s" "$_s-clone"
  mkdir -p "$_s/ci" "$_s/scripts" "$_s/docs/abi" "$_s/tests/upstream"
  cp "$REPO_ROOT/ci/lib.sh" "$REPO_ROOT/ci/conformance.sh" "$_s/ci/"
  printf 'exit 0\n' > "$_s/scripts/build.sh"
  for _n in 1 2 3; do
    printf '### ABI-00%s: entry %s\n\n- **Status:** active\n' "$_n" "$_n" > "$_s/docs/abi/ABI-00$_n.md"
  done
  printf 't-one ABI-001: one\nt-two TODO(#9): two\n' > "$_s/tests/upstream/deviations.txt"
  sgit -C "$_s" init -q
  sgit -C "$_s" add -A
  sgit -C "$_s" commit -qm base
  shrink_base=$(git -C "$_s" rev-parse HEAD)
}
# shrink NAME WANT-STATUS WANT-TEXT [DIR]: the check in DIR (default
# shrink), against shrink_base.
shrink() {
  shrink_tests "$plant/${4:-shrink}"
  expect "conformance-shrink: $1" "$2" "$3" env CHAINGUARD_BASE_REVISION="$shrink_base" \
    RATCHET_BASE_REQUIRED=1 sh "${4:-shrink}/ci/conformance.sh"
}
shrink_ok="PASS no test was added to deviations.txt"
if ! command -v git >/dev/null 2>&1; then
  skip conformance-shrink "git is not installed"
else
  shrink_tree
  shrink "no change passes" 0 "$shrink_ok"

  shrink_tree
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a removed deviation line passes" 0 "$shrink_ok"

  shrink_tree
  printf '### ABI-004: entry 4\n\n- **Status:** active\n' > "$plant/shrink/docs/abi/ABI-004.md"
  printf 't-new ABI-004: new\n' >> "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a new entry and a test citing it pass" 0 "$shrink_ok"

  shrink_tree
  printf 't-new TODO(#9): new\n' >> "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a new test with no new entry fails" 1 "tests added to deviations.txt since the base revision"

  # The rename: ABI-001's file becomes ABI-007's, its test cites the new
  # ID, and a new test cites it too, so ABI-007 reads as added here.
  shrink_tree
  mv "$plant/shrink/docs/abi/ABI-001.md" "$plant/shrink/docs/abi/ABI-007.md"
  printf '### ABI-007: entry 1\n\n- **Status:** active\n' > "$plant/shrink/docs/abi/ABI-007.md"
  printf 't-one ABI-007: one\nt-two TODO(#9): two\nt-new ABI-007: renamed\n' > "$plant/shrink/tests/upstream/deviations.txt"
  shrink "a renamed entry fails" 1 "have no docs/abi/ABI-nnn.md here"

  shrink_tree
  rm "$plant/shrink/docs/abi/ABI-003.md"
  shrink "a deleted highest entry fails" 1 "have no docs/abi/ABI-nnn.md here"

  # A base with no deviations.txt yet: the lost-entry check runs before
  # that SKIP, so a deleted highest entry cannot hand its ID out again
  # through scripts/abi-ledger.sh --next.
  shrink_tree
  sgit -C "$plant/shrink" rm -q tests/upstream/deviations.txt
  sgit -C "$plant/shrink" commit -qm "no list"
  shrink_base=$(git -C "$plant/shrink" rev-parse HEAD)
  mkdir -p "$plant/shrink/tests/upstream"
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  rm "$plant/shrink/docs/abi/ABI-003.md"
  shrink "a deleted highest entry fails with no deviations.txt at the base" 1 "have no docs/abi/ABI-nnn.md here"

  # A damaged object store: the base's deviations.txt blob is gone.
  shrink_tree
  _blob=$(git -C "$plant/shrink" rev-parse "$shrink_base:tests/upstream/deviations.txt")
  rm "$plant/shrink/.git/objects/$(printf '%s' "$_blob" | cut -c1-2)/$(printf '%s' "$_blob" | cut -c3-)"
  shrink "an unreadable base blob fails" 1 "git cannot read tests/upstream/deviations.txt at the base revision"

  # A blob:none partial clone that never fetched the base's blobs, whose
  # promisor is gone. The head's deviations.txt differs from the base's,
  # so the clone's checkout does not fetch the base's.
  shrink_tree
  printf 't-one ABI-001: one\n' > "$plant/shrink/tests/upstream/deviations.txt"
  sgit -C "$plant/shrink" add -A
  sgit -C "$plant/shrink" commit -qm head
  sgit -C "$plant/shrink" config uploadpack.allowFilter true
  sgit clone -q --no-local --filter=blob:none "file://$plant/shrink" "$plant/shrink-clone"
  rm -rf "$plant/shrink"
  shrink "a partial clone that cannot fetch the base fails" 1 "git cannot read" shrink-clone
fi

echo "=== ci/conformance.sh zlib and version probes ==="
# probe NAME WANT-STATUS WANT-TEXT [VAR=VALUE...]: the real
# ci/conformance.sh in a fresh shrink tree, with the fake cc's and apk's
# switches set.
probe() {
  _name=$1 _want=$2 _text=$3
  shift 3
  shrink_tree
  shrink_tests "$plant/shrink"
  expect "conformance-probes: $_name" "$_want" "$_text" env \
    CHAINGUARD_BASE_REVISION="$shrink_base" RATCHET_BASE_REQUIRED=1 "$@" \
    sh shrink/ci/conformance.sh
}
if ! command -v git >/dev/null 2>&1; then
  skip conformance-probes "git is not installed"
else
  probe "an owned zlib is named with its package" 0 \
    "PASS libz.so.1 is /usr/lib/libz.so.1, zlib 1.4 (headers 1.4), from zlib-1.4-r0"
  probe "the version probe passes" 0 "PASS headers 1.6.59, library 1.6.59"
  probe "a zlib no package owns fails" 1 \
    "FAIL libz.so.1 is /usr/lib/libz.so.1, zlib 1.4 (headers 1.4), which no installed package owns" \
    FAKE_ZLIB_OWNER=
  probe "no zlib to link fails" 1 "FAIL no zlib to link the tests against" \
    FAKE_CC_FAIL=zlib
  probe "no libz.so.1 at run time fails" 1 \
    "FAIL the loader finds no libz.so.1" FAKE_ZLIB_RC=127
  probe "a version probe that does not build fails" 1 \
    "FAIL could not build the header/library version probe" \
    FAKE_CC_FAIL=version
  probe "headers and library that differ fail" 1 "FAIL the headers in" \
    FAKE_LIBRARY_VERSION=9.9.9
  probe "a library the loader takes from another directory fails" 1 \
    "FAIL the programs load libpng16.so.16 from /usr/lib/libpng16.so.16, not from" \
    FAKE_LIBRARY_PATH=/usr/lib/libpng16.so.16
fi

# This script's own rules for its directory (its start, and fake): the
# script, started anew, with a tripwire cargo, rustc and apk behind that
# run's fakes and ahead of any other on PATH. A fake that a case does not
# get leaves the call to the tripwire, which writes it down and fails it.
#   - Six times under a relative TMPDIR, and every case passes. The first
#     run starts in a plain directory with a plain name for TMPDIR, which
#     needs no link and no colon. The next two start
#     in a directory reached through `alias`, a symbolic link to a directory
#     with a colon in its name: a $plant made from that directory's own
#     path could not be on PATH. Their TMPDIR is that plain name, then one
#     that begins with a hyphen and goes through a symbolic link and `..`,
#     so that a logical cd looks where mktemp did not make the directory.
#     The fourth and the fifth start in that directory by its own name,
#     colon and all. The fourth's TMPDIR leaves it by `..`: $PWD before it
#     has the colon, $dir has not. The fifth's leaves it by a link, and a
#     `..` that cd reads as mktemp did: only $real is without the colon,
#     and only where this run's own $real is. The sixth starts in a
#     directory with a percent sign in its name, which its TMPDIR leaves by
#     `..`.
#   - Four times where a case would not get the fakes, or might not, and
#     the run stops before its first case. In the directory with the
#     colon, by its own name, under that plain relative TMPDIR: every name
#     of $plant has the colon, PATH cannot carry it, and fake finds that
#     out. With `blind` first on PATH, which holds an sh that is the next
#     sh on PATH but for the PATH it reads, from which it drops the
#     directories of that run (blind_sh, ci/lib.sh): the shell the run is
#     started in finds the fakes, and the sh that would run the cases does
#     not, so fake has to ask sh. Under a TMPDIR with a percent sign in its
#     name. And with TMPDIR on a filesystem mounted noexec (noexec_dir,
#     ci/lib.sh), where no fake can run.
# The runs have ON_REQUEST_TEST_NESTED set, and start none themselves. A
# SKIP line stands for a run that has no directory to start in. Those are:
# the six that pass, where $dir has a colon or a percent sign, as the
# directory's own path may, since every path below $dir has it too; the
# two behind `alias` and the fifth, where the filesystem refuses the colon
# or the links, or does not follow the links; the fifth again, where $real
# has a colon or a percent sign; the runs in the directory with the colon,
# and those with the percent sign, where the filesystem refuses that
# character in a name; the last, where no filesystem mounted noexec is
# there to write to.
if [ -n "${ON_REQUEST_TEST_NESTED:-}" ]; then
  skip on-request-nested "this run was started by ci/on-request-test.sh, and starts no other"
else
  echo "=== ci/on-request-test.sh started anew: a relative TMPDIR, an sh that does not find the fakes, a percent sign, a filesystem mounted noexec ==="
  self=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
  mkdir -p "$plant/nested/bin" "$plant/nested/blind/bin" "$plant/nested/blind/tmp"
  for _tool in cargo rustc apk; do
    printf '#!/bin/sh\nprintf "%%s\\n" "%s $*" >>"$TRIPWIRE_CALLS"\nexit 1\n' "$_tool" >"$plant/nested/bin/$_tool"
    chmod +x "$plant/nested/bin/$_tool"
  done
  # The sh of the `blind` run: the next sh on PATH, started with a PATH
  # that has not the directories below $BLIND_BELOW, that run's TMPDIR.
  blind_sh "$plant/nested/blind/bin/sh"
  BLIND_BELOW=$plant/nested/blind/tmp
  export BLIND_BELOW
  # nested START TMPDIR [FIRST]: this script, started in START with TMPDIR,
  # and with the directory FIRST ahead of the tripwires on PATH; its status
  # in nested_rc, what it wrote in nested_out, and the tripwires' calls in
  # $plant/nested/calls.
  nested() {
    : >"$plant/nested/calls"
    nested_rc=0
    nested_out=$(cd "$1" && TMPDIR=$2 TRIPWIRE_CALLS=$plant/nested/calls ON_REQUEST_TEST_NESTED=1 \
      PATH="${3:+$3:}$plant/nested/bin:$PATH" sh "$self" 2>&1 </dev/null) || nested_rc=$?
  }
  # untripped NAME: no tripwire was called in the last nested run.
  untripped() {
    if [ ! -s "$plant/nested/calls" ]; then
      pass "$1: no call gets past the fakes"
    else
      fail "$1: calls that got past the fakes: got = $(paste -sd ';' - <"$plant/nested/calls"), want = none"
    fi
  }
  # passes NAME: the last nested run passed every case, and called no
  # tripwire.
  passes() {
    if [ "$nested_rc" -eq 0 ]; then
      pass "$1: the cases pass"
    else
      fail "$1: got = exit $nested_rc, want = exit 0"
      printf '%s\n' "$nested_out" | sed 's/^/  /'
    fi
    untripped "$1"
  }
  # stops NAME LINE: the last nested run stopped with the FAIL line that
  # begins with LINE, before its first case, and called no tripwire.
  stops() {
    _passes=$(printf '%s\n' "$nested_out" | grep -c '^PASS' || :)
    if [ "$nested_rc" -ne 0 ] && [ "$_passes" -eq 0 ] \
        && printf '%s\n' "$nested_out" | grep -q "^FAIL $2"; then
      pass "$1: the script stops before its first case"
    else
      fail "$1: got = exit $nested_rc and $_passes PASS lines; want = a non-zero exit, 'FAIL $2' and no PASS line"
      printf '%s\n' "$nested_out" | sed 's/^/  /'
    fi
    untripped "$1"
  }
  notfound='the fake cargo is not the cargo that sh finds on PATH '

  # The directories of the runs: `far`, where a TMPDIR that leaves its
  # directory leads, and the two that not every filesystem takes.
  mkdir -p "$plant/nested/far/dir/sub"
  if mkdir -p "$plant/nested/co:lon/start/rel"; then colon=yes; else colon=no; fi
  if mkdir -p "$plant/nested/per%cent/start"; then percent=yes; else percent=no; fi

  if case $dir in *[:%]*) false ;; esac; then
    mkdir -p "$plant/nested/plain/rel"
    nested "$dir/nested/plain" rel
    passes "relative TMPDIR (rel, in a plain directory)"
    if [ "$colon" = yes ]; then
      nested "$dir/nested/co:lon/start" ../../far
      passes "relative TMPDIR (../../far, out of a directory with a colon in its name)"
    fi
    if [ "$colon" = yes ] \
        && ln -s co:lon "$plant/nested/alias" \
        && ln -s ../../far/dir "$plant/nested/alias/start/-link" \
        && [ -d "$plant/nested/alias/start/rel" ] && [ -d "$plant/nested/alias/start/-link/sub" ]; then
      for _tmpdir in rel -link/..; do
        nested "$dir/nested/alias/start" "$_tmpdir"
        passes "relative TMPDIR ($_tmpdir, behind a link to a directory with a colon in its name)"
      done
      case $real in
        *[:%]*)
          skip on-request-own-path "the run whose TMPDIR leaves the directory with a colon in its name by a link was not made: the directory it would make has a colon or a percent sign in every name, as this one's own path has ($real)"
          ;;
        *)
          nested "$dir/nested/co:lon/start" -link/sub/..
          passes "relative TMPDIR (-link/sub/.., out of a directory with a colon in its name by a link)"
          ;;
      esac
    else
      skip on-request-links "the three runs that go through a symbolic link have no directory to start in: it takes a colon in a name and symbolic links that are followed ($dir)"
    fi
    if [ "$percent" = yes ]; then
      nested "$dir/nested/per%cent/start" ../../far
      passes "relative TMPDIR (../../far, out of a directory with a percent sign in its name)"
    fi
  else
    skip on-request-relative "the runs under a relative TMPDIR that pass have no directory to start in: only a path with a colon or a percent sign leads cd to this run's own ($dir)"
  fi

  if [ "$colon" = yes ]; then
    nested "$dir/nested/co:lon/start" rel
    # Where $dir has a percent sign, that run's $plant has it too, beside
    # the colon, and fake stops there before it asks sh.
    case $dir in
      *%*) stops "relative TMPDIR (rel, in a directory with a colon in its name)" "this test's directory has a percent sign in its path " ;;
      *) stops "relative TMPDIR (rel, in a directory with a colon in its name)" "$notfound" ;;
    esac
  else
    skip on-request-colon "the runs that start in a directory with a colon in its name have none to start in: this filesystem takes no colon in a name ($dir)"
  fi

  nested "$dir" "$BLIND_BELOW" "$plant/nested/blind/bin"
  stops "an sh that does not find the fakes on PATH" "$notfound"

  if [ "$percent" = yes ]; then
    nested "$dir" "$plant/nested/per%cent"
    stops "TMPDIR with a percent sign in its name" "this test's directory has a percent sign in its path "
  else
    skip on-request-percent "the runs with a percent sign in a directory's name have no such directory: this filesystem takes no percent sign in a name ($dir)"
  fi

  if noexec=$(noexec_dir); then
    nested "$dir" "$noexec"
    stops "TMPDIR on a filesystem mounted noexec" 'the fake cargo does not run from '
  else
    noexec=
    skip on-request-noexec "no filesystem mounted noexec here whose mount point the test can write to (/proc/mounts), so the run on one was not made"
  fi

  # This script under what a git hook's environment holds, in a scratch
  # caller's repository: a main checkout and a linked worktree of it, each
  # with a change staged on top of the one commit. Each run has to pass
  # its cases and leave that repository as it was. Its TMPDIR is absolute,
  # since the run starts in the caller's directory.
  if ! command -v git >/dev/null 2>&1; then
    skip on-request-hook "git is not installed, so the runs under a git hook's variables were not made"
  else
    echo "=== ci/on-request-test.sh started anew under a git hook's variables ==="
    caller=$plant/hooked/caller
    linked=$plant/hooked/caller-linked
    mkdir -p "$plant/hooked/tmp"
    sgit -c init.defaultBranch=main init -q "$caller"
    printf 'one\n' >"$caller/kept"
    sgit -C "$caller" add kept
    sgit -C "$caller" commit -qm kept
    sgit -C "$caller" worktree add -q -b linked "$linked"
    for _d in "$caller" "$linked"; do
      printf 'staged\n' >"$_d/staged"
      sgit -C "$_d" add staged
    done
    # caller_state: the caller's two indexes, its branches, its worktrees
    # with their HEADs, and its configuration.
    caller_state() {
      git -C "$caller" ls-files -s
      git -C "$linked" ls-files -s
      git -C "$caller" for-each-ref
      git -C "$caller" worktree list --porcelain
      cat "$caller/.git/config"
    }
    # hooked WHAT START VAR=VALUE...: this script, started in START (a
    # directory below $dir, as cd takes it) with the VARs in its
    # environment, the tripwires on PATH, and no LIB_REPO_ROOT of the
    # caller's, which a relative path would make name a place below
    # START. PASS when it exits 0, having passed a case, the caller's
    # repository is as it was, and no tripwire was called. A git that
    # fails in caller_state is part of the state compared, not the end of
    # this test.
    hooked() {
      _what=$1 _start=$2
      shift 2
      _before=$(caller_state 2>&1 || :)
      : >"$plant/nested/calls"
      nested_rc=0
      nested_out=$(cd "$_start" && env -u LIB_REPO_ROOT TMPDIR="$plant/hooked/tmp" TRIPWIRE_CALLS="$plant/nested/calls" \
        ON_REQUEST_TEST_NESTED=1 PATH="$plant/nested/bin:$PATH" "$@" sh "$self" 2>&1 </dev/null) || nested_rc=$?
      _after=$(caller_state 2>&1 || :)
      if [ "$nested_rc" -eq 0 ] && printf '%s\n' "$nested_out" | grep -q '^PASS ' && [ "$_after" = "$_before" ]; then
        pass "under $_what: the cases pass, the caller's repository as it was"
      else
        _changed=
        [ "$_after" = "$_before" ] || _changed=", the caller's repository changed"
        fail "under $_what: got = exit $nested_rc$_changed, want = exit 0 and the repository as it was"
        printf '%s\n' "$nested_out" | grep '^FAIL' | sed 's/^/  /' || :
        printf '%s\n' "$nested_out" | tail -n 8 | sed 's/^/  /'
      fi
      untripped "under $_what"
    }
    # What git gives a pre-commit hook: in a linked worktree, in a main
    # checkout under git commit -a (there the index's lock file), and in a
    # main checkout under git commit.
    gitdir=$(git -C "$linked" rev-parse --absolute-git-dir)
    hooked "a linked worktree's hook variables, GIT_DIR and GIT_INDEX_FILE" "$dir/hooked/caller-linked" \
      GIT_DIR="$gitdir" GIT_INDEX_FILE="$gitdir/index"
    hooked "an absolute GIT_INDEX_FILE, as under git commit -a" "$dir/hooked/caller" \
      GIT_INDEX_FILE="$caller/.git/index"
    hooked "GIT_INDEX_FILE=.git/index, as under git commit in a main checkout" "$dir/hooked/caller" \
      GIT_INDEX_FILE=.git/index
    # A template directory whose pre-commit hook fails: git init would copy
    # the hook into the planted repositories, where their commits run it.
    mkdir -p "$plant/hooked/template/hooks"
    printf '#!/bin/sh\necho "the pre-commit hook of GIT_TEMPLATE_DIR, failing as ci/on-request-test.sh asks" >&2\nexit 1\n' \
      >"$plant/hooked/template/hooks/pre-commit"
    chmod +x "$plant/hooked/template/hooks/pre-commit"
    hooked "a GIT_TEMPLATE_DIR whose pre-commit hook fails" "$dir/hooked/caller" \
      GIT_TEMPLATE_DIR="$plant/hooked/template"
    # The same hook by the user's git configuration (init.templateDir), and
    # by a caller's GIT_CONFIG_GLOBAL, which names that configuration. The
    # user's default ignore file ignores every file, which would leave the
    # planted repositories' git add -A nothing to add.
    mkdir -p "$plant/hooked/home/.config/git"
    printf '[init]\n\ttemplateDir = %s\n' "$plant/hooked/template" >"$plant/hooked/home/.gitconfig"
    printf '*\n' >"$plant/hooked/home/.config/git/ignore"
    hooked "a user's git configuration whose init.templateDir has a failing pre-commit hook, and an ignore file that ignores every file" \
      "$dir/hooked/caller" HOME="$plant/hooked/home" XDG_CONFIG_HOME="$plant/hooked/home/.config"
    hooked "a GIT_CONFIG_GLOBAL whose init.templateDir has a failing pre-commit hook" "$dir/hooked/caller" \
      GIT_CONFIG_GLOBAL="$plant/hooked/home/.gitconfig"
    # An env that fails, and a sed that fails on the list of GIT_ variables
    # (and runs the real sed otherwise): the script stops before its first
    # case, under the linked worktree's variables, and leaves the caller's
    # repository alone. The stand-ins come first on PATH as ../bad<tool>,
    # relative to the linked worktree where the run starts: PATH cannot
    # carry a colon, busybox sh and dash read an option after a percent
    # sign, and $plant's path may hold either.
    mkdir "$plant/hooked/badenv" "$plant/hooked/badsed"
    printf '#!/bin/sh\nexit 1\n' >"$plant/hooked/badenv/env"
    printf '#!/bin/sh\ncase "$*" in *GIT_*) exit 1 ;; esac\nexec "$REAL_SED" "$@"\n' >"$plant/hooked/badsed/sed"
    chmod +x "$plant/hooked/badenv/env" "$plant/hooked/badsed/sed"
    REAL_SED=$(command -v sed)
    export REAL_SED
    # A stand-in that cannot start (TMPDIR on a filesystem mounted noexec)
    # sends the PATH search on to the real tool, and the runs could check
    # nothing.
    if ! "$plant/hooked/badsed/sed" -n p </dev/null >/dev/null 2>&1; then
      skip on-request-stand-ins "the stand-ins under $plant cannot be started, so the runs under an env and a sed that fail were not made"
    else
      for _tool in env sed; do
        _before=$(caller_state 2>&1 || :)
        nested_rc=0
        nested_out=$(cd "$dir/hooked/caller-linked" && unset LIB_REPO_ROOT && GIT_DIR=$gitdir \
          GIT_INDEX_FILE=$gitdir/index TMPDIR=$plant/hooked/tmp ON_REQUEST_TEST_NESTED=1 \
          PATH=../bad$_tool:$PATH && export GIT_DIR GIT_INDEX_FILE TMPDIR ON_REQUEST_TEST_NESTED PATH \
          && sh "$self" 2>&1 </dev/null) || nested_rc=$?
        _after=$(caller_state 2>&1 || :)
        if [ "$nested_rc" -ne 0 ] && printf '%s\n' "$nested_out" | grep -q '^FAIL env and sed could not list the environment' \
            && ! printf '%s\n' "$nested_out" | grep -q '^PASS ' && [ "$_after" = "$_before" ]; then
          pass "under an $_tool that fails: the script stops before its first case, the caller's repository as it was"
        else
          fail "under an $_tool that fails: got = exit $nested_rc; want = a non-zero exit, its FAIL line, no PASS line and the caller's repository as it was"
          printf '%s\n' "$nested_out" | tail -n 8 | sed 's/^/  /'
        fi
      done
    fi
  fi
fi


finish
