#!/bin/sh
# ci/lib-test.sh: fixture tests for the paths ci/lib.sh takes with CDPATH in
# the caller's environment, for its only_in under a relative TMPDIR, and for
# its noexec_dir and blind_sh.
#
# With a CDPATH, cd looks a relative directory up under its entries before
# the working directory, and writes the directory it found to stdout. The
# Makefile and the checks start every script by a relative path
# (sh ci/graduation.sh), so the $(cd DIR && pwd) that takes REPO_ROOT, and
# any other of a script that sources ci/lib.sh, would hold that line and
# the one of pwd, or name a directory of another tree. ci/lib.sh unsets
# CDPATH before its first cd.
#
# This script plants a tree with a copy of the ci/lib.sh beside it (the
# one it sources itself, whatever LIB_REPO_ROOT its caller exports) and a
# probe in ci/ and one in scripts/. A probe sources the file and prints
# REPO_ROOT, what $(cd ci && pwd) gives after that, and the CDPATH a
# process it starts has. Each case starts a probe in the tree by the
# relative path the Makefile would give it, and wants the tree as
# REPO_ROOT, on one line, the tree's ci/, and no CDPATH:
#
#   - with no CDPATH;
#   - with CDPATH=. and with CDPATH naming the tree: cd finds the probe's
#     directory through an entry and writes it;
#   - with a CDPATH whose first entry is a decoy that holds a ci/ and a
#     scripts/ of its own: cd would go there;
#   - with CDPATH=. and LIB_REPO_ROOT naming another directory: REPO_ROOT
#     is that directory, and the cd after the file is read still gives
#     one line.
#
# only_in, through with_list, gives awk and rm the path of a file that
# mktemp makes, which is relative under a relative TMPDIR. Under
# TMPDIR=a=b and TMPDIR=-x, from the directory that holds them, it must
# print the lines A has and B lacks, write nothing on stderr and leave
# nothing in TMPDIR (a SKIP line where the filesystem takes no such name);
# and so under a relative TMPDIR so long that the path of mktemp's file is
# 4095 bytes, the most Linux takes, where nothing may be added to it (a SKIP
# line where mktemp makes no such file). With a stand-in mktemp that gives a
# list whose path begins with a dash, with_list must say so and remove the
# file where the list cannot be written (status 1) and where awk cannot
# read it (status 2; a SKIP line where a write-only file can be read).
#
# noexec_dir makes a directory on a filesystem mounted noexec, for the
# tests of what a script does with the programs it writes there. The
# cases give it lists of mounts of their own, as /proc/mounts writes them:
#
#   - a list with no such filesystem, and one that calls noexec a
#     directory in which a script runs: status 1, nothing printed, nothing
#     left behind;
#   - with the host's own list, where it finds a filesystem (a SKIP line
#     where it finds none): a script in the directory it prints has its x
#     bits and does not run. And lists that name a directory there: one
#     with a space, a backslash and a newline in its name, written with
#     their octal codes as /proc/mounts writes a mount point, a digit after
#     the first two and the newline at the end, gives a directory in that
#     one (a SKIP line where the filesystem takes no such name); a
#     filesystem of a type that is not on the function's list, and one
#     there whose line does not say noexec, give status 1. And, with a
#     stand-in id, lists that name directories there by a path relative to
#     that one, so that no directory above it is read: for root, one with
#     the sticky bit that every user may write in and look up, and one
#     below it, give a directory in that one, and one that neither it nor
#     a directory above it in the path as written lets every user write in
#     gives status 1, with nothing made, as does one with the sticky bit
#     that every user may write in but not look up, and the first where id
#     fails or prints a number and fails, and a link, as root's mount
#     point, below a sticky directory that every user may write in on
#     another filesystem (a SKIP line where there is none); for another
#     user, that first one gives a directory in it, and a TERM from a
#     stand-in for chmod while it probes gives status 143, and an INT from
#     one for mktemp once it has made the directory status 130, with
#     nothing left there (a SKIP line where this test runs with INT
#     ignored). And for root, a list of the system's mount points that
#     names the one below the sticky directory: status 1, and the same for
#     one there whose name ends in a newline (a SKIP line where the
#     filesystem takes no such name); and one with the sticky bit below a
#     directory that other users cannot look up: status 1. The probe's
#     case above runs as another user, for whom id stands in too.
#
# This script, started with TEST_TRAP_SIGNAL, makes its directory with
# noexec_dir and sends itself HUP, INT or TERM: it must exit 129, 130 or 143
# and leave nothing of it. A SKIP line stands for INT where this test runs
# with INT ignored, for all of them in a run that this test started, and for
# a run that made no directory (no filesystem mounted noexec to write to).
#
# blind_sh writes an sh for a test to put first on PATH, which does not
# find what lies below $BLIND_BELOW. The cases start it by the name sh,
# with directories of this test's scratch directory on PATH, under a name
# of that directory that PATH can carry: its own path, the caller's, or
# what cd makes of the caller's. A SKIP line stands for them where no
# script runs in that directory, and where this shell, asked for sh, finds
# another one under each of the names: a colon ends an entry of PATH, and
# busybox sh and dash read an option after a percent sign in one.
#
#   - with a directory below $BLIND_BELOW, one whose sh cannot be started
#     (it has no x bits, or is a directory where the filesystem shows every
#     file with them) and one whose sh runs after it on PATH: the last sh
#     is started, with the arguments as they were given and a PATH without
#     the first directory;
#   - with no sh after it but the one below $BLIND_BELOW: status 127, and
#     that sh is not started;
#   - found through an empty entry and through `.`, first on PATH, with
#     this shell in `bin`: the sh after it is started, as above;
#   - with a directory on the filesystem mounted noexec after it, whose sh
#     has its x bits, and then the one whose sh runs: that last one is
#     started (a SKIP line where noexec_dir found no filesystem, and where
#     the directory it made has a colon in its path).
#
# Those names, and that colon, hold by this script started anew, which starts
# none itself (LIB_TEST_NESTED), where the cases above ran. It writes down in
# LIB_TEST_NOTES which way the blind_sh cases went, with their SKIP lines, and
# its verdicts are read from there, not from its output, where a line break in
# a path would start a line. `co:lon`, in the scratch directory under the
# first of its names by which the sh on PATH, which starts the runs, finds the
# sh that blind_sh wrote, has a colon in its name, and `alias` is a link to
# it. The blind_sh cases run under TMPDIR=alias, by the caller's name, and
# started in `co:lon` with TMPDIR=../alias, by what cd makes of it, with the
# noexec case as it went here; under TMPDIR=co:lon they print SKIP. And given
# in LIB_TEST_MOUNTS, for noexec_dir, a list whose only filesystem mounted
# noexec is a directory `co:lon` on the one noexec_dir found, the noexec case
# prints its SKIP line and is not run. Started in `sub` with TMPDIR=lnk/..,
# where `lnk` is a link to `../far/deep`, a run makes its scratch directory in
# `far`, which cd, reading `lnk/..` by its text, would not find, and the
# blind_sh cases run with the noexec case as it went here, with nothing on
# stderr; so with TMPDIR=-lnk/.., a name that starts with a dash, and with
# TMPDIR=cln/.., where `cln` is a link to `../far:dir/deep`, whose path has a
# colon and the caller's name none, again with nothing on stderr; that run
# also notes that a run started anew from it would find no name of its scratch
# directory to start in, once cd has landed on it. Started where a relative
# entry first on PATH, `tools`, finds an sh that fails, and none in its
# scratch directory, a run notes that it would find one, quietly. A SKIP line
# stands for the runs where no script runs in the scratch directory, where the
# sh on PATH, which starts them, finds another sh under each name of the
# scratch directory, for the first two and the runs in `sub` where the
# filesystem takes no link, for the first three and the run with `cln` where
# it takes no colon in a name, and for the last where noexec_dir found no
# filesystem or that one takes no colon.
#
# The lint check lib-tests and `make lint` run it.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

# The list of mounts for noexec_dir, the file of notes and the ask to note
# $base (below), which this script gives a run of its own, and only that
# run.
[ -n "${LIB_TEST_NESTED:-}" ] || unset LIB_TEST_MOUNTS LIB_TEST_NOTES LIB_TEST_NOTE_BASE
# note WORD: write WORD down for the run that started this one.
note() { [ -z "${LIB_TEST_NOTES:-}" ] || printf '%s\n' "$1" >>"$LIB_TEST_NOTES"; }
# skipped WORD NAME REASON: skip NAME for REASON, and write WORD down.
skipped() { note "$1" && skip "$2" "$3"; }

tmp=$(mktemp -d)
# A relative path that starts with a dash would be read as options by cd
# and rm (TMPDIR=-lnk/..).
case $tmp in /*) ;; *) tmp=./$tmp ;; esac
# $nx is the directory noexec_dir makes, at the end: it is outside $tmp.
nx=
trap 'rm -rf "$tmp"; [ -z "$nx" ] || rm -rf "$nx"' EXIT
# dash and busybox sh do not run that trap where a signal ends the script,
# and $nx is on a filesystem kept in memory, such as /dev/shm, where what
# is left stays until a reboot: an interruption exits through it.
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
# The test of these traps (ci/lib-test.sh): with TEST_TRAP_SIGNAL set, this
# script makes its directory on a filesystem mounted noexec, writes its path
# to the file TEST_TRAP_HELD, and sends itself that signal, which must end
# it through the traps above, with the directory removed. Status 3: no
# filesystem mounted noexec to make one on.
if [ -n "${TEST_TRAP_SIGNAL:-}" ]; then
  nx=$(noexec_dir) || { nx=; exit 3; }
  printf '%s\n' "$nx" >"$TEST_TRAP_HELD"
  kill -s "$TEST_TRAP_SIGNAL" $$
  exit 4
fi
# The paths the cases compare with: absolute, and with no symbolic link.
# cd -P: a plain cd reads the path by its text first, and drops a link
# before a `..` that the system follows (TMPDIR=lnk/..).
top=$(cd -P "$tmp" && pwd -P)
tree=$top/tree
mkdir -p "$tree/ci" "$tree/scripts" "$top/decoy/ci" "$top/decoy/scripts" "$top/named"
cp "$(dirname "$0")/lib.sh" "$tree/ci/"
# probe LIB: a probe that sources ci/lib.sh by the path LIB, relative to
# its own directory, as the scripts of ci/ and scripts/ do.
probe() {
  cat << EOF
#!/bin/sh
. "\$(dirname "\$0")/$1"
printf 'REPO_ROOT=%s\n' "\$REPO_ROOT"
printf 'cd ci=%s\n' "\$(cd ci && pwd)"
printf 'CDPATH=%s\n' "\$(sh -c 'echo "\${CDPATH-unset}"')"
EOF
}
probe lib.sh > "$tree/ci/probe.sh"
probe ../ci/lib.sh > "$tree/scripts/probe.sh"

echo "=== ci/lib.sh with CDPATH in the caller's environment ==="

# expect LABEL ROOT CDPATH SCRIPT [NAME=VALUE]: start SCRIPT in the tree
# with CDPATH exported as given (-: no CDPATH), without a LIB_REPO_ROOT
# of this script's caller, and with NAME=VALUE in its environment; it
# must print ROOT as REPO_ROOT, the tree's ci/ and no CDPATH, each on one
# line, and nothing else.
expect() {
  _label=$1 _root=$2 _cdpath=$3 _script=$4
  _want="REPO_ROOT=$_root
cd ci=$tree/ci
CDPATH=unset"
  _rc=0
  _got=$(
    cd "$tree"
    if [ "$_cdpath" = - ]; then unset CDPATH; else CDPATH=$_cdpath && export CDPATH; fi
    unset LIB_REPO_ROOT
    env ${5:+"$5"} sh "$_script" 2>&1
  ) || _rc=$?
  if [ "$_rc" -eq 0 ] && [ "$_got" = "$_want" ]; then
    pass "$_label"
  else
    fail "$_label (status $_rc)"
    printf '%s\n' "$_got" | sed 's/^/  | /'
  fi
}

for s in ci/probe.sh scripts/probe.sh; do
  expect "sh $s, no CDPATH: REPO_ROOT is the tree" "$tree" - "$s"
  expect "sh $s, CDPATH=.: REPO_ROOT is the tree, on one line" "$tree" . "$s"
  expect "sh $s, CDPATH names the tree: REPO_ROOT is the tree, on one line" "$tree" "$tree" "$s"
  expect "sh $s, CDPATH names a decoy with its own ci/ and scripts/ first: REPO_ROOT is the tree" \
    "$tree" "$top/decoy:." "$s"
  expect "sh $s, CDPATH=. and LIB_REPO_ROOT: REPO_ROOT is what it names, and a later cd gives one line" \
    "$top/named" . "$s" "LIB_REPO_ROOT=$top/named"
done

echo "=== only_in under a relative TMPDIR ==="

# with_list gives awk and rm the path of its list's file, which mktemp makes
# relative under a relative TMPDIR, beginning with TMPDIR's text. awk would
# read a=b/tmp.XXXXXX as an assignment and take A as B, so that only_in
# reports no difference; rm would read -x/tmp.XXXXXX as options, say so on
# stderr and leave the file. Each case starts in $top/rel with TMPDIR naming
# a directory there by a relative name: only_in must print the lines of A
# that B lacks, write nothing on stderr, and leave nothing in TMPDIR.
mkdir "$top/rel"
for name in a=b -x; do
  label="only_in under TMPDIR=$name, a relative name"
  if ! mkdir "$top/rel/$name" 2>/dev/null; then
    skip "lib-only-in-tmpdir-$name" "the filesystem of $top takes no directory named $name"
    continue
  fi
  rc=0
  got=$(
    cd "$top/rel"
    TMPDIR=$name && export TMPDIR
    only_in "$(printf 'a\nb\nc\n')" "$(printf 'a\n')" 2>"$top/rel.err"
  ) || rc=$?
  left=$(ls -A "$top/rel/$name")
  if [ "$rc" -eq 0 ] && [ "$got" = "$(printf 'b\nc')" ] && [ ! -s "$top/rel.err" ] && [ -z "$left" ]; then
    pass "$label: the lines B lacks, nothing on stderr, nothing left"
  else
    fail "$label: got = status $rc, [$(printf '%s' "$got" | tr '\n' ' ')], left [$left]; want = status 0, [b c], nothing on stderr, nothing left"
    sed 's/^/  | /' "$top/rel.err"
  fi
done

# A relative TMPDIR so long that the path of mktemp's file is 4095 bytes,
# the most Linux takes: with_list must use that path as it is, and add
# nothing to it. The length of mktemp's file name is taken from a file it
# makes under TMPDIR=., and the directories are made and removed from
# $top/rel, by the relative name: its absolute path is too long for the
# system. A SKIP line stands where mktemp makes no file there.
label="only_in under a relative TMPDIR whose file's path is 4095 bytes"
probe=$(cd "$top/rel" && TMPDIR=. && export TMPDIR && mktemp) && rm -f -- "$top/rel/$probe"
long='' left=$((4095 - 1 - (${#probe} - 2)))
while [ "$left" -gt 0 ]; do
  if [ -n "$long" ]; then long=$long/ left=$((left - 1)); fi
  k=$left
  [ "$k" -le 200 ] || k=200
  # Leave no single byte for the next round: it would be a slash alone.
  [ $((left - k)) -ne 1 ] || k=$((k - 1))
  long=$long$(printf "%${k}s" '' | tr ' ' x) left=$((left - k))
done
if made=$(cd "$top/rel" && mkdir -p "$long" && TMPDIR=$long && export TMPDIR && mktemp 2>/dev/null) \
  && [ "${#made}" -eq 4095 ] && (cd "$top/rel" && rm -f -- "$made"); then
  rc=0
  got=$(
    cd "$top/rel"
    TMPDIR=$long && export TMPDIR
    only_in "$(printf 'a\nb\nc\n')" "$(printf 'a\n')" 2>"$top/rel.err"
  ) || rc=$?
  left=$(cd "$top/rel" && ls -A "$long")
  if [ "$rc" -eq 0 ] && [ "$got" = "$(printf 'b\nc')" ] && [ ! -s "$top/rel.err" ] && [ -z "$left" ]; then
    pass "$label: the lines B lacks, nothing on stderr, nothing left"
  else
    fail "$label: got = status $rc, [$(printf '%s' "$got" | tr '\n' ' ')], left [$left]; want = status 0, [b c], nothing on stderr, nothing left"
    sed 's/^/  | /' "$top/rel.err"
  fi
else
  skip lib-only-in-tmpdir-long "mktemp made no file whose path is 4095 bytes under a relative TMPDIR in $top/rel"
fi
# rm -rf "$tmp", at the exit, would name the deepest of them by a path too
# long for the system.
(cd "$top/rel" && rm -rf -- "${long%%/*}")

# The two ends of with_list that the cases above do not reach, with a list
# whose relative path begins with a dash, -w/...: a stand-in mktemp, first
# on PATH by the relative name `standin`, makes the file in $top/rel/-w and
# prints its path as a relative TMPDIR would give it.
#   - The list cannot be written (the stand-in makes a link into a
#     directory that does not exist): with_list must say so, return 1,
#     print nothing, and remove the link, which rm would not do were it to
#     read the path as options.
#   - The list is written and awk cannot read it (the stand-in makes it
#     write-only): with_list must say so, return 2 and print nothing, and
#     the file is removed. A SKIP line stands where a write-only file can
#     still be read (root).
# Where the stand-in does not run in $top (a TMPDIR mounted noexec), both
# are a SKIP.
mkdir "$top/rel/standin" "$top/rel/-w"
# standin KIND: the stand-in mktemp, for a list that cannot be written
# (link) or one that cannot be read (writeonly).
standin() {
  {
    echo '#!/bin/sh'
    case $1 in
      link) echo 'ln -s nowhere/list ./-w/listlink || exit 1' && echo "printf '%s\\n' -w/listlink" ;;
      writeonly) echo ': >./-w/list && chmod 200 ./-w/list || exit 1' && echo "printf '%s\\n' -w/list" ;;
    esac
  } >"$top/rel/standin/mktemp"
  chmod +x "$top/rel/standin/mktemp"
}
# with_list_standin: with_list, in $top/rel with the stand-in first on PATH,
# with a list of one line and A of another; its status in rc, its output
# in got, and its stderr in $top/rel.err.
with_list_standin() {
  rc=0
  got=$(cd "$top/rel" && PATH=standin:$PATH \
    && with_list x 'NF && ($0 in s)' x 2>"$top/rel.err") || rc=$?
}
standin link
probe=$(cd "$top/rel" && ./standin/mktemp 2>/dev/null) || probe=
rm -f -- "$top/rel/-w/listlink"
if [ "$probe" != -w/listlink ]; then
  skip lib-with-list-standin "the stand-in mktemp in $top/rel/standin does not run there: the failed write and the failed read were not put to the test"
else
  label="with_list where its list, -w/listlink, cannot be written"
  with_list_standin
  if [ "$rc" -eq 1 ] && [ -z "$got" ] && grep -qxF "with_list: cannot write the list to -w/listlink" "$top/rel.err" \
    && ! [ -e "$top/rel/-w/listlink" ] && ! [ -L "$top/rel/-w/listlink" ]; then
    pass "$label: status 1, with_list's line, nothing printed, the link removed"
  else
    fail "$label: got = status $rc, [$got]; want = status 1, \"with_list: cannot write the list to -w/listlink\", nothing printed, no $top/rel/-w/listlink"
    sed 's/^/  | /' "$top/rel.err"
  fi
  rm -f -- "$top/rel/-w/listlink"
  label="with_list where awk cannot read its list, -w/list"
  : >"$top/rel/-w/probe" && chmod 200 "$top/rel/-w/probe"
  if [ -r "$top/rel/-w/probe" ]; then
    skip lib-with-list-unreadable "a write-only file can be read here (root), so no list awk cannot read was made"
  else
    standin writeonly
    with_list_standin
    if [ "$rc" -eq 2 ] && [ -z "$got" ] && grep -qxF "with_list: awk cannot read the list in -w/list" "$top/rel.err" \
      && ! [ -e "$top/rel/-w/list" ]; then
      pass "$label: status 2, with_list's line, nothing printed, the file removed"
    else
      fail "$label: got = status $rc, [$got]; want = status 2, \"with_list: awk cannot read the list in -w/list\", nothing printed, no $top/rel/-w/list"
      sed 's/^/  | /' "$top/rel.err"
    fi
  fi
  rm -f -- "$top/rel/-w/probe" "$top/rel/-w/list"
fi

echo "=== noexec_dir ==="

# as_mounts PATH: PATH as /proc/mounts writes a mount point, with the octal
# code of a backslash, a space, a tab and a newline.
tab=$(printf '\t')
as_mounts() {
  printf '%s\n' "$1" | sed -e ':a' -e '$!N' -e '$!ba' \
    -e 's/\\/\\134/g' -e 's/ /\\040/g' -e "s/$tab/\\\\011/g" -e 's/\n/\\012/g'
}
# refuses LABEL DIR [IN]: noexec_dir, given $top/mounts and started in the
# directory IN (this one where none is given), exits 1, prints nothing and
# leaves nothing in DIR, which is read from IN too. Only a subshell goes to
# IN: this shell's own directory stays, which a relative $tmp is read from.
refuses() {
  _rc=0
  _got=$(cd "${3:-.}" && noexec_dir "$top/mounts" "$top/mountinfo" 2>&1) || _rc=$?
  _left=$(cd "${3:-.}" && ls -A "$2" 2>&1) || _left="(not listed: $_left)"
  if [ "$_rc" -eq 1 ] && [ -z "$_got" ] && [ -z "$_left" ]; then
    pass "$1"
  else
    fail "$1: got = status $_rc, '$_got' and in the directory '$(printf '%s' "$_left" | tr '\n' ' ')'; want = status 1 and nothing"
  fi
}
# ended LABEL DIR IN STATUS: noexec_dir, given $top/mounts and started in
# IN, where a stand-in sends it a signal while it holds a directory in DIR,
# exits STATUS, prints nothing and leaves nothing in DIR.
ended() {
  _rc=0
  _got=$(cd "$3" && noexec_dir "$top/mounts" "$top/mountinfo" 2>&1) || _rc=$?
  _left=$(cd "$3" && ls -A "$2" 2>&1) || _left="(not listed: $_left)"
  if [ "$_rc" -eq "$4" ] && [ -z "$_got" ] && [ -z "$_left" ]; then
    pass "$1"
  else
    fail "$1: got = status $_rc, '$_got' and in the directory '$(printf '%s' "$_left" | tr '\n' ' ')'; want = status $4 and nothing"
  fi
}
# sh $top/kill-up SIGNAL N sends SIGNAL to the process that started it and
# to the N-1 above that one, the nearest first, each found before the one
# below it is signalled. It is run by sh, as $top may be mounted noexec.
cat >"$top/kill-up" <<'EOF'
_p=$PPID _n=$2
while [ "$_n" -gt 0 ]; do
  _next=$(sed 's/.*) [A-Za-z] \([0-9]*\).*/\1/' "/proc/$_p/stat")
  kill -"$1" "$_p"
  _p=$_next _n=$((_n - 1))
done
EOF
# The list of mounts that noexec_dir reads for its mount points' own
# paths: none, unless a case names one.
: >"$top/mountinfo"
# gives LABEL DIR [IN]: noexec_dir, given $top/mounts and started in IN,
# exits 0 and prints a directory in DIR, as refuses reads them.
gives() {
  _rc=0
  _got=$(cd "${3:-.}" && noexec_dir "$top/mounts" "$top/mountinfo" 2>&1) || _rc=$?
  if [ "$_rc" -eq 0 ] && (cd "${3:-.}" && [ -d "$_got" ]) && [ "${_got%/*}" = "$2" ]; then
    pass "$1"
  else
    fail "$1: got = status $_rc and '$_got', want = a directory in '$2' (the list: $(cat "$top/mounts"))"
  fi
}
mkdir "$top/exec"
printf 'tmpfs %s tmpfs rw,nosuid,nodev 0 0\n' "$(as_mounts "$top/exec")" >"$top/mounts"
refuses "noexec_dir, a list with no filesystem mounted noexec: status 1 and nothing made" "$top/exec"
# The probe: what the list calls noexec is a directory in which a script
# runs, as this script's own scratch directory is unless TMPDIR names a
# filesystem mounted noexec. id stands in for a user who is not root, so
# that the probe, and not the check of root's mount points, refuses it.
printf '#!/bin/sh\n' >"$top/exec/script"
chmod u+x "$top/exec/script"
if "$top/exec/script" >/dev/null 2>&1; then
  rm -f "$top/exec/script"
  printf 'tmpfs %s tmpfs rw,nosuid,nodev,noexec 0 0\n' "$(as_mounts "$top/exec")" >"$top/mounts"
  id() { echo 1000; }
  refuses "noexec_dir, a list that calls noexec a directory in which a script runs: status 1 and nothing left there" "$top/exec"
  unset -f id
else
  rm -f "$top/exec/script"
  skip lib-noexec-dir-probe "no script runs in this test's own scratch directory ($top), so a list that calls it noexec is right"
fi

if nx=$(noexec_dir ${LIB_TEST_MOUNTS:+"$LIB_TEST_MOUNTS"}); then
  # Every user may look up $nx, which mktemp made for its owner alone: for
  # root, noexec_dir wants that of every directory on the path to a mount
  # point, and the cases below plant their mount points in $nx.
  chmod 755 "$nx"
  printf '#!/bin/sh\n' >"$nx/script"
  chmod u+x "$nx/script"
  # The x bits as ls prints them: on such a filesystem bash's [ -x ] is
  # false for a file that has them.
  if case $(ls -l "$nx/script") in ???x*) ! "$nx/script" >/dev/null 2>&1 ;; *) false ;; esac; then
    pass "noexec_dir, the host's mounts: a script in the directory it prints has its x bits and does not run"
  else
    fail "noexec_dir, the host's mounts: a script in $nx runs, or has no x bits ($(ls -l "$nx/script"))"
  fi
  # A mount point as /proc/mounts writes one whose name has a space and a
  # backslash, each before a digit, and a newline at its end. bash's printf
  # takes the digit after the space for part of the code, and a command
  # substitution drops the newline.
  odd="$nx/a 1b\\2c
"
  if mkdir "$odd"; then
    chmod 755 "$odd"
    printf 'tmpfs %s tmpfs rw,nosuid,nodev,noexec 0 0\n' "$(as_mounts "$odd")" >"$top/mounts"
    gives "noexec_dir, a mount point with a space, a backslash and a newline in its name: a directory in it" "$odd"
  else
    skip lib-noexec-dir-name "the filesystem of $nx takes no directory with a space, a backslash and a newline in its name, so no such mount point was read"
  fi
  # The type: only those on the function's list.
  mkdir "$nx/typed"
  printf '/dev/disk %s vfat rw,nosuid,nodev,noexec 0 0\n' "$(as_mounts "$nx/typed")" >"$top/mounts"
  refuses "noexec_dir, a filesystem of a type that is not on its list: status 1 and nothing made" "$nx/typed"
  # The option: a filesystem whose line does not say noexec is passed
  # over, though a script in that directory does not run.
  mkdir "$nx/unflagged"
  printf 'tmpfs %s tmpfs rw,nosuid,nodev 0 0\n' "$(as_mounts "$nx/unflagged")" >"$top/mounts"
  refuses "noexec_dir, a list that does not call noexec a filesystem mounted noexec: status 1 and nothing made" "$nx/unflagged"
  # Root, for whom id stands in: a mount point counts only where it, or a
  # directory above it in its path as the list writes it, lets every user
  # write in it and look it up and has the sticky bit. The list names
  # directories in $nx by a path relative to it, and noexec_dir starts
  # there, so that a directory above $nx, such as a sticky /dev/shm, is
  # not read. Every directory on the path to a mount point must let every
  # user look it up, as $nx does. An id that fails or gives no number is
  # root's. Another user's mount point counts without either.
  mkdir "$nx/plain" "$nx/shared" "$nx/shared/inner" "$nx/closed"
  chmod 755 "$nx/plain" "$nx/shared/inner"
  chmod 1777 "$nx/shared"
  chmod 1702 "$nx/closed"
  id() { echo 0; }
  printf 'tmpfs plain tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  refuses "noexec_dir, root, a mount point that neither it nor a directory above it lets every user write in: status 1 and nothing made" plain "$nx"
  printf 'tmpfs closed tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  refuses "noexec_dir, root, a mount point with the sticky bit that every user may write in but not look up: status 1 and nothing made" closed "$nx"
  printf 'tmpfs shared tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  gives "noexec_dir, root, a mount point with the sticky bit that every user may write in: a directory in it" shared "$nx"
  printf 'tmpfs shared/inner tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  gives "noexec_dir, root, a mount point below a directory with the sticky bit that every user may write in: a directory in it" shared/inner "$nx"
  # The same one, emptied of what gives made there, where the list of the
  # system's mount points names it, as a bind mount from the filesystem of
  # $nx would be: read alone.
  rm -rf "$nx/shared/inner"
  mkdir "$nx/shared/inner"
  chmod 755 "$nx/shared/inner"
  printf '36 25 0:32 / %s rw,nosuid,nodev,noexec shared:1 - tmpfs tmpfs rw\n' \
    "$(as_mounts "$(cd -P "$nx/shared/inner" && pwd -P)")" >"$top/mountinfo"
  refuses "noexec_dir, root, a mount point below a directory with the sticky bit that the system names as a mount point: status 1 and nothing made" shared/inner "$nx"
  # The same, where the name of the mount point ends in a newline, which
  # MOUNTINFO writes as a code.
  ends="$nx/shared/ends
"
  if mkdir "$ends" 2>/dev/null; then
    chmod 755 "$ends"
    printf 'tmpfs %s tmpfs rw,nosuid,nodev,noexec 0 0\n' "$(as_mounts "shared/ends
")" >"$top/mounts"
    _phys=$(cd -P "$ends" && pwd -P && echo .)
    _phys=${_phys%.}
    printf '36 25 0:32 / %s rw,nosuid,nodev,noexec shared:1 - tmpfs tmpfs rw\n' \
      "$(as_mounts "${_phys%?}")" >"$top/mountinfo"
    refuses "noexec_dir, root, a mount point whose name ends in a newline, below a directory with the sticky bit, that the system names as a mount point: status 1 and nothing made" "shared/ends
" "$nx"
    rm -rf "$ends"
  else
    skip lib-noexec-dir-ends "the filesystem of $nx takes no directory whose name ends in a newline, so no such mount point was read"
  fi
  : >"$top/mountinfo"
  # A mount point with the sticky bit that every user may write in, below
  # a directory that only its owner may look up: others cannot reach it.
  mkdir "$nx/private" "$nx/private/cache"
  chmod 1777 "$nx/private/cache"
  chmod 700 "$nx/private"
  printf 'tmpfs private/cache tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  refuses "noexec_dir, root, a mount point with the sticky bit below a directory that other users cannot look up: status 1 and nothing made" private/cache "$nx"
  id() { return 1; }
  printf 'tmpfs plain tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  refuses "noexec_dir, an id that fails and prints nothing, taken for root's: status 1 and nothing made" plain "$nx"
  id() { echo 1000; return 1; }
  refuses "noexec_dir, an id that prints a number and fails, taken for root's: status 1 and nothing made" plain "$nx"
  # A sticky directory above the mount point counts only on the same
  # filesystem: wide, in $top, is sticky and every user's, and wide/far a
  # link to far, a directory of its own on the filesystem of $nx.
  mkdir "$nx/far"
  chmod 755 "$nx/far"
  if [ "$(stat -L -c %d "$top")" = "$(stat -L -c %d "$nx")" ]; then
    skip lib-noexec-dir-fs "this test's scratch directory ($top) and $nx are on one filesystem, so no directory above a mount point is on another"
  elif mkdir "$top/wide" && chmod 1777 "$top/wide" && ln -s "$nx/far" "$top/wide/far" 2>/dev/null; then
    id() { echo 0; }
    printf 'tmpfs wide/far tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
    refuses "noexec_dir, root, a mount point below a sticky directory that every user may write in on another filesystem: status 1 and nothing made" wide/far "$top"
    rm -rf "$top/wide"
  else
    rm -rf "$top/wide"
    skip lib-noexec-dir-fs "the filesystem of this test's scratch directory ($top) takes no sticky directory with a link in it"
  fi
  id() { echo 1000; }
  printf 'tmpfs plain tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  gives "noexec_dir, another user, a mount point that only its owner may write in: a directory in it" plain "$nx"
  # A signal while noexec_dir holds a directory whose path it has not
  # printed: TERM from a stand-in for chmod, which it runs on its probe,
  # and INT, as ^C sends it to them all, from one for mktemp, after the
  # directory is made, to the substitution that runs it and to
  # noexec_dir. held is a mount point of its own, empty, as the directory
  # gives made is left in plain. Where this test was started with INT
  # ignored, as a command started in the background is, no trap takes it.
  mkdir "$nx/held"
  printf 'tmpfs held tmpfs rw,nosuid,nodev,noexec 0 0\n' >"$top/mounts"
  chmod() { command chmod "$@" && sh "$top/kill-up" TERM 1; }
  ended "noexec_dir, TERM while it probes its directory: status 143 and nothing left" held "$nx" 143
  unset -f chmod
  if sh -c 'kill -INT $$; exit 0' 2>/dev/null; then
    skip lib-noexec-dir-int "this test was started with INT ignored, so no trap of noexec_dir takes it"
  else
    mktemp() { _mk=$(command mktemp "$@") && sh "$top/kill-up" INT 2 && printf '%s\n' "$_mk"; }
    ended "noexec_dir, INT to mktemp's command substitution and to it once the directory is made: status 130 and nothing left" held "$nx" 130
    unset -f mktemp
  fi
  unset -f id
else
  nx=
  skip lib-noexec-dir "no filesystem mounted noexec here whose mount point the test can write to (/proc/mounts), so noexec_dir made no directory to look at"
fi

echo "=== a signal to the scripts that hold a noexec directory ==="

# This script makes a directory with noexec_dir and leaves its removal to its
# EXIT trap, which dash and busybox sh do not run where a signal ends the
# script: its HUP, INT and TERM traps exit through it. It is started here
# with TEST_TRAP_SIGNAL, with which it makes that directory, writes its path
# down and sends itself the signal: it must exit 128 and the signal's number
# and leave nothing of the directory.
if [ -n "${LIB_TEST_NESTED:-}" ]; then
  skip lib-traps "this is a nested run, and the run that started it sends the signals"
else
  mkdir "$top/trap"
  _here=$(cd "$(dirname "$0")" && pwd)
  _int=yes
  sh -c 'kill -INT $$; exit 0' 2>/dev/null || _int=
  _s=lib-test
  for _sig in HUP:129 INT:130 TERM:143; do
    _name=${_sig%:*} _want=${_sig#*:}
    if [ "$_name" = INT ] && [ -n "$_int" ]; then
      skip "lib-traps-$_s-INT" "this test was started with INT ignored, so no trap takes it"
      continue
    fi
    : >"$top/trap/held"
    _rc=0
    TEST_TRAP_SIGNAL=$_name TEST_TRAP_HELD=$top/trap/held \
      sh "$_here/$_s.sh" >"$top/trap/out" 2>&1 </dev/null || _rc=$?
    _n=$(cat "$top/trap/held")
    if [ -z "$_n" ]; then
      skip "lib-traps-$_s-$_name" "ci/$_s.sh made no directory on a filesystem mounted noexec (status $_rc): $(head -n 1 "$top/trap/out")"
    elif [ "$_rc" -eq "$_want" ] && [ ! -e "$_n" ]; then
      pass "ci/$_s.sh, $_name while it holds its noexec directory: status $_want and the directory gone"
    else
      _left=nothing
      [ ! -e "$_n" ] || _left=$_n
      fail "ci/$_s.sh, $_name while it holds its noexec directory: got = status $_rc and $_left left, want = status $_want and nothing left"
      rm -rf "$_n"
    fi
  done
fi

echo "=== blind_sh ==="

# The sh that blind_sh writes, in `bin`, and four directories for the PATH
# after it. `below/any` is below $BLIND_BELOW, and `next` is not: the sh of
# each writes down its own name, the PATH and the arguments it got. The sh
# of `dead` has no x bits, and the one of $nx/bin, on the filesystem
# mounted noexec, has them: neither can be started. The directories are
# made, and the files written, by the directory's own path.
mkdir -p "$top/blind/bin" "$top/blind/below/any" "$top/blind/dead" "$top/blind/next"
blind_sh "$top/blind/bin/sh"
for _sh in "$top/blind/below/any/sh" "$top/blind/next/sh"; do
  cat >"$_sh" <<'EOF'
#!/bin/sh
printf 'sh=%s\n' "$0"
printf 'PATH=%s\n' "$PATH"
printf 'argument=%s\n' "$@"
EOF
  chmod u+x "$_sh"
done
printf '#!/bin/sh\n' >"$top/blind/dead/sh"
# A filesystem that shows every file with its x bits, as a vfat does, runs
# that file: there the sh of `dead` is a directory, which nothing starts.
if "$top/blind/dead/sh" >/dev/null 2>&1; then
  rm -f "$top/blind/dead/sh"
  mkdir "$top/blind/dead/sh"
fi
# The cases put these directories on PATH, and a path with a colon in it
# cannot be an entry of PATH; busybox sh and dash also pass over an entry
# with %builtin or %func in it. The scratch directory has three names: its own
# path, the caller's, with $PWD before a relative one, and what cd makes of
# the caller's, where cd gets there: it does not when the caller's name goes
# through a link and then a `..` that cd drops. $blind is `blind` under the
# first of them by which this shell, asked for sh with `bin` first on PATH,
# names the file that blind_sh wrote, and empty where it names another sh
# under each.
case $tmp in /*) named=$tmp ;; *) named=$PWD/$tmp ;; esac
blind=
for _b in "$top" "$named" "$(cd "$named" 2>/dev/null && pwd)"; do
  [ -n "$_b" ] || continue
  if [ "$(PATH="$_b/blind/bin:$PATH" command -v sh)" = "$_b/blind/bin/sh" ]; then
    blind=$_b/blind
    break
  fi
done
# started LABEL AFTER: sh, looked up on a PATH of `bin`, the directories
# AFTER and this script's own PATH, and given two arguments, is the sh of
# `next`, which gets those arguments and that PATH without `below/any`.
started() {
  _path=$blind/bin:$2:$PATH
  _rc=0
  _got=$(PATH="$blind/bin:$blind/below/any:$2:$PATH" sh one 'two three' 2>&1) || _rc=$?
  _want="sh=$blind/next/sh
PATH=$_path
argument=one
argument=two three"
  if [ "$_rc" -eq 0 ] && [ "$_got" = "$_want" ]; then
    pass "$1"
  else
    fail "$1 (status $_rc)"
    printf '%s\n' "$_got" | sed 's/^/  | /'
  fi
}
# The note the noexec case below writes, wherever the cases run.
case $nx in
  '') noexec='noexec-none' ;;
  *:*) noexec='noexec-colon' ;;
  *) noexec='noexec-ran' ;;
esac
if ! "$top/blind/next/sh" >/dev/null 2>&1; then
  skipped blind-skipped lib-blind-sh "no script runs in this test's own scratch directory ($top), so the sh that blind_sh writes there cannot be started"
elif [ -z "$blind" ]; then
  skipped blind-skipped lib-blind-sh "with the directory of the sh that blind_sh wrote first on PATH, this shell finds another sh, under each name of this test's scratch directory ($top, and the caller's, $named): a colon in a path ends an entry of PATH, and busybox sh and dash read an option after a percent sign in one"
else
  note blind-ran
  BLIND_BELOW=$blind/below
  export BLIND_BELOW
  started "blind_sh, an sh below \$BLIND_BELOW and one that cannot be started after it on PATH: the next sh is started, with its arguments and a PATH without the first" \
    "$blind/dead:$blind/next"
  _rc=0
  _got=$(PATH="$blind/bin:$blind/below/any:$blind/dead" sh one 2>&1) || _rc=$?
  if [ "$_rc" -eq 127 ] && [ -z "$_got" ]; then
    pass "blind_sh, no sh after it on PATH but the one below \$BLIND_BELOW: status 127, and that sh is not started"
  else
    fail "blind_sh, no sh after it on PATH but the one below \$BLIND_BELOW: got = status $_rc and '$_got', want = status 127 and nothing"
  fi
  # Found through an empty entry, $0 is a bare sh, which names no
  # directory to compare the entry with; through `.` it is ./sh. cd -P:
  # $blind may be the caller's name, through a link and then a `..` that a
  # plain cd drops (TMPDIR=cln/..).
  for _first in '' .; do
    _rc=0
    _got=$(cd -P "$blind/bin" && PATH="$_first:$blind/below/any:$blind/next:$PATH" sh one 'two three' 2>&1) || _rc=$?
    _want="sh=$blind/next/sh
PATH=$_first:$blind/next:$PATH
argument=one
argument=two three"
    if [ "$_rc" -eq 0 ] && [ "$_got" = "$_want" ]; then
      pass "blind_sh, found through the entry '$_first' first on PATH, in its own directory: the next sh is started, with its arguments and a PATH without the one below \$BLIND_BELOW"
    else
      fail "blind_sh, found through the entry '$_first' first on PATH, in its own directory (status $_rc)"
      printf '%s\n' "$_got" | sed 's/^/  | /'
    fi
  done
  # The sh on the filesystem mounted noexec comes after `bin` on PATH, so
  # only a colon in its directory's path keeps it from being an entry.
  case $nx in
    '')
      skipped noexec-none lib-blind-sh-noexec "no filesystem mounted noexec here whose mount point the test can write to (/proc/mounts), so no sh was put on one"
      ;;
    *:*)
      skipped noexec-colon lib-blind-sh-noexec "the directory made on the filesystem mounted noexec ($nx) has a colon in its path, which ends an entry of PATH, so no sh in it can come after the first on PATH"
      ;;
    *)
      mkdir "$nx/bin"
      printf '#!/bin/sh\n' >"$nx/bin/sh"
      chmod u+x "$nx/bin/sh"
      started "blind_sh, an sh with its x bits on a filesystem mounted noexec after it on PATH: the next sh is started" \
        "$nx/bin:$blind/next"
      note noexec-ran
      ;;
  esac
fi

echo "=== blind_sh, this script started anew ==="

# The names of the scratch directory, and the colon in the path of the
# directory on the filesystem mounted noexec: this script, started anew,
# in setups where the cases above can run only under some of the names,
# or under none. $base, chosen below, is a name of the scratch directory;
# `co:lon` in it has a colon in its name, and `alias` is a link to it.
# nested START TMPDIR [MOUNTS]: this script, started in START with TMPDIR
# and, for its noexec_dir, the list of mounts MOUNTS; its status in
# nested_rc, what it wrote in nested_out, and its notes in $top/notes.
# With nested_sh and nested_path set, it is started by that sh, with that
# PATH.
nested() {
  : >"$top/notes"
  nested_rc=0
  nested_out=$(cd "$1" && TMPDIR=$2 LIB_TEST_NESTED=1 LIB_TEST_MOUNTS=${3:-} \
    LIB_TEST_NOTES=$top/notes LIB_TEST_NOTE_BASE=${nested_note_base:-} \
    PATH=${nested_path:-$PATH} "${nested_sh:-sh}" "$self" 2>"$top/stderr" </dev/null) || nested_rc=$?
}
# went LABEL NOTES: the last nested run passed, and its notes are NOTES,
# one word a line.
went() {
  _notes=$(cat "$top/notes")
  if [ "$nested_rc" -eq 0 ] && [ "$_notes" = "$2" ]; then
    pass "$1: $(printf '%s' "$2" | tr '\n' ' ')"
  else
    fail "$1: got = exit $nested_rc and '$(printf '%s' "$_notes" | tr '\n' ' ')', want = exit 0 and '$(printf '%s' "$2" | tr '\n' ' ')'"
    printf '%s\n' "$nested_out" | sed 's/^/  | /'
    sed 's/^/  ! /' "$top/stderr"
  fi
}
# quiet LABEL: the last nested run wrote nothing on stderr.
quiet() {
  if [ ! -s "$top/stderr" ]; then
    pass "$1: nothing on stderr"
  else
    fail "$1: it wrote on stderr"
    sed 's/^/  ! /' "$top/stderr"
  fi
}
# The runs are started by sh, looked up on PATH as this shell looks it up in
# the directory they start in, and that sh's rules for an entry of PATH need
# not be this shell's (busybox sh and dash read an option after a percent
# sign): $base is the first name of the scratch directory by which that sh
# finds the sh of `bin`, as $blind is for this shell, and empty where it
# finds another under each. The runs start in $base, and a working
# directory never holds a `..` in its name, so each name is taken as the
# one cd lands on: cd drops a link and the `..` after it, and where the
# directory is not there under what is left, dash and busybox sh fail
# while bash goes on to the name with the links resolved. That sh is looked
# up from the directory, as the runs look it up, so that a relative entry
# of PATH means there what it means to them.
base=
for _b in "$top" "$named" "$(cd "$named" 2>/dev/null && pwd)"; do
  [ -n "$_b" ] || continue
  _p=$(cd "$_b" 2>/dev/null && pwd) || continue
  if [ "$(cd "$_p" 2>/dev/null && sh -c 'PATH="$1/blind/bin:$PATH"; command -v sh' sh "$_p" 2>/dev/null)" = "$_p/blind/bin/sh" ]; then
    base=$_p
    break
  fi
done
if [ -n "${LIB_TEST_NESTED:-}" ]; then
  # Whether a run started anew from this one would find a name for $base,
  # where the run that started this one asks.
  if [ -n "${LIB_TEST_NOTE_BASE:-}" ]; then
    if [ -n "$base" ]; then note base-found; else note base-none; fi
  fi
  skip lib-blind-sh-nested "this run was started by ci/lib-test.sh, and starts no other"
elif ! "$top/blind/next/sh" >/dev/null 2>&1; then
  skip lib-blind-sh-nested "no script runs in this test's own scratch directory ($top), so no run under a name of a directory in it would start the sh that blind_sh writes"
elif [ -z "$base" ]; then
  skip lib-blind-sh-nested "the sh that starts the runs, sh on PATH, cannot be started, or finds another sh with the directory of the one blind_sh wrote first on PATH, under the name that cd lands on from each name of this test's scratch directory ($top, and the caller's, $named)"
else
  # The script by its own path, as sh opened it.
  self=$(cd -P "$(dirname "$0")" && pwd -P)/$(basename "$0")
  if mkdir "$base/co:lon" 2>/dev/null; then
    if ln -s co:lon "$base/alias" 2>/dev/null && [ -d "$base/alias/." ]; then
      # Its own path has the colon, the caller's name does not.
      nested "$base" "$base/alias"
      went "blind_sh, TMPDIR a link to a directory with a colon in its name" "blind-ran
$noexec"
      # Its own path and the caller's name have the colon; what cd makes
      # of the caller's name does not.
      nested "$base/co:lon" ../alias
      went "blind_sh, started in a directory with a colon in its name, with a TMPDIR that leaves it by a link" "blind-ran
$noexec"
    else
      skip lib-blind-sh-nested-link "the filesystem of $base takes no symbolic link, or does not follow it, so no directory with a colon in its own path has another name without one"
    fi
    # Every name has the colon.
    nested "$base" "$base/co:lon"
    went "blind_sh, TMPDIR a directory with a colon in its name" blind-skipped
  else
    skip lib-blind-sh-nested-colon "the filesystem of $base takes no colon in a name, so no directory has a colon in its own path"
  fi
  # A TMPDIR through a link and a `..`, where the link's target lies in
  # another directory than the link: the system reads `lnk/..` as `far`,
  # where mktemp makes the directory, and cd by its text as `sub`. Also
  # with a name that starts with a dash, and with a target whose path has
  # a colon, where only the caller's name can be an entry of PATH.
  if ! mkdir -p "$base/sub" "$base/far/deep"; then
    skip lib-blind-sh-nested-dotdot "no directory could be made in $base"
  elif ln -s ../far/deep "$base/sub/lnk" 2>/dev/null && ln -s ../far/deep "$base/sub/-lnk" 2>/dev/null \
    && [ -d "$base/sub/lnk/." ]; then
    nested "$base/sub" lnk/..
    went "blind_sh, started with TMPDIR=lnk/.., where lnk is a link to a directory of another one" "blind-ran
$noexec"
    quiet "blind_sh, started with TMPDIR=lnk/.."
    nested "$base/sub" -lnk/..
    went "blind_sh, started with TMPDIR=-lnk/.., a name that starts with a dash" "blind-ran
$noexec"
    quiet "blind_sh, started with TMPDIR=-lnk/.."
    if mkdir -p "$base/far:dir/deep" 2>/dev/null && ln -s ../far:dir/deep "$base/sub/cln" 2>/dev/null; then
      # Its own path has the colon, and the caller's name a `..` after a
      # link, which cd drops: no run started anew from it would find a name
      # for $base, and it says so on no stderr.
      nested_note_base=1
      nested "$base/sub" cln/..
      nested_note_base=
      went "blind_sh, started with TMPDIR=cln/.., where cln is a link to a directory of one with a colon in its name" "blind-ran
$noexec
base-none"
      quiet "blind_sh, started with TMPDIR=cln/.."
    else
      skip lib-blind-sh-nested-dotdot-colon "the filesystem of $base takes no colon in a name, so no link leads to a directory whose path has one"
    fi
  else
    skip lib-blind-sh-nested-dotdot "the filesystem of $base takes no symbolic link, or does not follow it, so no TMPDIR goes through one and then a .."
  fi
  # A relative entry first on PATH finds an sh, which fails, in the
  # directory the run starts in and none in its scratch directory: the
  # runs it would start anew look sh up from there, so it finds a name
  # for $base. The run is started by sh as it is found from $base, by its
  # path.
  nested_sh=$(cd "$base" && command -v sh) || nested_sh=
  case $nested_sh in /*) ;; *) nested_sh='' ;; esac
  if [ -z "$nested_sh" ]; then
    skip lib-blind-sh-nested-relpath "from $base, sh on PATH is no path that starts with a slash, so no run is started by it from another directory"
  elif mkdir -p "$base/rel/tools" && printf '#!/bin/sh\nexit 1\n' >"$base/rel/tools/sh" \
    && chmod +x "$base/rel/tools/sh"; then
    nested_note_base=1 nested_path=tools:$PATH
    nested "$base/rel" "$base"
    nested_note_base='' nested_sh='' nested_path=''
    went "blind_sh, started where a relative entry first on PATH finds an sh that fails" "blind-ran
$noexec
base-found"
    quiet "blind_sh, started where a relative entry first on PATH finds an sh that fails"
  else
    fail "blind_sh: could not write an sh that fails in $base/rel/tools"
  fi
  nested_sh=''
  # The only filesystem mounted noexec has a colon in the path of its
  # mount point: noexec_dir makes the directory there.
  if [ -n "$nx" ] && mkdir "$nx/co:lon" 2>/dev/null; then
    chmod 755 "$nx/co:lon"
    printf 'tmpfs %s tmpfs rw,nosuid,nodev,noexec 0 0\n' "$(as_mounts "$nx/co:lon")" >"$top/mounts"
    nested "$base" "$base" "$top/mounts"
    went "blind_sh, a filesystem mounted noexec whose mount point has a colon in its path" "blind-ran
noexec-colon"
  else
    skip lib-blind-sh-nested-noexec "no directory with a colon in its name was made on a filesystem mounted noexec (${nx:-none found}), so no run was given one as its mount point"
  fi
fi

finish
