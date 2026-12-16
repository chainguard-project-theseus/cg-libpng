#!/bin/sh
# ci/copy-tree-check.sh [--need-gnu-tar] [--cases-only]: scripts/copy-tree.sh
# on scratch repositories: what it copies from a linked worktree, and that it
# stops with status 1 and its own line on stderr when git cannot list the
# files, when git lists none that exists, or when tar fails, having copied
# nothing; that its scratch directory is neither copied, with TMPDIR
# inside the tree, nor left behind by an interrupt; that under a relative
# TMPDIR whose first component holds a colon (tmp:ci) the copy is made and
# tar starts no remote shell that the caller's TAR_OPTIONS names, also with
# a tar that is not GNU tar and where the scratch archive's name is the
# longest path the kernel takes, that under one whose name starts with a
# dash (-x) the scratch directory is removed, and that a caller's
# TAR_OPTIONS=--verify still gets its copy; and that under a git
# hook's variables the copy still gets a .git of its own, with the hook's
# repository left as it was, or the script stops with status 1 and no git
# init when git cannot list a repository's variables.
#
# Needs git and GNU tar, as scripts/copy-tree.sh does, and runs it with the
# sh on PATH, as its callers do. Everything it makes is in one temporary
# directory, removed at the end, and git there reads no configuration or
# ignore file of this host's or user's and no GIT_ variable of the caller's.
# The copy-tree check (.chainguard/ci/lint.yaml) and make lint run it. Where
# tar is not GNU tar (busybox's, which scripts/copy-tree.sh cannot use) it
# prints SKIP and exits 0, unless --need-gnu-tar is given, as the check gives
# it, which installs GNU tar. Its cases of a relative TMPDIR need a mktemp
# that names its directory as TMPDIR does, as busybox's and coreutils' do,
# and the long one a file system that takes it: a case that cannot be made
# prints SKIP, and FAIL under --need-gnu-tar; so do the last part's runs
# under a TMPDIR of their own, which need a mktemp that names its directory
# as that TMPDIR does. A signal ignored when this
# script started cannot be trapped, so its interrupt case prints a SKIP line
# naming the cause. Its stand-ins of git, tar and a remote shell are scripts
# in its temporary directory: where one does not run, as on a filesystem
# mounted noexec, or is not what sh finds on PATH, the test stops before the
# first case that needs it, with a FAIL line that asks for another TMPDIR;
# and so it does at the start where the temporary directory resolves no
# symbolic link.
#
# The last part is about this test itself. It runs the script again,
# with --cases-only, which leaves that part out, under what a caller's
# environment can hold: a git hook's GIT_DIR and GIT_INDEX_FILE, a
# GIT_TEMPLATE_DIR whose hook fails, the same in a UTF-8 locale at a path
# that is no UTF-8, a TMPDIR that is relative, that goes through a symbolic
# link and .., or whose path holds a colon or the words of options, tar's
# variables, and a PATH whose relative entry finds git and tar at a path with
# an apostrophe. Each run has to pass and leave the caller's repository as it
# was. And four times where its stand-ins are not what the cases would get:
# three times with an sh first on PATH that does not find one of them, git,
# the tar that is not GNU tar or the failing tar, and under a TMPDIR on a
# filesystem mounted noexec. There it has to stop at that stand-in, before
# the first case that needs it.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

need_gnu_tar=no
cases_only=no
for arg; do
  case $arg in
    --need-gnu-tar) need_gnu_tar=yes ;;
    --cases-only) cases_only=yes ;;
    *) echo "usage: $0 [--need-gnu-tar] [--cases-only]" >&2; exit 2 ;;
  esac
done

echo "=== scripts/copy-tree.sh on scratch repositories ==="
# tar takes none of the caller's options (TAR_OPTIONS), here and in every
# case: with an option tar refuses, tar --version below fails too. And the
# stand-in tar further down fails or signals only where a case says so.
unset TAR_OPTIONS TAR_FAILS TAR_SIGNALS
for tool in git tar; do
  command -v "$tool" >/dev/null 2>&1 || fail "$tool is not on PATH (scripts/copy-tree.sh needs git and GNU tar)"
done
finish || exit 1
if ! tar --version 2>/dev/null | grep -q 'GNU tar'; then
  if [ "$need_gnu_tar" = yes ]; then
    fail "tar is not GNU tar, which scripts/copy-tree.sh needs"
    exit 1
  fi
  skip copy-tree "tar is not GNU tar, which scripts/copy-tree.sh needs (the copy-tree check installs it)"
  exit 0
fi

# The caller's TMPDIR as given: a path without a colon to $work through it
# can put a directory of $work on PATH (the last part).
given_tmp=${TMPDIR:-/tmp}
work=$(mktemp -d)
# $noexec is the directory of the run on a filesystem mounted noexec, in
# the last part: it is outside $work.
noexec=
trap 'rm -rf "$work"; [ -z "$noexec" ] || rm -rf "$noexec"' EXIT
# The scratch directory's path as the kernel resolves it, whatever TMPDIR
# is. Absolute: the cases change directory, where a relative one would name
# another place, and git reads a ceiling (GIT_CEILING_DIRECTORIES) only as an
# absolute path. Without a symbolic link or a .. in it: the shell's cd takes
# those by the text, which can name another directory than the one mktemp
# made. The ./ keeps cd from looking a relative path up in CDPATH.
case $work in /*) ;; *) work=./$work ;; esac
work=$(cd -P "$work" && pwd -P)
# scripts/copy-tree.sh takes its scratch directory from TMPDIR, in the
# directory a case runs it in, where a relative TMPDIR of the caller's would
# name no directory. It gets one inside $work, unless a case names another.
TMPDIR=$work/tmpdir
mkdir "$TMPDIR"
export TMPDIR
# git sees the scratch repositories only: no system or global configuration
# and no default ignore file ($XDG_CONFIG_HOME/git/ignore, else
# ~/.config/git/ignore), either of which would change what --exclude-standard
# leaves out; no repository above $work; untranslated messages. And no GIT_
# variable of the caller's. Under a git hook GIT_DIR and GIT_INDEX_FILE name
# the caller's repository and index, where the fixtures' git init, add and
# commit would write, and that commit would run the caller's hooks, this
# test again among them; GIT_TEMPLATE_DIR gives a new repository the
# caller's hooks, which the fixtures' commits would run. The ones the
# fixtures need are set below. sed reads env's lines as bytes (LC_ALL=C): in
# a UTF-8 locale its . stops at a byte that is no UTF-8, and a name would
# come out with the rest of its value behind it: busybox sh's unset refuses
# that name, and bash's unsets nothing and leaves the variable set.
for var in $(env | LC_ALL=C sed -n 's/^\(GIT_[A-Za-z0-9_]*\)=.*/\1/p'); do unset "$var"; done
# The ceiling that keeps git from a repository above $work is a list that a
# colon splits, so it cannot name a path that holds one. The ceiling is then
# the part of $work's path above the first directory with a colon in its
# name: git still finds a repository that lies between the two, and the case
# that needs none above says SKIP (below).
ceiling=$work
case $work in
  *:*)
    ceiling=${work%%:*}
    ceiling=${ceiling%/*}
    ;;
esac
HOME=$work XDG_CONFIG_HOME=$work/.config GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
GIT_CEILING_DIRECTORIES=$ceiling LC_ALL=C
export HOME XDG_CONFIG_HOME GIT_CONFIG_NOSYSTEM GIT_CONFIG_GLOBAL GIT_CEILING_DIRECTORIES LC_ALL
copy_tree=$REPO_ROOT/scripts/copy-tree.sh

# copy DIR NAME [VAR=VALUE...]: run copy-tree.sh in $work/DIR with the new,
# empty directory $work/NAME as DEST and the VARs in its environment. status
# is its exit status; its stderr is in $work/NAME.err.
copy() {
  _dir=$1 _name=$2
  shift 2
  mkdir "$work/$_name"
  status=0
  (cd "$work/$_dir" && env "$@" sh "$copy_tree" "$work/$_name") 2>"$work/$_name.err" || status=$?
}

# show NAME: copy-tree.sh's stderr and what DEST holds, under a FAIL line.
show() {
  sed 's/^/       stderr: /' "$work/$1.err"
  ls -A "$work/$1" | sed 's/^/       in DEST: /'
}

# refused NAME WHAT SAYS...: PASS when copy-tree.sh exited with status 1,
# left DEST empty (no file, no .git) and wrote each SAYS (a fixed string) on
# stderr.
refused() {
  _name=$1 _what=$2
  shift 2
  _ok=yes
  [ "$status" -eq 1 ] || _ok=no
  [ -z "$(ls -A "$work/$_name")" ] || _ok=no
  for _says; do grep -qF -- "$_says" "$work/$_name.err" || _ok=no; done
  if [ "$_ok" = yes ]; then
    pass "copy-tree: $_what: status 1, nothing copied; its stderr:"
    sed 's/^/       /' "$work/$_name.err"
  else
    fail "copy-tree: $_what: status $status, where 1, an empty DEST and stderr saying '$*' are expected"
    show "$_name"
  fi
}

# A repository with one commit and a linked worktree of it. In the worktree:
# a tracked file edited since the commit, one in a subdirectory, one whose
# name has a space and a newline, a tracked symbolic link (as a port's
# header can be), an untracked file, an ignored one, and a tracked file
# deleted, zz-deleted, which is the last name git lists (the untracked
# files first, then the index, in name order).
main=$work/main
wt=$work/linked
# oneline TEXT: TEXT with each newline as ?, for a path in a FAIL line, which
# a newline would split.
oneline() { printf '%s' "$1" | tr '\n' '?'; }
# A filesystem mounted nosymfollow resolves no symbolic link, so there
# copy-tree.sh's check of which listed files exist ([ -e ], which follows
# the link) leaves the tracked link out: the case of a linked worktree would
# report a failure of copy-tree.sh that is none, and the test stops before
# it.
ln -s . "$work/follows"
if [ ! -d "$work/follows/." ]; then
  fail "the scratch directory $(oneline "$work") does not follow symbolic links (a filesystem mounted nosymfollow?), so the case of a tracked link would fail: give the test a TMPDIR that follows them"
  exit 1
fi
rm "$work/follows"
odd=$(printf 'sp ace\nnew line')
git -c init.defaultBranch=main init -q "$main"
printf '*.log\n' >"$main/.gitignore"
printf 'one\n' >"$main/a"
mkdir "$main/d"
printf 'two\n' >"$main/d/b"
printf 'three\n' >"$main/$odd"
ln -s d/b "$main/link"
printf 'gone\n' >"$main/zz-deleted"
git -C "$main" add -A
git -C "$main" -c user.name=copy-tree-check -c user.email=copy-tree-check@invalid commit -qm files
git -C "$main" worktree add -q --detach "$wt"
printf 'edited\n' >>"$wt/a"
rm "$wt/zz-deleted"
printf 'four\n' >"$wt/u"
printf 'ignored\n' >"$wt/i.log"

# The copy: the five files and the link as they are in the worktree, not the
# ignored or the deleted file, and a .git directory of its own.
copy linked full
c=$work/full
bad=
for f in .gitignore a d/b "$odd" u; do
  cmp -s "$wt/$f" "$c/$f" || bad="$bad; '$f' is not as in the worktree"
done
if [ ! -L "$c/link" ] || [ "$(readlink "$c/link")" != d/b ]; then
  bad="$bad; 'link' is not a link to d/b"
fi
for f in i.log zz-deleted; do
  [ ! -e "$c/$f" ] || bad="$bad; '$f' was copied"
done
files=$(cd "$c" && find . -path ./.git -prune -o -type f -exec printf . \; | wc -c | tr -d ' ')
[ "$files" -eq 5 ] || bad="$bad; $files files where 5 are expected"
if [ ! -d "$c/.git" ] || [ "$(git -C "$c" rev-parse --git-dir 2>/dev/null)" != .git ]; then
  bad="$bad; DEST is not a git checkout of its own"
fi
if [ "$status" -eq 0 ] && [ -z "$bad" ]; then
  pass "copy-tree: a linked worktree: status 0, its 5 files and its link as they are, not the ignored or the deleted file, a .git of its own"
else
  fail "copy-tree: a linked worktree: status $status$bad"
  show full
fi

# The same copy under the variables a git hook has in a linked worktree:
# GIT_DIR and GIT_INDEX_FILE, naming the worktree's own repository and index
# by absolute paths. The copy holds the same paths, DEST still gets a .git
# of its own, and the repository's configuration is as it was. A plain git
# init would re-initialise the repository GIT_DIR names: exit 0, leave DEST
# without a .git, and mark that repository bare.
# paths DIR: the paths under DIR, without its .git.
paths() { (cd "$1" && find . -path ./.git -prune -o -print | sort); }
gitdir=$(git -C "$wt" rev-parse --absolute-git-dir)
cp "$main/.git/config" "$work/main.config"
copy linked hook GIT_DIR="$gitdir" GIT_INDEX_FILE="$gitdir/index"
c=$work/hook
bad=
[ "$(paths "$c")" = "$(paths "$work/full")" ] || bad="$bad; it does not hold the paths of the copy made without them"
cmp -s "$wt/a" "$c/a" || bad="$bad; 'a' is not as in the worktree"
if [ ! -d "$c/.git" ] || [ "$(git -C "$c" rev-parse --git-dir 2>/dev/null)" != .git ]; then
  bad="$bad; DEST is not a git checkout of its own"
fi
cmp -s "$work/main.config" "$main/.git/config" || bad="$bad; the configuration of the repository GIT_DIR names changed"
if [ "$status" -eq 0 ] && [ -z "$bad" ]; then
  pass "copy-tree: under a git hook's GIT_DIR and GIT_INDEX_FILE: status 0, the same paths, a .git of its own, the hook's repository as it was"
else
  fail "copy-tree: under a git hook's GIT_DIR and GIT_INDEX_FILE: status $status$bad"
  show hook
fi

# git cannot say which variables are a repository's own, under the same
# variables: a git first on PATH fails on rev-parse --local-env-vars and
# otherwise runs this host's git. The script stops with status 1 and its own
# line rather than run git init with them: DEST holds the files and no .git,
# and the repository's configuration is as it was. The stand-in reads this
# host's git from the file beside it, git.real: written into its own text,
# a path with a quote in it would end the string there. Its directory goes
# on PATH as ../gitbin, from the directory the case runs the script in: PATH
# is a list that a colon splits, and $work's path may hold one.
# real TOOL: this host's TOOL as an absolute path. command -v gives a
# relative one when the PATH entry that finds the tool is relative, and a
# stand-in runs where a case changes directory to.
real() {
  _real=$(command -v "$1")
  case $_real in /*) ;; *) _real=$(pwd)/$_real ;; esac
  printf '%s\n' "$_real"
}
# runs FILE STATUS [ARG...]: the test stops unless the stand-in FILE,
# started by its path with the ARGs, exits with STATUS. On a
# filesystem mounted noexec, as hardened hosts mount /tmp, no file in $work
# runs: busybox sh and dash still name a stand-in with command -v, and then
# leave each call to the next program of its name on PATH, this host's,
# which does what the case wanted to see fail. Six cases would report a
# failure of copy-tree.sh that is none: git failing to list its repository
# variables, tar failing to archive and to unpack, and INT, TERM and HUP
# while archiving. Every stand-in is in $work, so this check of the stand-in
# git, the first, covers the filesystem for all of them.
runs() {
  _file=$1 _want=$2
  shift 2
  _got=0
  "$_file" "$@" >/dev/null 2>&1 </dev/null || _got=$?
  if [ "$_got" -ne "$_want" ]; then
    fail "the stand-in $(oneline "$_file") does not run: status $_got where $_want is expected (a filesystem mounted noexec?), so its cases would get another program: give the test a TMPDIR whose programs can run"
    exit 1
  fi
}
# found DIR TOOL: the test stops unless sh, which runs copy-tree.sh, finds
# the stand-in TOOL with ../DIR first on PATH, as the cases put it there,
# asked from the linked worktree, where they run. bash passes over a
# stand-in it cannot start already here. sh is started by env, as the cases
# start it: busybox sh and dash pass over an entry of PATH with %builtin in
# it, and env does not, so a shell's own lookup could start another sh. sh
# names the file as ../DIR/TOOL, or, as bash does, with the working
# directory's path before that: what is compared is the directory that name
# leads to.
found() {
  _found=$(cd "$wt" && env PATH="../$1:$PATH" sh -c "command -v $2") || _found=
  _where=
  case $_found in
    */"$2") _where=$(cd "$wt" && cd -P -- "${_found%/*}" 2>/dev/null && pwd -P) || _where= ;;
  esac
  if [ "$_where" != "$work/$1" ]; then
    fail "the stand-in $2 is not the one that sh finds on PATH from the cases' directory: [$(oneline "$_found")] where ../$1/$2 is expected: give the test a TMPDIR whose programs can run"
    exit 1
  fi
}
mkdir "$work/gitbin"
real git >"$work/gitbin/git.real"
cat >"$work/gitbin/git" <<'EOF'
#!/bin/sh
case " $* " in
  *" --local-env-vars "*) echo "git: failing on --local-env-vars, as ci/copy-tree-check.sh asks" >&2; exit 1 ;;
esac
exec "$(cat "$0.real")" "$@"
EOF
chmod +x "$work/gitbin/git"
runs "$work/gitbin/git" 0 --version
found gitbin git
copy linked no-vars PATH="../gitbin:$PATH" GIT_DIR="$gitdir" GIT_INDEX_FILE="$gitdir/index"
c=$work/no-vars
bad=
for says in "failing on --local-env-vars" "copy-tree: git could not make"; do
  grep -qF -- "$says" "$c.err" || bad="$bad; its stderr does not say '$says'"
done
[ ! -e "$c/.git" ] || bad="$bad; DEST has a .git"
cmp -s "$work/main.config" "$main/.git/config" || bad="$bad; the configuration of the repository GIT_DIR names changed"
if [ "$status" -eq 1 ] && [ -z "$bad" ]; then
  pass "copy-tree: git failing to list its repository variables: status 1, no git init under a hook's variables; its stderr:"
  sed 's/^/       /' "$c.err"
else
  fail "copy-tree: git failing to list its repository variables: status $status, where 1 is expected$bad"
  show no-vars
fi

# TMPDIR inside the tree: copy-tree.sh's scratch directory is then an
# untracked directory of the tree it lists. The copy of a repository with
# one file holds that file alone, and a repository with no file is refused,
# where the scratch file would be the one file listed.
git -c init.defaultBranch=main init -q "$work/one"
printf 'one\n' >"$work/one/a"
git -C "$work/one" add a
copy one tmp-inside TMPDIR="$work/one"
held=$(ls -A "$work/tmp-inside" | tr '\n' ' ')
left=$(ls -A "$work/one" | tr '\n' ' ')
if [ "$status" -eq 0 ] && [ "$held" = ".git a " ] && [ "$left" = ".git a " ]; then
  pass "copy-tree: TMPDIR inside the tree: status 0, the copy holds .git and a alone, no scratch directory is left in the tree"
else
  fail "copy-tree: TMPDIR inside the tree: status $status, the copy holds [$held], the tree [$left]"
  show tmp-inside
fi
git -c init.defaultBranch=main init -q "$work/empty-tmp"
copy empty-tmp empty-tmp-copy TMPDIR="$work/empty-tmp"
refused empty-tmp-copy "TMPDIR inside a repository with no file" "copy-tree: git lists no file to copy"

# A relative TMPDIR whose name a tool reads as something else. mktemp
# names the scratch directory as TMPDIR does, and the script uses that name
# as it is: it tells GNU tar that such an archive is local, and rm where its
# options end. Each TMPDIR is a new directory of the linked worktree; the
# copy holds the paths of the first one, and the scratch directory is gone.
#   tmp:ci, t:
#           The first component holds a colon after its first character. GNU
#           tar takes an archive named tmp:ci/... for a file on the host tmp:
#           it cannot open it, or starts a remote shell to reach it. t: is
#           the other name of the issue, a colon at the component's end. The
#           second run under tmp:ci names a remote shell in the caller's
#           TAR_OPTIONS,
#           which a tar whose build names none (Wolfi's) needs before it
#           starts one: a stand-in that writes down how it was called, and
#           fails. Its path is relative, from the worktree: tar splits
#           TAR_OPTIONS at blanks, which $work's path may hold. The third run
#           has a tar first on PATH that is not GNU tar, as bsdtar is not:
#           it does not say that it is, it refuses --force-local, and it
#           reads an archive's name as a file's. The script gives it no
#           such option.
#   -x      The name starts with a dash. rm takes a directory named -x/...
#           for options and removes nothing: an EXIT trap that hands it
#           that name leaves the scratch directory behind, and the script
#           ends with rm's status.
#   lo:ng.log/..., long.log/...
#           As long as a TMPDIR can be: the scratch archive's name,
#           TMPDIR/tmp.XXXXXX/tree.tar, is 4,095 bytes, the longest path the
#           kernel takes. A script that puts anything before the name to
#           keep tar or rm from misreading it, the working directory's path
#           or ./, fails here. The first has a colon in its first component
#           and is run twice, the second time with --force-local in the
#           caller's TAR_OPTIONS, under which no script has trouble with the
#           colon. The second has no colon. The worktree ignores *.log, so
#           git does not walk into these directories.
mkdir "$work/rsh"
cat >"$work/rsh/rsh" <<'EOF'
#!/bin/sh
echo "$*" >>"$RSH_CALLS"
exit 1
EOF
chmod +x "$work/rsh/rsh"
# The tar that is not GNU tar: it runs this host's tar, which it reads from
# the file beside it as the stand-in git above does, and tells it that the
# archive is local. It looks for its two options among its arguments one by
# one: joined, a path that holds their words would read as them.
mkdir "$work/othertar"
real tar >"$work/othertar/tar.real"
cat >"$work/othertar/tar" <<'EOF'
#!/bin/sh
for arg; do
  case $arg in
    --version) echo "a stand-in of ci/copy-tree-check.sh, as bsdtar"; exit 0 ;;
    --force-local) echo "tar: Option --force-local is not supported, as ci/copy-tree-check.sh asks" >&2; exit 1 ;;
  esac
done
exec "$(cat "$0.real")" --force-local "$@"
EOF
chmod +x "$work/othertar/tar"
found othertar tar
# relative NAME TMPDIR WHAT [VAR=VALUE...]: copy-tree.sh in the linked
# worktree under the relative TMPDIR, a new directory there, and the VARs.
# PASS when it exits 0, DEST holds the paths of the first copy and a .git of
# its own, TMPDIR is empty again and the stand-in remote shell was not
# started. Everything is done from the worktree, by TMPDIR's relative name:
# with the worktree's path before it, the long one is no path the kernel
# takes. The run shows something only where mktemp makes its directory in
# TMPDIR and names it as TMPDIR does. One that looks elsewhere first
# (macOS's) gives the script an absolute name, with which a script that
# does nothing about tar and rm passes too: the case then says SKIP, as
# it does where the directory cannot be made (a file system that takes no
# name so long); under --need-gnu-tar it says FAIL, since the check's own
# mktemp (busybox's) names its directory as TMPDIR does. A mktemp that makes
# no directory there is the script's failure, and the case's.
relative() {
  _rel=$1 _tmpdir=$2 _under=$3
  shift 3
  _top=${_tmpdir%%/*}
  case $_tmpdir in
    */*) _shown="$_top/... (${#_tmpdir} bytes)" ;;
    *) _shown=$_tmpdir ;;
  esac
  _why=
  if (cd "$wt" && mkdir -p -- "$_tmpdir") 2>/dev/null; then
    _made=$(cd "$wt" && TMPDIR=$_tmpdir mktemp -d 2>/dev/null) || _made=
    case $_made in
      "") ;;
      /*) rmdir "$_made" ;;
      *) (cd "$wt" && rmdir -- "$_made") ;;
    esac
    case $_made in
      "" | "$_tmpdir"/?*) ;;
      *) _why="mktemp -d under TMPDIR=$_shown made [$(printf '%s' "$_made" | cut -c1-60)], not a directory it names as TMPDIR does: copy-tree.sh gets no such name there, and the run would show nothing" ;;
    esac
  else
    _why="the directory $_shown cannot be made in the worktree"
  fi
  if [ -n "$_why" ]; then
    (cd "$wt" && rm -rf -- "${_top:?}")
    if [ "$need_gnu_tar" = yes ]; then
      fail "copy-tree: $_under: $_why"
    else
      skip "copy-tree-$_rel" "$_why"
    fi
    return 0
  fi
  copy linked "$_rel" TMPDIR="$_tmpdir" "$@"
  c=$work/$_rel
  bad=
  [ "$(paths "$c")" = "$(paths "$work/full")" ] || bad="$bad; it does not hold the paths of the copy made without it"
  cmp -s "$wt/a" "$c/a" || bad="$bad; 'a' is not as in the worktree"
  if [ ! -d "$c/.git" ] || [ "$(git -C "$c" rev-parse --git-dir 2>/dev/null)" != .git ]; then
    bad="$bad; DEST is not a git checkout of its own"
  fi
  left=$(cd "$wt" && ls -A -- "$_tmpdir" | tr '\n' ' ')
  [ -z "$left" ] || bad="$bad; TMPDIR holds [$left]"
  [ ! -e "$work/rsh/calls" ] || bad="$bad; tar started the remote shell, as [$(tr '\n' ' ' <"$work/rsh/calls")]"
  if [ "$status" -eq 0 ] && [ -z "$bad" ]; then
    pass "copy-tree: $_under: status 0, the paths of the first copy, a .git of its own, no scratch directory left"
  else
    fail "copy-tree: $_under: status $status$bad"
    show "$_rel" | cut -c1-300
  fi
  (cd "$wt" && rm -rf -- "${_top:?}")
  rm -rf "$work/rsh/calls"
}
relative colon tmp:ci "a relative TMPDIR whose first component holds a colon (tmp:ci)"
relative colon-end t: "a relative TMPDIR whose name ends in a colon (t:)"
relative colon-rsh tmp:ci "TMPDIR=tmp:ci and a remote shell in the caller's TAR_OPTIONS, which is not started" \
  TAR_OPTIONS=--rsh-command=../rsh/rsh RSH_CALLS="$work/rsh/calls"
relative nognu tmp:ci "TMPDIR=tmp:ci and a tar that is not GNU tar and has no --force-local, as bsdtar" PATH="../othertar:$PATH"
relative dash -x "a relative TMPDIR whose name starts with a dash (-x)"
# The long TMPDIRs. 4,095 bytes are TMPDIR, a slash, mktemp's name for its
# directory (10 characters with busybox's, 14 with coreutils') and /tree.tar.
# longest FIRST: the TMPDIR of that length made of the directory FIRST,
# fifteen directories of 255 characters and a last one of what is left;
# nothing where mktemp's name leaves no room for the last one.
_mk=$(mktemp -d)
rmdir "$_mk"
_mk=${_mk##*/}
longest() {
  _last=$((4095 - 9 - ${#_mk} - 1 - ${#1} - 15 * 256 - 1))
  [ "$_last" -ge 1 ] && [ "$_last" -le 255 ] || return 0
  _l=$1
  _i=0
  while [ "$_i" -lt 15 ]; do
    _l=$_l/$(printf '%0255d' 0)
    _i=$((_i + 1))
  done
  printf '%s/%s\n' "$_l" "$(printf "%0${_last}d" 0)"
}
_long=$(longest lo:ng.log)
_plain=$(longest long.log)
if [ -n "$_long" ] && [ -n "$_plain" ]; then
  relative long "$_long" "a relative TMPDIR with a colon in its first component and the longest name for the scratch archive that the kernel takes (4,095 bytes)"
  relative long-force "$_long" "the longest relative TMPDIR with a colon and --force-local in the caller's TAR_OPTIONS" \
    TAR_OPTIONS=--force-local
  relative long-plain "$_plain" "a relative TMPDIR without a colon and the longest name for the scratch archive that the kernel takes"
else
  for _rel in long long-force long-plain; do
    if [ "$need_gnu_tar" = yes ]; then
      fail "copy-tree: the longest relative TMPDIR ($_rel): mktemp names its directory with ${#_mk} characters, which leave no room to build it"
    else
      skip "copy-tree-$_rel" "mktemp names its directory with ${#_mk} characters, which leave no room to build the longest relative TMPDIR"
    fi
  done
fi

# A caller's TAR_OPTIONS=--verify, which GNU tar takes only for an archive
# that it is given by name: the copy of the repository with one file is
# made, as without it.
copy one verify TAR_OPTIONS=--verify
held=$(ls -A "$work/verify" | tr '\n' ' ')
if [ "$status" -eq 0 ] && [ "$held" = ".git a " ]; then
  pass "copy-tree: a caller's TAR_OPTIONS=--verify: status 0, the copy holds .git and a alone"
else
  fail "copy-tree: a caller's TAR_OPTIONS=--verify: status $status, the copy holds [$held]"
  show verify
fi

# A tar first on PATH, for the cases below: it fails when one of its
# arguments is TAR_FAILS, sends the signal TAR_SIGNALS to the shell that runs
# it when it archives (an argument -cf), and otherwise runs this host's tar,
# which it reads from the file beside it, tar.real, as the stand-in git above
# does. The cases put its directory on PATH as ../bin, as they do the
# stand-in git's. It looks at its arguments one by one, as the tar that is
# not GNU tar does: joined, an archive's path that holds the word -xf
# between spaces would fail the archive command too.
mkdir "$work/bin"
real tar >"$work/bin/tar.real"
cat >"$work/bin/tar" <<'EOF'
#!/bin/sh
archives=no
for arg; do
  if [ -n "${TAR_FAILS:-}" ] && [ "$arg" = "$TAR_FAILS" ]; then
    echo "tar: failing on $TAR_FAILS, as ci/copy-tree-check.sh asks" >&2
    exit 2
  fi
  [ "$arg" != -cf ] || archives=yes
done
if [ -n "${TAR_SIGNALS:-}" ] && [ "$archives" = yes ]; then
  kill -s "$TAR_SIGNALS" "$PPID"
fi
exec "$(cat "$0.real")" "$@"
EOF
chmod +x "$work/bin/tar"
found bin tar

# tar fails, first when archiving, then when unpacking.
copy linked tar-archive PATH="../bin:$PATH" TAR_FAILS=-cf
refused tar-archive "tar failing to archive" "failing on -cf" "copy-tree: tar could not archive"
copy linked tar-unpack PATH="../bin:$PATH" TAR_FAILS=-xf
refused tar-unpack "tar failing to unpack" "failing on -xf" "copy-tree: tar could not unpack"

# ignored NUMBER: true when the signal NUMBER is ignored in this shell, and so
# in copy-tree.sh too: INT in a job that a non-interactive shell starts in the
# background, HUP under nohup. A shell cannot trap a signal ignored on entry,
# so copy-tree.sh then runs on through it, as it should, and the case cannot
# be checked. Linux's /proc/PID/status gives the mask in hex; the last eight
# digits hold signals 1 to 32.
ignored() {
  _ign=$(sed -n 's/^SigIgn:[[:space:]]*//p' "/proc/$$/status" 2>/dev/null) || return 1
  [ -n "$_ign" ] || return 1
  _ign=${_ign#"${_ign%????????}"}
  [ "$(((0x$_ign >> ($1 - 1)) & 1))" -eq 1 ]
}

# An interrupt: the tar sends INT, TERM or HUP to copy-tree.sh while it
# archives. The script stops with 128 plus the signal's number, and its
# scratch directory, which by then holds a tar of the tree, is gone.
for sig in INT:2 TERM:15 HUP:1; do
  name=${sig%:*} want=$((128 + ${sig#*:}))
  if ignored "${sig#*:}"; then
    skip "copy-tree-$name" "$name is ignored in this shell (a background job of a non-interactive shell, or nohup), so copy-tree.sh cannot trap it"
    continue
  fi
  mkdir "$work/scratch-$name"
  copy one "signal-$name" PATH="../bin:$PATH" TAR_SIGNALS="$name" TMPDIR="$work/scratch-$name"
  left=$(ls -A "$work/scratch-$name" | tr '\n' ' ')
  if [ "$status" -eq "$want" ] && [ -z "$left" ]; then
    pass "copy-tree: $name while archiving: status $want, no scratch directory left"
  else
    fail "copy-tree: $name while archiving: status $status where $want is expected, TMPDIR holds [$left]"
    show "signal-$name"
  fi
done

# git cannot list the files: the linked worktree once its repository is gone
# (its .git names a directory that no longer exists), a directory in no
# repository, and a repository whose index git cannot read. git's own error
# comes first; its wording differs between git releases, so only its
# "fatal: " is matched.
mv "$main" "$work/main.moved"
copy linked gone
refused gone "a linked worktree whose repository is gone" "fatal: " "copy-tree: git could not list the files"
mkdir "$work/plain"
printf 'one\n' >"$work/plain/a"
# Where $work's path holds a colon the ceiling is above it (see above), and
# git may find a repository from this directory. The case cannot be made
# there.
plain=checked
case $work in
  *:*) ! git -C "$work/plain" rev-parse --git-dir >/dev/null 2>&1 || plain=skipped ;;
esac
if [ "$plain" = checked ]; then
  copy plain plain-copy
  refused plain-copy "a directory in no repository" "fatal: " "copy-tree: git could not list the files"
else
  skip copy-tree-plain "the scratch directory's path holds a colon, which a git ceiling cannot name, and git finds a repository above it: no directory there is in no repository"
fi
git -c init.defaultBranch=main init -q "$work/corrupt"
printf 'one\n' >"$work/corrupt/a"
git -C "$work/corrupt" add a
printf 'not an index\n' >"$work/corrupt/.git/index"
copy corrupt corrupt-copy
refused corrupt-copy "an index git cannot read" "fatal: " "copy-tree: git could not list the files"

# git lists no file that exists: a repository with no file, and one whose
# only file is tracked and deleted.
git -c init.defaultBranch=main init -q "$work/empty"
copy empty empty-copy
refused empty-copy "a repository with no file" "copy-tree: git lists no file to copy"
git -c init.defaultBranch=main init -q "$work/deleted"
printf 'gone\n' >"$work/deleted/a"
git -C "$work/deleted" add a
rm "$work/deleted/a"
copy deleted deleted-copy
refused deleted-copy "a repository whose one file is deleted" "copy-tree: git lists no file to copy"

# ---------------------------------------------------------- the test itself
# This test under what its caller's environment can hold. It runs
# again, --cases-only, started in a scratch caller's repository: a main
# checkout and a linked worktree of it, each with a change staged on top of
# the one commit. Each run has to pass and leave that repository as it was.
if [ "$cases_only" = no ]; then
  echo "=== ci/copy-tree-check.sh under its caller's variables ==="
  caller=$work/caller
  linked=$work/caller-linked
  git -c init.defaultBranch=main init -q "$caller"
  printf 'one\n' >"$caller/kept"
  git -C "$caller" add kept
  git -C "$caller" -c user.name=copy-tree-check -c user.email=copy-tree-check@invalid commit -qm kept
  git -C "$caller" worktree add -q -b linked "$linked"
  for dir in "$caller" "$linked"; do
    printf 'staged\n' >"$dir/staged"
    git -C "$dir" add staged
  done

  # caller_state: the caller's two indexes, its branches, its worktrees with
  # their HEADs, and its configuration.
  caller_state() {
    git -C "$caller" ls-files -s
    git -C "$linked" ls-files -s
    git -C "$caller" for-each-ref
    git -C "$caller" worktree list --porcelain
    cat "$caller/.git/config"
  }

  # under WHAT DIR [VAR=VALUE...]: this test, --cases-only, started in DIR
  # with the VARs in its environment. PASS when it exits 0, having run its
  # cases, and the caller's repository is as it was. A git that fails in
  # caller_state is part of the state compared, not the end of this test.
  # With want_plain set to checked or skipped, the run also has to have
  # made, or skipped, its case of a directory in no repository: its PASS
  # line, or its SKIP line.
  want_plain=
  under() {
    _what=$1 _dir=$2
    shift 2
    _before=$(caller_state 2>&1 || :)
    status=0
    (cd "$_dir" && env "$@" sh "$REPO_ROOT/ci/copy-tree-check.sh" --cases-only) >"$work/under.out" 2>&1 || status=$?
    _after=$(caller_state 2>&1 || :)
    _plain="neither made nor skipped"
    ! grep -q '^PASS copy-tree: a directory in no repository: ' "$work/under.out" || _plain=checked
    ! grep -q '^SKIP copy-tree-plain ' "$work/under.out" || _plain=skipped
    if [ "$status" -eq 0 ] && grep -q '^PASS copy-tree: ' "$work/under.out" && [ "$_after" = "$_before" ] \
      && [ "${want_plain:-$_plain}" = "$_plain" ]; then
      pass "copy-tree-check: under $_what: it passes, the caller's repository as it was"
    else
      _changed=
      [ "$_after" = "$_before" ] || _changed=", the caller's repository changed"
      [ "${want_plain:-$_plain}" = "$_plain" ] || _changed="$_changed, its case of a directory in no repository was $_plain"
      fail "copy-tree-check: under $_what: status $status$_changed; its FAIL lines and the end of its output:"
      grep '^FAIL' "$work/under.out" | sed 's/^/       /' || :
      tail -n 8 "$work/under.out" | sed 's/^/       /'
    fi
  }
  # emptied DIR WHAT: FAIL when the run under WHAT left something in DIR,
  # its TMPDIR.
  emptied() {
    left=$(ls -A "$1" | tr '\n' ' ')
    [ -z "$left" ] || fail "copy-tree-check: under $2: it left [$left] in TMPDIR"
  }
  # follows NAME DIR TMP WHAT: whether mktemp -d, started in DIR under
  # TMPDIR=TMP, makes its directory in TMP: where the two resolve, as the
  # nested run resolves its scratch directory, whatever text names them.
  # Each run below under a TMPDIR of its own takes its scratch directory
  # there, and what it is about lies in that directory's path. A mktemp that
  # makes it elsewhere (macOS's looks elsewhere first) gives the run a path
  # without it: the run then reaches nothing, and the one in a repository
  # whose path holds a colon fails. Such a run is not made: SKIP
  # copy-tree-check-NAME, and FAIL under --need-gnu-tar, as the cases of a
  # relative TMPDIR above say. A mktemp that makes no directory there
  # is the run's failure, and the run is made. The line names the paths
  # with oneline, so a newline in one cannot split it. $mktemp is the
  # mktemp it asks, the one on PATH that the nested run gets; the test of
  # follows below gives it stand-ins.
  mktemp=mktemp
  follows() {
    _made=$(cd "$2" && TMPDIR=$3 "$mktemp" -d 2>/dev/null) || _made=
    [ -n "$_made" ] || return 0
    # A relative name is looked up from DIR, not in CDPATH: ci/lib.sh
    # unsets it.
    _in=$(cd "$2" && cd -P -- "$_made/.." && pwd -P) || _in=
    _tmp=$(cd "$2" && cd -P -- "$3" && pwd -P) || _tmp=
    (cd "$2" && rmdir -- "$_made")
    [ -z "$_in" ] || [ "$_in" != "$_tmp" ] || return 0
    _why="mktemp -d under TMPDIR=$(oneline "$3") made [$(oneline "$_made")], which is not in that directory: the run would not reach what it is about"
    if [ "$need_gnu_tar" = yes ]; then
      fail "copy-tree-check: under $4: $_why"
    else
      skip "copy-tree-check-$1" "$_why"
    fi
    return 1
  }
  # follows itself, with stand-ins of mktemp -d that make their directory
  # themselves: one that makes it elsewhere than TMPDIR, beside itself; one
  # that makes it two levels above TMPDIR and names it by TMPDIR's text and
  # ..; and one that makes it in TMPDIR and names it by another text, with
  # the last component of TMPDIR's path after a /./. The first two
  # have to say SKIP, and FAIL under --need-gnu-tar, in one line although
  # TMPDIR's name, and so the second's directory, has a newline; the third
  # says nothing.
  # This host's mktemp is asked by the runs below. Each is asked in a
  # subshell, which keeps a FAIL it prints out of this test's count, without
  # colours, and nothing may be left behind.
  mkdir -p "$work/mk/made" "$work/mk/a/b/$odd"
  cat >"$work/mk/elsewhere" <<'EOF'
#!/bin/sh
mkdir "${0%/*}/made/tmp.$$" && printf '%s\n' "${0%/*}/made/tmp.$$"
EOF
  cat >"$work/mk/updown" <<'EOF'
#!/bin/sh
mkdir "$TMPDIR/../../tmp.$$" && printf '%s\n' "$TMPDIR/../../tmp.$$"
EOF
  cat >"$work/mk/respelled" <<'EOF'
#!/bin/sh
mkdir "$TMPDIR/tmp.$$" && printf '%s/./%s/%s\n' "${TMPDIR%/*}" "${TMPDIR##*/}" "tmp.$$"
EOF
  chmod +x "$work/mk/elsewhere" "$work/mk/updown" "$work/mk/respelled"
  for _case in elsewhere:no:1:SKIP elsewhere:yes:1:FAIL updown:no:1:SKIP updown:yes:1:FAIL \
    respelled:no:0: respelled:yes:0:; do
    _mk=${_case%%:*} _rest=${_case#*:}
    _gnu=${_rest%%:*} _rest=${_rest#*:}
    _want=${_rest%%:*} _says=${_rest#*:}
    _st=0
    # shellcheck disable=SC2034 # the colours that skip and fail print (ci/lib.sh)
    _out=$(mktemp=$work/mk/$_mk need_gnu_tar=$_gnu RED='' YELLOW='' NC='' && follows probe "$work" "$work/mk/a/b/$odd" "the test of follows") || _st=$?
    _left=$(cd "$work/mk" && find made a -mindepth 1 ! -path a/b ! -path "a/b/$odd" | tr '\n' ' ')
    case $_says in
      SKIP) _ok="SKIP copy-tree-check-probe mktemp -d under TMPDIR=" ;;
      FAIL) _ok="FAIL copy-tree-check: under the test of follows: mktemp -d under TMPDIR=" ;;
      *) _ok= ;;
    esac
    if [ "$_st" -eq "$_want" ] && [ -z "$_left" ] && {
      { [ -z "$_ok" ] && [ -z "$_out" ]; } || { [ -n "$_ok" ] && [ "$(printf '%s\n' "$_out" | wc -l)" -eq 1 ] && case $_out in "$_ok"*) true ;; *) false ;; esac; }
    }; then
      pass "copy-tree-check: follows under the mktemp $_mk, need_gnu_tar=$_gnu: status $_want${_says:+, one $_says line}, nothing left"
    else
      fail "copy-tree-check: follows under the mktemp $_mk, need_gnu_tar=$_gnu: status $_st where $_want is expected, it printed [$(printf '%s' "$_out" | tr '\n' ' ' | cut -c1-200)], it left [$_left]"
    fi
  done

  # What git gives a pre-commit hook: in a linked worktree, in a main
  # checkout under git commit -a (there the index's lock file), and in a
  # main checkout under git commit.
  gitdir=$(git -C "$linked" rev-parse --absolute-git-dir)
  under "a linked worktree's hook variables, GIT_DIR and GIT_INDEX_FILE" "$linked" \
    GIT_DIR="$gitdir" GIT_INDEX_FILE="$gitdir/index"
  under "an absolute GIT_INDEX_FILE, as under git commit -a" "$caller" GIT_INDEX_FILE="$caller/.git/index"
  under "GIT_INDEX_FILE=.git/index, as under git commit in a main checkout" "$caller" GIT_INDEX_FILE=.git/index

  # A template directory whose pre-commit hook fails: git init would copy the
  # hook into each scratch repository, where the fixtures' commits run it.
  mkdir -p "$work/template/hooks"
  printf '#!/bin/sh\necho "the pre-commit hook of GIT_TEMPLATE_DIR, failing as ci/copy-tree-check.sh asks" >&2\nexit 1\n' \
    >"$work/template/hooks/pre-commit"
  chmod +x "$work/template/hooks/pre-commit"
  under "a GIT_TEMPLATE_DIR whose pre-commit hook fails" "$caller" GIT_TEMPLATE_DIR="$work/template"
  # The same in a UTF-8 locale, with a template directory whose name ends in
  # a byte that is no UTF-8 (0xff): sed's . does not match that byte there,
  # and the variable has to go all the same. The run shows that only where
  # sed and the locale are so, and where the file system takes such a name.
  ff=$(printf '\377')
  if [ "$(printf 'a\377\n' | LC_ALL=C.UTF-8 sed 's/.*//' | wc -c | tr -d ' ')" -ne 2 ]; then
    skip copy-tree-check-utf8 "in this host's C.UTF-8 locale, or for want of one, sed's . matches a byte that is no UTF-8, as in the C locale: a run there shows nothing"
  elif ! cp -R "$work/template" "$work/template$ff" 2>/dev/null; then
    skip copy-tree-check-utf8 "the scratch directory's file system takes no name that ends in a byte that is no UTF-8"
  else
    under "a UTF-8 locale and a GIT_TEMPLATE_DIR whose path ends in a byte that is no UTF-8" "$caller" \
      LC_ALL=C.UTF-8 GIT_TEMPLATE_DIR="$work/template$ff"
  fi

  # A relative TMPDIR, inside the caller's main checkout: the scratch
  # directory has a repository above it, which only an absolute ceiling
  # keeps git from finding.
  mkdir "$caller/tmp"
  if follows tmp "$caller" tmp "a relative TMPDIR"; then
    under "a relative TMPDIR" "$caller" TMPDIR=tmp
    emptied "$caller/tmp" "a relative TMPDIR"
  fi
  # A relative TMPDIR whose text names another directory than the kernel
  # finds: link/.. is $work/elsewhere to the kernel, which follows the link,
  # and the caller's main checkout to the shell's cd, which takes .. by the
  # text. Only $work/elsewhere has a directory named scratch.
  mkdir -p "$work/elsewhere/nested" "$work/elsewhere/scratch"
  ln -s "$work/elsewhere/nested" "$caller/link"
  if follows link "$caller" link/../scratch "a relative TMPDIR through a symbolic link and .."; then
    under "a relative TMPDIR through a symbolic link and .." "$caller" TMPDIR=link/../scratch
    emptied "$work/elsewhere/scratch" "a relative TMPDIR through a symbolic link and .."
  fi
  # A TMPDIR whose path holds a colon, which neither PATH nor a git ceiling
  # can name, in the caller's main checkout: the stand-ins are found, and the
  # ceiling above the colon keeps git from the caller's repository, so the
  # case of a directory in no repository is made. That much is only seen
  # where this test's own scratch directory has no colon in its path.
  mkdir "$caller/co:lon"
  if follows colon "$caller" "$caller/co:lon" "a TMPDIR whose path holds a colon"; then
    case $work in *:*) ;; *) want_plain=checked ;; esac
    under "a TMPDIR whose path holds a colon" "$caller" TMPDIR="$caller/co:lon"
    want_plain=
    emptied "$caller/co:lon" "a TMPDIR whose path holds a colon"
  fi
  # The same in a repository whose own path holds the colon, which no
  # ceiling hides: that one case says SKIP, and the rest pass.
  git -c init.defaultBranch=main init -q "$work/re:po"
  mkdir "$work/re:po/tmp"
  if follows repo-colon "$caller" "$work/re:po/tmp" "a TMPDIR in a repository whose path holds a colon"; then
    want_plain=skipped
    under "a TMPDIR in a repository whose path holds a colon" "$caller" TMPDIR="$work/re:po/tmp"
    want_plain=
    emptied "$work/re:po/tmp" "a TMPDIR in a repository whose path holds a colon"
  fi
  # A TMPDIR whose path holds the words of the options that the stand-in
  # tars look for: those of the tar that is not GNU tar, and the -xf on which
  # the failing tar fails to unpack. The paths of the DESTs and scratch
  # archives of every case that keeps this TMPDIR, tar failing to unpack
  # among them, then hold them too, and each stand-in has to tell an
  # argument from a part of one.
  opts="$work/an --force-local --version -xf option"
  mkdir "$opts"
  if follows options "$caller" "$opts" "a TMPDIR whose path holds the words of options"; then
    under "a TMPDIR whose path holds the words of options" "$caller" TMPDIR="$opts"
    emptied "$opts" "a TMPDIR whose path holds the words of options"
  fi

  # tar's variables: an option tar refuses, with which even tar --version
  # fails, and the two that the stand-in tar reads.
  under "tar's variables: a TAR_OPTIONS tar refuses, and the stand-in tar's TAR_FAILS and TAR_SIGNALS" "$caller" \
    TAR_OPTIONS=--no-such-option TAR_FAILS=-cf TAR_SIGNALS=TERM

  # git and tar found through a relative PATH entry, at a path that holds an
  # apostrophe: the stand-ins have to name this host's tools from the
  # directories the cases change to, and without their text ending there.
  mkdir "$caller/it's"
  for tool in git tar; do
    ln -s "$(real "$tool")" "$caller/it's/$tool"
  done
  under "git and tar found through a relative PATH entry, at a path with an apostrophe" "$caller" PATH="it's:$PATH"

  # stopped WHAT TOOL SAYS NEEDS: PASS when the run in $work/under.out
  # exited with status 1 and one FAIL line, which begins with "the stand-in",
  # SAYS (a fixed string) on that line, and made no case NEEDS, the first
  # that needs the stand-in TOOL. The line names paths with oneline,
  # so a newline in the scratch directory's path cannot split it.
  stopped() {
    _fails=$(grep -c '^FAIL' "$work/under.out" || :)
    if [ "$status" -eq 1 ] && [ "$_fails" -eq 1 ] && grep '^FAIL the stand-in ' "$work/under.out" | grep -qF -- "$3" \
      && ! grep -qF -- "PASS copy-tree: $4" "$work/under.out"; then
      pass "copy-tree-check: $1: it stops at the stand-in $2, before a case that needs it"
    else
      fail "copy-tree-check: $1: status $status, $_fails FAIL lines, where 1 and the stand-in $2's alone are expected; the end of its output:"
      tail -n 8 "$work/under.out" | sed 's/^/       /'
    fi
  }
  # An sh first on PATH that drops the entry ../$CT_HIDE of PATH, where the
  # cases put a stand-in, and starts the first sh after itself on PATH that
  # can be started, as blind_sh (ci/lib.sh) does: the shell this test runs
  # in finds that stand-in, and the sh that runs copy-tree.sh does not. Each
  # run stops where the test asks sh for that stand-in; the cases before it
  # pass. Its directory goes on PATH by its absolute path, which a colon
  # would split, and env starts the run: a shell's own lookup passes over an
  # entry with %builtin in it.
  mkdir "$work/relblind"
  cat >"$work/relblind/sh" <<'EOF'
#!/bin/sh
_all=$PATH: _kept= _after= _past=
while [ -n "$_all" ]; do
  _d=${_all%%:*} _all=${_all#*:}
  [ "$_d" != "../${CT_HIDE:?}" ] || continue
  _kept=$_kept$_d:
  if [ "$_d" = "${0%/*}" ]; then
    _past=yes
  elif [ -n "$_past" ]; then
    _after=$_after$_d:
  fi
done
PATH=${_kept%:}
while [ -n "$_after" ]; do
  _d=${_after%%:*} _after=${_after#*:}
  "${_d:-.}/sh" -c : >/dev/null 2>&1 </dev/null || continue
  exec "${_d:-.}/sh" "$@"
done
exit 127
EOF
  chmod +x "$work/relblind/sh"
  # Where $work's path holds a colon, the caller's TMPDIR may still lead to
  # it by one without.
  blind=$work/relblind
  case $blind in
    *:*)
      case $given_tmp/${work##*/} in
        /*) [ "$(cd "$given_tmp/${work##*/}" 2>/dev/null && pwd -P)" != "$work" ] || blind=$given_tmp/${work##*/}/relblind ;;
      esac
      ;;
  esac
  case $blind in
    *:*) skip copy-tree-check-blind "the scratch directory's path holds a colon, so the directory of the sh that does not find the stand-ins cannot be an entry of PATH" ;;
    *)
      # hidden DIR TOOL NEEDS: the run with ../DIR hidden from sh.
      hidden() {
        status=0
        (cd "$caller" && env CT_HIDE="$1" PATH="$blind:$PATH" sh "$REPO_ROOT/ci/copy-tree-check.sh" --cases-only) >"$work/under.out" 2>&1 || status=$?
        stopped "an sh that does not find ../$1 on PATH" "$2" "the stand-in $2 is not the one that sh finds on PATH" "$3"
      }
      hidden gitbin git "git failing"
      hidden othertar tar "TMPDIR=tmp:ci and a tar that is not GNU tar"
      hidden bin tar "tar failing to archive"
      ;;
  esac
  # TMPDIR on a filesystem mounted noexec (noexec_dir, ci/lib.sh), where no
  # stand-in runs: the run stops at the first one, the stand-in git, when it
  # is started by its path. Where /proc/mounts names no such filesystem that
  # this user can write to, the run is not made and a SKIP line says so.
  # Each line of /proc/mounts is tried on its own, until a filesystem whose
  # links resolve: one also mounted nosymfollow stops the run at the link
  # check, before the stand-ins.
  noexec=
  if [ -r /proc/mounts ]; then
    while IFS= read -r _line; do
      printf '%s\n' "$_line" >"$work/mount"
      noexec=$(noexec_dir "$work/mount") || { noexec=; continue; }
      if { ln -s . "$noexec/link" && [ -d "$noexec/link/." ]; } 2>/dev/null; then
        rm -f "$noexec/link"
        break
      fi
      rm -rf "$noexec"
      noexec=
    done </proc/mounts
  fi
  if [ -n "$noexec" ] && ! follows noexec "$caller" "$noexec" "a TMPDIR on a filesystem mounted noexec"; then
    :
  elif [ -n "$noexec" ]; then
    status=0
    (cd "$caller" && TMPDIR=$noexec sh "$REPO_ROOT/ci/copy-tree-check.sh" --cases-only) >"$work/under.out" 2>&1 || status=$?
    stopped "a TMPDIR on a filesystem mounted noexec" git "/gitbin/git does not run: " "git failing"
    emptied "$noexec" "a TMPDIR on a filesystem mounted noexec"
  else
    skip copy-tree-check-noexec "no filesystem mounted noexec here whose mount point the test can write to and whose links resolve (/proc/mounts), so the run on one was not made"
  fi
fi

finish
