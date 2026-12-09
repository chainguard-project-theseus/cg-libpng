#!/bin/sh
# ci/copy-tree-check.sh [--need-gnu-tar]: scripts/copy-tree.sh on scratch
# repositories: what it copies from a linked worktree, and that it stops
# with status 1 and its own line on stderr when git cannot list the files,
# when git lists none that exists, or when tar fails, having copied nothing
# (#6); that its scratch directory is neither copied, with TMPDIR inside the
# tree, nor left behind by an interrupt.
#
# Needs git and GNU tar, as scripts/copy-tree.sh does, and runs it with the
# sh on PATH, as its callers do. Everything it makes is in one temporary
# directory, removed at the end, and git there reads no configuration or
# ignore file of this host's or user's. The copy-tree check
# (.chainguard/ci/lint.yaml) and make lint run it. Where tar is not GNU tar
# (busybox's, which scripts/copy-tree.sh cannot use) it prints SKIP and
# exits 0, unless --need-gnu-tar is given, as the check gives it, which
# installs GNU tar. A signal ignored when this script started cannot be
# trapped, so its interrupt case prints a SKIP line naming the cause.
#
# Customize: nothing here.
set -eu

. "$(dirname "$0")/lib.sh"

need_gnu_tar=no
case ${1-} in
  --need-gnu-tar) need_gnu_tar=yes ;;
  "") ;;
  *) echo "usage: $0 [--need-gnu-tar]" >&2; exit 2 ;;
esac

echo "=== scripts/copy-tree.sh on scratch repositories ==="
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

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# git sees the scratch repositories only: no system or global configuration
# and no default ignore file ($XDG_CONFIG_HOME/git/ignore, else
# ~/.config/git/ignore), either of which would change what --exclude-standard
# leaves out; no repository above $work; untranslated messages.
HOME=$work XDG_CONFIG_HOME=$work/.config GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
GIT_CEILING_DIRECTORIES=$work LC_ALL=C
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

# A tar first on PATH, for the cases below: it fails when its arguments hold
# the word TAR_FAILS, sends the signal TAR_SIGNALS to the shell that runs it
# when it archives, and otherwise runs this host's tar.
mkdir "$work/bin"
{
  echo '#!/bin/sh'
  printf "real_tar='%s'\n" "$(command -v tar)"
  cat <<'EOF'
args=" $* "
if [ -n "${TAR_FAILS:-}" ]; then
  case $args in *" $TAR_FAILS "*) echo "tar: failing on $TAR_FAILS, as ci/copy-tree-check.sh asks" >&2; exit 2 ;; esac
fi
if [ -n "${TAR_SIGNALS:-}" ]; then
  case $args in *" -cf "*) kill -s "$TAR_SIGNALS" "$PPID" ;; esac
fi
exec "$real_tar" "$@"
EOF
} >"$work/bin/tar"
chmod +x "$work/bin/tar"

# tar fails, first when archiving, then when unpacking.
copy linked tar-archive PATH="$work/bin:$PATH" TAR_FAILS=-cf
refused tar-archive "tar failing to archive" "failing on -cf" "copy-tree: tar could not archive"
copy linked tar-unpack PATH="$work/bin:$PATH" TAR_FAILS=-xf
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
  copy one "signal-$name" PATH="$work/bin:$PATH" TAR_SIGNALS="$name" TMPDIR="$work/scratch-$name"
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
copy plain plain-copy
refused plain-copy "a directory in no repository" "fatal: " "copy-tree: git could not list the files"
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

finish
