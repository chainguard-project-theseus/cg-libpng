#!/bin/sh
# scripts/copy-tree.sh DEST: copy this worktree's files to the empty directory
# DEST: the tracked and untracked files, without ignored ones or history, and
# make DEST a git checkout of its own. A linked worktree's .git is a file
# pointing elsewhere, so the copy works where that repository is out of
# reach. ci/melange.sh builds the package from a copy, so that nothing
# ignored reaches it.
#
# Each step runs on its own, so that its status counts: in a pipeline only
# the last command's does, and a listing git could not make would give an
# empty copy and status 0 (#6). set -o pipefail is no way out: the sh of
# Debian 12 and Ubuntu 24.04 (dash) refuses it. The script stops with
# status 1, and a line on stderr after whatever the failing tool said, when
# git cannot list the files (no repository, a linked worktree whose
# repository is gone, an index it cannot read, a repository it refuses for
# its owner), when it lists none that exists, or when tar fails. Nothing is
# copied when the listing fails or lists nothing.
#
# The steps keep their files in a scratch directory under TMPDIR, which the
# EXIT trap removes. A HUP, INT or TERM stops the script through that trap,
# with 128 plus the signal's number, since dash and busybox sh run no EXIT
# trap when a signal kills them; a signal ignored when the script started
# stays ignored. A KILL leaves the directory behind, and so does a QUIT
# under dash (bash and busybox sh ignore QUIT).
#
# Needs git and GNU tar (busybox tar has no --null). ci/copy-tree-check.sh
# tests it: the copy-tree check (.chainguard/ci/lint.yaml) and make lint run
# that.
set -eu

[ $# -eq 1 ] && [ -d "$1" ] || { echo "usage: $0 DEST (an existing directory)" >&2; exit 2; }
dest=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
fail() { echo "copy-tree: $*" >&2; exit 1; }

# The scratch directory is left out of the listing: with TMPDIR inside the
# worktree it is an untracked directory there.
git ls-files -z --cached --others --exclude-standard --exclude="${tmp##*/}" >"$tmp/listed" \
  || fail "git could not list the files of $(pwd); nothing copied"
# The listed files that exist: git also lists a tracked file deleted from the
# worktree. A missing file must not be the loop's last status, which xargs
# would turn into a failure.
# shellcheck disable=SC2016 # expanded by the inner sh
xargs -0 sh -c 'for f; do [ ! -e "$f" ] || printf "%s\0" "$f"; done' sh <"$tmp/listed" >"$tmp/files" \
  || fail "could not check which listed files exist"
[ -s "$tmp/files" ] || fail "git lists no file to copy in $(pwd); nothing copied"
tar --null -T "$tmp/files" -cf "$tmp/tree.tar" || fail "tar could not archive the files of $(pwd)"
tar -xf "$tmp/tree.tar" -C "$dest" || fail "tar could not unpack the files into $dest"
git -C "$dest" init -q || fail "git could not make $dest a checkout"
