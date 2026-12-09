#!/bin/sh
# tests/consumers/vips/run.sh: libvips on each corpus file: vips copy to a
# .v file, vips pngsave of it, and vipsheader -a of the PNG (README.md).
# vips's warnings carry its process id and the time of day,
#   (vips:1234): VIPS-WARNING **: 16:19:43.494: not enough data
# so vipsq removes both from a command's output, and keeps its status
# (the status goes through .status, which it removes).
LIB_REPO_ROOT=$REPO_ROOT
# shellcheck source=ci/lib.sh
. "$REPO_ROOT/ci/lib.sh"
# shellcheck source=tests/consumers/common/workload.sh
. "$REPO_ROOT/tests/consumers/common/workload.sh"

elves() { ls /usr/lib/libvips.so.42.*; }

# vipsq ID SED PROGRAM ARGS...: cmd, with the pid and the time removed from
# the output, and the lines SED (a sed script, possibly empty) deletes.
vipsq() {
  _id=$1
  _sed=$2
  shift 2
  cmd "$_id" sh -c '
    sed_script=$1
    shift
    { "$@" 2>&1; echo $? >.status; } |
      sed -e "s/([a-z]*:[0-9]*)/(vips)/" \
        -e "s/[0-9][0-9]:[0-9][0-9]:[0-9][0-9]\.[0-9]*: //" -e "$sed_script"
    rc=$(cat .status)
    rm -f .status
    exit "$rc"' sh "$_sed" "$@"
}

work() {
  vipsq copy '' vips copy in.png out.v
  [ ! -s out.v ] || vipsq save '' vips pngsave out.v out.png
  [ ! -s out.png ] || vipsq header '/^filename:/d;/^vips-loader:/d' vipsheader -a out.png
}

consumer_run
