#!/bin/sh
# bench/unkchunks/cg.sh [CASE...]: the instruction counts of one png_read_info of each CASE (many_large, few_small or one_huge; default few_small) under callgrind, the port and Wolfi's libpng on the same bytes: the program total and the memset, memcpy and memmove lines of callgrind_annotate. The profiles are left in target/callgrind-out/cg.<port|ref>.<case>.out.
# Run it on Linux, or in a Linux container with the repository mounted (`make run CMD='sh bench/unkchunks/cg.sh'`): it builds the port with scripts/build.sh, and needs cc, valgrind and valgrind-scripts (installed with apk when missing) and Wolfi's libpng and libpng-dev.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
# lib.sh finds the repository from $0, which lies two levels down here.
LIB_REPO_ROOT=$(cd "$here/../.." && pwd)
export LIB_REPO_ROOT
. "$LIB_REPO_ROOT/ci/lib.sh"

[ $# -gt 0 ] || set -- few_small
ref_lib=/usr/lib/$SONAME
[ -f "$ref_lib" ] || { echo "FAIL bench/unkchunks/cg.sh: $ref_lib not installed (libpng)"; exit 1; }
command -v callgrind_annotate > /dev/null || apk add valgrind valgrind-scripts > /dev/null
command -v valgrind > /dev/null && command -v callgrind_annotate > /dev/null || { echo "FAIL bench/unkchunks/cg.sh: no valgrind or callgrind_annotate"; exit 1; }

w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cc -O2 -o "$w/gen" "$here/gen.c"
"$w/gen" "$w"
sh "$REPO_ROOT/scripts/build.sh" > /dev/null
mkdir "$w/lib"
cp -P "$RELEASE_DIR/$SONAME_FULL" "$w/lib/"
for n in $LINK_NAMES; do ln -sf "$SONAME_FULL" "$w/lib/$n"; done
cc -O2 -o "$w/speed-port" "$here/speed.c" -I "$REPO_ROOT/include" -L "$w/lib" -Wl,-rpath,"$w/lib" -Wl,--no-as-needed -l:"$SONAME"
cc -O2 -o "$w/speed-ref" "$here/speed.c" -I "$REPO_ROOT/include" "$ref_lib"
if ! LD_TRACE_LOADED_OBJECTS=1 "$w/speed-port" | grep -q "=> $w/lib/"; then
  echo "FAIL bench/unkchunks/cg.sh: the port's build does not load $w/lib/$SONAME"; exit 1
fi
out=$TARGET_DIR/callgrind-out
mkdir -p "$out"
for c in "$@"; do
  for v in port ref; do
    # Each step's status is read on its own: in a pipeline or an echo argument, a failure would not stop the script.
    res=$("$w/speed-$v" "$w/$c.png" 1) || { echo "FAIL bench/unkchunks/cg.sh: speed-$v failed on $c (no such case?)"; exit 1; }
    echo "== $v $c: $res"
    valgrind --tool=callgrind --error-exitcode=99 --callgrind-out-file="$out/cg.$v.$c.out" "$w/speed-$v" "$w/$c.png" 1 > "$w/vg.log" 2>&1 ||
      { cat "$w/vg.log"; echo "FAIL bench/unkchunks/cg.sh: valgrind failed on $v $c"; exit 1; }
    grep -E "Collected|Process terminating|rror" "$w/vg.log" | head -3 || :
    callgrind_annotate "$out/cg.$v.$c.out" > "$w/annot.txt" || { echo "FAIL bench/unkchunks/cg.sh: callgrind_annotate failed on $v $c"; exit 1; }
    grep -E "PROGRAM TOTALS|memset|memcpy|memmove" "$w/annot.txt" | head -6 || :
  done
done
