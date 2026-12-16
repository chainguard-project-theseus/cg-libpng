# shellcheck shell=sh
# shellcheck disable=SC2154 # ref_lib is the caller's
# ci/fence.sh: the fence around a consumer run. Sourced by ci/consumers.sh,
# never run, after ci/lib.sh; the caller sets ref_lib, the reference
# library's absolute path (Wolfi's, /usr/lib/libpng16.so.16).
#
# A consumer test counts only if the consumer ran on cg-libpng's library.
# LD_LIBRARY_PATH does not make it so: Wolfi's libpng is installed in
# the same environment, since the consumers depend on it, and a process with
# a cleaned environment, an RPATH ahead of LD_LIBRARY_PATH or a path of its
# own loads the original and passes.
#
# So a run happens in a mount and pid namespace of its own (bwrap) in which
# the reference library, at the path it is installed under, is bind-mounted
# over by a tripwire: a library with the same SONAME and a function for each
# symbol the reference exports, so that a program links against it and the
# loader loads it. Its constructor appends the process (pid, executable,
# command line) to the record file and exits FENCE_STATUS before main runs.
# A process that reaches the original cannot run on it, and the run fails on
# the record, whatever the consumer's test runner made of its child's death.
# The namespace ends with the run, and every process left in it with it;
# nothing outside it sees the tripwire, and there is nothing to restore.
#
# The fence hides paths, not contents: a consumer that bundles its own copy
# of the original, or links one statically from elsewhere, is not caught
# (tests/consumers/README.md says how a run.sh rules that out).
#
# Before the runs, ci/consumers.sh proves the fence once (fence_probe): a
# program that needs libpng16.so.16, run inside it with an empty environment
# (but for PWD), must trip.

# The exit status of a process the tripwire stopped.
FENCE_STATUS=86

# fence_missing: print what a fence needs that is not here, or nothing.
fence_missing() {
  if [ ! -e "$ref_lib" ]; then
    echo "$ref_lib is not installed (libpng)"
  elif ! command -v bwrap >/dev/null 2>&1; then
    echo "bwrap is not installed (bubblewrap)"
  elif ! command -v cc >/dev/null 2>&1; then
    echo "cc is not installed (build-base)"
  fi
}

# fence_files: the shared libraries the fence hides, one a line: the
# reference library, resolved, so every link to it is covered.
fence_files() {
  readlink -f "$ref_lib"
}

# fence_archives: the static archives the fence hides: the one beside the
# reference library, resolved, if its -dev package ships one.
fence_archives() {
  _archive=$(dirname "$ref_lib")/${LINKNAME%.so}.a
  [ ! -e "$_archive" ] || readlink -f "$_archive"
}

# fence_build DIR: make DIR afresh with the tripwire (DIR/$SONAME and
# DIR/tripwire.a), the record file DIR/tripped (world-writable, so a process
# that changed its user records too) and the probe, with its link DIR/ref
# to the reference library's directory. The status is whether everything
# built.
fence_build() {
  rm -rf "$1"
  mkdir -p "$1"
  _dir=$(cd "$1" && pwd)
  case $_dir in
    *[\"\\]* | *"
"*)
      echo "fence: $_dir holds a quote, a backslash or a newline" >&2
      return 1 ;;
  esac
  : > "$_dir/tripped"
  chmod 666 "$_dir/tripped"
  {
    cat << 'EOF'
/* The fence's tripwire (ci/fence.sh): it stands in for the reference
   library, at the paths the fence hides, during a consumer run. */
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>
EOF
    printf '#define TRIP_LOG "%s/tripped"\n' "$_dir"
    printf '#define TRIP_STATUS %s\n' "$FENCE_STATUS"
    cat << 'EOF'
__attribute__((constructor)) static void fence_trip(void) {
  char exe[1024], cmd[1024], line[4096];
  ssize_t n = readlink("/proc/self/exe", exe, sizeof exe - 1);
  exe[n < 0 ? 0 : n] = 0;
  ssize_t m = 0;
  int fd = open("/proc/self/cmdline", O_RDONLY | O_CLOEXEC);
  if (fd >= 0) {
    m = read(fd, cmd, sizeof cmd - 1);
    close(fd);
  }
  if (m < 0) m = 0;
  for (ssize_t i = 0; i < m; i++)
    if (cmd[i] == 0) cmd[i] = ' ';
  cmd[m] = 0;
  int len = snprintf(line, sizeof line, "pid %ld exe %s cmdline %s\n", (long)getpid(), exe, cmd);
  if (len < 0) len = 0;
  if ((size_t)len >= sizeof line) len = sizeof line - 1;
  fd = open(TRIP_LOG, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0666);
  if (fd >= 0) {
    (void)!write(fd, line, (size_t)len);
    close(fd);
  }
  static const char msg[] = "consumers fence: this process loaded the reference library, not the one under test: ";
  (void)!write(2, msg, sizeof msg - 1);
  (void)!write(2, line, (size_t)len);
  _exit(TRIP_STATUS);
}
EOF
  } > "$_dir/tripwire.c"
  # Every export as a function, data symbols included, in a file of its own
  # that includes nothing, so no name clashes with a declaration. That only
  # has to satisfy the linker and the loader: the constructor exits before
  # anything could call or read one. The names the linker itself defines are
  # left out.
  exports_of "$ref_lib" | awk '
    /^[A-Za-z_][A-Za-z0-9_]*$/ && !/^(_init|_fini|_edata|_end|__bss_start|__data_start)$/ {
      printf "void %s(void) {}\n", $1
    }' > "$_dir/stubs.c"
  cc -shared -fPIC -O1 -w -Wl,-soname,"$SONAME" -o "$_dir/$SONAME" "$_dir/tripwire.c" "$_dir/stubs.c" || return 1
  # The static archive's tripwire: one member with every export and the
  # constructor, so a program linked with the archive pulls it in.
  cc -c -fPIC -O1 -w -o "$_dir/tripwire.o" "$_dir/tripwire.c" || return 1
  cc -c -fPIC -O1 -w -o "$_dir/stubs.o" "$_dir/stubs.c" || return 1
  ld -r -o "$_dir/member.o" "$_dir/tripwire.o" "$_dir/stubs.o" || return 1
  ar rcs "$_dir/tripwire.a" "$_dir/member.o" || return 1
  # The probe: needs the reference library by its SONAME, and finds it where
  # it is installed, through DIR/ref, a link to that directory: the probe's
  # search path is $ORIGIN/ref, where the loader puts the probe's own
  # directory for $ORIGIN. The directory's name is not written there, since
  # not every name can be: a comma in it ends the -Wl option that carries
  # it, and a colon ends the search path's entry. The link names the
  # directory as ref_lib does, an absolute path, so the system takes both
  # for the same place, through any link and ".." in the name.
  printf 'int main(void) { return 0; }\n' > "$_dir/probe.c"
  ln -s "$(dirname "$ref_lib")" "$_dir/ref" || return 1
  # shellcheck disable=SC2016 # $ORIGIN is the loader's
  cc -o "$_dir/probe" "$_dir/probe.c" -Wl,--no-as-needed "$ref_lib" \
    -Xlinker -rpath -Xlinker '$ORIGIN/ref' || return 1
}

# fence_exec [--clearenv] DIR COMMAND...: exec COMMAND under bwrap, in a
# mount and pid namespace where each of fence_files is DIR's tripwire and
# each of fence_archives its static archive. The rest of the file system,
# /dev included, is the caller's. With --clearenv, bwrap empties COMMAND's
# environment, but for PWD, which bwrap sets (bubblewrap 0.5.0 or later).
fence_exec() {
  _clearenv=
  if [ "$1" = --clearenv ]; then
    _clearenv=yes
    shift
  fi
  _trip=$(cd "$1" && pwd)
  shift
  _k=$#
  # --unshare-pid: the namespace ends with COMMAND, and every process COMMAND
  # left behind with it, so none runs on after the record is read. --proc
  # /proc: a /proc whose pids are the namespace's.
  set -- "$@" bwrap --dev-bind / / --unshare-pid --proc /proc --die-with-parent
  [ -z "$_clearenv" ] || set -- "$@" --clearenv
  _files=$(fence_files)
  _archives=$(fence_archives)
  _ifs=$IFS
  IFS='
'
  set -f
  for _f in $_files; do
    set -- "$@" --bind "$_trip/$SONAME" "$_f"
  done
  for _f in $_archives; do
    set -- "$@" --bind "$_trip/tripwire.a" "$_f"
  done
  set +f
  IFS=$_ifs
  set -- "$@" --
  # rotate COMMAND... behind bwrap's arguments
  while [ "$_k" -gt 0 ]; do
    set -- "$@" "$1"
    shift
    _k=$((_k - 1))
  done
  exec "$@"
}

# fence_probe DIR: prove the fence built in DIR. Prints why it does not
# hold, or nothing; the record file is empty afterwards.
fence_probe() {
  _dir=$(cd "$1" && pwd)
  _rc=0
  # bwrap empties the probe's environment and starts the probe by its
  # absolute path, with nothing between them inside the namespace.
  # Not through env -i: env reads its arguments up to the command's name
  # as NAME=VALUE wherever they have a =, so a probe whose path has one
  # would be taken for one more variable, and env would start nothing and
  # exit 0; and env itself would be looked up inside the namespace. Not
  # through a shell that becomes the probe, as ci/sanitize.sh does: a
  # shell that links the reference library would trip before the probe.
  (fence_exec --clearenv "$_dir" "$_dir/probe") > "$_dir/probe.log" 2>&1 || _rc=$?
  if [ "$_rc" != "$FENCE_STATUS" ]; then
    echo "the fence did not stop a process with an empty environment from loading $ref_lib: exit $_rc, not $FENCE_STATUS ($(head -c 300 "$_dir/probe.log" | tr '\n' ' '))"
  elif [ "$(wc -l < "$_dir/tripped" | tr -d ' ')" != 1 ] ||
    ! grep -qF "exe $_dir/probe " "$_dir/tripped"; then
    echo "the fence's probe left no record of itself in $_dir/tripped"
  fi
  : > "$_dir/tripped"
}
