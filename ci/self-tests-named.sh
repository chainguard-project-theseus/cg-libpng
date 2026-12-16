#!/bin/sh
# ci/self-tests-named.sh: every gate script's self-test, ci/*-test.sh, is
# run by a check (the lint / self-tests-named check, and `make lint`). A
# self-test runs only where a check in .chainguard/ci/ names it, so one
# that a pull request adds and no check names stays green while it runs
# nowhere. This script finds the self-tests by their names, as
# ci/shellcheck.sh finds the scripts it lints, and fails for each one
# that no check file names.
#
# A check names a self-test when a word of one of its commands (its own
# `cmd` or a step's, read as YAML with yq and its aliases followed) is the
# self-test's path, ci/<name>-test.sh or ./ci/<name>-test.sh, compared as
# a string. The words of a cmd list are its elements, whole; the words of
# a shell script (a cmd given as one string, or the argument after a
# shell's -c option) are split as a shell splits them, quotes and
# comments included, and a shell -c inside a script is read in turn. A
# description, a YAML or shell comment, a part of a longer or quoted
# argument, a word that holds a newline or a line of one, or a file under
# .chainguard/ci/env/ (an environment, not a check) does not count. A
# command that names a self-test without running it (`cat ci/a-test.sh`)
# still counts: the review prompt's "Weakened checks" item covers that.
#
# The published copy of a port leaves .chainguard/ out (its export
# lockfile), so it has no checks; there the script prints SKIP and passes,
# as ci/graduation.sh does.
#
# The self-test at the end plants trees and checks the result on them.
set -eu

. "$(dirname "$0")/lib.sh"

# command_words FILE: every word of the commands in the check file FILE,
# one per line: each check's cmd and each of its steps' cmd, with YAML
# aliases followed (explode), and no other key, so an environment
# variable named cmd is not a command. yq prints each cmd as lines that
# say what they hold (below), and awk splits them into words:
# - the elements of a cmd list are words, whole;
# - a shell script (a cmd that is one string, or the argument after the
#   options of sh, bash, dash or ash when one of them holds c, at the
#   start of a command) is split as a shell splits words: at unquoted
#   whitespace and ; & | ( ) < and backquote, with quotes taken off and
#   their text kept in one word, a backslash before a newline dropped
#   with the newline outside single quotes, and a comment (an unquoted #
#   at the start of a word, to the end of its line) left out.
# A word that still holds a newline, of a list or of a script, is not
# printed: neither it nor a line of it names a self-test. (Printed with
# a space for the newline, `ci/a<newline>b-test.sh` would name a
# self-test ci/a b-test.sh.)
# = and > do not end a word, so `ci/a-test.sh=x` and `>ci/a-test.sh` do
# not name ci/a-test.sh. What the split does not follow (`-o c`, a shell
# called through another program) can only leave a self-test unnamed,
# never name one. Fails when yq cannot read FILE.
command_words() {
  _lines=$(yq 'explode(.) | .checks // {} | .[] | (., (.steps // [] | .[])) | select(tag == "!!map" and has("cmd")) | .cmd | (
    ( select(tag == "!!str") | "S" + sub("\n"; "\nC") ),
    ( select(tag == "!!seq") | to_entries | .[] | (if .key == 0 then "L" else "A" end) + (.value | tostring | sub("\n"; "\nC")) ) )' "$1") || return 1
  printf '%s\n' "$_lines" | awk '
    # Input, from yq: "L<text>" starts a cmd list with its first element,
    # "A<text>" is one of its further elements,
    # "S<text>" is a cmd given as one string, and "C<text>" continues the
    # element or string above it after a newline. Output: every word, one per
    # line.
    function shellname(w) { sub(/.*\//, "", w); return w == "sh" || w == "bash" || w == "dash" || w == "ash" }
    # words W[1..N]: print each; where a shell with a -c option starts a
    # command, read the argument after its options as a script too. SEP
    # marks a command separator.
    function walk(w, n,    i, j, cs, c) {
      cs = 1
      for (i = 1; i <= n; i++) {
        if (w[i] == SEP) { cs = 1; continue }
        if (index(w[i], "\n") == 0) print w[i]
        if (!cs) continue
        if (w[i] ~ /^[A-Za-z_][A-Za-z0-9_]*=/) continue
        cs = 0
        if (!shellname(w[i])) continue
        c = 0
        for (j = i + 1; j <= n && w[j] ~ /^-[A-Za-z]+$/; j++) if (w[j] ~ /c/) c = 1
        if (c && j <= n && w[j] != SEP) script(w[j])
      }
    }
    # script S: split S as a shell splits words, into W, and walk it.
    function script(s,    w, n, i, ch, q, word, started, len) {
      n = 0; q = ""; word = ""; started = 0; len = length(s)
      for (i = 1; i <= len; i++) {
        ch = substr(s, i, 1)
        if (q == "\047") { if (ch == "\047") q = ""; else word = word ch; continue }
        if (q == "\"") {
          if (ch == "\"") q = ""
          else if (ch == "\\" && i < len) { i++; if (substr(s, i, 1) != "\n") word = word substr(s, i, 1) }
          else word = word ch
          continue
        }
        if (ch == " " || ch == "\t" || ch == "\n" || index(";&|()<`", ch)) {
          if (started) { w[++n] = word; word = ""; started = 0 }
          if (ch != " " && ch != "\t") w[++n] = SEP
        } else if (ch == "#" && !started) {
          while (i < len && substr(s, i + 1, 1) != "\n") i++
        } else if (ch == "\047" || ch == "\"") { q = ch; started = 1 }
        else if (ch == "\\" && i < len) { i++; if (substr(s, i, 1) != "\n") { word = word substr(s, i, 1); started = 1 } }
        else { word = word ch; started = 1 }
      }
      if (started) w[++n] = word
      walk(w, n)
    }
    function flush(    w, i) {
      if (kind == "L") { for (i = 1; i <= ne; i++) w[i] = el[i]; walk(w, ne) }
      else if (kind == "S") script(str)
      kind = ""; ne = 0; str = ""
    }
    BEGIN { SEP = "\001" }
    /^L/ { flush(); kind = "L"; el[++ne] = substr($0, 2); next }
    /^A/ { el[++ne] = substr($0, 2); next }
    /^S/ { flush(); kind = "S"; str = substr($0, 2); next }
    /^C/ { if (kind == "L") el[ne] = el[ne] "\n" substr($0, 2); else str = str "\n" substr($0, 2); next }
    END { flush() }
  '
}

# unnamed DIR: print the self-tests under DIR/ci that no check in
# DIR/.chainguard/ci names, one ci/<name>-test.sh per line. Prints
# nothing when every one is named, or there is none. Fails, with the
# reason on stderr, when DIR has no check files or yq cannot read one.
unnamed() {
  _words=''
  _any=''
  for _f in "$1"/.chainguard/ci/*.yaml; do
    [ -f "$_f" ] || continue
    _any=yes
    if ! _w=$(command_words "$_f"); then
      echo "ci/self-tests-named.sh: yq cannot read $_f" >&2
      return 1
    fi
    _words="$_words
$_w"
  done
  if [ -z "$_any" ]; then
    echo "ci/self-tests-named.sh: no check files (.chainguard/ci/*.yaml) under $1" >&2
    return 1
  fi
  for _t in "$1"/ci/*-test.sh; do
    [ -f "$_t" ] || continue
    _name=ci/${_t##*/}
    # Compared as strings, line by line: no character of the name is a
    # pattern.
    if ! printf '%s\n' "$_words" | awk -v a="$_name" -v b="./$_name" \
      '$0 == a || $0 == b { found = 1 } END { exit !found }'; then
      printf '%s\n' "$_name"
    fi
  done
  return 0
}

if [ ! -d "$REPO_ROOT/.chainguard" ]; then
  skip self-tests-named "no .chainguard/: the published copy has no check files"
elif ! command -v yq >/dev/null 2>&1; then
  fail "yq is not installed, so the check files cannot be read as YAML"
elif missing=$(unnamed "$REPO_ROOT"); then
  if [ -z "$missing" ]; then
    pass "every ci/*-test.sh is named by a check in .chainguard/ci/"
  else
    printf '%s\n' "$missing" | while IFS= read -r m; do
      fail "$m is named by no check in .chainguard/ci/: add it to the check of the script it tests"
    done
    fail_count=$((fail_count + 1))
  fi
else
  fail "the self-tests could not be checked (above)"
fi

[ -z "${SELF_TESTS_NAMED_NO_SELF_TEST:-}" ] || { finish; exit; }

# --------------------------------------------------------------- self-test
echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
# put TREE PATH LINE...: plant LINE... as $plant/TREE/PATH.
put() {
  mkdir -p "$(dirname "$plant/$1/$2")"
  _p=$plant/$1/$2
  shift 2
  printf '%s\n' "$@" > "$_p"
}
# expect NAME TREE WANT: unnamed $plant/TREE prints WANT (the unnamed
# self-tests, space-separated), or WANT is "error" and it fails.
expect() {
  if _got=$(unnamed "$plant/$2" 2>/dev/null); then
    _got=$(printf '%s\n' "$_got" | tr '\n' ' ' | sed 's/ $//')
  else
    _got=error
  fi
  if [ "$_got" = "$3" ]; then
    pass "self-test: $1"
  else
    fail "self-test: $1: got = '$_got', want = '$3'"
  fi
}
put named ci/a-test.sh '#!/bin/sh'
put named ci/b-test.sh '#!/bin/sh'
put named ci/c-test.sh '#!/bin/sh'
put named .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [sh, ci/a-test.sh]'
put named .chainguard/ci/other.yaml 'version: 1' 'checks:' '  b:' '    cmd: [sh, -c, "sh ./ci/b-test.sh && sh ci/b.sh"]' '  c:' '    cmd: >-' '      sh -c "true' '      && FENCE_REQUIRED=1 sh ci/c-test.sh"'
expect "self-tests named in commands of two check files pass" named ''

put unnamed ci/a-test.sh '#!/bin/sh'
put unnamed ci/c-test.sh '#!/bin/sh'
put unnamed .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [sh, ci/a-test.sh]'
expect "a self-test that no check names fails" unnamed 'ci/c-test.sh'

put comment ci/a-test.sh '#!/bin/sh'
put comment .chainguard/ci/lint.yaml 'checks:' '  # a: cmd: [sh, ci/a-test.sh]' '  b:' '    cmd: [sh, ci/b.sh] # ci/a-test.sh'
expect "a self-test named only in a comment fails" comment 'ci/a-test.sh'

put desc ci/a-test.sh '#!/bin/sh'
put desc .chainguard/ci/lint.yaml 'checks:' '  a:' '    description: its self-test is ci/a-test.sh' '    cmd: [sh, ci/a.sh]'
expect "a self-test named only in a description fails" desc 'ci/a-test.sh'

put env ci/a-test.sh '#!/bin/sh'
put env .chainguard/ci/lint.yaml 'checks: {}'
put env .chainguard/ci/env/dev.yaml 'checks:' '  a:' '    cmd: [sh, ci/a-test.sh]'
expect "a self-test named only in an environment file fails" env 'ci/a-test.sh'

put word ci/a-test.sh '#!/bin/sh'
put word ci/xa-test.sh '#!/bin/sh'
put word .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [sh, ci/a-test.sh.orig, ci/xa-test.sh, notci/a-test.sh]'
expect "a self-test named only inside a longer name fails" word 'ci/a-test.sh'

put meta 'ci/a+b-test.sh' '#!/bin/sh'
put meta 'ci/a.b-test.sh' '#!/bin/sh'
put meta .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [sh, ci/a+b-test.sh, ci/aXb-test.sh]'
expect "a name is compared as a string: + is a plus, a dot only a dot" meta 'ci/a.b-test.sh'

put steps ci/a-test.sh '#!/bin/sh'
put steps .chainguard/ci/lint.yaml 'checks:' '  a:' '    steps:' '      - name: one' '        cmd: [sh, ci/a-test.sh]'
expect "a self-test named in a step's command passes" steps ''

# The anchors are outside .checks, so only the aliases name the
# self-tests: without explode a cmd alias gives no words.
put alias ci/a-test.sh '#!/bin/sh'
put alias ci/b-test.sh '#!/bin/sh'
put alias .chainguard/ci/lint.yaml 'defs:' '  s: &s' '    - name: one' '      cmd: [sh, ci/a-test.sh]' '  c: &c [sh, ci/b-test.sh]' 'checks:' '  b:' '    steps: *s' '  d:' '    cmd: *c'
expect "self-tests named only through YAML aliases pass" alias ''

put arg ci/a-test.sh '#!/bin/sh'
put arg ci/b-test.sh '#!/bin/sh'
put arg ci/c-test.sh '#!/bin/sh'
put arg .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [sh, ci/a-test.sh=fixture.sh]' '  b:' '    cmd: [sh, -c, "echo >ci/b-test.sh"]' '  c:' '    cmd: [sh, "ci/c-test.sh,fixture.sh"]'
expect "a self-test named only in an argument with = or a comma, or a write with >, fails" arg 'ci/a-test.sh ci/b-test.sh ci/c-test.sh'

put frag ci/a-test.sh '#!/bin/sh'
put frag ci/b-test.sh '#!/bin/sh'
put frag ci/c-test.sh '#!/bin/sh'
put frag ci/d-test.sh '#!/bin/sh'
put frag ci/e-test.sh '#!/bin/sh'
put frag .chainguard/ci/lint.yaml 'checks:' '  a:' "    cmd: [sh, -c, 'true # ci/a-test.sh']" '  b:' "    cmd: [echo, 'fixture for ci/b-test.sh']" '  c:' '    cmd: |' '      sh ci/c-test.sh' '      # sh ci/d-test.sh' '      true;sh ci/e-test.sh # ci/a-test.sh'
expect "a self-test named only in a shell comment or inside a longer argument fails" frag 'ci/a-test.sh ci/b-test.sh ci/d-test.sh'

put shell ci/a-test.sh '#!/bin/sh'
put shell ci/b-test.sh '#!/bin/sh'
put shell ci/c-test.sh '#!/bin/sh'
put shell ci/d-test.sh '#!/bin/sh'
put shell .chainguard/ci/lint.yaml 'checks:' '  a:' "    cmd: [echo, -c, 'fixture for ci/a-test.sh']" '  b:' "    cmd: [sh, -c, 'echo \"fixture for ci/b-test.sh\"']" '  c:' "    cmd: [sh, -ec, 'X=1 bash -c \"sh ci/c-test.sh\"']" '  d:' "    cmd: [/bin/sh, -c, 'true && sh ''ci/d-test.sh''']"
expect "a -c script is read only after a shell, and a quoted argument is one word" shell 'ci/a-test.sh ci/b-test.sh'

# A word that holds a newline names no self-test, neither by a line of
# it nor with the newline read as a space (f). A backslash before a
# newline goes with the newline, as in a shell, so d and e give the
# words fixtureci/d-test.sh and fixtureci/e-test.sh.
put newline ci/a-test.sh '#!/bin/sh'
put newline ci/b-test.sh '#!/bin/sh'
put newline ci/c-test.sh '#!/bin/sh'
put newline ci/d-test.sh '#!/bin/sh'
put newline ci/e-test.sh '#!/bin/sh'
put newline 'ci/f g-test.sh' '#!/bin/sh'
put newline .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: [echo, "fixture\nci/a-test.sh"]' '  b:' "    cmd: [sh, -c, \"echo 'fixture\\nci/b-test.sh'\"]" '  c:' '    cmd: |' '      echo "fixture' '      ci/c-test.sh"' '  d:' '    cmd: |' '      echo fixture\' '      ci/d-test.sh' '  e:' '    cmd: |' '      echo "fixture\' '      ci/e-test.sh"' '  f:' '    cmd: [echo, "ci/f\ng-test.sh"]'
expect "a self-test named only by a word that holds a newline, or a line of one, fails" newline 'ci/a-test.sh ci/b-test.sh ci/c-test.sh ci/d-test.sh ci/e-test.sh ci/f g-test.sh'

# A backslash before a newline joins the lines, between two words and
# inside double quotes, so the shell runs sh ci/a-test.sh and
# sh ci/b-test.sh.
put continued ci/a-test.sh '#!/bin/sh'
put continued ci/b-test.sh '#!/bin/sh'
put continued .chainguard/ci/lint.yaml 'checks:' '  a:' '    cmd: |' '      sh \' '      ci/a-test.sh' '  b:' '    cmd: |' '      sh "ci/b-\' '      test.sh"'
expect "a self-test joined by a backslash and a newline in a script, between words or in double quotes, passes" continued ''

put vars ci/a-test.sh '#!/bin/sh'
put vars .chainguard/ci/lint.yaml 'checks:' '  a:' '    environment:' '      vars:' '        cmd: ci/a-test.sh' '    cmd: [cargo, doc]'
expect "a self-test named only in an environment variable called cmd fails" vars 'ci/a-test.sh'

put none ci/a.sh '#!/bin/sh'
put none .chainguard/ci/lint.yaml 'checks: {}'
expect "a tree with no self-test passes" none ''

put nochecks ci/a-test.sh '#!/bin/sh'
expect "a tree with no check files fails" nochecks error

put broken ci/a-test.sh '#!/bin/sh'
put broken .chainguard/ci/lint.yaml 'checks: [unclosed'
expect "a check file yq cannot read fails" broken error

# A yq that fails fails the check, also where it printed the name. A
# function, not a program on PATH.
if (yq() { echo ci/a-test.sh; return 1; } && unnamed "$plant/named" >/dev/null 2>&1); then
  fail "self-test: a failing yq passes"
else
  pass "self-test: a failing yq fails"
fi

# The published copy: no .chainguard/ at all gives SKIP, and the run
# passes.
put published ci/a-test.sh '#!/bin/sh'
mkdir -p "$plant/published/ci"
cp "$(dirname "$0")/lib.sh" "$(dirname "$0")/self-tests-named.sh" "$plant/published/ci/"
# The planted copy runs only its first part: its self-test would plant
# again, which this run already does.
if _out=$(LIB_REPO_ROOT='' SELF_TESTS_NAMED_NO_SELF_TEST=1 sh "$plant/published/ci/self-tests-named.sh" 2>&1 </dev/null) &&
  printf '%s\n' "$_out" | grep -q 'SKIP self-tests-named'; then
  pass "self-test: a published copy (no .chainguard/) gives SKIP and passes"
else
  fail "self-test: a published copy: got '$_out'"
fi

finish
