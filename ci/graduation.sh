#!/bin/sh
# ci/graduation.sh: a check stays advisory only while it has nothing to
# check.
#
# The check files below start with `advisory: true` (.chainguard/ci/): their
# checks report a result on a pull request without blocking it. Each file
# graduates once the port has what its checks look at, and from then on this
# check fails until the file's `advisory: true` line is removed:
#
#   conformance.yaml   the ratchet lists a test, or ci/conformance.sh runs a
#                      test runner (run_runner)
#   fuzz.yaml          fuzz/fuzz_targets/ holds a target, or fuzz/regressions/
#                      an input
#   headers.yaml       include/ holds a header
#   consumers.yaml     tests/consumers/ holds a consumer (a run.sh), or
#                      ci/consumers.sh names one in a CONSUMERS="..." list
#   install.yaml       ci/expected-exports.txt lists an export
#
# Removing the line takes effect on the pull request that removes it, so the
# change that adds the first header, consumer or runner is the one its check
# starts to block.
#
# No other file in .chainguard/ci/ may hold an advisory check: the lint and
# test checks block from the first commit, and a check made advisory to get a
# change through is a weakened check.
#
# Customize: a port that adds a check which is advisory by design lists its
# file in ADVISORY_BY_DESIGN, with the reason in a comment beside it.
set -eu

. "$(dirname "$0")/lib.sh"

# Check files whose checks may stay advisory whatever the port holds.
# conformance-latest.yaml: the scheduled run against the newest reference
# Wolfi ships, not the pinned one; it reports, and a person reads it.
# challoc.yaml: challoc is optional; its weekly run against the newest
# challoc reports, and a person reads it (its other check is on request).
ADVISORY_BY_DESIGN="conformance-latest.yaml challoc.yaml"

ci_dir="$REPO_ROOT/.chainguard/ci"

# advisory FILE: FILE holds an advisory check. The value is read as YAML,
# not as a line of text: the CI reads `advisory` as a boolean after YAML
# parsing, with Go's strconv.ParseBool, so a quoted value, a tag, a quoted
# key, a space before the colon or a value on the next line all count, as
# do 1, t, T, TRUE and True; a line of prose that reads `advisory: true`
# does not. Other spellings (yes, on, tRuE) are refused by the CI's
# configuration validator and never reach a check. Status 0: advisory; 1: not; 2: yq
# could not read FILE, with what it said in $_adv.
advisory() {
  _adv=$(yq '[.checks[]? | (.advisory // "") | tostring | test("^(1|t|T|TRUE|true|True)$")] | any' "$1" 2>&1) || return 2
  case $_adv in
    true) return 0 ;;
    false) return 1 ;;
    *) return 2 ;;
  esac
}

# lists FILE: FILE has a line that is neither blank nor a comment.
lists() { [ -f "$1" ] && [ -n "$(awk 'NF && $1 !~ /^#/' "$1")" ]; }

# holds DIR [FIND-EXPRESSION...]: DIR holds a regular file (one the
# expression matches).
holds() {
  _dir=$1
  shift
  [ -d "$_dir" ] && [ -n "$(find "$_dir" -type f "$@" | head -n 1)" ]
}

# registered_consumers FILE: the names FILE's literal CONSUMERS="..."
# assignments list, space-separated (nothing when FILE is missing or every
# list is empty). Comments are not read, nor is an assignment that expands
# a variable (this template's ci/consumers.sh builds CONSUMERS from the
# run.sh directories, which holds already looks for).
registered_consumers() {
  [ -f "$1" ] || return 0
  sed -n 's/^[[:space:]]*CONSUMERS="\([^"$]*\)".*/\1/p' "$1" | tr -s ' \n' '  ' | sed 's/^ //; s/ $//'
}

# What each graduating check file waits for: the reason, or nothing while
# there is nothing for its checks to look at.
content_of() {
  case $1 in
    conformance.yaml)
      if lists "$REPO_ROOT/tests/upstream/deviations.txt"; then
        echo "tests/upstream/deviations.txt lists a test"
      elif grep -Eq '^[[:space:]]*run_runner[[:space:]]' "$REPO_ROOT/ci/conformance.sh" 2>/dev/null; then
        echo "ci/conformance.sh runs a test runner"
      fi ;;
    fuzz.yaml)
      if holds "$REPO_ROOT/fuzz/fuzz_targets" -name '*.rs'; then
        echo "fuzz/fuzz_targets/ holds a fuzz target"
      elif holds "$REPO_ROOT/fuzz/regressions" ! -name .gitkeep ! -name 'README*'; then
        echo "fuzz/regressions/ holds an input"
      fi ;;
    headers.yaml)
      if holds "$REPO_ROOT/include"; then echo "include/ holds a header"; fi ;;
    consumers.yaml)
      # A port may register its consumers by name in ci/consumers.sh
      # (CONSUMERS="python php shell", each a function over the cases in
      # tests/consumers/) rather than as directories with a run.sh.
      if holds "$REPO_ROOT/tests/consumers" -name run.sh; then
        echo "tests/consumers/ holds a consumer"
      elif _names=$(registered_consumers "$REPO_ROOT/ci/consumers.sh") && [ -n "$_names" ]; then
        echo "ci/consumers.sh registers consumers ($_names)"
      fi ;;
    install.yaml)
      if lists "$REPO_ROOT/ci/expected-exports.txt"; then
        echo "ci/expected-exports.txt lists an export"
      fi ;;
    *) return 1 ;;
  esac
}

# graduate PATH: the verdict on one check file under $REPO_ROOT, as a pass
# or a fail.
graduate() {
  _file=$(basename "$1")
  _rc=0
  advisory "$1" || _rc=$?
  case $_rc in
    0) ;;
    1) pass "$_file: blocking, or on request"; return ;;
    *) fail "$_file: yq could not read it as YAML: $(printf '%s' "$_adv" | head -n 1)"; return ;;
  esac
  case " $ADVISORY_BY_DESIGN " in
    *" $_file "*) pass "$_file: advisory by design (ADVISORY_BY_DESIGN)"; return ;;
  esac
  if ! _content=$(content_of "$_file"); then
    fail "$_file holds an advisory check, and is not a file whose checks start that way (ci/graduation.sh): remove its 'advisory: true' line"
  elif [ -n "$_content" ]; then
    fail "$_file is still advisory although $_content: remove its 'advisory: true' line, so that the check blocks"
  else
    pass "$_file: advisory, with nothing to check yet"
  fi
}

echo "=== Graduation ==="
[ -d "$ci_dir" ] || { fail "$ci_dir not found"; exit 1; }
command -v yq >/dev/null 2>&1 || { fail "yq is not installed, so the check files cannot be read as YAML"; exit 1; }
for path in "$ci_dir"/*.yaml; do
  [ -f "$path" ] || continue
  graduate "$path"
done

# Self-test: an advisory consumers.yaml in planted trees, one per way a
# port registers its consumers, then a planted lint.yaml per spelling of
# `advisory`. Each verdict runs in a subshell, so its
# pass or fail is read from its status and does not count here.
echo "=== Self-test ==="
plant=$(mktemp -d)
trap 'rm -rf "$plant"' EXIT
mkdir -p "$plant/.chainguard/ci" "$plant/ci" "$plant/tests/consumers"
printf 'checks:\n  consumers:\n    advisory: true\n' > "$plant/.chainguard/ci/consumers.yaml"

# expect_graduate NAME WANT [FILE]: graduating the planted FILE (default
# consumers.yaml) fails (WANT=fail) or passes (WANT=pass).
expect_graduate() {
  _want=$2
  _plant_file=$plant/.chainguard/ci/${3:-consumers.yaml}
  _erc=0
  # fail_count is lib.sh's, which fail and finish read: reset in the
  # subshell so the planted verdict alone decides its status.
  # shellcheck disable=SC2034
  _out=$(REPO_ROOT=$plant; fail_count=0; graduate "$_plant_file"; finish) || _erc=$?
  case $_want,$_erc in
    fail,0) fail "self-test: $1: got = advisory allowed, want = refused"; printf '%s\n' "$_out" | sed 's/^/  /' ;;
    pass,0|fail,*) pass "self-test: $1" ;;
    *) fail "self-test: $1: got = refused, want = advisory allowed"; printf '%s\n' "$_out" | sed 's/^/  /' ;;
  esac
}

# Consumers named in ci/consumers.sh, their cases in tests/consumers/, no
# run.sh anywhere.
printf '#!/bin/sh\nCONSUMERS="python php shell"\n' > "$plant/ci/consumers.sh"
: > "$plant/tests/consumers/python-junit.py"
expect_graduate "consumers registered in ci/consumers.sh (CONSUMERS=...), no run.sh" fail
# This template's ci/consumers.sh: an empty list it fills from the
# directories, of which there are none.
printf '#!/bin/sh\n# CONSUMERS="python"\nCONSUMERS=""\n' > "$plant/ci/consumers.sh"
expect_graduate "an empty CONSUMERS list, and one only in a comment" pass
# The template's form: a list built from the directories, fixed here
# rather than copied, since a port's own ci/consumers.sh may name its
# consumers.
cat > "$plant/ci/consumers.sh" <<'EOF'
#!/bin/sh
CONSUMERS=""
for dir in "$consumers_dir"/*/; do
  c=$(basename "$dir")
  if [ -f "$dir/run.sh" ]; then
    CONSUMERS="$CONSUMERS $c"
  fi
done
CONSUMERS=${CONSUMERS# }
EOF
expect_graduate "the template's ci/consumers.sh form, with no consumer directory" pass
rm -f "$plant/ci/consumers.sh"
expect_graduate "no ci/consumers.sh and no run.sh" pass
mkdir -p "$plant/tests/consumers/curl"
: > "$plant/tests/consumers/curl/run.sh"
expect_graduate "the template's layout: tests/consumers/<name>/run.sh" fail

# The spellings of `advisory` in a planted lint.yaml, whose checks never
# start advisory: every spelling the CI reads as true is refused, and
# false, a line of prose and the spellings the CI's configuration
# validator refuses (so no check ever runs with them) are not read as
# advisory.
# plant_lint LINE...: lint.yaml's rustfmt check, with LINE... under it.
plant_lint() {
  {
    printf 'checks:\n  rustfmt:\n'
    for _line in "$@"; do printf '    %s\n' "$_line"; done
    printf '    cmd: [sh, ci/rustfmt.sh]\n'
  } > "$plant/.chainguard/ci/lint.yaml"
}
for spelling in 'advisory: true' 'advisory: true # comment' \
  'advisory: True' 'advisory: TRUE' 'advisory: "true"' "advisory: 'True'" \
  'advisory: 1' 'advisory: t' 'advisory: T' '"advisory": true' \
  'advisory : true' 'advisory: !!bool true'; do
  plant_lint "$spelling"
  expect_graduate "lint.yaml with $spelling" fail lint.yaml
done
plant_lint 'advisory:' '  true'
expect_graduate "lint.yaml with advisory: and true on the next line" fail lint.yaml
for spelling in 'advisory: false' 'advisory: 0' 'advisory: f' \
  'advisory: yes' 'advisory: on' 'advisory: tRuE'; do
  plant_lint "$spelling"
  expect_graduate "lint.yaml with $spelling" pass lint.yaml
done
plant_lint 'description: >-' '  Runs rustfmt.' '  advisory: true'
expect_graduate "lint.yaml with advisory: true as a line of a description" pass lint.yaml
printf 'checks: [\n' > "$plant/.chainguard/ci/lint.yaml"
expect_graduate "a lint.yaml yq cannot read" fail lint.yaml

finish
