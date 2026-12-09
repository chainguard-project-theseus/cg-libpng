#!/bin/sh
# ci/melange-test.sh: fixture tests for the helpers ci/melange.sh relies on
# (ci/lib.sh).
#
# A run of the melange check shows only the APKs of cg-libpng, never how a
# helper behaves on an input that is wrong. This script holds:
#   - pinned_download, which guards the Wolfi pipeline YAML that melange runs,
#     returns 0 and writes the file for a URL whose content has the digest; for
#     content with another digest it returns 1, prints "checksum mismatch" and
#     leaves neither the file nor its .part, also when a file was already
#     there; a file already there with the digest is kept without a fetch; a
#     stale file is replaced; a URL that cannot be fetched fails and leaves no
#     file or .part;
#   - files_of lists an APK's payload and not its metadata (.PKGINFO, .SIGN.*,
#     .melange.yaml, .source.sha256, the SBOM), lists a payload path that
#     starts with a dot, and fails on a file that is not an archive.
# The URLs are file: URLs: nothing is fetched from the network.
# The lint check melange-tests and `make lint` run it.
set -eu

. "$(dirname "$0")/lib.sh"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# ------------------------------------------------------------ pinned_download

printf 'pipeline: one\n' > "$work/served.yaml"
good=$(sha256sum "$work/served.yaml" | awk '{print $1}')
bad=$(printf 'something else\n' | sha256sum | awk '{print $1}')

# run_pd URL SHA DEST: pinned_download in a subshell, so that its fail count
# and exit do not end this script; prints its output, then "rc=N".
run_pd() {
  ( pinned_download "$1" "$2" "$3" ) 2>&1 && echo "rc=0" || echo "rc=$?"
}

dest=$work/out.yaml
rm -f "$dest"
out=$(run_pd "file://$work/served.yaml" "$good" "$dest")
if [ "$out" = "rc=0" ] && cmp -s "$dest" "$work/served.yaml"; then
  pass "pinned_download: content with the digest is written"
else
  fail "pinned_download: content with the digest: $out"
fi

rm -f "$dest"
out=$(run_pd "file://$work/served.yaml" "$bad" "$dest")
if echo "$out" | grep -q 'checksum mismatch' && echo "$out" | grep -q 'rc=1' && [ ! -e "$dest" ] && [ ! -e "$dest.part" ]; then
  pass "pinned_download: content with another digest returns 1, says so and leaves no file"
else
  fail "pinned_download: content with another digest: $out ($(ls "$dest" 2>&1))"
fi

printf 'old\n' > "$dest"
out=$(run_pd "file://$work/served.yaml" "$bad" "$dest")
if echo "$out" | grep -q 'rc=1' && [ ! -e "$dest" ] && [ ! -e "$dest.part" ]; then
  pass "pinned_download: a file already there is removed when the fetch has another digest"
else
  fail "pinned_download: a file already there, another digest: $out"
fi

cp "$work/served.yaml" "$dest"
out=$(run_pd "file://$work/missing.yaml" "$good" "$dest")
if [ "$out" = "rc=0" ] && cmp -s "$dest" "$work/served.yaml"; then
  pass "pinned_download: a file already there with the digest is kept without a fetch"
else
  fail "pinned_download: a file already there with the digest: $out"
fi

printf 'stale\n' > "$dest"
out=$(run_pd "file://$work/served.yaml" "$good" "$dest")
if [ "$out" = "rc=0" ] && cmp -s "$dest" "$work/served.yaml"; then
  pass "pinned_download: a stale file is replaced by content with the digest"
else
  fail "pinned_download: a stale file: $out"
fi

rm -f "$dest"
out=$(run_pd "file://$work/missing.yaml" "$good" "$dest")
if echo "$out" | grep -q '^rc=1$' && [ ! -e "$dest" ] && [ ! -e "$dest.part" ]; then
  pass "pinned_download: a URL that cannot be fetched fails and leaves no file"
else
  fail "pinned_download: a URL that cannot be fetched: $out"
fi

# ------------------------------------------------------------------ files_of

pkg=$work/pkg
mkdir -p "$pkg/usr/lib" "$pkg/var/lib/db/sbom" "$pkg/.cache"
for f in .PKGINFO .SIGN.RSA.melange.rsa.pub .melange.yaml .source.sha256 \
  usr/lib/libx.so.1 var/lib/db/sbom/x.spdx.json .cache/x; do
  echo "$f" > "$pkg/$f"
done
ln -s libx.so.1 "$pkg/usr/lib/libx.so"
tar -czf "$work/x.apk" -C "$pkg" .

got=$(files_of "$work/x.apk" "$work/unpacked")
want=$(printf '%s\n' .cache/x usr/lib/libx.so usr/lib/libx.so.1)
if [ "$got" = "$want" ]; then
  pass "files_of: the payload, links and a path with a leading dot, and none of the metadata"
else
  fail "files_of: expected $(echo "$want" | tr '\n' ' '), got $(echo "$got" | tr '\n' ' ')"
fi

echo 'not an archive' > "$work/bad.apk"
if files_of "$work/bad.apk" "$work/unpacked2" >/dev/null 2>&1; then
  fail "files_of: a file that is not an archive succeeded"
else
  pass "files_of: a file that is not an archive fails"
fi

finish
