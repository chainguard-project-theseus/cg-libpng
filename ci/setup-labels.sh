#!/usr/bin/env bash
# ci/setup-labels.sh — Create standard issue labels for cg-libpng, and the
# labels that request its on-request checks.
# Run once after repo creation: bash ci/setup-labels.sh
# Idempotent: safe to re-run.

set -euo pipefail
REPO="${1:-$(gh repo view --json nameWithOwner -q .nameWithOwner)}"

gh label create "upstream issue" \
  --repo "$REPO" \
  --color "d93f0b" \
  --description "Tracks a bug we found in upstream libpng, not in cg-libpng" \
  --force

# The on-request checks (.chainguard/ci/fuzz.yaml, bench.yaml,
# melange.yaml, challoc.yaml, consumers.yaml) run when a pull request
# carries their label, ci/run:<check>, and GitHub only offers labels that
# exist.
for check in fuzz fuzz-diff bench melange challoc consumers-upstream; do
  gh label create "ci/run:$check" \
    --repo "$REPO" \
    --color "1d76db" \
    --description "Run the on-request $check check" \
    --force
done
