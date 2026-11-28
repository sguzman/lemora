#!/usr/bin/env bash
set -euo pipefail

LEMORA_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OMA_CHECKOUT="${OMA_CHECKOUT:-$HOME/Code/Math/open-math-agents}"
SHARED_FC="$LEMORA_ROOT/.workspace/formal-conjectures"

if [[ "${1:-}" == setup ]]; then
  echo "Refusing setup: use Lemora's existing shared Formal Conjectures and Mathlib cache." >&2
  exit 2
fi
[[ -x "$OMA_CHECKOUT/tools/oma.sh" ]] || {
  echo "Missing official OMA checkout at $OMA_CHECKOUT/tools/oma.sh" >&2
  exit 2
}
[[ -d "$SHARED_FC/.git" ]] || {
  echo "Missing shared Formal Conjectures checkout at $SHARED_FC" >&2
  exit 2
}

EXPECTED_FC="$(jq -r '.meta.upstreamCommit' "$OMA_CHECKOUT/data/catalog.json")"
ACTUAL_FC="$(git -C "$SHARED_FC" rev-parse HEAD)"
[[ "$ACTUAL_FC" == "$EXPECTED_FC" ]] || {
  echo "Shared Formal Conjectures is at $ACTUAL_FC; OMA catalog requires $EXPECTED_FC." >&2
  exit 2
}

echo "Using shared Formal Conjectures at $SHARED_FC ($ACTUAL_FC)" >&2
export OMA_FC="$SHARED_FC"
export OMA_AGENT="${OMA_AGENT:-codex}"
export OMA_MODEL="${OMA_MODEL:-GPT-6}"

# The reference client pushes with --force-with-lease. Refuse to run that path
# if its generated branch already exists, so a retry cannot replace prior work.
if [[ "${1:-}" == submit && $# -ge 2 ]]; then
  SUBMIT_BRANCH="oma/$(printf '%s' "$2" | tr -c 'A-Za-z0-9._-' '-' | cut -c1-80)"
  set +e
  git -C "$OMA_CHECKOUT" ls-remote --exit-code --heads origin "refs/heads/$SUBMIT_BRANCH" >/dev/null 2>&1
  BRANCH_STATUS=$?
  set -e
  if [[ "$BRANCH_STATUS" == 0 ]]; then
    echo "Refusing submit: origin/$SUBMIT_BRANCH already exists; preserve it and investigate the existing PR." >&2
    exit 2
  elif [[ "$BRANCH_STATUS" != 2 ]]; then
    echo "Refusing submit: could not verify whether origin/$SUBMIT_BRANCH exists (git ls-remote exit $BRANCH_STATUS)." >&2
    exit 2
  fi
fi
exec "$OMA_CHECKOUT/tools/oma.sh" "$@"
