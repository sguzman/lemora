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
exec "$OMA_CHECKOUT/tools/oma.sh" "$@"
