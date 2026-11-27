#!/usr/bin/env bash
set -euo pipefail
die() { printf 'lemora: %s\n' "$*" >&2; exit 1; }
root="$(git rev-parse --show-toplevel 2>/dev/null)" || die "run from the Lemora checkout"
config="$root/config/upstream.json"
[[ -f "$config" && -f "$root/scripts/lemora.sh" ]] || die "run from the Lemora checkout, not an upstream checkout"
work="$root/.workspace"
oma="$work/oma"
fc="$work/formal-conjectures"
export ELAN_HOME="$work/elan"
# Resolve Nix's elan shims before any user-managed Lean installation.
export PATH="$(dirname "$(command -v elan)"):$PATH"
export OMA_FC="$fc"
export OMA_SITE="$(jq -er .site "$config")"
oma_rev="$(jq -er .oma.commit "$config")"
fc_rev() { jq -er '.meta.upstreamCommit' "$oma/data/catalog.json"; }
checkout_pin() {
  local dest="$1" url="$2" rev="$3"
  [[ "$rev" =~ ^[0-9a-f]{40}$ ]] || die "invalid commit pin: $rev"
  if [[ ! -e "$dest" ]]; then
    git init -q "$dest"
    git -C "$dest" remote add origin "$url"
  fi
  [[ -d "$dest/.git" ]] || die "$dest is not a Git checkout"
  [[ "$(git -C "$dest" remote get-url origin)" == "$url" ]] || die "unexpected origin at $dest"
  if [[ "$(git -C "$dest" rev-parse HEAD 2>/dev/null || true)" == "$rev" ]]; then
    return
  fi
  [[ -z "$(git -C "$dest" status --porcelain)" ]] || die "checkout has changes: $dest"
  git -C "$dest" fetch --depth=1 --filter=blob:none origin "$rev"
  git -C "$dest" checkout --detach "$rev"
}
require_prepared() {
  [[ -f "$oma/data/catalog.json" && -f "$fc/lean-toolchain" ]] || die "run lemora prepare first"
  [[ "$(git -C "$oma" rev-parse HEAD)" == "$oma_rev" ]] || die "OMA revision mismatch"
  [[ "$(git -C "$fc" rev-parse HEAD)" == "$(fc_rev)" ]] || die "Formal Conjectures revision mismatch"
}
prepare() {
  mkdir -p "$work"
  checkout_pin "$oma" "$(jq -er .oma.url "$config")" "$oma_rev"
  checkout_pin "$fc" "$(jq -er .formalConjectures.url "$config")" "$(fc_rev)"
  require_prepared
  (cd "$fc"; elan toolchain install "$(cat lean-toolchain)"; lean --version; lake --version)
}
smoke() {
  require_prepared
  (cd "$fc"; lean "$root/tests/Smoke.lean")
}
case "${1:-help}" in
  prepare) prepare ;;
  setup)
    prepare
    (cd "$fc"; lake exe cache get)
    smoke
    (cd "$fc"; lake env lean "$root/tests/MathlibSmoke.lean")
    ;;
  smoke) smoke ;;
  mathlib-smoke) require_prepared; (cd "$fc"; lake env lean "$root/tests/MathlibSmoke.lean") ;;
  doctor)
    printf 'Nix-provided tools:\n'
    for tool in elan lean lake git gh curl jq python3; do command -v "$tool" || exit 1; done
    if [[ -f "$oma/data/catalog.json" && -f "$fc/lean-toolchain" ]]; then
      require_prepared
      printf 'OMA: %s\nFormal Conjectures: %s\nToolchain: %s\n' "$oma_rev" "$(fc_rev)" "$(cat "$fc/lean-toolchain")"
      (cd "$fc"; lean --version; lake --version)
    else printf 'Upstream not prepared. Run lemora prepare.\n'; fi
    ;;
  catalog)
    require_prepared
    kind="${2:-open}"
    jq -r --arg kind "$kind" '[.problems[] | select($kind == "any" or .kind == $kind) | {id, title, kind, difficulty}] | sort_by(.difficulty // 999) | .[] | [.id, .kind, (.difficulty // "unknown"), .title] | @tsv' "$oma/data/catalog.json"
    ;;
  brief)
    id="${2:-}"
    [[ "$id" =~ ^[A-Za-z0-9_.-]+$ ]] || die "usage: lemora brief ID"
    curl --fail --silent --show-error --location --max-time 60 "$OMA_SITE/p/$id/agent.txt"
    ;;
  lean)
    require_prepared
    [[ $# == 2 ]] || die "usage: lemora lean FILE"
    src="$(realpath "$2")"
    (cd "$fc"; lake env lean "$src")
    ;;
  check)
    require_prepared
    [[ $# == 2 ]] || die "usage: lemora check submissions/{proofs,reductions,statements}/ID.lean"
    rel="${2#submissions/}"
    [[ "$2" == "submissions/$rel" && "$rel" =~ ^(proofs|reductions|statements)/[A-Za-z0-9_.-]+\.lean$ ]] || die "invalid submission path"
    src="$root/submissions/$rel"
    [[ -f "$src" && ! -L "$src" ]] || die "missing regular candidate: $src"
    cd "$oma"
    [[ ! -e "$rel" && ! -L "$rel" ]] || die "upstream already contains $rel; refusing to overwrite"
    mkdir -p "$(dirname "$rel")"
    cp -- "$src" "$rel"
    trap 'rm -f -- "$rel"' EXIT
    bash tools/check.sh "$rel"
    ;;
  help|-h|--help)
    cat <<'EOF'
lemora prepare        Fetch pinned upstreams and exact Lean toolchain (no Mathlib cache)
lemora setup          Prepare, fetch Mathlib cache, run both smoke tests
lemora doctor         Print environment and upstream versions
lemora smoke          Verify core Lean
lemora mathlib-smoke  Verify Mathlib
lemora catalog [kind] List pinned catalogue (open, known, any); status may be stale
lemora brief ID       Read a live problem brief without acquiring a lease
lemora lean FILE      Compile a local research file in the Formal Conjectures environment
lemora check PATH     Stage a candidate temporarily and run the official checker
EOF
    ;;
  *) die "unknown command: $1" ;;
esac
