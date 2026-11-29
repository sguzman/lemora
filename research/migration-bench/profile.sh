#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
lab="$PWD/research/lisp-migration"
work="$PWD/.workspace/lisp-migration/profile"
mkdir -p "$work"
export XDG_CACHE_HOME="$work/cache"
export CARGO_TARGET_DIR="$work/cargo"
cargo build --locked --release --manifest-path "$lab/oracle/Cargo.toml"
"$CARGO_TARGET_DIR/release/lemora-lisp-oracle" > "$work/oracle.tsv"
sbcl --noinform --no-userinit --no-sysinit --script "$lab/differential-profile.lisp" > "$work/warm.tsv" 2> "$work/warm.log"
cmp "$work/oracle.tsv" "$work/warm.tsv"
for trial in 1 2 3; do
  sbcl --noinform --no-userinit --no-sysinit --script "$lab/differential-profile.lisp" > "$work/$trial.tsv" 2> "$work/$trial.log"
  cmp "$work/oracle.tsv" "$work/$trial.tsv"
  cat "$work/$trial.log"
done
echo PROFILE_EXACT_PASS
