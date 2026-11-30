#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
lab="$PWD/research/lisp-migration"
work="$PWD/.workspace/lisp-migration/tuning"
mkdir -p "$work"
export CARGO_TARGET_DIR="$work/cargo"
cargo build --locked --release --manifest-path "$lab/oracle/Cargo.toml"
"$CARGO_TARGET_DIR/release/lemora-lisp-oracle" > "$work/oracle.tsv"
for policy in default speed space; do
  mkdir -p "$work/$policy"
  export XDG_CACHE_HOME="$work/$policy/cache"
  case "$policy" in
    default) declaration='(proclaim (quote (optimize)))';;
    speed) declaration='(proclaim (quote (optimize (speed 3) (safety 2) (debug 0) (space 1) (compilation-speed 0))))';;
    space) declaration='(proclaim (quote (optimize (speed 2) (safety 2) (debug 0) (space 3) (compilation-speed 0))))';;
  esac
  sbcl --noinform --no-userinit --no-sysinit --eval "$declaration" --script "$lab/differential-profile.lisp" > "$work/$policy/warm.tsv" 2> "$work/$policy/warm.log"
  cmp "$work/oracle.tsv" "$work/$policy/warm.tsv"
  for trial in 1 2 3; do
    "$(type -P time)" -f 'wall=%e rss=%M' -o "$work/$policy/$trial.time" sbcl --noinform --no-userinit --no-sysinit --eval "$declaration" --script "$lab/differential-profile.lisp" > "$work/$policy/$trial.tsv" 2> "$work/$policy/$trial.log"
    cmp "$work/oracle.tsv" "$work/$policy/$trial.tsv"
    echo "$policy $trial"; cat "$work/$policy/$trial.time" "$work/$policy/$trial.log"
  done
done
echo TUNING_EXACT_PASS
