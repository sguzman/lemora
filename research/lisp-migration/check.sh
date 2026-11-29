#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
lab=research/lisp-migration
export XDG_CACHE_HOME="$PWD/.workspace/lisp-migration/cache"
mkdir -p "$XDG_CACHE_HOME" .workspace/lisp-migration
export CARGO_TARGET_DIR="$PWD/.workspace/lisp-migration/cargo"
sbcl --no-userinit --no-sysinit --script "$lab/run-tests.lisp"
cargo run --quiet --locked --release --manifest-path "$lab/oracle/Cargo.toml" > .workspace/lisp-migration/rust.tsv
sbcl --no-userinit --no-sysinit --script "$lab/differential.lisp" > .workspace/lisp-migration/lisp.tsv
diff -u .workspace/lisp-migration/rust.tsv .workspace/lisp-migration/lisp.tsv
awk -F '\t' '{n[$1]++} END {for (k in n) print k, n[k]}' .workspace/lisp-migration/rust.tsv | sort
echo L1_DIFFERENTIAL_PASS
