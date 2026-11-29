#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
lab=research/lisp-migration
export XDG_CACHE_HOME="$PWD/.workspace/lisp-migration/cache"
mkdir -p "$XDG_CACHE_HOME" .workspace/lisp-migration
export CARGO_TARGET_DIR="$PWD/.workspace/lisp-migration/cargo"
sbcl --noinform --no-userinit --no-sysinit --script "$lab/run-tests.lisp"
cargo run --quiet --locked --release --manifest-path "$lab/oracle/Cargo.toml" > .workspace/lisp-migration/rust.tsv
sbcl --noinform --no-userinit --no-sysinit --script "$lab/differential.lisp" > .workspace/lisp-migration/lisp.tsv
diff -u .workspace/lisp-migration/rust.tsv .workspace/lisp-migration/lisp.tsv
awk -F '\t' '{n[$1]++} END {for (k in n) print k, n[k]}' .workspace/lisp-migration/rust.tsv | sort
test "$(grep -c '^R' .workspace/lisp-migration/rust.tsv)" = 3130
test "$(grep -c '^M' .workspace/lisp-migration/rust.tsv)" = 351
test "$(grep -c '^Q' .workspace/lisp-migration/rust.tsv)" = 12675
sha256sum .workspace/lisp-migration/{rust,lisp}.tsv
test "$(grep -c '^A' .workspace/lisp-migration/rust.tsv)" = 4
test "$(grep -c '^E' .workspace/lisp-migration/rust.tsv)" = 2504
test "$(grep -c '^S' .workspace/lisp-migration/rust.tsv)" = 2
test "$(grep -c '^T' .workspace/lisp-migration/rust.tsv)" = 70
test "$(grep -c '^U' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c '^B' .workspace/lisp-migration/rust.tsv)" = 128
test "$(grep -c '^C' .workspace/lisp-migration/rust.tsv)" = 768
test "$(grep -c '^P' .workspace/lisp-migration/rust.tsv)" = 99
test "$(grep -c '^I' .workspace/lisp-migration/rust.tsv)" = 138
test "$(grep -c '^V' .workspace/lisp-migration/rust.tsv)" = 3238
test "$(grep -c '^W' .workspace/lisp-migration/rust.tsv)" = 3873
test "$(grep -c '^H' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c '^J' .workspace/lisp-migration/rust.tsv)" = 83
test "$(grep -c '^K' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c '^L' .workspace/lisp-migration/rust.tsv)" = 26
test "$(grep -c '^X' .workspace/lisp-migration/rust.tsv)" = 52
test "$(grep -c '^Y' .workspace/lisp-migration/rust.tsv)" = 24
test "$(grep -c '^F' .workspace/lisp-migration/rust.tsv)" = 4
test "$(grep -c '^G' .workspace/lisp-migration/rust.tsv)" = 1611
test "$(grep -c '^D' .workspace/lisp-migration/rust.tsv)" = 2
test "$(grep -c '^Z' .workspace/lisp-migration/rust.tsv)" = 25
test "$(grep -c '^N' .workspace/lisp-migration/rust.tsv)" = 351
test "$(grep -c '^AA' .workspace/lisp-migration/rust.tsv)" = 16
test "$(grep -c '^AB' .workspace/lisp-migration/rust.tsv)" = 598
test "$(grep -c '^AC' .workspace/lisp-migration/rust.tsv)" = 1053
echo L3_FRONTIER14_DIFFERENTIAL_PASS
