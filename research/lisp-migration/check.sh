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
test "$(grep -c $'^R\t' .workspace/lisp-migration/rust.tsv)" = 3130
test "$(grep -c $'^M\t' .workspace/lisp-migration/rust.tsv)" = 351
test "$(grep -c $'^Q\t' .workspace/lisp-migration/rust.tsv)" = 12675
sha256sum .workspace/lisp-migration/{rust,lisp}.tsv
test "$(grep -c $'^A\t' .workspace/lisp-migration/rust.tsv)" = 4
test "$(grep -c $'^E\t' .workspace/lisp-migration/rust.tsv)" = 2504
test "$(grep -c $'^S\t' .workspace/lisp-migration/rust.tsv)" = 2
test "$(grep -c $'^T\t' .workspace/lisp-migration/rust.tsv)" = 70
test "$(grep -c $'^U\t' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c $'^B\t' .workspace/lisp-migration/rust.tsv)" = 128
test "$(grep -c $'^C\t' .workspace/lisp-migration/rust.tsv)" = 768
test "$(grep -c $'^P\t' .workspace/lisp-migration/rust.tsv)" = 99
test "$(grep -c $'^I\t' .workspace/lisp-migration/rust.tsv)" = 138
test "$(grep -c $'^V\t' .workspace/lisp-migration/rust.tsv)" = 3238
test "$(grep -c $'^W\t' .workspace/lisp-migration/rust.tsv)" = 3873
test "$(grep -c $'^H\t' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c $'^J\t' .workspace/lisp-migration/rust.tsv)" = 83
test "$(grep -c $'^K\t' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c $'^L\t' .workspace/lisp-migration/rust.tsv)" = 26
test "$(grep -c $'^X\t' .workspace/lisp-migration/rust.tsv)" = 52
test "$(grep -c $'^Y\t' .workspace/lisp-migration/rust.tsv)" = 24
test "$(grep -c $'^F\t' .workspace/lisp-migration/rust.tsv)" = 4
test "$(grep -c $'^G\t' .workspace/lisp-migration/rust.tsv)" = 1611
test "$(grep -c $'^D\t' .workspace/lisp-migration/rust.tsv)" = 2
test "$(grep -c $'^Z\t' .workspace/lisp-migration/rust.tsv)" = 25
test "$(grep -c $'^N\t' .workspace/lisp-migration/rust.tsv)" = 351
test "$(grep -c $'^AA\t' .workspace/lisp-migration/rust.tsv)" = 16
test "$(grep -c $'^AB\t' .workspace/lisp-migration/rust.tsv)" = 598
test "$(grep -c $'^AC\t' .workspace/lisp-migration/rust.tsv)" = 1053
test "$(grep -c $'^AD\t' .workspace/lisp-migration/rust.tsv)" = 1878
test "$(grep -c $'^AE\t' .workspace/lisp-migration/rust.tsv)" = 46
test "$(grep -c 
^AF\t' .workspace/lisp-migration/rust.tsv)" = 626
test "$(grep -c 
^AG\t' .workspace/lisp-migration/rust.tsv)" = 351
test "$(grep -c 
^AH\t' .workspace/lisp-migration/rust.tsv)" = 50
test "$(grep -c 
^AI\t' .workspace/lisp-migration/rust.tsv)" = 1
test "$(grep -c 
^AJ\t' .workspace/lisp-migration/rust.tsv)" = 1
echo L3_LEGACY_DIFFERENTIAL_PASS
