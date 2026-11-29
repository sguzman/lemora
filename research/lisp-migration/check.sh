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
awk -F '\t' '{n[$1]++} END {for (k in n) print k, n[k]}' .workspace/lisp-migration/rust.tsv | sort > .workspace/lisp-migration/counts.txt
cat .workspace/lisp-migration/counts.txt
diff -u <(printf '%s\n' 'R 3130' 'M 351' 'Q 12675' 'A 4' 'E 2504' 'S 2' 'T 70' 'U 1' 'B 128' 'C 768' 'P 99' 'I 138' 'V 3238' 'W 3873' 'H 1' 'J 83' 'K 1' 'L 26' 'X 52' 'Y 24' 'F 4' 'G 1611' 'D 2' 'Z 25' 'N 351' 'AA 16' 'AB 598' 'AC 1053' 'AD 1878' 'AE 46' 'AF 626' 'AG 351' 'AH 50' 'AI 1' 'AJ 1' | sort) .workspace/lisp-migration/counts.txt
test "$(wc -l < .workspace/lisp-migration/rust.tsv)" = 33781
sha256sum .workspace/lisp-migration/{rust,lisp}.tsv
echo L3_LEGACY_DIFFERENTIAL_PASS
