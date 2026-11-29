#!/usr/bin/env bash
# Run in the migration lab's pinned Nix devShell, from a full Git checkout.
# No network downloads inside measured trials; build and warm-up are separate.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
root="$PWD"
lab="$root/research/lisp-migration"
work="$root/.workspace/lisp-migration/bench"
mkdir -p "$work"/{logs,cache,cargo}
export XDG_CACHE_HOME="$work/cache"
timer="$(type -P time)"
test -x "$timer"
export CARGO_NET_OFFLINE=true
export LC_ALL=C
export CARGO_TARGET_DIR="$work/cargo/oracle"
test -z "$(git status --porcelain --untracked-files=no)"
git rev-parse HEAD > "$work/source.txt"
{ uname -a; lscpu; rustc --version; sbcl --version; git hash-object "$lab/flake.lock"; } > "$work/environment.txt"
printf 'workload\timplementation\ttrial\twall_s\tmax_rss_kib\n' > "$work/metrics.tsv"
# The wrapper reports Lisp GC time without contaminating canonical stdout.
cat > "$work/measure.lisp" <<'LISP'
(let ((path (second sb-ext:*posix-argv*))
      (gc0 sb-ext:*gc-run-time*))
  (load path)
  (format *error-output* "~&BENCH_GC_SECONDS ~,9F~%"
          (/ (- sb-ext:*gc-run-time* gc0) (float internal-time-units-per-second 1d0))))
LISP
measure() {
  local workload="$1" engine="$2" trial="$3"; shift 3
  local label="$workload-$engine-$trial"
  "$timer" -f "%e\t%M" -o "$work/logs/$label.time" "$@" \
    > "$work/logs/$label.out" 2> "$work/logs/$label.err"
  printf '%s\t%s\t%s\t' "$workload" "$engine" "$trial" >> "$work/metrics.tsv"
  cat "$work/logs/$label.time" >> "$work/metrics.tsv"
}
lisp() { sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$1"; }
# Warm ASDF and build Rust separately; no compilation inside timed trials.
"$timer" -f '%e %M' -o "$work/logs/rust-build.time" \
  cargo build --locked --release --manifest-path "$lab/oracle/Cargo.toml" > "$work/logs/rust-build.out" 2>&1
oracle="$CARGO_TARGET_DIR/release/lemora-lisp-oracle"
"$timer" -f '%e %M' -o "$work/logs/lisp-warm.time" \
  sbcl --noinform --no-userinit --no-sysinit --script "$lab/run-tests.lisp" > "$work/logs/lisp-warm.out" 2>&1
"$oracle" > "$work/logs/oracle-warm.out"
lisp "$lab/differential.lisp" > "$work/logs/lisp-differential-warm.out" 2> "$work/logs/lisp-differential-warm.err"
cmp "$work/logs/oracle-warm.out" "$work/logs/lisp-differential-warm.out"
# Five paired trials; reverse execution order on alternating trials.
for trial in 1 2 3 4 5; do
  if (( trial % 2 )); then
    measure differential rust "$trial" "$oracle"
    measure differential lisp "$trial" sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$lab/differential.lisp"
  else
    measure differential lisp "$trial" sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$lab/differential.lisp"
    measure differential rust "$trial" "$oracle"
  fi
  cmp "$work/logs/differential-rust-$trial.out" "$work/logs/differential-lisp-$trial.out"
  cmp "$work/logs/oracle-warm.out" "$work/logs/differential-rust-$trial.out"
done
# Match the original finite census, not the later extended frontier campaign.
# Archived sources are copied only into the persistent workspace.
build_reference_test() {
  local name="$1" ref="$2"
  local src="$work/reference-$name"
  mkdir -p "$src"
  git archive "$ref" problems/wolfram-s-combinator | tar -xf - -C "$src"
  export CARGO_TARGET_DIR="$work/cargo/$name"
  "$timer" -f '%e %M' -o "$work/logs/$name-build.time" \
    cargo test --release --locked --no-run --manifest-path "$src/problems/wolfram-s-combinator/search/Cargo.toml" \
    > "$work/logs/$name-build.out" 2>&1
  mapfile -t tests < <(find "$CARGO_TARGET_DIR/release/deps" -maxdepth 1 -type f -executable -name 'lemora_pure_s-*')
  test "${#tests[@]}" = 1
  reference_test="${tests[0]}"
}
build_reference_test census13 e9cc6dd053850d832ebb9dbd305301712e834812
measure census13 rust 1 "$reference_test" thirteen_leaf_compact_frontier --ignored --nocapture
measure census13 lisp 1 sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$lab/census13.lisp"
grep -F 'frontier13 total=208012 divergent=119946 exposed=1483251 certified=76033 rescued=0 unknown=14' "$work/logs/census13-rust-1.err"
grep -Fx 'CENSUS13 208012 119946 1483251 76033 0 14' "$work/logs/census13-lisp-1.out"
grep -Fx 'CENSUS13_EXACT_PASS' "$work/logs/census13-lisp-1.out"
build_reference_test census14 6aba122db277f4ee236314de8b48e1f2146ee6d8
measure census14 rust 1 "$reference_test" fourteen_leaf_compact_frontier --ignored --nocapture
measure census14 lisp 1 sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$lab/census14.lisp"
grep -F 'frontier14 total=742900 divergent=477885 exposed=6317434 certified=372773 rescued=0 unknown=183' "$work/logs/census14-rust-1.err"
grep -Fx 'CENSUS14 742900 477885 6317434 372773 0 183' "$work/logs/census14-lisp-1.out"
grep -Fx 'CENSUS14_EXACT_PASS' "$work/logs/census14-lisp-1.out"
# Matched original compact checker with the same 27 rejection controls.
build_reference_test compact c1f3122f2f891b9a5fb8aaf6d85cf9ebb2ff642e
git show 9b2f14eadb60bf1a664648e6180eee3e1aacfb4a:research/lisp-migration/compact-replay.lisp |
  sed 's|(merge-pathnames "lemora-search.asd" \*load-truename\*)|(merge-pathnames "research/lisp-migration/lemora-search.asd" *default-pathname-defaults*)|' \
  > "$work/compact-matched.lisp"
measure compact rust 1 "$reference_test" fourteen_leaf_compact_proof_replay --nocapture
measure compact lisp 1 sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$work/compact-matched.lisp"
test "$(grep -c 'rejection_controls=9' "$work/logs/compact-rust-1.err")" = 3
test "$(grep -c '^COMPACT_REJECTIONS .* 9$' "$work/logs/compact-lisp-1.out")" = 3
grep -Fx COMPACT_REPLAY_PASS "$work/logs/compact-lisp-1.out"
# Record Lisp-only generation/export/validation separately; not a Rust comparison.
measure compact-generation lisp 1 sbcl --noinform --no-userinit --no-sysinit --script "$work/measure.lisp" "$lab/compact-replay.lisp"
grep -Fx COMPACT_REPLAY_PASS "$work/logs/compact-generation-lisp-1.out"
grep -h 'BENCH_GC_SECONDS' "$work"/logs/*lisp*.err > "$work/gc.txt"
# Median and full range for the five paired workload measurements.
for column in 4 5; do
  if (( column == 4 )); then metric="wall_s"; else metric="max_rss_kib"; fi
  awk -F '\t' -v c="$column" 'NR>1 && $1=="differential" {print $2 "\t" $c}' "$work/metrics.tsv" |
    sort -k1,1 -k2,2n |
    awk -F '\t' -v metric="$metric" '
      { n[$1]++; value[$1,n[$1]]=$2 }
      END {
        for (e in n) {
          if (n[e] != 5) exit 1
          printf "%s %s median=%s min=%s max=%s\n", e, metric, value[e,3], value[e,1], value[e,5]
        }
      }' >> "$work/summary.txt"
done
cat "$work/metrics.tsv" "$work/summary.txt"
echo BENCHMARK_PASS
