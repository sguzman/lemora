# L6 matched benchmark harness (staged, not run)

Run from the migration branch root after L4/L5 correctness gates pass, in a single GitHub hosted runner with a full checkout:

```bash
nix develop ./research/lisp-migration -c bash research/migration-bench/benchmark.sh
```

No automatic benchmark CI trigger yet: the existing four verification workflows are still queued. This source is staged outside the migration workflow's push path to avoid another redundant migration run. When the queue clears, add a dedicated benchmark job, full checkout history, upload the entire .workspace/lisp-migration/bench evidence directory and record exact commit/run/job IDs. The harness has not been executed, and its build/test discovery and metrics still require validation.

- Five paired differential-suite runs (33,781 exact records) with alternating implementation order and byte-identical outputs. This is an end-to-end small-corpus/multi-kernel measurement, including startup and I/O. No claim that it isolates contraction throughput.
- Full 13- and 14-leaf baseline census runs: original historical Rust test snapshots at e9cc6dd053850d832ebb9dbd305301712e834812 and 6aba122db277f4ee236314de8b48e1f2146ee6d8; exact prior budgets and counters. Lisp census includes exact residual-identity checks; account for this extra work when interpreting timing.
- Compact matched verification: original Rust proof replay versus original Lisp verification-only script (three circuits, 27 rejection controls, same inputs). Native generation/export is measured separately; not compared to checker-only Rust.
- Nix setup/build/warmup outside timed trials. GNU time wall time and max RSS, SBCL GC seconds, runner CPU, versions, lock hash, source SHA, raw outputs. Five trials for differential suite, single trials for large census and compact. Report medians/ranges for both wall and RSS from raw records, not speedup based on old CI timestamps. Keep cold builds distinct.
- Aim at <=2x Rust wall/RSS on representative kernels. If aggregated workload exceeds the target, isolate expensive kernels before deciding what to optimize or retain. Compare actual evidence and never claim performance from staged source.

Still required: release Nix package, ASDF build/cache validation, native CLI, verified benchmark results and full cutover checks. No math research expansion.


## L6 optimization checkpoint (2026-11-30 UTC)

Source: `51818b0a586330d717c3e540f872d3e4ae5179e5`; [matched CI run 46329969525](https://github.com/sguzman/lemora/actions/runs/46329969525), BENCHMARK_PASS, raw evidence uploaded.

| Workload | Rust seconds | SBCL seconds | Rust peak KiB | SBCL peak KiB |
|---|---:|---:|---:|---:|
| Differential (five-trial median) | 1.40 | 7.97 | 25260 | 418752 |
| Census 13 | 5.74 | 7.22 | 63268 | 246644 |
| Census 14 | 26.97 | 31.17 | 226016 | 277632 |
| Compact replay | 0.08 | 0.61 | 19496 | 187392 |

Differential SBCL range 7.84–8.09 s; Rust 1.39–1.42 s. All exact-output checks passed. Historical SBCL median 17.47 s is from a different runner; the within-run Lisp/Rust ratio improved from historical 16.33 to 5.69. Do not attribute the entire absolute difference to code changes without a same-run historical comparison. Next: reprofile optimized differential suite, target remaining hot paths, retain Rust oracle; production cutover pending.
