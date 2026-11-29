# Common Lisp migration — owner-approved engineering campaign

Activated 2026-11-29. Mathematical campaign 4 is paused, not abandoned. Source of truth: this branch and STATE.md. Research resume checkpoint: research/frontier14 at c1f3122f2f891b9a5fb8aaf6d85cf9ebb2ff642e. Preserve the separately verified Lean branch research/frontier14-compact at 243706395d33b487b36a5a05b9437458eb5d1d3c, and all evidence, including case74 pilot run 46289170548. At pause: 183/183 computational witnesses, 115/183 kernel-verified residuals. No new mathematical campaign execution until migration accepted and owner resumes it.

## Scope and design decisions

- Common Lisp/SBCL is the default for new computational search, symbolic research, exact arithmetic, certificate generation, and research-only orchestration. ASDF systems and FiveAM tests; pin libraries through existing Nix lock. No npm, global installs or unpinned runtime downloads. Use native SBCL compilation and SLY-compatible interactive development; terminal/CLI first.
- Migrate the **active Wolfram search engine**, including pure and marked terms, bounded rewriting, reachability, automata, protection classifiers, shared DAG evaluation, enumeration, compact certificate checking and export. The three source files are the behavioral reference. Port substantive experimental helpers used to resume the current campaign; do not rederive or alter the underlying theorems.
- Retain Rust during parity work and afterward as a frozen independent oracle. The other 14 historical Rust crates are parked experiments, not part of this active rewrite. Keep them and their historical CI reproducible. Convert an old crate when its research campaign is reactivated or the owner expands scope. If an active hot kernel fails a measured performance gate, retain it behind a documented bounded data interface; do not claim a pure-Lisp cutover while active Rust paths are silently required.
- Lean/Mathlib, Nix, LaTeX, upstream checker, pinned normalization automaton, exact datasets, existing proof text and artifacts remain untouched in semantics. Lean is the proof authority. Maintain canonical wire formats and explicit outcomes (unknown/budget is not negative). Never read untrusted text as executable Lisp; use schema-aware parsers and immutable-by-contract data. Keep thin shell launchers and GitHub YAML, plus low-bandwidth dependency setup and upstream submission integration; migrate newly authored research computation/generation scripts from ad-hoc glue only where useful.
- Separate migration branch; no main merge or external submission without applicable authorization. Review concurrent changes before integrating migration into paused research branch. No browser automation.

## Baseline inventory

Pinned active source: rust lib.rs 4fad36d0e0a2268149e056b39787524e50011f55 (788 lines, 34 tests); symbolic.rs b3f499ac30cc381c4fc84376783780264ec73c04 (4495 lines, 91 tests, 12 ignored); compact.rs 86ac15591da2a34d22d63ccd08e2af836765c7d6 (177 lines, one test). 126 test declarations including 12 ignored. No external Cargo dependencies. Active crate lemora-pure-s. Source snapshot is the semantic oracle, not an estimate of Lisp performance. Fifteen crates across Lemora total; only the active one is in migration scope. Baseline audit must enumerate tests, APIs, corpus inputs/outputs, exact arithmetic widths and known bounded-search semantics.

## Staged roadmap

| Phase | Deliverable | Acceptance gate |
|---|---|---|
| L0 Freeze and inventory | Pause queue, durable checkpoint, pinned reference, test/API inventory | Evidence and branch verified; no lost research |
| L1 Toolchain and kernel | SBCL + ASDF/FiveAM under unchanged flake lock; pure S and marked term model, selectors, size bounds, parsing, reachability | Clean Nix CI; Rust-vs-Lisp differential results for small trees, all five orders, malformed input and budget controls |
| L2 Finite algebras | Automata validation/evaluation, saturation, minimization and provenance, pinned normalization table | Golden state counts, exact relations, equivalent language on bounded corpus and product checks |
| L3 Symbolic research | Port active protection/observation algorithms and classifier families; preserve public behavior and historical test contracts | Ported tests + cross-language fixtures, 13-leaf census and exact residual checks; all unsupported APIs explicitly inventoried |
| L4 Compressed execution | Interned DAGs, explicit proof circuits, exact bignum leaf counts, compact certificate checker and deterministic export | Replay all three compressed witnesses, 27 rejection controls; source and manifest compatibility, no expanded huge trees |
| L5 Full frontier replay | Reproduce exact staged 14-leaf census and residual ledger from original inputs | 6,690,390 divergent markings: 6,317,434 exposed, 372,956 protected, zero unknown, 183 exact residual IDs and witness outcomes; no count-only substitution for input identity |
| L6 Performance and delivery | Benchmark same workloads, Nix/ASDF clean build, reproducible CLI, documentation and CI | Record median/range of >=5 small workload trials, elapsed/RSS and GC; matched runner/toolchain/corpus; full-census and compact replay at least once. Aim for <=2x Rust wall time/RSS on representative hot workloads; if exceeded, optimize or retain narrowly scoped Rust kernel with explicit rationale. Report actual rather than invented timings |
| L7 Cutover and return | Switch active search defaults, verify regression and certificate generation, integrate into paused research branch, preserve Rust oracle and fallback | All active contracts covered or explicit documented retained kernel; clean CI, no change to proof semantics; owner sees completed status and can resume research from the exact checkpoint |

No artificial iteration target. Stop migration when these gates are met; do not expand into parked problem ports or rewrite working formal proof infrastructure. If a gate is blocked, report exact cause and continue independent approved migration tasks. No research frontier expansion until resume.

## Tracking

L0 complete once this roadmap is persisted. L1 next: inventory source test names and generate deterministic cross-language fixtures from Rust reference; create small Lisp kernel and CI. All later gates pending. Record exact commit/run IDs and remaining API/test contracts in STATE.md and migration ledger. Use the existing philosophy repository as reference, not a dependency or proof of performance.
