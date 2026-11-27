# Erdős–Selfridge problem 647

Selected 2026-11-27. Open existential problem; £25 offered for an example, not for
a finite exclusion. No lease, external PR, prize claim or solution.

- https://www.erdosproblems.com/647
- https://lefttosolve.com/p/Erdos647.erdos_647
- https://www.erdosproblems.com/forum/thread/647
- https://arxiv.org/abs/2608.17880 (Mian–Siddique, kernel-checked exclusion to 10^9)
- https://github.com/scottdhughes/erdos647-proof-chain (modular and prime-chain reductions)
- https://github.com/veljjanoski/erdos647 (reported GPU exclusion to 10^22, not kernel-certified)
- https://doi.org/10.5281/zenodo.21084248 (Idén, direct sieve to 10^12)

Target as seen on Formal Conjectures default branch 2026-11-27:
```lean
theorem erdos_647 : ∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2 := by
  sorry
```
The exact pinned declaration still needs checking in CI. Here sigma 0 is the
divisor count. Verify the zero case and equivalence to the positive-integer
formulation before using a computational result for a Lean proof.

## Reformulation

For positive m < n, require tau(m) <= n-m+2. Equivalently every shift
1 <= k < n must satisfy tau(n-k) <= k+2.
A witness m excludes every integer n in [m+1, m+tau(m)-3] when nonempty.
This follows by rearranging m+tau(m)>n+2. A lower bound on tau(m) is enough.

Prior work is far ahead of any small CI sieve. Do not confuse reproducing a
finite benchmark with a new mathematical result. The 10^22 claim is a reported
uncertified computation; verify the literature, code and current status before
asserting a frontier. Mian–Siddique explicitly distinguish kernel checking
from native_decide and external computation.

## Campaigns

1. Baseline: independent divisor-count implementations, exact running maximum,
   relaxed-threshold tests, exclusion interval witnesses. Verify on CI.
2. Literature audit: reproduce modular restrictions (2520, then 41 residues
   modulo 46189) with documented hypotheses and independently checked tests.
3. Develop sound divisor lower-bound and prime-chain obstructions; formalize
   generic lemmas and audit axioms. Prioritize reducing residue families or
   establishing structural obstructions over brute-force range extension.
4. Search surviving families only if a new reduction makes it worthwhile.
   Measure cost, record negative results, and independently validate any survivor.
5. If a complete proof or explicit counterexample is discovered, verify against
   the unchanged pinned target. Obtain approval before upstream interaction.

## Commands

```sh
nom develop .#search -c cargo test --manifest-path problems/erdos-647/search/Cargo.toml --locked
nom develop .#search -c cargo run --release --manifest-path problems/erdos-647/search/Cargo.toml --locked -- 1000000 0
nom develop -c lemora lean problems/erdos-647/Intervals.lean
```

CI runs the Rust baseline and Lean/Mathlib verification independently. No
local QA needed for initial research. See RESULTS.md for evidence.
