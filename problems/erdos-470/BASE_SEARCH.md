# Fixed-base search feasibility experiment

2026-11-27. Budget per k: at most 50,000 entered nodes and
1,000,000 prime probes (candidate visits plus trial divisions).
Exact arbitrary-precision integer reference prototype, with
deduplication on (u, selected-unfixed bases, r, last base).
Ascending prime order, exponent branches in ascending order.
Excess-630 equation only. No paid compute or new frontier claim.

Additional sound pruning: let t0=u*product(S), setting every
unfixed exponent to one and ignoring unselected bases.
Every completion has t>=t0 and sigma(t)/t>=sigma(t0)/t0.
If A*sigma(t0)-B*t0>C, then A*sigma(t)-B*t>C.
Reject the whole branch. This improves constant factors but
does not solve the practical branching problem.

Reference results with that pruning, stopping on first budget:
k  entered*  unique  prime-probes*  pruned  max-depth  result
4  1         1       0              0       0          complete
5  50001     37728   802946         20465   10         node cap
6  7602      7602    1000001        7592    10         probe cap
7  7602      7602    1000001        7592    10         probe cap
*Reference counters increment before the cap check (the final
over-budget attempt was not processed). Zero witnesses found.
For k=5,6,7 only the first root-prime branch was entered.
k=4 exclusion follows immediately from the root bound and is
weaker than existing reported results. All other results
INCONCLUSIVE, not exclusions. The reference was run in a
tool-side BigInt interpreter; the repo implementation is
checked u128 Rust with the same traversal and hard caps,
and may stop earlier on overflow. Its independent CI is pending.
The Rust test logs outcome and statistics for each k and treats
only k=4 as a required completed exclusion.

Previous CI 46083300025 passed 12 Rust tests and all eight
supporting Lean scalar lemmas. No full proof of tree completeness
in Lean. The finite branching theorem does not bound k and does
not make the search feasible by itself. A stronger prime interval
or factorization-based tail is needed to compete with prior work.

Next: attempt a genuinely distinct odd-core construction rather
than repeat the same multiplier tree. If no credible method,
park #470(i) and advance under the approved queue. No solution.
