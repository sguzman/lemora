# Two-edge cuts and terminal path spectra

2026-11-27. Literature audit: Ducoffe–Dumitru (arXiv:2609.28594)
already establish bridgelessness and a restricted cut-vertex
decomposition for globally minimal counterexamples, as confirmed
by MathWorld's Erdős–Gyárfás conjecture summary. No novelty claim
for these reductions. Direct arXiv PDF/HTML retrieval failed this
turn; do not infer details not inspected. Additional independent
2026 excess-degree work at
https://github.com/ZackaryLoevseth/erdos-64-excess-degree-bounds
needs review before attempting degree-bound improvements.

## Conditional two-edge-cut restriction

Let G be a minimum-order hypothetical counterexample, and let a
two-edge cut separate disjoint nonempty vertex sets A and B, with
distinct terminals a1,a2 in A and b1,b2 in B. Assume each terminal
pair is nonadjacent within its own side. Write P_A, P_B for the sets
of lengths of simple terminal-to-terminal paths in the two induced
sides. Every cycle crossing the cut uses both cut edges, so its
length belongs to P_A+P_B+2; conversely every such pair of paths
gives a simple crossing cycle because the sides are disjoint.

Closing either side by adding its missing terminal edge restores
minimum degree at least three and produces a smaller simple graph.
By minimality it has a dyadic cycle, necessarily containing the
new edge (otherwise already present in G). Thus each side has a
terminal path of length 2^k-1 for some k>=2. Define K_A and K_B
as the sets of those exponents. Both are nonempty, and they must be
disjoint: equal exponents on both sides give a crossing cycle of
length 2*(2^k-1)+2=2^(k+1). Also |A|>=2^min(K_A),
|B|>=2^min(K_B). This is a necessary restriction, not a proof
that such cuts cannot occur. If both terminal pairs are adjacent,
the two internal edges plus cut edges form a 4-cycle. When one
pair is adjacent or cut edges share an endpoint, the closing-edge
argument does not apply as written.

Exact Rust terminal path spectra (64-vertex cap), explicitly
budgeted, and crossing-sum decision function added. Tests cover
225 pairs of simple paths and all 4096 pairs of four-vertex sides
with distinct terminals, as well as malformed/budget cases in
the existing verifier. Lean verifies only the arithmetic identity.
CI pending. This is an elementary research reduction; originality
unestablished. Search for the exact two-edge-cut formulation was
inconclusive, so no publication claim.

Next: extend to three-edge cuts (any crossing simple cycle uses
two cut edges) and use path-spectrum incompatibilities to constrain
minimality/gadget compositions. Audit existing window-calculus
literature first. Avoid small graph searches below published bounds.

Reward note: the historical UCSD problem list explicitly advertises
$100 proof / $50 counterexample
(https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/PowerOfTwoCycles.html),
whereas the maintained database lists $1000 without polarity.
Amounts and eligibility are not interchangeable; current payable
terms remain unverified.
