# Squarefree dependency forest and deterministic reconstruction

2026-11-28 UTC. Let E consist of the even component 2^a and
every odd component p^e with e>=2; let F be the other odd
bases (all exponent one). Work in the exact dependency graph
of DEPENDENCY_CUTS.md. Each vertex in F has exactly one
incoming edge of multiplicity one, since its valuation target
is one. If its parent also belongs to F, the parent prime q
is strictly larger: r|q+1 and q+1 is even, so r<q.
Hence the subgraph on F is a forest directed away from roots
whose unique parents belong to E. Every F vertex reaches an
E parent by following parents backwards along strictly
increasing primes in the finite graph.

This proves uniqueness of the squarefree completion given
all exceptional components E. Factor each q+1 for q in E,
and for every newly discovered odd prime outside E assign
exponent exactly one and factor its successor. Repeat.
Every new squarefree successor factor is strictly smaller,
and every squarefree vertex of a true completion is reachable
from E. Thus no undiscovered squarefree vertex can be appended.
Check all received valuations, including target a+1 at 2
and the specified exponent at each other base. Reject
overshoot immediately (all exact components, so all
contributions are monotone as new vertices are discovered).
Unlike propagating provisional exponent bounds, this is sound.
For fixed E, the descent tree is finite; factoring and node
caps in the implementation give INCONCLUSIVE, not rejection.
The test implementation reconstructs the unique completion or
rejects the given exceptional input without searching over F.

Quantitative bound: let R be the product of squarefree root
primes, I=R, and O all outgoing weighted factors from F to E.
For F nonempty the cut identity gives S_F/Q_F=O/R<2.
Since every odd component contributes a factor of two to O,
2^|F|<=O<2R. Also R divides the product of exceptional
successors. This gives a logarithmic bound in terms of the
fixed exceptional components, not a uniform upper bound.
The case F empty does not need a cut inequality.
Graham's known squarefree-odd-part classification is not
reproved; related descending closure and source methods are
present in prior work, and novelty is unconfirmed. The
reconstruction generalizes the exact fixed-E viewpoint but
does not bound the number or sizes of exceptional components.

Regression: reconstruct all five known examples from only
their exceptional components; verify unique parent, strict
descent and root-product bound, and check rejection and caps.
Lean scalar descent lemma only. Previous exact budget Rust
suite 15/15 passed (46085464917). An independent exhaustive
BigInt parity-mask scan verifies 11830 configurations,
265 ordinary abundance passes, 241 additional exclusions
under exact budget, leaving 24. The prior 235 was a relaxed
floating-point count. No new UPN frontier.
Next: investigate bounding exceptional components rather
than extending the existing finite support search. If no
credible new approach emerges, consolidate the campaign in
LaTeX and park. Prior Lean repair still pending.
