# Three-exception heavy-tail theorem

For ordinary mass a>=0 and combined exceptional mass B>=26a, all
three-exception Petersen blow-ups satisfy the sparse-half bound. This
covers an unbounded region, not merely a discrete grid.

The induced graph on the three exceptional vertices is triangle-free
and hence bipartite. One color class has mass at least B/2. Select mass
exactly B/2 from that independent class and a/2 from each of the seven
ordinary vertices. This gives total (7a+B)/2. There are at most eight
ordinary-ordinary base edges: Petersen is cubic with 15 edges, so
deleting three vertices leaves 15-9+e(X)=6+e(X)<=8. Their cost is at
most 2a². Each exceptional vertex has at most three ordinary
neighbors, so the cross cost is at most (3a/2)(B/2)=3aB/4.
No exceptional-exception cost occurs.

Write B=26a+h, h>=0. Then
(7a+B)²-50(2a²+3aB/4)=14a²+(57/2)ah+h²>=0.
For integer weights, reduce the real half to floor(N/2), then use
the pairwise exchange rounding argument (WEIGHTED.md) to obtain an
integer selection without increasing cost. No full graph-level Lean
proof yet. The scalar inequality and explicit finite light-side
support table are submitted to Lean CI. A doubled-integer witness
regression checks all 120 exceptional triples at bounded heavy
weights; CI pending.

The new theorem leaves only 3a<B<26a to cover in general.
For independent exceptional triples, B>=7a is trivially covered
by choosing the half entirely inside the independent triple.
For a=0, the heavy-tail argument already applies.

## Literature audit

Norin–Yepremyan, Sparse halves in dense triangle-free graphs (2015),
https://arxiv.org/abs/1311.5818, Theorem 6.3 establishes a local
Petersen stability theorem near balanced blow-ups. This is not a
stated arbitrary-weight theorem. The earlier one/two-exception
arguments allow ratios far from balance, but originality remains
unconfirmed: other structural results may imply them. Do not present
the family results as new published mathematics until a systematic
comparison is completed.

## Superseding prior-art finding

Razborov's Corollary 3.7 implies the full weighted Petersen family; see PRIOR_ART.md. This note is retained as a reproduction, not an originality claim.
