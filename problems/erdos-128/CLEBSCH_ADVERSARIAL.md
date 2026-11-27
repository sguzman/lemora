# Adversarial matching-side counterexample

2026-11-27. Purpose: falsify or strengthen the restricted witness
conjecture rather than repeat random-weight experiments. An exact
integer objective evaluates minimum matching-side cost, independence
mass (56 maximal independent sets obtained from all 393 independent
sets), and total edge mass. Search used a fixed-seed u32 LCG (781),
70 restarts, 1200 mass-transfer mutations per restart, initial weights
1..20, moves of up to 8 units between randomly chosen parts. Objective
is matching-side cost/N² penalized by 2 max(0,alpha/N-0.3999) and
max(0,0.1752-rho); accept nondecreasing objective or a 3/1000 random
move. Floating comparisons only guide exploration; result is verified
with exact integers. Found at iteration 83786 of 84000 budget;
65564 encountered states meet both strict screening bounds (duplicates
possible, not a count of distinct graphs).

Weights w=[24,0,14,4,4,0,0,8,20,2,27,26,0,2,4,26].
N=161, maximum independent mass=64, edge mass=4884.
alpha=64/161<2/5, rho=9768/25921~0.37684. These evade the two
selected sufficient conditions; other known bounds have not all
been ruled out. The exact optimized parity-class half cost is 524.5,
or 1049 in doubled-cost units. 25*1049=26225>25921=N².
Thus the ten-side construction is NOT universal, even outside the
two selected known bounds. This is a counterexample to a sufficient
construction, NOT to the Erdos sparse-half conjecture.

Unrestricted exact exchange enumeration of doubled capacities
finds cost 1548 at half mass 161, i.e. original cost 387.
Explicit doubled witness [5,0,28,0,8,0,0,16,40,0,0,52,0,4,8,0].
All entries nonnegative and bounded by twice their original
capacities, sum=161; 50*1548<=4*161². The normalized true optimum
is 387/25921~0.01493, well below 1/50.
Independent Rust regression will verify all these statements; CI
pending. The elementary matching formula and previous 10000-vector
sparse regression have passed the prior Rust job; Lean status pending.

Prior-art search: Razborov 2022 primary source
https://arxiv.org/abs/2104.09406 and current problem progress
https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0128
(accessed 2026-11-27) list the general problem as open and prior
structural regimes. The published results do not establish originality
of any of our restricted witness approaches. Next: investigate a
broader induced matching/low-degree support class, with the explicit
negative control, or reassess the research direction if the gap
between the restricted and global optimum remains large. Do not
claim a novel complete theorem or prize result.
