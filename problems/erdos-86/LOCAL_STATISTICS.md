# Local degree constraints and an explicit local-statistics barrier

2026-11-28 UTC. Informal analysis; no proof/disproof of #86 and no novelty claim.

## A rooted-star degree budget
Write d(x) for selected degree, and S(x) for selected directions at x. For each i in S(x), count selected edges at x+e_i in directions j!=i. For each pair i,j both in S(x), at most one of the two cross edges can be selected, since both would complete a square. For i in S(x), j outside S(x), at most one cross edge is counted. Hence
    sum_{y adjacent to x in G} (d(y)-1) <= binom(d(x),2)+d(x)(n-d(x)),
or equivalently
    sum_{y adjacent to x in G} d(y) <= n*d(x)-binom(d(x),2).
Summing over vertices gives 3 sum_x d(x)^2 <= (2n+1) sum_x d(x). Jensen implies rho <= (2n+1)/(3n) when rho>0; rho=0 trivial. This is weaker than Baber's known bound. It is a classical-type double count, not an improved frontier. The pointwise version can be useful with more information on degree distribution.

## Local-square and 3-cube statistics are insufficient
Take a distribution on labeled Q3 subgraphs: with probability 4/5 choose a uniformly random cube automorphic image of the 9-edge graph with edges
    01,04,13,23,26,37,45,46,57
(vertices integers 0..7, adjacency by one-bit flip); with probability 1/5 choose the empty graph. Every one of the six squares in the first graph has three selected edges; all six in the second graph are empty. Every support graph is square-free and obeys the 3-cube even-defect parity. By symmetry, normalized face frequencies are p3=4/5, p0=1/5, all other types zero, and edge density rho=3/5. Restrictions to uniformly chosen squares and edges give consistent lower-dimensional marginals. The asymptotic signed-field necessary inequality (2rho-1)^2<=p0-p2opp is satisfied strictly (1/25<=1/5). Thus face-count, square-freeness, three-cube parity, and this asymptotic second-moment inequality alone, even with exact Q3 realizability, permit density 0.6.

This is deliberately a local relaxation, not a graph or a full flag-algebra feasible solution. In fact this particular distribution is ruled out by a further global star-moment condition. For three random distinct coordinate directions incident at a random vertex, let a_j be probability that j specified directions are all selected. In the 9-edge Q3 graph six vertices have degree 2 and two have degree 3, so its a1=3/4, a2=1/2, a3=1/4. For the mixture, (a1,a2,a3)=(3/5,2/5,1/5). In any cube family as n grows, choosing distinct directions rather than independently with replacement changes these moments by O(1/n); with X=d(x)/n in [0,1], a_j=E[X^j]+O(1/n). Cauchy-Schwarz gives a2^2<=a1*a3+O(1/n), contradicted here since 4/25>3/25. Thus one cannot extend the local mixture to an asymptotic family, even ignoring additional face constraints.

This explicit failure explains the need for stronger global consistency (higher-degree star constraints and flag algebra, not just face parity). It does not prove a barrier for all bounded-dimensional relaxations or improve the known upper bound. Do not repeat finite record searches.

## Verification
Prior expanded Rust run 46093212557 verifier job 140818654501 passed by job status; logs confirm test count. Initial Lean job still pending when inspected. Add exact Q3 rooted-star budgets for every square-free edge mask, exact local-mixture arithmetic and witness verification. No optimization or external compute. Next check CI and investigate scalable product/lifting construction obstruction.
