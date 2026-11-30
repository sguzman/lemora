# Erdős #552 — screening and exact threshold

2026-11-28 UTC. Rank 3, historical $100 reward for proof or disproof of the second (asymptotic deficit) question, not finite values. Catalog source https://www.erdosproblems.com/552 (indexed text accessed; direct page blocked), https://www.erdosproblems.com/latex/552. Pinned primary formal statement inspected at https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/552.lean, namespace Erdos552, declaration erdos_552.parts.ii. It asserts for every real c>0 infinitely many natural n with R(C4,S_n)<=n+sqrt(n)-c. A refutation is a uniform lower bound up to a constant for all sufficiently large n. Reward availability unverified; no contact or submission.

## Known context
Catalog reports n+sqrt(n)-6n^(11/40)<=R(C4,S_n)<=n+ceil(sqrt(n))+1, lower due to Burr–Erdős–Faudree–Rousseau–Schelp and upper due to Parsons. Parsons exact values: n=q²+1 gives n+ceil(sqrt(n)); n=q² gives n+ceil(sqrt(n))+1 for prime powers q. Zhang–Chen–Cheng conjecture these two rounded forms always suffice, which would give a negative answer to the prize question. The reported 2026 finite result (https://erdosproblemaday.com/day/552-c4-star-46-vertex-witness) is not the asymptotic prize. The pinned declaration also records Chen's solved increment inequality R(n+1)<=R(n)+2 for n>=1; not an open target. Full primary proof audit pending.

## Exact extremal translation
For m>=1 let f(m) be the maximum minimum degree of a simple C4-free graph on m vertices. This is related to Erdős #85 (https://www.erdosproblems.com/85); the following derivation is elementary, not novel. A red C4-free graph avoids a blue S_n iff every complement degree is <=n-1, i.e. its minimum degree is >=m-n. Therefore a countercoloring on m vertices exists iff f(m)>=m-n. The exact threshold for n>=1 is R(C4,S_n)=min{m>=1:f(m)<m-n}. In particular R<=m iff f(m)<=m-n-1; monotonicity of the Ramsey property follows by restriction. This strict inequality matters by one vertex.

Counting unordered pairs of neighbors in a C4-free graph gives sum_v binom(d(v),2)<=binom(m,2), since any distinct pair has at most one common neighbor. Thus f(m)(f(m)-1)<=m-1 and f(m)<=sqrt(m)+1.

The prize question is equivalent to unbounded deficit sqrt(m)-f(m) along a sequence m->infinity. In one direction choose m=R(C4,S_n), so f(m)<=m-n-1 and sqrt(m)-f(m)>=n+sqrt(n)-m+1, since m>=n. For the reverse direction choose n=m-f(m)-1 (positive for sufficiently large m). Then R<=m and n+sqrt(n)-R>=sqrt(n)-f(m)-1. Since sqrt(m)-sqrt(n)=(f(m)+1)/(sqrt(m)+sqrt(n))<=1+2/sqrt(m), the deficit is at least sqrt(m)-f(m)-2-2/sqrt(m). As m->infinity, n->infinity. Unboundedness yields infinitely many n above any given constant deficit, as desired. A negative solution is equivalently f(m)>=sqrt(m)-O(1) uniformly for large m.

## Next research
Audit finite-geometry constructions and prime-gap losses in the known lower bound; investigate whether C4-free near-regular graphs of arbitrary orders with minimum degree sqrt(m)-O(1) can be constructed, or prove unbounded deficit via necessary structural constraints. Do not mistake edge-count bounds or missing prime powers for a proof of nonexistence. Explore local codegree deficiency, polarity graph deletions, and degree/integer feasibility as possible leads; finite search only for diagnostics. Exact pinned target remains open, no claim of reward or originality.

## Active campaign

[POLARITY_DELETION.md](POLARITY_DELETION.md) derives the standard spectral identity's consequence: induced polarity graphs retaining at least half the plane and constant degree deficit can delete only O(q) vertices. Prime-gap interpolation by arbitrary large deletion fails within this family; not a global nonexistence result. New Rust controls pending. Next investigate general near-regular codegree constraints and stability applicability.

## General structural constraints

[CODEGREE_DEFICIENCY.md](CODEGREE_DEFICIENCY.md) derives exact A²=J+diag(d-1)-B, bounded degree spread, O(sqrt(m)) maximum missing-codegree degree and nonleading squared eigenvalue concentration under constant minimum-degree deficit. Existing stability theorems found require special orders and much smaller edge deficit, so no polarity conclusion. New Rust regressions pending. Next examine constraints on B or independent constructions; no prize result.

## Cyclic sum graph route

[CYCLIC_SUM_GRAPHS.md](CYCLIC_SUM_GRAPHS.md): standard Sidon sum construction, converse if doubling image >2|S|, quotient autocorrelation capacity. Loop deletion alone cannot permit repeated differences for sufficiently large near-optimal cyclic constructions. Uniform bounded modular Sidon deficit would refute #552; not necessary for arbitrary graphs. Four previous Rust tests passed; 8,190 new subset controls pending. Next audit modular Sidon order interpolation or independent non-sum construction.

## Modular parity and literature screening

[MODULAR_PARITY.md](MODULAR_PARITY.md): Eberhard–Manners dense Sidon geometry is conjectural. Exact character identity and involution force maximal size k to fail at m=k(k-1)+2 for k=4j²+1. This rules out only the elementary maximal size, not bounded deficit. Five Rust tests passed; two new parity regressions pending. Next bounded non-sum construction screen, then consolidate/reassess. No full #552 result.

## Polarity extension and consolidation

[POLARITY_EXTENSION.md](POLARITY_EXTENSION.md): intact core permits <=2 old neighbors per added vertex; for t additions and e original edge deletions, e>=tL(L-2)/(8q), L=delta-sqrt(t)-1>=2. This restricts near-optimal extensions, not arbitrary graphs. Seven Rust tests passed; new two tests, three scalar Lean lemmas and consolidated manuscript pending CI. No credible global asymptotic route established. Next verify, reassess, and park unless a specific new mechanism emerges.
