# Erdős 86 — square-free subgraphs of the hypercube

2026-11-28 UTC. Exact pinned target inspected at FormalConjectures/ErdosProblems/86.lean, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53:
```lean
∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
  H ≤ hypercube n →
    (1 / 2 + ε) * n * 2 ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →
      cycleGraph 4 ⊑ H
```
For every epsilon>0, eventually all subgraphs of Q_n of density at least 1/2+epsilon contain a square. Equivalent to limsup ex(Q_n,C4)/|E(Q_n)| <=1/2. Every other edge layer is C4-free, choosing the larger of the two parities, giving >=1/2. Averaging over coordinate subcubes shows normalized maxima nonincreasing, so the limit exists. To disprove need an asymptotic fixed positive gap, not a finite record. Live Left to Solve inaccessible; indexed Erdős Problems page reports open/$100 (https://www.erdosproblems.com/86). Alon–Krech–Szabó and Conlon report $100 for solution (https://www.cs.tau.ac.il/~nogaa/PDFS/aszabo8.pdf, https://www.its.caltech.edu/~dconlon/HypercubeCycle.pdf); primary original offer and precise polarity not independently inspected. No payout guarantee, lease, submission.

## Frontier audit
- Baber, Turán densities of hypercubes, arXiv:1201.3587v2, https://arxiv.org/abs/1201.3587, asymptotic upper bound 0.60318 using flag algebras. Brass–Harborth–Nienborg 1995 lower bound (1+1/sqrt(n))/2 for powers of four; general bounds also approach 1/2. No later complete resolution found in limited search.
- Minamoto latest v5 (2026-08-28), https://arxiv.org/abs/2603.29127v5: odd-square subclass g(6)=132, g(7)=304, g(8)=682; ex(Q7,C4)>=304, ex(Q8,C4)>=682. v5 explicitly credits older fully frustrated hypercube results and does not independently reproduce Harborth–Nienborg's unrestricted Q6 upper bound. Earlier v1-v4 Q8=680 lower bound superseded. Odd-square means each square contains one or three selected edges; this is stricter than square-free. Full v5 abstract inspected, full proof not yet.
- Recent claimed Q9 lower bound 1531 (https://erdosproblemaday.com/day/86-hypercube-q9-1531), independent certificate not yet checked. Not an asymptotic result. Avoid duplicating finite record search.
- Known exact n=1..6: 1,3,9,24,56,132 (published/secondary reports; check individual references before asserting independent verification).

## Starting reductions
Each square is defined by two free coordinates and remaining fixed bits; every edge belongs to n-1 squares. Thus at most three selected edges per square implies density <=3/4 for n>=2. Alternating edge layers give >=1/2. For odd-square edge sets, use signs a_i(x) in {+1,-1} on undirected edges and impose product around every square=-1. Standard canonical fully frustrated signs b_i(x)=(-1)^(sum_{j<i}x_j) have this property; ratio of any two such sign assignments is a cut/gauge (integrate along paths using commutation and backtracking). Signed adjacency matrices of canonical coordinate flips anticommute and square to identity, giving A^2=nI and spectral density upper bound 1/2+1/(2sqrt(n)). This is classical and only for odd-square subclass. Need quantify how general C4-free graphs evade it. Do not claim this as novel.

## Bounded screening plan
1. Inspect full Minamoto v5 and classical bounds, implement exact Rust cube/face indexing and verifier, layer and odd-square gauge controls; exhaustive edge masks through Q3 (2^12=4096) and gauge assignments through Q4 (2^15=32768 modulo global sign). Verify signs and square counts independently. Lean supporting scalar and parity lemmas. Objective: distinguish unrestricted from odd-square frontier, not a new record.
2. Investigate quantitative defect extension: for arbitrary square-free sign assignment, even-square faces break anticommutation. Derive spectral error budget / local corrections and test on bounded controls; seek a rigorous implication of positive density excess. Objective: bound density by 1/2+o(1) under specified defect assumptions, or construct obstruction.
3. Examine product and lifting constructions; a finite density above 1/2 does not suffice, and direct Cartesian product introduces squares. Seek explicit scalable construction with fixed density gap or rigorous barrier. If none credible, review rather than blind high-dimensional search. No full proof or prize.

## Frontier update
Wang arXiv:2611.14906 (November 11, 2026) reports g(9)=1532 and asymptotically sharp odd-square constructions. See ODD_SQUARE_CONTROLS.md. Full proof not audited; unrestricted target unresolved.
