# Modular Sidon defect: parity obstruction and literature boundary

2026-11-28 UTC. Eberhard and Manners, The Apparent Structure of Dense Sidon Sets, Electron. J. Combin. 30 (2023), P1.33, https://doi.org/10.37236/11191 and https://arxiv.org/abs/2107.05744, explain a common finite-projective-plane framework for known dense abelian Sidon constructions and conjecture a general structural explanation. This is a conjecture, not a classification theorem. The 2026 survey Sidon sets from Erdős and Turán to yesterday (https://doi.org/10.1112/jlms.70702) discusses modular examples and prime-power-related fluctuations. Abstract and indexed excerpts inspected, full proofs not audited. No uniform constant-deficit cyclic construction was found in this screening; this is not evidence of impossibility. Integer interval embeddings in a cyclic group of roughly twice the interval length preserve distinct differences but lose the leading constant. The same caveat applies to using a near-optimal modular construction at a different modulus.

## Parity and missing differences

Let S be a strict Sidon set of size k in Z/m, m even. Set e=m-1-k(k-1) >=0, and let D be the missing nonzero differences. Then |D|=e, D=-D, and the nonzero involution m/2 belongs to D (an occurrence would give two ordered representations). Write k0,k1 for counts in the two parity classes. Taking the nontrivial order-two character in the difference identity gives exactly

(k0-k1)^2 = k-1 - sum_{h in D} (-1)^h.

Indeed the squared character sum equals k+sum_{h nonzero represented}(-1)^h, and the full nonzero character sum is -1. Consequently there is an integer a with |a|<=k, a congruent k mod 2, and |a²-(k-1)|<=e. The missing involution is compulsory, so the remaining missing differences occur in pairs. Equivalently, e>=1 and e odd, and

a² = k-1-(-1)^(m/2) - 2 sum_{h in T} (-1)^h,

where T picks one element from each remaining inverse pair. This gives a necessary integer condition |a²-[k-1-(-1)^(m/2)]|<=e-1 and the corresponding congruence modulo 4 (the last term is congruent -(e-1) mod 4). For odd m the order-two argument is unavailable.

In particular let m=k(k-1)+2, so the elementary bound allows k and e=1. Then k-1-(-1)^(m/2) must be the square of an integer with parity k. For k=4j²+1, j>=1, m/2=k(k-1)/2+1 is odd; the square would have to equal k, which lies strictly between (2j)² and (2j+1)². Thus every such modulus has maximum strict Sidon size <=k-1. This is an infinite exact-size obstruction but only a one-unit loss. It cannot establish the unbounded deficit required for #552; decreasing k by one increases e by 2(k-1), overwhelming this square-distance obstruction.

The same difference identity for any nontrivial complex character chi is |sum_S chi|²=k-1-sum_D chi. This links missing difference sets to nonnegative character values, but mere nonnegativity and the bound |sum_D chi|<=e are weak when e=Theta(k), as in constant size deficit. No general arithmetic exclusion for unbounded deficit is established.

## Verification and next direction

Rust cyclic sum and quotient CI 46099181556 passed all five tests (8,190 subset cases). New parity filter checks the exact character identity for every strict Sidon subset in even cyclic orders up to 12, rejects the infinite family formula for j=1..100, and verifies no false exclusions on enumerated subsets. CI pending. Next examine non-sum graph construction/degree regularization as an alternative; preserve this modular restriction as a useful bridge to later Sidon work, not a solution. Novelty not established.
