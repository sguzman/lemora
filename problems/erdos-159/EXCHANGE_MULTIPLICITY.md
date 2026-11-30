# Exchange bounds by independent-set neighbor multiplicity

2026-11-28 UTC. Candidate informal result; originality unconfirmed.
Let G be finite simple C4-free, I maximum independent of size k>=1,
B_r={v outside I: |N(v) intersect I|=r}, m_r=|B_r|, 1<=r<=k.
Maximum implies no B_0. For S subset I, let W_r(S) consist of
vertices of B_r with all I-neighbors in S. Replacing S with any
independent subset of W_r(S) cannot enlarge I; hence alpha(W_r(S))<=|S|.
Deleting at most one endpoint per edge shows |W_r(S)|-e(W_r(S))<=|S|.

For fixed v in B_r, the I-neighbor sets of its neighbors in B_r
are pairwise disjoint: otherwise v and an I vertex have two common
neighbors, a C4. Consequently d_{B_r}(v)<=k/r. Also at most r such
neighbors share an I-neighbor with v, by the same codegree property.
Any two distinct B_r vertices share at most one I-neighbor.
Write E_1 for edges in B_r sharing one I-neighbor and E_0 for
edges sharing none. Thus E_1<=r*m_r/2 and E_0<=k*m_r/(2r)
(the latter bound could also be used on total edges).

Choose each member of I for S independently with probability p.
A vertex survives with probability p^r; an edge in E_1 with
p^(2r-1), and an edge in E_0 with p^(2r). Averaging yields
    p^r*m_r - p^(2r-1)*E_1 - p^(2r)*E_0 <= p*k.
For r>=2 and p=1/(2r*k^(1/r)), the shared-edge cost after dividing
by p^r is at most (r/2)*p^(r-1)<=1/4; the disjoint cost
at most (k/(2r))*p^r<=1/4. Hence
    m_r <= 2*(2r)^(r-1)*k^(2-1/r).
For r=1, the vertices with sole neighbor i form a clique by the
exchange condition, and a neighborhood is a matching, so each
i has at most two private neighbors. Thus m_1<=2k.

Sharper r=2: for k>=16 take p=1/sqrt(k), giving
shared cost <=p<=1/4, disjoint cost <=k*p^2/4=1/4.
Then m_2<=2*k^(3/2). For k<16 use m_2<=binom(k,2)
(unique pair) <=2*k^(3/2). Equivalently m_2^2<=4*k^3.

Restricted consequence: if a fixed positive fraction of outside
vertices have multiplicity <= a fixed R>=2, then N=O_R(k^(2-1/R))
(with constant also depending on the fraction), yielding a
polynomial independence improvement for this class. It does not
prove the universal target, since r may grow and constants depend
on r. The basic pair budget sum_r binom(r,2)m_r<=binom(k,2)
only limits the tail by O(k^2/R^2), not polynomially for fixed R.
Even classical logarithmic improvement allows increasing multiplicity.
Next: explore stronger simultaneous/mixed-class exchange bounds or
structural reasons for bounded multiplicity in a large fraction.
Do not mistake these restricted bounds for a solution.

Related literature: Mubayi–Williford, DOI 10.1002/jgt.20251,
reports alpha(ER_q) of order q^(3/2) for the orthogonal polarity
graph (N of order q^2). This is a useful dense positive control,
not a universal bound. Limited literature search for exact
multiplicity-exchange inequality did not identify direct overlap;
not a novelty audit.

Controls: previous Rust run 46091971008 job 140814721043 passed
2 tests, 33867 graphs including 8597 C4-free. New test enumerates
all maximum independent sets on C4-free graphs up to order six,
checks per-class edge budgets and exact p=1/2 expectation by
enumerating subsets, and integer r=2 conclusion. Finite controls
only; full probabilistic theorem not Lean-formalized. Prior Lean
job pending at start of this pass.
