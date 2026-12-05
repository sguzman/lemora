# Exact prime-window reformulation of H2

2026-12-05 UTC. Informal lemma, not Lean checked. Target oeis-a000166.R1.H2.R4.H2.

For even n>10000 and odd prime q, an odd r with 0<2r<n and q | n-r exists exactly when q<n/3 or n/2<q<n. All inequalities here are strict, equivalently 3q<n or n<2q and q<n.

Proof: write n-r=tq. As n is even and r,q odd, t is positive odd. The range r>0 and 2r<n is equivalent to n/2<tq<n. If t=1, this gives n/2<q<n. If t>=3, then 3q<=tq<n, hence q<n/3. Conversely, for q<n/3, if q>n/4 choose t=3: n/2<3q<n. If q<=n/4, choose the largest positive odd t with tq<n. The next odd multiple is >=n, hence tq>=n-2q>=n/2. Equality tq=n/2 can only occur when q=n/4 in this case (otherwise the lower bound is strict). At q=n/4, n=4q and t=3, so tq=3q>n/2, contradiction. This yields r=n-tq. For n/2<q<n choose t=1. q=2 cannot divide odd n-r.

By upstream A000166.signed_mod_reduce (credit @Heart-galaxy), for every admissible r, D_n congruent -D_r modulo q. Thus H2 is exactly equivalent to: for every even n>10000, there is an odd prime q in the two windows above at which D_n is a quadratic nonresidue. No need to search offsets separately; their existence is automatic once q and the character are known. The same equivalence holds with A_(n mod q), permitting modular evaluation without constructing D_n.

Consequence: an H2 exception forces D_n to be square-compatible modulo every odd prime below n/3 and every odd prime strictly between n/2 and n. Primes in the middle gap are not admissible. This is a necessary and sufficient local-character criterion, not a proof of the existence of a negative character in either window.

Independent bounded JS check: all 449955 pairs (even n from 4 through 20000, odd primes q<200) agreed between the least-odd-representative condition and the strict window inequalities. No discrepancies.

The standard least quadratic nonresidue bounds for a character of conductor depending on D_n cannot be applied directly to conclude a prime below n/3: the squarefree part of D_n may be huge, and the classical bounds in terms of conductor do not give the required scale. An actual new argument would need to exploit the recurrence or special arithmetic of this character. This is a precise next proof obligation, not evidence that the conjecture is resolved.

## Integration evidence

Exact H2 preflight run 47467912985 passed on 2026-12-05 02:40 UTC: exact brief retrieved, five points, zero agents, no matching open PR title, no merged exact proof, zero rejected submissions. The brief calls the result known but contains no actual reference proving H2 in the retrieved text. Treat that claim as unverified; literature audit remains open. Full known H1 proof kernel control run 47467924897 passed with permitted axioms, artifact 15909803241. Lint-only default restored at 1865efd5dbfc65a9dfaddcb02bf50bb12b051a1a. These checks establish infrastructure, not a solution of H2 or a live desk lease.

Next: attempt Lean formalization of the prime-window lemma as internal research, and assess whether a recurrence-specific character estimate or a constructive prime family could discharge the exact universal obligation. No external claim or submission.
