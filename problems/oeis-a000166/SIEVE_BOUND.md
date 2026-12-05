# Exceptional-set sieve for the derangement witness conjecture
2026-12-05 UTC. Informal proof, not Lean-checked. Classical sieve application; no novelty claim and no solution of the exact H2. The only target remains oeis-a000166.R1.H2.R4.H2.

## Theorem (arbitrarily large fixed logarithmic saving)
Let E(X) count even integers 10000<n<=X for which no odd r with 2r<n and prime q dividing n-r satisfies (-D_r | q)=-1. For every fixed real B>0,
    
    E(X) = O_B(X/(log X)^B).

In fact, for any fixed set R of k distinct odd integers >=3, let E_R(X) count even n>max(10000,2 max R) with no witness whose offset r lies in R. Then E_R(X) = O_R(X/(log X)^(k/2)).

## Proof
1. Write n=2m and discard the finite initial interval n<=2 max R. For any prime p>max(2,k,max R) exclude the residues m=r*2^{-1} mod p for each r in R with chi_r(p)=(-D_r|p)=-1. We may also discard all p dividing any D_r. Every such forbidden residue gives a valid witness; all r in R meet the size constraint. For these p the residues are pairwise distinct. Define nu(p)=# {r in R : chi_r(p)=-1}; 0<=nu(p)<=k<p. Restrict the sieve prime set to nu(p)>0. No independence of different chi_r is assumed.
2. D_r>0 for r>=3, so -D_r is a negative nonsquare integer. The associated quadratic character is nonprincipal, with a fixed fundamental discriminant (finite excluded primes do not matter). The prime number theorem in arithmetic progressions gives, for each fixed r, sum_{p<=z, chi_r(p)=-1} (log p)/p = (1/2) log z+O_r(1). Thus g(p)=nu(p)/p (zero on omitted primes) satisfies sum_{p<=z} g(p) log p=(k/2) log z+O_R(1), and sum_p g(p)^2 log p converges. This yields sieve dimension k/2.
3. For squarefree d supported on sieve primes, CRT gives exactly nu(d)=product_{p|d} nu(p) classes forbidden at every p dividing d. The count in m<=Y=floor(X/2) is Y*g(d)+O(nu(d)), g(d)=nu(d)/d. This is a genuine residue-class sieve: one can encode each m by the product of sieve primes at which it occupies a forbidden residue, to apply the usual Selberg upper bound for a weighted sequence. The count avoiding all forbidden residues is an upper bound for E_R(X), after restoring O_R(1) endpoint differences.
4. Apply Selberg's upper-bound sieve (Kedlaya, Analytic Number Theory, Theorem 13.1 and Section 14.2, cited below). Set sieve level y=Y^(1/2) and prime cutoff z=sqrt(y), so every d<sqrt(y) with nonzero squarefree h(d) is supported on P(z). The main term Y/H has H=sum_{d<sqrt(y),d|P(z)} h(d), h(p)=g(p)/(1-g(p)), h supported on squarefree sieve divisors. The fixed-dimension estimate gives H asymptotic to a positive R-dependent constant times (log y)^(k/2). For clarity the error can be bounded independently: Selberg weights rho_d satisfy |rho_d|<=1 and d<sqrt(y), hence the absolute remainder sum is at most sum_{d,e<sqrt(y)} nu(lcm(d,e)) <= (sum_{d<sqrt(y)} k^omega(d))^2 = O_k(y (1+log y)^(2k-2)). The last estimate follows from k^omega(d)<=tau_k(d), where tau_k counts ordered k-fold factorizations; use the usual divisor-sum upper bound. For fixed k this is o(Y/(log Y)^(k/2)). Thus E_R(X) has the stated upper bound.
5. For arbitrary B choose k>=2B distinct fixed odd offsets. Every global exception is an R-exception, except at most O_R(1) small indices. This proves the theorem.

## What this does and does not establish
This substantially strengthens the density-zero result and does not depend on quantitative independence of the characters, on any unproved prime-distribution hypothesis, or on the numerical behavior of growing residue tables. The constants depend on R (including the discriminants of D_r), so k cannot be taken to grow with X without a new uniform argument. Even simultaneous bounds for every fixed B allow infinitely many exceptions, e.g. a set of square indices. Nothing here proves the exact universal witness requirement. The step brief remains inaccessible, so novelty relative to ongoing agents is not established.

## Next analytical direction
The sieve only counts global exceptions; seek a pointwise obstruction. Explore whether the signed recurrence can force a nonresidue at a prime divisor of n-r for an adaptively chosen r, or whether a finite set of offsets has a CRT-compatible obstruction to a composite-Jacobi certificate. Distinguish composite Jacobi = +1 (which can hide an even number of nonresidue prime factors) from the actual absence of a witness. Avoid claiming a universal bound merely from larger numerical scans.

## References and verification
- Kiran Kedlaya, Analytic Number Theory, Chapter 13, Theorem 13.1 (Selberg upper-bound sieve), https://kskedlaya.org/ant/chap-selberg.html
- Chapter 14, especially 14.2 (main term under the weighted prime-sum hypotheses), https://kskedlaya.org/ant/chap-selberg2.html
- Standard fixed-modulus prime number theorem in arithmetic progressions and quadratic reciprocity. No new analytic assumptions.
- Existing upstream signed-period theorem A000166.signed_mod_reduce in reductions/oeis-a000166.R1.lean is credited to @Heart-galaxy; the fixed-offset sieve proof itself only needs the definition D_r>0 and the witness condition.
- The three GitHub Actions jobs 47463259812, 47463234226, 47465134283 are still queued at inspection. No Lean verification, external lease, submission, or points acquired in this pass.
