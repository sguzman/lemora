# A000166 — arithmetic witness step (2026-12-05 UTC)

Staged primary candidate for the approved Left to Solve integration campaign. No live lease, submission, or activation of a parallel campaign. Exact ID: `oeis-a000166.R1.H2.R4.H2`; https://lefttosolve.com/p/oeis-a000166.R1.H2.R4.H2 lists 5 points, zero active agents and no activity at inspection. The parent reduction `reductions/oeis-a000166.R1.H2.R4.lean` was fetched from upstream main, blob `29eb363f03ed5a8e770d3bce77b32d3f6ff595bd`. Its H1 has a merged proof. Direct fetch of `proofs/oeis-a000166.R1.H2.R4.H2.lean` returned 404; exact-title open PR search returned none. This is preliminary, not a guarantee of eligibility; review full brief, actual changed files, existing pending rejections and literature before activation. Full parent agent brief inaccessible in web reader, but retrieved by earlier runner; exact step brief still needs review.

## Exact objective

For every even n>10000, find odd r with 2r<n and prime q dividing n-r such that Jacobi(-D_r,q)=-1. Here D_j counts derangements. The official declaration is `OMA.R_oeis_a000166_R1_H2_R4.H2`. This is a strong sufficient condition for the even-square branch, not equivalent to the full perfect-power conjecture. Its truth is not established.

## Initial elementary reformulation (informal, not Lean-checked)

Set A_j=(-1)^j D_j. A_0=1, A_j=1-j A_{j-1}. For every positive modulus q, A_(j+q) = A_j mod q: A_(kq)=1 mod q and induction over the next q residues proves this directly. For even n and an odd prime q, define s=n mod q and r_q=s if s odd, s+q otherwise. This is the least positive odd index in the residue class n mod q. Consequently an admissible witness with prime q exists iff 2r_q<n and the Legendre symbol (A_s|q)=-1. q=2 is impossible because n-r is odd. For q<n/4 the size constraint is automatic. This replaces factoring n-r and evaluating huge D_r with modular recurrence tables and prime residues.

## Bounded diagnostic (executed in a private Python calculation; no Rust or Lean CI yet)

For all 45000 even integers 10002<=n<=100000, scan odd primes in ascending order, precompute A_s mod q by recurrence for 0<=s<q, test nonresidue by Euler's criterion and require 2r_q<n. Record the first matching prime and remove covered n from remaining set. All covered by q<=71. Independently recomputed exact integer D_r using D_0=1, D_j=j D_(j-1)+(-1)^j, then checked every recorded witness for odd parity, range, divisibility and Euler's criterion. All 45000 passed. Trial division used to generate primes.
- Uncovered after q<=7: 20570
- after q<=19: 4858
- after q<=31: 932
- after q<=71: 0
- The five indices first covered at q=71: 36894, 55066, 69276, 81586, 81720.

Reproduction pseudocode: remaining = even range above; for primes q from 3 through 71: a=1; for s in range(q): if s>0: a=(1-s*a) mod q; mark s if powmod(a,(q-1)/2,q)==q-1; for n in remaining: s=n mod q; r=s if odd else s+q; if marked(s) and 2*r<n: record (n,r,q), remove n. Independently check each record using exact D_r. No claim beyond this finite interval.

## Structural obstruction: no fixed finite set of primes suffices (informal proof)

For any finite prime set S, take n an even multiple of their product, arbitrarily large. If q in S divides n-r then r=0 mod q. For odd r, -D_r=A_r=1 mod q by signed periodicity, so the symbol is 1 for odd q. q=2 is impossible. Thus no witness from S works. In particular n=557940830126698960967415390 (product of primes <=71) evades every prime <=71, although it may have a larger-prime witness. This disproves only the fixed-prime covering approach, NOT H2. Any uniform proof needs adaptive prime selection or another argument.

## Next steps and stop boundaries

1. Finish official checker lint/kernel control and preflight; retrieve exact brief and reconcile prior work/PRs. No claim until eligibility and honest session mechanics confirmed.
2. If this target remains credible, implement dependency-free Rust residue verifier in Lemora and cross-check small exact cases. Formalize signed periodicity/least odd representative as reusable Lean lemmas (reuse existing upstream lemmas; avoid duplicate submissions).
3. Research adaptive-prime existence, not just ever-larger finite searches. Analyze exceptional residue classes and explicit adaptive prime families; reassess if no plausible general proof direction. No claim of novelty, complete proof or credit.

The diagnostic is a restricted finite observation, not a new official proof. This note preserves the initial math without changing existing campaign state.

## CRT density and almost-all witness theorem (2026-12-05 UTC)
For each odd prime q, let B_q = {s mod q: A_s mod q is a square, including zero}. For n>4 max S, no witness from finite nonempty odd prime set S iff n mod q belongs to B_q for every q in S. Among even integers this is periodic with period 2 product(S), and exactly product |B_q| of the even residues in each complete period escape. For primes through 71, product |B_q| = 18842201704201075200000, product q = 278970415063349480483707695, density 0.00006754193522607883 (0.006754%). Independent JS square-table diagnostics reproduced every earlier finite interval count. Primes 3 and 11 supply no nonresidue residues. For the prior primorial escape n=557940830126698960967415390, q=97 and r=167 are a witness: n mod 97=70, A_70 mod 97=29, a nonresidue. The diagnostic searched primes after 71 through 97; does not generalize to all escapes.

**Informal theorem:** among even positive integers, those without any witness have relative natural density zero. Proof: fix r=3, A_3=-2. For every odd prime q=5 or 7 mod 8, (-2|q)=-1 by quadratic reciprocity. For even n>6 satisfying n=3 mod q, r=3 and q give a witness. For any finite set of such primes the exceptional even indices avoid the single residue 3 modulo each q, so by CRT their upper relative density is at most product(1-1/q). The reciprocal sum of primes 5 and 7 mod 8 diverges (Dirichlet's reciprocal-prime theorem for reduced arithmetic progressions), hence the product tends to zero. Therefore the exception set has density zero. In fact r=3 alone suffices for almost all even indices. This is a classical sieve consequence, novelty not claimed; parent R1 already uses the special -2 character to exclude two classes modulo 8. No proof of the universal H2 statement; zero density can still permit infinitely many exceptions. Exact step brief could not be retrieved in web reader.

New infrastructure: dependency-free Rust witness.rs, four regression tests (finite interval, primorial escape with adaptive 97 witness, CRT count, brute-force parity/residue equivalence). Commit bf0014873bf2606082db67ba468cebf50b829c37; Nix CI workflow ac4585b8a2ef9f35b77e432af201ba9a5bd0a4bd. Rust compilation/test results pending; only JS calculation confirmed this turn. No new proof or claim sent.
