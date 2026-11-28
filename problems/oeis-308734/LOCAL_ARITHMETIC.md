# M2-A — Exponent growth and local solvability

2026-11-28 UTC. Exact target A308734. These elementary arguments are not claimed novel. No full solution. They define the arithmetic branch's next obligations.

## Quantified finite-menu obstruction

For an integer E>=2, let T_E be the distinct integer shifts 4^a 9^b + 4^c 25^d with 0<=a,b,c,d<=E. Thus K=|T_E| <= (E+1)^4 and T_max<=2*100^E. Choose the first K primes p_j=3 mod 4, and assign one prime to each shift s. With M=4 product_j p_j², CRT gives a residue class n=1 mod4, n=s+p_j mod p_j² for each assigned s. Choose a representative n_E in (T_max,T_max+M]. Each n_E-s is positive with v_{p_j}=1, hence not a sum of two squares. Every representation of n_E, if one exists, has at least one exponent >E.

By the classical prime number theorem for arithmetic progressions (fixed modulus 4; see https://kskedlaya.org/ant/chapter-5.html), the j-th prime congruent 3 mod4 is O(j log(j+2)). Hence log M=O(K log(K+2))=O(E^4 log E). As T_max grows exponentially in E, n_E tends to infinity, while log n_E=O(E^4 log E). For all sufficiently large E there is an absolute c>0 such that E>=c (log n_E/log log n_E)^(1/4): if E>log n_E this is immediate, and otherwise substitute log E<=log log n_E into the preceding bound. Thus there is an unbounded sequence of primitive integers n=1 mod4 on which every valid representation needs max(a,b,c,d)>=c(log n/log log n)^(1/4). This does not assume the conjecture true, nor produce a counterexample to it. The largest restricted root along such a sequence must be at least exp(c' (log n/log log n)^(1/4)) in every representation. It rules out globally bounded exponents and uniformly polylogarithmic restricted roots as proof strategies. It does not rule out exponents of order log n or a variable-exponent descent.

## Every individual prime power is locally solvable

For each prime p and e>=1, every residue n mod p^e is represented by the exact expression modulo p^e, with nonnegative exponents and unrestricted roots. No magnitude bound on the roots is asserted.

For odd p, choose one of the shifts 2=1²+1² and 5=2²+1² when p!=3; these differ modulo p. For p=3 choose shifts 2 and 10=3²+1². At least one leaves a unit m=n-s mod p. Every nonzero m mod p is a sum of two squares: the sets of square residues and m minus square residues each have (p+1)/2 elements and must intersect. At least one root is nonzero mod p. Lift this root inductively through p^e, keeping the other root fixed: adding t*p^j changes the squared sum mod p^(j+1) by 2*x*t*p^j, whose coefficient is a unit. This covers all odd prime powers.

For p=2, if n=0 mod 2^e choose both restricted roots powers of 2 divisible by 2^e and x=y=0. Otherwise choose a positive representative n, write n=4^j r with r not divisible by 4, and first represent r modulo 2^(e-2j). For r=1,2,3 mod4 choose respectively shifts 8=2²+2², 5=2²+1², 2=1²+1². The remainder m is 1 mod4, possibly a negative integer but considered only modulo the power of 2. Pick y=0 if m=1 mod8, y=2 if m=5 mod8; m-y²=1 mod8. Every integer 1 mod8 is an odd square modulo 2^h for all h: base h=3, and replacing an odd root x by x+2^(h-1) changes its square mod 2^(h+1) by 2^h, so inductively lift. Small h<=3 follow by reducing an odd square modulo 8. Multiply all roots by 2^j to lift the representation to n. This preserves the allowed root supports.

Consequently no obstruction at a single prime power can refute the conjecture. This is strictly weaker than arbitrary composite modulus coverage, since exponent choices must be common to all local congruences; ordinary CRT can combine the unrestricted roots but cannot independently prescribe the same global restricted exponents.

## Exact composite-modulus diagnostic

Squared restricted-root residues are exactly the finite multiplicative orbits generated from 1 by (4,9) and (4,25) modulo m, including nonunits. BFS is complete because every finite nonnegative-exponent word is reachable; commuting generators give precisely the allowed powers. Form the Minkowski sum of the two orbits with all two-square residues. The resulting set is exactly the locally represented residue classes for that modulus, with no real size restriction. Independent JavaScript diagnostic in current turn gave full coverage for m=8,16,32,64,128,9,27,81,25,49,121,343,72,3600,3528,3087,4356,2156,2200. Rust implementation and tests added, pending CI. This is not a proof for all composite moduli; it is a way to discover exact local incompatibility if present. Next develop a common-exponent simultaneous-local theorem or a certificate of failure, with explicit prime order coupling. Finite local solvability, even for every modulus, would not alone imply integer solvability.

M1 verifier job 140849005022 in 46102859555 succeeded; Lean still running at inspection. New CI pending. No payout or external submission.
