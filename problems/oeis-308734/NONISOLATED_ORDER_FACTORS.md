# M3-C — Non-isolated order factors: deletion and bounded distortion

2026-11-28 UTC. Extends ISOLATED_ORDER_FACTORS.md on the hard progression 7 mod8. This is an unconditional local ratio bound under explicit finite order conditions, not an unconditional density-one or pointwise theorem.

## The criterion

Let p>5 be inert and let r be an odd prime occurring to valuation exactly one in both ord_p(9), ord_p(25). Let I and J be respectively the inert and split odd primes q<p, q!=r, for which r divides the order of either unit base. Assume:
* At each q in I or J the r-valuation of each unit-base order is at most one.
* Every q in J is >p/2.

Write t=|I| and M=floor((1+sqrt(4r-3))/2), the line-fiber bound of the preceding note. For q in J set k_q=min(v_q(9^(q-1)-1),v_q(25^(q-1)-1)), and B=product_{q in J}(k_q+1+1/(q-1)), with empty product one. All q in J are >5 except in vacuous small cases (r>=3, q split with r|q-1 forces q>=13).

On almost every positive prior-mass history,

R_p >= (1+1/p) max(0,r-(t+1)M)/(r B).

In particular if (p+1)(r-(t+1)M)>=r B, then R_p>=1/p, whether or not p is simultaneously Wieferich. When J is empty, the condition r>(t+1)M alone suffices (since r<p). This strictly generalizes isolation. A stronger hypothesis r²>p automatically enforces the order-valuation restriction at all earlier primes, but is not necessary.

## Proof

Use the profinite exponent prior and earlier likelihoods of POSTERIOR_COLLISIONS.md. Condition on all exponent primary components except the r-primary pair and the q-primary pairs for q in J. Each such q>p/2 is invisible to every other earlier odd-prime likelihood and to the shift modulo p: a prime l<=p distinct from q has l-1<2q, and an odd l cannot have q|l-1 unless l>=2q+1. Thus these q-primary pairs may be integrated separately. They also do not affect the likelihood at r.

Every earlier prime outside I,J,{r} has likelihood independent of the r-primary digits. For each q in I or J, its local shift depends on the r-primary components only through their first digits, because r occurs with valuation at most one in the relevant orders modulo q and hence modulo q^h. Integrate the higher r-adic exponent digits at r exactly as in ISOLATED_ORDER_FACTORS.md. The remaining likelihood at r is constant on each affine line in the two first digits determined by the nonzero principal-unit linear form. The prior is uniform on each line; decompose the posterior by these lines and by the fixed outside components.

On one such line, for q in I, the shift modulo q has form A G^j+B H^j, possibly with a constant zero nonunit term, and G,H have order dividing r. If nonconstant, its fibers have size at most M: when both bases are units use the same proof as the preceding finite exponential-line lemma, and if a term is zero the nonconstant map is injective. If both G,H are one, the shift is constant even in Z_q because the r-primary dependence factors through the order-r Teichmueller component. At an inert prime cancellation of two nonzero square terms cannot make a nonconstant line expression constant. Thus any constant expression gives a common likelihood factor, either zero (discard the line) or 1+1/q. A nonconstant expression gives the factor 1+1/q off the at most M matching-residue indices; on matching indices its actual likelihood is either this same factor or zero. Across I at most t M indices are deleted. This argument does not assume independence of their deletions.

For q in J, with the first r-digits and the other components fixed, a minimal-depth unit base supplies uniform principal-unit powers on a coset modulo q^k_q. Its other exponent components are fixed; integrating its q-primary component makes the sum shift uniform on a coset modulo q^k_q even after integrating the other term. For split q the local density is (1-1/q)(v_q(z)+1). If the target is not in that coset, its valuation is fixed below k_q; if it is, the mean valuation is k_q+1/(q-1) by the geometric valuation distribution. Hence the averaged likelihood at q lies between (1-1/q) and (1-1/q)(k_q+1+1/(q-1)) uniformly over the line. The independent integrations just justified mean the full split-prime product, after extracting its fixed lower factors, lies in [1,B].

Consequently on any line with positive weight the residual posterior is supported on undeleted indices, with weights between 1 and B after common factors are removed. At p both terms are nonzero squares and both r-order components have order r. Its target residue fiber has at most M indices. At least max(0,r-(t+1)M) indices are simultaneously undeleted and outside that fiber. Their posterior mass is at least this number divided by rB. On unmatched residues the inert local likelihood equals 1+1/p. Mixing over the lines and conditioned components preserves this lower bound, proving the criterion. All statements about conditional likelihoods are almost sure, using Tonelli and finite integrability as in the isolated case.

## Concrete non-isolated examples

Exact modular order enumeration (primes through 4000, no claim of exhaustive coverage beyond that) identifies:
* p=67, r=11, orders (11,11), I={23}, J empty, M=3. Lower ratio >=(1+1/67)*5/11.
* p=139, r=23, orders (69,69), I={47}, J empty, M=5. Lower ratio >=(1+1/139)*13/23.
* p=43, r=7, orders (21,21), I empty, J={29}, M=3. Here the split prime is >p/2. Even the elementary bound k_q<= (q-1) log 9/log q gives B<20, enough for (p+1)*4>=7 B.
These are examples of the order criterion, not examples of actual simultaneous Wieferich primes.

## What remains

Replace E2* of the preceding theorem by the subset of simultaneous base-3/base-5 Wieferich inert primes admitting neither the isolated nor the non-isolated criterion. No theorem proving emptiness or reciprocal summability of that subset has been obtained. In particular small shared order factors, multiple split interveners with overlapping primary components, and high r-valuations can defeat the present argument. An arbitrary prime may lack any suitable factor. Further work should address this genuine obstruction or switch to a materially distinct uniform pointwise approach, not assume the criterion is generic. The full conjecture still needs every integer, not almost all. Independent review, full formalization and novelty assessment remain outstanding.
