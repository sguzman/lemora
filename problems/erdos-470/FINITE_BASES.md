# Finite branching for fixed distinct-prime count

2026-11-27. For the particular excess-630 equation
 A*sigma(t)=B*t+C, A=32656, B=32865, C=105,
all primes of t exceed 630. We derive a finite exact search
tree for any fixed number k of distinct prime bases, including
unbounded exponents. This is an effectiveness result, not
a feasible runtime bound or a new exclusion of any k.

At a node, let u be the product of already fixed prime powers,
S a set of selected distinct primes with exponents not yet
fixed, and r the number of still unselected bases. Select new
bases in ascending order. All chosen bases are distinct and
>630. Define the rational limiting ratio
 R=(sigma(u)/u) * product_{p in S} p/(p-1),
 T=B/A. The exact ratio for any completion is
 (sigma(t)/t)=T+C/(A*t).
The ratio contributed by a selected p with v=p^e is exactly
 p/(p-1)*(1-1/(p*v)).

## Equality is impossible

If S is empty, R=sigma(u)/u has reduced denominator dividing
the odd integer u, whereas B/A has even reduced denominator
(gcd(A,B)=1). If S is nonempty, let P=max S. In the displayed
expression for R, the numerator is divisible by P, whereas
the denominator u*product(p-1) is not: u is coprime to P,
and every p-1<P. Thus P survives reduction of R, but P>630
cannot divide B=32865=3*5*7*313. Hence R != T at every node.

## Branch when R<T

If r=0, no completion can have ratio >T; reject. Otherwise
let q be the smallest unselected prime. Every unselected
factor has abundance ratio < q/(q-1) or <= that limit,
and selected powers contribute at most their limits.
If q>r, Bernoulli gives (1-1/q)^r >= 1-r/q >0.
For a solution,
 T < R*(q/(q-1))^r <= R/(1-r/q),
 so q < r*T/(T-R). If q<=r the same bound holds because
 R>0. Enumerate the finitely many primes greater than the
 previous selected base, >630, and below this strict rational
 upper bound. Append q to S, decrement r.

## Branch when R>T

If S is empty, all selected exponents are fixed. With r>0,
the integer excess A*sigma(u)-B*u >=1 implies
 A*sigma(t)-B*t = (A*sigma(u)-B*u)*w
                  + A*sigma(u)*(sigma(w)-w) >= A > C
for t=u*w, w>1. Reject. If S is empty and r=0, test equation
directly (this terminal check also covers R<T).
If S is nonempty and every unresolved power v=p^e exceeds M,
then product(1-1/(p*v)) >= 1-sum(1/(p*v)) and all unselected
abundancy factors >=1. Moreover t>=v. Consequently a solution
must have at least one unresolved power
  v <= M = (R*sum_{p in S}(1/p)+C/A)/(R-T).
Indeed if all v>M, then
 sigma(t)/t >= R*(1-sum(1/(p*v)))
              > T+C/(A*t)
by the bound and t>M. Enumerate each choice of p in S and each
positive e with p^e<=M; move p^e to u and remove p from S.
Overlapping branches can be deduplicated, not omitted.

## Termination and scope

The integer measure 2*r+|S| decreases by one at every
nonterminal edge. All branching bounds are finite rational
numbers, so depth <=2k and the tree is finite. At terminal
nodes use exact arithmetic to check the original equation.
The last-prime inversion can further prune fixed-cofactor
branches. No claim that the resulting tree is practically
small, nor that k itself is bounded. This proof uses elementary
rational inequalities; finiteness for restricted prime counts
has substantial prior literature and novelty is unconfirmed.
Known ProofAtlas bounds (at least five arbitrary-exponent
bases or seven squarefree bases, as reported) are not improved.

Initial root bound q<k*32865/209 (since R=1).
For k=5, q<=786; for k=7, q<=1100. A root-only check is not
a full enumeration. Rust tests rational branch inequalities
on bounded synthetic factor configurations and exact root
bounds. Lean supporting integer algebra only; the recursive
completeness theorem remains informal. No full solution.
Next: estimate branching cost using explicit budgets and
test whether any unexplored base count is tractable, without
claiming completion on budget exhaustion. If not, pivot to a
different core or park #470(i).

Follow-up: BASE_SEARCH.md records the capped feasibility experiment, with no completed exclusion for k>=5.
