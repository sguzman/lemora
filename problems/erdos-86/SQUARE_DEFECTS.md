# Signed-field defect identity

2026-11-28 UTC. Informal restricted result; originality unconfirmed. No resolution of unrestricted #86.

Let v=2^n, E=nv/2, F=n(n-1)v/8 (n>=2), m selected edges, rho=m/E. Give selected edges sign +1 and unselected sign -1, A the symmetric signed adjacency matrix, h=A*1. Thus h(x)=2d(x)-n and sum h=4m-2E=nv(2rho-1).
For each square, call its four cyclic signs a,b,c,d. The off-diagonal entries of A^2 between its two pairs of opposite vertices are ab+cd and bc+da. Each contributes twice to 1^T A^2 1. Its total contribution beyond the diagonal is 2(ab+bc+cd+da). Odd squares contribute zero. Even squares with zero or four selected edges contribute +8, adjacent two selected edges contribute zero, opposite two selected edges contribute -8. Every distance-two pair corresponds to exactly one square. Therefore for arbitrary selections,
    sum_x h(x)^2 = nv + 8(F0 + F4 - F2opp).
For C4-free selections F4=0. This is also an elementary double-counting identity for the second moment of the selected degrees; no novelty asserted.

Cauchy-Schwarz then yields
    n^2(2rho-1)^2 <= n + n(n-1)(p0-p2opp),
where p_j denotes the relevant square frequency divided by F. In particular
    rho <= 1/2 + (1/2)*sqrt(1/n+(1-1/n)(p0-p2opp)).
Thus any family with p0-p2opp <= o(1) satisfies the target, even if adjacent-two defects are abundant. If rho>=1/2+epsilon then necessarily
    p0-p2opp >= (4n epsilon^2-1)/(n-1).
In particular a hypothetical asymptotic counterexample must have a positive excess of empty squares over opposite-two squares. The identity alone gives no bound forcing that excess to vanish. Do not confuse a sufficient condition for the conjecture with proof of that condition.

## Parity constraint
Every 3-dimensional subcube has an even number of even-square defects: the product of its six square sign products is +1 because every edge occurs twice. This is a necessary local constraint, not a small-defect theorem. In the arbitrary selection case the face identity includes F4; square-free assumption is needed to drop it.

## Verification
Enumerate all 4096 Q3 edge masks, including non-square-free ones as controls; independently classify square types by their endpoint pattern, check the exact signed-field identity, second moment, Cauchy inequality, and the 3-cube parity. Three scalar Lean candidates from prior pass await results. This pass adds one scalar Cauchy consequence; full graph identity remains informal. Next examine whether local constraints and density yield a bound on p0-p2opp or admit a relaxation barrier, then examine product constructions.
