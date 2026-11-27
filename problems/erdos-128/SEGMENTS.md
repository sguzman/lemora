# Exact line-segment interpolation

2026-11-27. Objective: strengthen CONVEX.md where a mixed coefficient
exceeds the original sufficient limit. Budget: two endpoint witnesses,
Petersen control, bounded Rust and Lean CI. No new graph-family theorem.

For Q(x)=a, Q(y)=c, B(x,y)=b, T=N²/50, set u=T-a, v=T-c,
e=b-2T. The deficit along the interpolation is

T-Q((1-t)x+ty)=u(1-t)^2+vt^2-e t(1-t).

For u,v>=0, if e<=0 every term is nonnegative. If e>0, the condition
e²<=4uv is sufficient and necessary for the *chosen interpolated
witness* to obey the threshold on the whole segment:
AM-GM proves sufficiency. For necessity, if u,v>0 choose positive
a0,b0 with sqrt(u)a0=sqrt(v)b0, and normalize a0+b0=1.
If either deficit is zero and e>0, an arbitrarily small positive
movement away from the corresponding zero-deficit endpoint fails.
This is not a necessary condition for existence of some sparse half
at every point; other witnesses may succeed.

Petersen graph with vertices the ascending two-element bitmasks of
{0,1,2,3,4}, adjacency iff disjoint. Exploratory JS search over 1000
feasible witness pairs (no originality claim) found:

w0=(9,9,12,6,8,14,11,12,9,10), x0=(9,0,0,0,8,0,11,12,0,10)
w1=(11,18,6,10,17,10,7,8,6,7), x1=(11,0,0,0,17,0,7,8,0,7)

N=100, T=200, a=178, c=196, b=416. Old coefficient test fails
because 416>400. New test: e²=256<=4*22*4=352. Thus all points
on this continuous segment admit the interpolated sparse half.
Rust uses integer-scaled coefficients and checks the exact
criterion; it also samples 101 rational points as a regression.
This is a known extremal graph family, not a publishable novelty.

The criterion is the elementary copositivity test for a 2x2 symmetric
matrix. For higher-dimensional hulls, pairwise copositivity alone is
NOT sufficient: several mixed terms can overwhelm the same diagonal
deficit. Next investigate an exact diagonal-budget allocation or
other certified copositive sufficient condition; compare established
literature before claiming a contribution. Lean scalar lemma and
Rust regression await CI. No full graph theorem or prize result.
