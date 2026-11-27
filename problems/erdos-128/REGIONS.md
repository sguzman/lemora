# Adaptive integer-region certificates

2026-11-27. Objective: test the weight-neighborhood proof as a recursive
certificate on a bounded integer simplex. Budget: 5-part C5, total 10,
at most 100,000 boxes, one bounded Rust CI run. Not a new graph theorem.

For a box l_i<=w'_i<=u_i, sum w'_i=N, choose a feasible reference w and
a minimizing half x<=w. For any w' in the box, clipping x loses mass
d<=sum_i max(0,x_i-l_i). Also d<=TV(w,w')=sum_i max(0,w'_i-w_i)
<=sum_i(u_i-w_i). Thus the minimum of these two upper bounds may replace
the radius r in TRANSPORT.md. This uses the actual selected witness, not
only distance from the center. If the inequality certifies the box,
every feasible integer weighting has a sparse half. Otherwise split the
widest integer interval at its midpoint. Children partition the parent;
infeasible boxes are discarded by exact sum bounds. A budget-exhausted
box or uncertified singleton is explicitly unresolved, never a proof
of either direction. Only zero unresolved boxes establishes coverage.

The implementation tests all integer C5 weights of total 10, and
compares against a direct 1001-vector enumeration using the existing
weighted oracle. This is a sanity check, not a new bound, and the two
routes share that oracle. Rust CI pending. The branch splits at mid+1,
so it is strictly an integer-lattice certificate, not a proof about
continuous weights or all blow-up sizes. Future continuous certificates
need overlapping rational children and a finite stopping argument or
symbolic boundary treatment. Near an extremizer the slack vanishes:
adaptive subdivision alone cannot certify an open-ended limiting
family. Next: investigate exact symbolic or piecewise quadratic
certificates and consider graph families beyond known census.
