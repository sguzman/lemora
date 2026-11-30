# Vertex-dependent regular-union restrictions

2026-11-28 UTC. Informal restricted result, originality unconfirmed. No resolution of Erdős 86.

Partition the coordinates of Q_n into k blocks of sizes d_i>=1. Let G be any square-free subgraph, with no assumption of parity-dependent choices. For each block i, let U_i be the graph on Q_{d_i} consisting of every internal edge that appears in at least one fiber of the other blocks. It has density u_i in Q_{d_i}. Suppose each U_i is regular (possibly empty). This is an assumption on the union, not on G or individual fibers.

For each nonempty U_i independently choose one uniform edge e_i. For an empty block choose one uniform edge of the full block cube. The product of these k edges is an embedded Q_k, with the endpoints of each edge labeled by their block parity. Restrict G to this product; its macro graph is square-free. For each i the fraction r_i of selected direction-i macro edges is measured in that restricted graph.

Since a uniformly random endpoint of a uniformly random edge of a nonempty regular graph is uniform over the entire vertex set, averaging over the two possible endpoint bits and random edges in all other blocks gives a uniform tuple of other-block vertices. This also holds for an empty block with its full-cube sampling rule. In direction i, e_i is uniform over U_i, so
    rho(G) = E[sum_i d_i*u_i*r_i]/n.
For an empty U_i its weight and selected fraction are zero. Thus the weighted restriction bound from ARBITRARY_PALETTES.md applies verbatim:
    rho(G) <= (2 sum_i d_i*u_i + max_i d_i*u_i)/(3n).
When max_i d_i=o(n) and weighted mean union density has limsup <=3/4, the conjectured 1/2 bound holds for this class. Baber's reported bound yields the same stronger sufficient threshold 0.5/0.60318 as in the prior note. This extension allows arbitrary detailed vertex-dependence but requires regular unions; dense regular unions are not ruled out. The nonregular case does not automatically inherit exact averaging because sampling edges biases the endpoint distribution by degrees.

A useful additional special case: if each U_i contains a spanning regular subgraph R_i such that U_i minus R_i contributes o(n*2^(n-1)) actual edges to G in total, delete the latter actual edges and apply the result with sampling over R_i (regular supersets suffice, not necessarily exact unions). The bound then holds with densities of R_i and additive o(1). Proof of averaging needs only that all selected edges in that block belong to the specified regular sampling graph.

## A necessary high/low balance for parity-dependent palettes

Return to arbitrary parity-dependent palettes, write a_i(z) for the density of the palette assigned to the macro edge at z in direction i. For t in [0,1/2), mark direction i high at z when a_i(z)>1/2+t and low when a_i(z)<1/2-t. Let b_i=d_i/n, eta=max b_i, H(z)=sum_i b_i*1_high, L(z)=sum_i b_i*1_low, and h,l their uniform means. If i and j are both high at z, absence of a mixed square implies one opposite palette is disjoint from its high palette; its density must then be below 1/2-t. Hence at least one of direction-i at z+e_j and direction-j at z+e_i is low. Summing pair weights at z,
    (H(z)^2 - sum_i b_i^2*1_high)/2
      <= sum_{i!=j} b_i*b_j*1_low_i(z+e_j).
Average over z and apply Jensen:
    h^2 <= eta*h+2*l.
Also rho<=1/2+t+(1/2-t)*h. Consequently a family with eta=o(1) and vanishing fraction of low palettes at every fixed t>0 cannot have limsup density above 1/2. A fixed density excess requires a nonvanishing weighted population of substantially sub-half palettes. This is a necessary condition, not a contradiction; it does not exclude the dense-union regime generally.

## Verification and disposition
Add exhaustive 2-block Q4 control with regular matching supersets in both blocks and arbitrary micro edge choices (2^16 masks). Enumerate the four sampled product squares directly; verify their square counts, density averaging, and weighted bound for square-free selections. This control includes detailed vertex-dependent choices, not merely parity palettes. Add high/low arithmetic check to the existing 81 palette-assignment test using t=0. No new high-dimensional record search.

The available routes yield restricted construction barriers but no credible general proof or fixed-gap construction yet. Next audit the new verification, consolidate a manuscript with signed-field, local-statistics and lift results, and decide campaign disposition. Full proofs remain informal.
