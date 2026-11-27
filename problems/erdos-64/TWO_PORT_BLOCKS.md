# Two-port block screening and bridge reduction

2026-11-27. Fixed near-counterexample data: four order-24 and 23
order-26 cubic graphs avoiding C4 and C8, retrieved from
https://github.com/chriss1245/erdos-gyarfas-cubic-frontier/tree/master/data/markstrom-class
Git blobs f528bda5c32d624450f9423250438fbb037dd007 and
7797eab3a36e9303e09712268c88ccab5d130543 respectively. This is a
screen of those inputs only, not a claim of census completeness.

Independent JS enumeration counted all simple C16s by smallest
root and both orientations, with per-edge incidences. For any
deleted edge, surviving count equals total C16 minus incidence.
Across all 144 order-24 edge deletions, at least 70 survive.
Across all 897 order-26 deletions, at least 53 survive.
Thus all 1,041 candidates fail the internal cycle condition,
without needing terminal path spectra. Counts by graph below
(total, minimum edge incidence, maximum edge incidence):
24: (330,116,197),(315,104,196),(207,70,136),(228,80,158).
26: (330,109,170),(454,145,217),(286,87,193),(304,91,165),
(255,72,164),(287,80,186),(247,70,166),(294,81,168),
(281,79,183),(351,84,194),(351,105,194),(283,82,162),
(165,44,108),(213,52,138),(197,41,138),(181,29,127),
(192,30,138),(183,46,120),(161,41,108),(421,130,203),
(372,126,207),(314,85,171),(363,112,208).
Rust checks one concrete C16 witness per edge deletion;
no isomorphism deduplication required. CI pending.

## Structural reduction for admissible two-port blocks

Suppose H is connected, dyadic-free, with distinct degree-two
terminals x,y and all other degrees three. Remove bridges and
contract each remaining connected component; the result is a tree.
If a leaf component contains neither terminal, that component has
exactly one degree-two vertex and all others degree three. Two
disjoint copies joined by a bridge at the degree-two vertices
would be a finite simple cubic counterexample. This is conditional
on H; it is not an existence proof.

Otherwise every leaf contains a terminal. If the bridge tree
has at least two vertices it is a path, with one terminal in
each end block. Each component then has exactly two external
degree deficits (two incident bridges, or one bridge and one
terminal). A singleton component would have original degree
equal to its bridge count, which is two internally (contradicts
degree three) or one at an end (contradicts terminal degree two).
No vertex in a nonsingleton bridgeless component has internal
degree one. Thus the two deficits occur at distinct vertices,
both degree two internally; all others degree three.
Consequently H is a chain of bridgeless admissible two-port
blocks. If A_i are their shifted terminal spectra, the total
shifted spectrum is exactly A_1+...+A_k: each x-y path crosses
all k-1 bridges and traverses one path per block. In particular
a=sum a_i, b=sum b_i. If b<2a, some b_i<2a_i. For a search
targeting the narrow-ratio sufficient criterion, it suffices
to find a bridgeless block, unless a one-port block already
gives a counterexample. This does not cover all ratio-two or
modular cases, nor prove such blocks exist.

Proof is informal; standard bridge decomposition and cycle
gluing. Novelty not established. No full conjecture solution.
Next: inspect existing excess-degree structural work and seek
a genuinely new inequality or reduction. If no credible route,
park the ring approach rather than repeat small graph scans.
