# Vertex-deletion screening of the Markstrom 24-vertex graphs

2026-11-27. Markstrom's four cubic order-24 graphs avoid C4 and C8
but contain C16. Fixed graph6 inputs retrieved directly from
https://github.com/chriss1245/erdos-gyarfas-cubic-frontier/blob/master/data/markstrom-class/n24_no-c4c8_survivors.g6
Git blob f528bda5c32d624450f9423250438fbb037dd007 (192 bytes).
See also https://fabianarevalo.com/erdos-gyarfas for independently
reported cycle counts 330,315,207,228. Data retained as a small
mathematical fixture, not an exhaustive census by Lemora.

Falsifiable goal: does deleting any single vertex remove every
dyadic cycle, giving a three-port gadget with internal degrees
3 except at the three former neighbors? Four graphs x 24 vertices
=96 candidates. Independent JS enumeration counted all simple
16-cycles, fixing the least vertex as root and dividing by two
orientations. For each graph, count cycles containing each vertex.
A deletion removes all C16 exactly when some vertex has incidence
equal to the total.

Graph | total C16 | min incidence | max incidence | minimum surviving C16
1 | 330 | 195 | 256 | 74
2 | 315 | 184 | 232 | 83
3 | 207 | 123 | 158 | 49
4 | 228 | 135 | 185 | 43

Every deletion leaves a C16, so no candidate can serve as an
internally dyadic-free vertex replacement. A Rust test independently
counts cycles and checks a concrete surviving witness after each
deletion, with a 10M-node budget for each witness search. CI pending.
This result is a negative screen, not an original prize result.
No arbitrary multi-vertex deletion or larger graph exclusion follows.

Next: rather than repeatedly screening graphs with many surviving
C16, investigate narrower gadget architectures (two-port blocks,
or compositions with bare vertices) and determine whether an exact
path-spectrum design can avoid all dyadic sums; audit prior art
and the degree-bound approach before deciding sustained direction.
