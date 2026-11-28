# Erdős #30 — closure

2026-11-28 UTC. Parked after examining both lower-bound constructions and upper-bound smoothing. No unrestricted exponent improvement, full proof or disproof.

## Preserved results
- [Singer arcs](SINGER_ARCS.md): exact variance and deterministic omitted-arc deficit bound delta³<=27R/4; large-gap trimming obstruction.
- [Cyclic slack](CYCLIC_SLACK.md): extends the deficit bound to near-perfect cyclic Sidon sets, and records exact interval-to-cyclic collision/hole accounting.
- [Scalar smoothing](SMOOTHING.md): exact weighted convolution defect identity, restricted exponent barrier when both defects are discarded.
- [Collision averaging](COLLISION_AVERAGE.md): macroscopic collision law for asymptotically optimal interval Sidon sets, positive fraction of candidate moduli require substantial deletion. Exceptional moduli remain uncontrolled.
- [Consolidated LaTeX manuscript](paper/trimming-and-smoothing.tex).

Final CI 46102170864 passed (8 Rust tests and three supporting scalar Lean lemmas with standard axioms only); manuscript CI 46102170865 passed (3 pages); Bootstrap 46102170866 passed.
Lean axioms: propext, Classical.choice, Quot.sound. Only supporting scalar arithmetic is kernel-checked. The Rust tests verify finite combinatorial identities, not the asymptotic arguments. Full primary proof comparisons, independent review and novelty assessment remain outstanding. Historical prize eligibility unverified.

Revisit if a concrete opening emerges: Quantitative fine-scale collision control that handles exceptional moduli, a direct interval construction beyond prime-power gaps, or a genuinely stronger missing-difference or variance estimate that improves the error exponent.

Campaign 2 has now completed its six ranked assessments; see [campaign review](../../research/CAMPAIGN_2_REVIEW.md). No further active candidate. No prize award, submission, external contact or paid compute.
