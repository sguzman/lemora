import Mathlib

namespace Lemora.Shallit4

/-- Arithmetic part of the constant-fraction fiber bound.
The combinatorial small-fiber mass estimate is proved in the manuscript. -/
theorem forced_mean_bound (k a : ℝ) (hk : 0 ≤ k)
    (ha : a ≤ 1/4) :
    (k/4)*(1-a)+k*a ≤ 7*k/16 := by
  have h := mul_nonneg hk (sub_nonneg.mpr ha)
  nlinarith

/-- At least an eighth of all good pairs survive the bound on forced pairs. -/
theorem successful_fraction (k n bad : ℝ)
    (hb : bad ≤ 7*k*n/16) :
    k*n/2 - bad ≥ (k*n/2)/8 := by
  linarith

/-- A greedy step covering at least an eighth of the remaining triples. -/
theorem greedy_remaining (r covered : ℝ) (hc : r/8 ≤ covered) :
    r - covered ≤ 7*r/8 := by
  linarith

#print axioms forced_mean_bound
#print axioms successful_fraction
#print axioms greedy_remaining
end Lemora.Shallit4
