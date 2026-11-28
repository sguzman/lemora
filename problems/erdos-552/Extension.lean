import Mathlib

namespace Lemora.Erdos552

theorem partition_pair_bound (a b : ℝ) :
    (a+b)*(a+b-2) ≤ 2*(a*(a-1)+b*(b-1)) := by
  nlinarith [sq_nonneg (a-b)]

theorem edit_bound (q t c e : ℝ)
    (h : t*c*(c-2) ≤ 8*q*e)
    (hq : 0 < q) :
    t*c*(c-2)/(8*q) ≤ e := by
  apply (div_le_iff₀ (by positivity : 0 < 8*q)).2
  nlinarith only [h]

theorem monotone_cross (c L : ℝ) (h : L ≤ c) (hL : 2 ≤ L) :
    L*(L-2) ≤ c*(c-2) := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ c+L-2 by linarith)
  nlinarith only [hp]

#print axioms partition_pair_bound
#print axioms edit_bound
#print axioms monotone_cross
end Lemora.Erdos552
