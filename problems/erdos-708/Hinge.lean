import Mathlib

namespace Lemora.Erdos708

/-- A hinge is supermodular under nonnegative increments.
This is the scalar ingredient in the two-prime divisor-count expansion,
not the full covering theorem. -/
theorem hinge_supermodular (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max 0 (x + a) + max 0 (x + b) ≤
      max 0 x + max 0 (x + a + b) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- The single-coordinate increment is nonnegative. -/
theorem hinge_mono (x a : ℝ) (ha : 0 ≤ a) :
    max 0 x ≤ max 0 (x + a) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- A third mixed difference need not be nonnegative. In particular
the positive two-coordinate expansion cannot simply extend to three. -/
theorem third_difference_negative :
    (max (0 : ℝ) (3 - 1)) - 3 * max 0 (2 - 1) +
      3 * max 0 (1 - 1) - max 0 (0 - 1) < 0 := by
  norm_num

#print axioms hinge_supermodular
#print axioms hinge_mono
#print axioms third_difference_negative

end Lemora.Erdos708
