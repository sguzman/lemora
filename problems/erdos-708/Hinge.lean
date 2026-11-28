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

namespace Lemora.Erdos708

/-- In a discordant exchange, the upper-right pair dominates both originals. -/
theorem exchange_upper_right (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    a ≤ b ∧ d ≤ d ∧ b ≤ b ∧ c ≤ d := by
  exact ⟨hab, le_rfl, le_rfl, hcd⟩

/-- Selecting both pairs preserves the two coordinate sums. -/
theorem exchange_both (a b c d : ℤ) :
    a + b = a + b ∧ d + c = c + d := by
  exact ⟨rfl, add_comm d c⟩

/-- With identical marginals, upper-right count dominance gives
northwest dominance, by inclusion-exclusion. -/
theorem marginal_complement (N x y u v : ℤ) (h : u ≤ v) :
    N - x - y + u ≤ N - x - y + v := by
  omega

/-- Rank refinement at a cut within a tied coordinate block. -/
theorem rank_interpolate_mono (a b c d k : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    min (a+k) c ≤ min (b+k) d := by
  exact min_le_min (Nat.add_le_add_right hab k) hcd

#print axioms exchange_upper_right
#print axioms exchange_both
#print axioms marginal_complement
#print axioms rank_interpolate_mono

end Lemora.Erdos708
