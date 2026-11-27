import Mathlib

namespace Lemora.Erdos470

/-- Complement subset-sum arithmetic, assuming a disjoint partition
of proper divisors. This is not a proof of existence of a weird number. -/
theorem complement_target (n total selected remaining : ℕ)
    (h : selected + remaining = total) (ha : n ≤ total) :
    selected = n ↔ remaining = total - n := by omega

/-- The complementary target is the smaller target for abundancy < 3. -/
theorem small_excess (n total : ℕ) (h : n < total) (h' : total < 2*n) :
    0 < total-n ∧ total-n < n := by omega

#print axioms complement_target
#print axioms small_excess
end Lemora.Erdos470
