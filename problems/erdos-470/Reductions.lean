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

namespace Lemora.Erdos470

/-- Algebraic identity for a deficient core and one new prime.
Multiplicativity of the divisor sum is a separate obligation. -/
theorem prime_extension_excess (m s d q : ℕ)
    (h : s+d=2*m) :
    s*(q+1)+d*q=2*m*q+s := by
  have hm := congrArg (fun x : ℕ => x*q) h
  nlinarith only [hm]

/-- If excess is less than the new prime, no positive multiple of
the prime participates in an excess subset-sum. -/
theorem no_scaled_term (a q x y : ℕ)
    (h : a<q) (he : x+q*y=a) : y=0 := by
  by_contra hn
  have hy : 1≤y := by omega
  have hq := Nat.mul_le_mul_left q hy
  simp only [Nat.mul_one] at hq
  omega

#print axioms prime_extension_excess
#print axioms no_scaled_term
end Lemora.Erdos470
