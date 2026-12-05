import Mathlib

namespace Lemora.A000166

/-- An admissible odd offset is equivalent to an odd multiple in the upper half. -/
theorem offset_iff_multiple (n q : ℕ) (hn : Even n) (hq : Odd q) :
    (∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q ∣ n - r) ↔
    ∃ t : ℕ, Odd t ∧ n < 2 * (t * q) ∧ t * q < n := by
  constructor
  · rintro ⟨r, hr, hsize, t, ht⟩
    have hn2 := Nat.even_iff.mp hn
    have hr2 := Nat.odd_iff.mp hr
    have hq2 := Nat.odd_iff.mp hq
    have hsub : (n - r) % 2 = 1 := by omega
    have hprod : (q * t) % 2 = 1 := by rw [← ht]; exact hsub
    have ht2 : t % 2 = 1 := by
      rw [Nat.mul_mod, hq2, one_mul] at hprod
      omega
    have heq : n - r = t * q := by simpa [Nat.mul_comm] using ht
    exact ⟨t, Nat.odd_iff.mpr ht2, by omega, by omega⟩
  · rintro ⟨t, ht, hlo, hhi⟩
    have hn2 := Nat.even_iff.mp hn
    have hp2 : (t * q) % 2 = 1 := Nat.odd_iff.mp (ht.mul hq)
    refine ⟨n - t * q, Nat.odd_iff.mpr (by omega), by omega, t, ?_⟩
    rw [Nat.mul_comm q t]
    omega

/-- Exact admissible prime windows; primality is not needed for this lemma. -/
theorem odd_multiple_iff_windows (n q : ℕ) (hq : 0 < q) :
    (∃ t : ℕ, Odd t ∧ n < 2 * (t * q) ∧ t * q < n) ↔
    3 * q < n ∨ (n < 2 * q ∧ q < n) := by
  constructor
  · rintro ⟨t, ht, hlo, hhi⟩
    have ht2 := Nat.odd_iff.mp ht
    by_cases h : t = 1
    · right
      subst t
      simpa using And.intro hlo hhi
    · left
      have ht3 : 3 ≤ t := by omega
      have hm := Nat.mul_le_mul_right q ht3
      omega
  · rintro (h | ⟨hlo, hhi⟩)
    · -- Largest odd multiple strictly below n.
      let k := (n - 1 - q) / (2 * q)
      let t := 2 * k + 1
      have hpos : 0 < 2 * q := by omega
      have hdiv : (n - 1 - q) % (2 * q) + (2 * q) * k = n - 1 - q :=
        Nat.mod_add_div _ _
      have hrem := Nat.mod_lt (n - 1 - q) hpos
      have hmul : t * q = (2 * q) * k + q := by
        dsimp [t]
        ring
      have hhi : t * q < n := by omega
      have hnext : n ≤ t * q + 2 * q := by omega
      have hthree : 3 * q ≤ t * q := by
        have hk : 1 ≤ k := by
          dsimp [k]
          apply (Nat.le_div_iff_mul_le hpos).2
          omega
        have ht : 3 ≤ t := by dsimp [t]; omega
        exact Nat.mul_le_mul_right q ht
      have hlo : n < 2 * (t * q) := by omega
      exact ⟨t, ⟨k, by dsimp [t]; omega⟩, hlo, hhi⟩
    · exact ⟨1, by decide, by simpa using hlo, by simpa using hhi⟩

theorem offset_iff_windows (n q : ℕ) (hn : Even n) (hq : Odd q)
    (hqpos : 0 < q) :
    (∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q ∣ n - r) ↔
    3 * q < n ∨ (n < 2 * q ∧ q < n) :=
  (offset_iff_multiple n q hn hq).trans (odd_multiple_iff_windows n q hqpos)

#print axioms Lemora.A000166.offset_iff_windows
end Lemora.A000166
