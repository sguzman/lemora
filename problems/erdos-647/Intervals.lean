import Mathlib

namespace Lemora.Erdos647

/-- A lower bound on the divisor count excludes an interval of candidates.
    Abstracting the divisor function isolates the arithmetic argument. -/
theorem interval_obstruction (t : ℕ → ℕ) (m n d : ℕ)
    (hm : 0 < m) (hmn : m < n) (hd : d ≤ t m)
    (hend : n + 2 < m + d) :
    ¬ (∀ x : ℕ, 0 < x → x < n → x + t x ≤ n + 2) := by
  intro h
  have hbound := h m hm hmn
  omega

theorem shift_equiv (t : ℕ → ℕ) (n : ℕ) :
    (∀ m : ℕ, 0 < m → m < n → m + t m ≤ n + 2) ↔
    (∀ k : ℕ, 0 < k → k < n → t (n - k) ≤ k + 2) := by
  constructor
  · intro h k hk hkn
    have hb := h (n - k) (by omega) (by omega)
    omega
  · intro h m hm hmn
    have hb := h (n - m) (by omega) (by omega)
    have he : n - (n - m) = m := by omega
    rw [he] at hb
    omega

#print axioms interval_obstruction
#print axioms shift_equiv
end Lemora.Erdos647
