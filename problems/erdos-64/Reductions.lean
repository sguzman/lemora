import Mathlib

namespace Lemora.Erdos64

/-- Subdivision by two preserves the dyadic nature of a cycle length.
    Arithmetic only, not a graph-level lift theorem. -/
theorem dyadic_double (k : ℕ) : 2 * 2^k = 2^(k+1) := by
  rw [pow_succ, Nat.mul_comm]

/-- Arithmetic step of Ducoffe--Dumitru's Proposition 3.4. -/
theorem cubic_fraction (l h e : ℕ) (hl : e ≤ 2*l)
    (hh : 4*h ≤ e) : 2*(l+h) ≤ 3*l := by omega

#print axioms dyadic_double
#print axioms cubic_fraction
end Lemora.Erdos64

namespace Lemora.Erdos64

/-- Equal closing-path lengths force a dyadic crossing cycle length. -/
theorem equal_closing_lengths (p q k : ℕ)
    (hp : p+1=2^k) (hq : q+1=2^k) :
    p+q+2=2^(k+1) := by
  rw [pow_succ]
  omega

#print axioms equal_closing_lengths
end Lemora.Erdos64

namespace Lemora.Erdos64

/-- A path forced by star closure, paired with an unshifted power path. -/
theorem star_and_power (p q k : ℕ)
    (hp : p+2=2^k) (hq : q=2^k) :
    p+q+2=2^(k+1) := by
  rw [pow_succ]
  omega

/-- Two star-closure paths cannot themselves force a dyadic cycle
    divisible by four: their combined length is 2 modulo 4. -/
theorem star_pair_mod_four (p q a b : ℕ)
    (hp : p+2=4*a) (hq : q+2=4*b) :
    (p+q+2)%4=2 := by omega

#print axioms star_and_power
#print axioms star_pair_mod_four
end Lemora.Erdos64

namespace Lemora.Erdos64

theorem h15_window_ratio (l a : ℕ) (ha : a ≤ l) :
    2*(6*l-2*a) ≤ 15*l := by omega

theorem h7_window_ratio (l a : ℕ) (ha : a ≤ l) (h : l ≤ 2*a) :
    2*(4*l-a) ≤ 7*l := by omega

#print axioms h15_window_ratio
#print axioms h7_window_ratio
end Lemora.Erdos64
