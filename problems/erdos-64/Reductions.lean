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
