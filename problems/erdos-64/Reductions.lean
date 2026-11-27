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

namespace Lemora.Erdos64

theorem mixed_window_ratio (l7 l15 a7 a15 : ℕ)
    (h7 : a7 ≤ l7) (h15 : a15 ≤ l15)
    (h : l7+l15 ≤ 2*(a7+a15)) :
    2*((4*l7-a7)+(6*l15-2*a15)) ≤ 7*l7+15*l15 := by omega

/-- Twice the distinguished-port incidence budget exceeds the edge
    count of a bridgeless cubic block or a nontrivial leaf block. -/
theorem leaf_block_budget (n m c : ℕ)
    (hn : 4 ≤ n) (hc : n ≤ c+1) (hm : 2*m ≤ 3*n)
    (h : 5 ≤ n ∨ n ≤ c) :
    m < 2*c := by
  omega

#print axioms mixed_window_ratio
#print axioms leaf_block_budget
end Lemora.Erdos64

namespace Lemora.Erdos64

/-- Counts of each local pair in a uniform even-subgraph family. -/
theorem local_pair_balance (a b c t : ℕ)
    (h1 : 2*(a+b)=t) (h2 : 2*(a+c)=t) (h3 : 2*(b+c)=t) :
    4*a=t ∧ 4*b=t ∧ 4*c=t := by omega

theorem h15_density (n h : ℕ) (hle : h ≤ n)
    (hd : 3*n ≤ 20*h) : 3*(n-h) ≤ 17*h := by omega

theorem h7_density (n h : ℕ) (hle : h ≤ n)
    (hd : 3*n ≤ 4*h) : 3*(n-h) ≤ h := by omega

#print axioms local_pair_balance
#print axioms h15_density
#print axioms h7_density
end Lemora.Erdos64

namespace Lemora.Erdos64

/-- A conservative integer sufficient condition for the ring gap.
Here p is a lower power of two, m=floor(p/a)+1, and b<2a.
The hypotheses express the floor estimate and a large enough p. -/
theorem narrow_ring_gap (a b m p : ℕ)
    (hlo : p < m*a) (hfloor : m*a ≤ p+a)
    (hsize : a*b < p*(2*a-b)) (hb : b ≤ 2*a)
    (ha : 0 < a) : p < m*a ∧ m*b < 2*p := by
  have he : p*(2*a-b)+p*b=2*p*a := by
    rw [← Nat.mul_add]
    rw [Nat.sub_add_cancel hb]
    ring
  have hmul : m*a*b ≤ (p+a)*b := Nat.mul_le_mul_right b hfloor
  have hlt : m*b*a < (2*p)*a := by nlinarith only [hmul, he, hsize]
  exact ⟨hlo, (Nat.mul_lt_mul_right ha).mp hlt⟩

#print axioms narrow_ring_gap
end Lemora.Erdos64

namespace Lemora.Erdos64

/-- Central interval ratio from the bounded endpoint loss c. -/
theorem broad_ring_window (a b m c : ℕ)
    (h : 2*m*a+3*c ≤ m*b) :
    2*(m*a+c) ≤ m*b-c := by
  have h' : 2*(m*a+c)+c ≤ m*b := by nlinarith only [h]
  omega

#print axioms broad_ring_window
end Lemora.Erdos64

namespace Lemora.Erdos64
/-- Two disjoint components can both trigger deletion of a high
vertex only if its degree is four and the split is exactly 2+2. -/
theorem two_component_trigger (d a b : ℕ)
    (hd : 4 ≤ d) (ha : d ≤ a+2) (hb : d ≤ b+2)
    (hab : a+b ≤ d) : d=4 ∧ a=2 ∧ b=2 := by omega
#print axioms two_component_trigger
end Lemora.Erdos64
