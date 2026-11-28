import Mathlib

namespace Lemora.Erdos1052

/-- The odd-only component product cannot equal twice an odd n:
the first odd component contributes an even factor, as does the second. -/
theorem two_even_factors_obstruction (a b c n : ℕ)
    (ha : a%2=0) (hb : b%2=0) (hn : n%2=1)
    (h : a*b*c=2*n) : False := by
  have ha' : a=2*(a/2) := by omega
  have hb' : b=2*(b/2) := by omega
  have he : a*b*c=4*((a/2)*(b/2)*c) := by
    calc
      a*b*c=(2*(a/2))*(2*(b/2))*c := by
        exact congrArg₂ (fun x y : ℕ => x*y*c) ha' hb'
      _ = 4*((a/2)*(b/2)*c) := by ring
  omega

/-- A single positive prime-power component can only satisfy q+1=2q at q=1. -/
theorem one_component_obstruction (q : ℕ) (hq : 2≤q) (h : q+1=2*q) : False := by omega

/-- Valuation balance implies at most a+1 odd components, given the
positive contribution of each. The valuation identity itself is separate. -/
theorem odd_component_bound (a k v : ℕ) (h : k≤v) (hv : v=a+1) :
    k≤a+1 := by omega

#print axioms two_even_factors_obstruction
#print axioms one_component_obstruction
#print axioms odd_component_bound
end Lemora.Erdos1052

namespace Lemora.Erdos1052
/-- Cut-flow order in the odd-only case, as a rational ratio. -/
theorem odd_cut_order (incoming outgoing q s : ℚ)
    (hi : 0 < incoming) (hq : 0 < q) (hlo : q < s) (hhi : s < 2*q)
    (h : incoming*s = outgoing*q) : incoming < outgoing ∧ outgoing < 2*incoming := by
  have h1 := mul_lt_mul_of_pos_left hlo hi
  have h2 := mul_lt_mul_of_pos_left hhi hi
  have h3 : incoming*q < outgoing*q := by linarith only [h1,h]
  have h4 : outgoing*q < (2*incoming)*q := by nlinarith only [h2,h]
  exact ⟨(mul_lt_mul_right hq).mp h3, (mul_lt_mul_right hq).mp h4⟩

theorem even_cut_order (incoming outgoing q s : ℚ)
    (hi : 0 < incoming) (hq : 0 < q) (hlo : q < s) (hhi : s < 2*q)
    (h : incoming*s = 2*outgoing*q) : outgoing < incoming ∧ incoming < 2*outgoing := by
  have h1 := mul_lt_mul_of_pos_left hlo hi
  have h2 := mul_lt_mul_of_pos_left hhi hi
  have h3 : (2*outgoing)*q < (2*incoming)*q := by nlinarith only [h2,h]
  have h4 : incoming*q < (2*outgoing)*q := by nlinarith only [h1,h]
  have h5 := (mul_lt_mul_right hq).mp h3
  exact ⟨by linarith only [h5], (mul_lt_mul_right hq).mp h4⟩

#print axioms odd_cut_order
#print axioms even_cut_order
end Lemora.Erdos1052

namespace Lemora.Erdos1052

/-- If the base is 1 modulo an odd modulus, its powers plus one
cannot be divisible by that modulus. Arithmetic version. -/
theorem minus_one_not_one (r x : ℕ) (hr : 3≤r) (hx : x%r=1) :
    (x+1)%r=2 := by
  rw [Nat.add_mod, hx]
  have h1 : 1%r=1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

theorem valuation_nonmonotone_control :
    (4:ℕ)%4=0 ∧ (10:ℕ)%4≠0 := by decide

#print axioms minus_one_not_one
#print axioms valuation_nonmonotone_control
end Lemora.Erdos1052


namespace Lemora.Erdos1052
theorem odd_cube_factor (x : ℤ) : x^3+1=(x+1)*(x^2-x+1) := by ring

theorem incompatible_parity_domains (e : ℕ) (h1 : e % 2 = 1) (h2 : e % 4 = 2) : False := by omega

#print axioms odd_cube_factor
#print axioms incompatible_parity_domains
end Lemora.Erdos1052

namespace Lemora.Erdos1052
theorem forced_budget_parity (a k b c : ℕ)
    (h : k+b+c ≤ a+1) (ht : a+1 < k+b+2) : c < 2 := by omega

theorem even_power_odd_target_bound (r v : ℕ)
    (h : 0 < v) (hr : r=4*v+1) : 5 ≤ r := by omega

#print axioms forced_budget_parity
#print axioms even_power_odd_target_bound
end Lemora.Erdos1052

namespace Lemora.Erdos1052

/-- An even positive exponent gives a component at least p^2.
Scalar comparison used by the abundance envelope. -/
theorem abundance_ratio_bound (q m : ℚ) (hm : 0 < m) (h : m ≤ q) :
    (q+1)*m ≤ (m+1)*q := by nlinarith only [h]

#print axioms abundance_ratio_bound
end Lemora.Erdos1052

namespace Lemora.Erdos1052
/-- A squarefree odd source has strictly smaller odd target. -/
theorem squarefree_descent (p r m : ℕ)
    (hp : 3 ≤ p) (hr : 3 ≤ r) (hm : 2 ≤ m) (h : p+1=r*m) :
    r < p := by
  have h1 : r*2 ≤ r*m := Nat.mul_le_mul_left r hm
  omega

#print axioms squarefree_descent
end Lemora.Erdos1052
