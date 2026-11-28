import Mathlib
namespace Lemora.Sun308734

def A (n : ℕ) : Prop :=
  ∃ a b c d x y : ℕ, n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

theorem scale_four {n : ℕ} (h : A n) : A (4*n) := by
  obtain ⟨a,b,c,d,x,y,h⟩ := h
  refine ⟨a+1,b,c+1,d,2*x,2*y,?_⟩
  rw [h, pow_succ 2 a, pow_succ 2 c]
  ring

theorem base_four : A 4 := by
  exact ⟨0,0,0,0,1,1,by norm_num⟩

theorem scale_four_pow (n j : ℕ) (h : A n) : A (4^j*n) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h' := scale_four ih
    convert h' using 1
    rw [pow_succ]
    ring

#print axioms scale_four
#print axioms base_four
#print axioms scale_four_pow

/-- Reduction to primitive four-adic cores, including the exceptional core one. -/
theorem primitive_complete
    (hp : ∀ n : ℕ, 1 < n → n % 4 ≠ 0 → A n) :
    ∀ n : ℕ, 1 < n → A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hz : n % 4 = 0
    · have hm : 4 * (n / 4) = n := by omega
      by_cases ht : n / 4 = 1
      · have he : n = 4 := by omega
        simpa [he] using base_four
      · have hgt : 1 < n / 4 := by omega
        have hlt : n / 4 < n := by omega
        rw [← hm]
        exact scale_four (ih (n / 4) hlt hgt)
    · exact hp n hn hz

theorem square_residues_eight (u : ℕ) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have hu : u % 8 < 8 := Nat.mod_lt _ (by decide)
  have hs : u ^ 2 % 8 = (u % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  rw [hs]
  generalize he : u % 8 = t at *
  interval_cases t <;> decide

/-- In a four-square representation of a number congruent to seven modulo eight,
    neither restricted square can be zero modulo eight, nor can both be four. -/
set_option maxHeartbeats 1000000 in
theorem seven_square_pattern (u v x y : ℕ)
    (h : (u^2 + v^2 + x^2 + y^2) % 8 = 7) :
    (u^2 % 8 = 1 ∨ u^2 % 8 = 4) ∧
    (v^2 % 8 = 1 ∨ v^2 % 8 = 4) ∧
    ¬ (u^2 % 8 = 4 ∧ v^2 % 8 = 4) := by
  rcases square_residues_eight u with hu | hu | hu <;>
    rcases square_residues_eight v with hv | hv | hv <;>
    rcases square_residues_eight x with hx | hx | hx <;>
    rcases square_residues_eight y with hy | hy | hy <;> omega

theorem high_two_exponent_zero (a w : ℕ) (ha : 2 ≤ a) :
    (2^a * w)^2 % 8 = 0 := by
  have he : a = 2 + (a-2) := by omega
  have h : (2^a*w)^2 = 8*(2*(2^(a-2)*w)^2) := by
    conv_lhs => rw [he, pow_add]
    ring
  rw [h]
  omega

theorem positive_two_exponent_four_dvd (a w : ℕ) (ha : 1 ≤ a) :
    (2^a*w)^2 % 4 = 0 := by
  have he : a = 1 + (a-1) := by omega
  have h : (2^a*w)^2 = 4*(2^(a-1)*w)^2 := by
    conv_lhs => rw [he, pow_add]
    ring
  rw [h]
  omega

theorem restricted_seven_exponents (a b c d x y : ℕ)
    (h : ((2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) % 8 = 7) :
    (a=0 ∧ c=0) ∨ (a=1 ∧ c=0) ∨ (a=0 ∧ c=1) := by
  obtain ⟨hu,hv,hn⟩ := seven_square_pattern (2^a*3^b) (2^c*5^d) x y h
  have ha : a ≤ 1 := by
    by_contra hh
    have hz := high_two_exponent_zero a (3^b) (by omega)
    omega
  have hc : c ≤ 1 := by
    by_contra hh
    have hz := high_two_exponent_zero c (5^d) (by omega)
    omega
  by_cases ha0 : a = 0
  · omega
  · by_cases hc0 : c = 0
    · omega
    · have hu4 := positive_two_exponent_four_dvd a (3^b) (by omega)
      have hv4 := positive_two_exponent_four_dvd c (5^d) (by omega)
      omega

#print axioms primitive_complete
#print axioms square_residues_eight
#print axioms seven_square_pattern
#print axioms high_two_exponent_zero
#print axioms positive_two_exponent_four_dvd
#print axioms restricted_seven_exponents

end Lemora.Sun308734
