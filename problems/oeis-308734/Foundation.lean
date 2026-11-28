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
end Lemora.Sun308734
