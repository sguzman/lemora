import Mathlib

namespace Lemora.Erdos86

/-- Face-incidence bound: k is the positive number of faces per edge. -/
theorem face_budget (m e f k : ℝ)
    (hk : 0 < k) (h : k * m ≤ 3 * f) (hf : 4 * f = k * e) :
    4 * m ≤ 3 * e := by
  by_contra hn
  have hpos : 0 < k * (4 * m - 3 * e) :=
    mul_pos hk (sub_pos.mpr (lt_of_not_ge hn))
  linarith [hpos]

theorem square_sign (a b c d : ℤ) (h : a*b*c*d = -1)
    (ha : a*a = 1) (hb : b*b = 1) : c*d = -(a*b) := by
  calc
    c*d = (a*a)*(b*b)*(c*d) := by rw [ha,hb]; ring
    _ = (a*b)*(a*b*c*d) := by ring
    _ = -(a*b) := by rw [h]; ring

theorem spectral_density (m e v n : ℝ)
    (h : (4*m-2*e)^2 ≤ n*v^2) (he : 2*e=n*v) :
    (4*m-n*v)^2 ≤ n*v^2 := by
  rw [← he]
  exact h

theorem defect_budget (n v m e f0 fo : ℝ)
    (h : (4*m-2*e)^2 ≤ v*(n*v+8*(f0-fo)))
    (hv : 0 ≤ v) (ho : 0 ≤ fo) :
    (4*m-2*e)^2 ≤ v*(n*v+8*f0) := by
  calc
    (4*m-2*e)^2 ≤ v*(n*v+8*(f0-fo)) := h
    _ ≤ v*(n*v+8*f0) := mul_le_mul_of_nonneg_left (by linarith) hv

#print axioms defect_budget
#print axioms face_budget
#print axioms square_sign
#print axioms spectral_density

end Lemora.Erdos86
