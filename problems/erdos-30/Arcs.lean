import Mathlib
namespace Lemora.Erdos30

theorem variance_numerator (k M R : ℝ) (h : k*(k-1)=M-1) :
    M*(k*R+R*(R-1))-k^2*R^2=(k-1)*R*(M-R) := by
  calc
    _ = (k-1)*R*(M-R) + R^2*(M-1-k*(k-1)) := by ring
    _ = _ := by rw [h]; ring

theorem deficit_product (d a b : ℝ) (hd : 0 ≤ d)
    (ha : d/3 ≤ a) (hb : 2*d/3 ≤ b) :
    4*d^3 ≤ 27*a*b^2 := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hsq : (2*d/3)^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+2*d/3 by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hsq ha0
  have h2 := mul_le_mul_of_nonneg_right ha (sq_nonneg (2*d/3))
  nlinarith only [h1,h2]

theorem containment_budget (d a b cap : ℝ) (hd : 0 ≤ d)
    (ha : d/3 ≤ a) (hb : 2*d/3 ≤ b) (hc : a*b^2 ≤ cap) :
    4*d^3 ≤ 27*cap := by
  linarith [deficit_product d a b hd ha hb]

#print axioms variance_numerator
#print axioms deficit_product
#print axioms containment_budget
end Lemora.Erdos30
