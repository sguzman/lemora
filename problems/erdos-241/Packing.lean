import Mathlib
namespace Lemora.Erdos241

theorem ordered_good_count (k : ℤ) :
    k*(k-1)^2+k*(2*k-1)=k^3 := by ring

theorem local_packing_arithmetic (k T own H : ℝ)
    (hk : 0 ≤ k) (ho : own ≤ T) (hb : k + k*T-k*own/2 ≤ 3*H) :
    k*T/2 ≤ 3*H := by
  have h := mul_nonneg hk (sub_nonneg.mpr ho)
  linarith [show k*own ≤ k*T by nlinarith only [h]]

theorem two_full_fibers (q : ℤ) (hq : 2 ≤ q) :
    2*q+3*q*q*(q-1) > 2*(q^3-1) := by
  by_cases h : q = 2
  · norm_num [h]
  · have h3 : 3 ≤ q := by omega
    have hp : 0 ≤ q*q*(q-3) := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    nlinarith only [hp,hq]

#print axioms ordered_good_count
#print axioms local_packing_arithmetic
#print axioms two_full_fibers
end Lemora.Erdos241
