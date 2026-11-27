import Mathlib

namespace Lemora.Erdos128

/-- Local exchange step for the quadratic edge objective. The available
    moves are -a and b, with a,b nonnegative. At least one endpoint does
    not increase the objective. This is a scalar lemma, not the full
    weighted-graph rounding theorem. -/
theorem exchange_endpoint (q d c a b : ℝ)
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q + d * (-a) - c * (-a)^2 ≤ q ∨
      q + d * b - c * b^2 ≤ q := by
  by_cases hd : 0 ≤ d
  · left
    have hda := mul_nonneg hd ha
    have hca := mul_nonneg hc (sq_nonneg a)
    nlinarith
  · right
    have hdb := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hd)) hb
    have hcb := mul_nonneg hc (sq_nonneg b)
    nlinarith

#print axioms exchange_endpoint
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Monotonicity of the scaled perturbation penalty in the certified range. -/
theorem perturbation_penalty_mono (k d r : ℝ)
    (hd : 0 ≤ d) (hdr : d ≤ r) (hr : 3*r ≤ 2*k) :
    4*k*d - 3*d^2 ≤ 4*k*r - 3*r^2 := by
  have hfactor : 0 ≤ 4*k - 3*(r+d) := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hdr) hfactor
  nlinarith

#print axioms perturbation_penalty_mono
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Degree-two Bernstein coefficient certificate for a line segment.
    A scalar inequality, not yet the full graph interpolation theorem. -/
theorem segment_certificate (a b c T t : ℝ)
    (ha : a ≤ T) (hb : b ≤ 2*T) (hc : c ≤ T)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (1-t)^2*a + t*(1-t)*b + t^2*c ≤ T := by
  have h1 := mul_nonneg (sq_nonneg (1-t)) (sub_nonneg.mpr ha)
  have h2 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hb)
  have h3 := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hc)
  nlinarith

#print axioms segment_certificate
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- A nonnegative quadratic on the nonnegative orthant, using the
    discriminant criterion. Here the mixed coefficient may be negative. -/
theorem segment_deficit (u v e a b : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : e^2 ≤ 4*u*v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ u*a^2 + v*b^2 - e*a*b := by
  by_cases hzero : u = 0
  · subst u
    have hezero : e = 0 := by nlinarith [sq_nonneg e]
    subst e
    have hp := mul_nonneg hv (sq_nonneg b)
    nlinarith
  · have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
    have hs := sq_nonneg (2*u*a - e*b)
    have hp := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg b)
    by_contra! h
    have hn := mul_neg_of_pos_of_neg (show 0 < 4*u by linarith) h
    nlinarith only [hs, hp, hn]

#print axioms segment_deficit
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Elementary weighted Young inequality in denominator-free form.
    Summing this over pairs with a diagonal budget gives a hull certificate. -/
theorem scaled_pair (a b p q e : ℝ)
    (he : 0 ≤ e) :
    2*p*q*e*a*b ≤ e*(q^2*a^2 + p^2*b^2) := by
  have h := mul_nonneg he (sq_nonneg (q*a-p*b))
  nlinarith only [h]

#print axioms scaled_pair
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Scalar edge-count inequality for the heavy exceptional part. -/
theorem petersen_heavy (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    50*(2*a^2) ≤ (9*a+b)^2 := by
  have h := mul_nonneg ha (sub_nonneg.mpr hab)
  nlinarith [sq_nonneg (b-a)]

/-- Scalar edge-count inequality for the light exceptional part. -/
theorem petersen_light (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hd : a-b ≤ 2*d) :
    50*(2*a^2-a*d) ≤ (9*a+b)^2 := by
  have h := mul_nonneg ha (sub_nonneg.mpr hd)
  have h' := mul_nonneg ha (sub_nonneg.mpr hba)
  nlinarith [sq_nonneg (a-b)]

#print axioms petersen_heavy
#print axioms petersen_light
end Lemora.Erdos128
