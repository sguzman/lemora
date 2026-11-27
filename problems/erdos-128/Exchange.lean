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
