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

namespace Lemora.Erdos128

/-- The heavier exceptional part can supply the remaining half mass. -/
theorem two_heavy_capacity (a b c : ℝ) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hbc : c ≤ b) :
    0 ≤ (8*a+b+c)/2 - 4*a ∧ (8*a+b+c)/2 - 4*a ≤ b := by
  constructor <;> linarith

theorem two_heavy_cost (a b c : ℝ) (ha : 0 ≤ a)
    (h : 2*a ≤ b+c) : 50*(2*a^2) ≤ (8*a+b+c)^2 := by
  have h1 := mul_nonneg ha (sub_nonneg.mpr h)
  nlinarith [sq_nonneg (b+c-2*a)]

theorem two_light_cost (a b c d : ℝ) (ha : 0 ≤ a)
    (h : b+c ≤ 2*a) (hd : 2*a-b-c ≤ 2*d) :
    50*(2*a^2-a*d) ≤ (8*a+b+c)^2 := by
  have h1 := mul_nonneg ha (sub_nonneg.mpr h)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hd)
  nlinarith [sq_nonneg (2*a-b-c)]

/-- Petersen edge list in ascending two-subset bitmask order. -/
def twoExceptionalEdges : List (Nat × Nat) :=
  [(0,5),(0,8),(0,9),(1,4),(1,7),(1,9),(2,3),(2,6),(2,9),
   (3,7),(3,8),(4,6),(4,8),(5,6),(5,7)]

def supportEdges (s : List Nat) : List (Nat × Nat) :=
  twoExceptionalEdges.filter (fun p => s.contains p.1 && s.contains p.2)

theorem two_exception_supports :
    supportEdges [0,1,2,3,4] = [(1,4),(2,3)] ∧
    supportEdges [1,2,6,7,8] = [(1,7),(2,6)] ∧
    supportEdges [0,2,3,4,7] = [(2,3),(3,7)] ∧
    supportEdges [2,4,5,7,8] = [(4,8),(5,7)] := by decide

#print axioms two_heavy_capacity
#print axioms two_heavy_cost
#print axioms two_light_cost
#print axioms two_exception_supports
end Lemora.Erdos128

namespace Lemora.Erdos128

/-- Light-side scalar inequality with three exceptional parts. -/
theorem three_light_cost (a B d : ℝ) (ha : 0 ≤ a)
    (h : B ≤ 3*a) (hd : 3*a-B ≤ 2*d) :
    50*(2*a^2-a*d) ≤ (7*a+B)^2 := by
  have h1 := mul_nonneg ha (sub_nonneg.mpr h)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hd)
  nlinarith [sq_nonneg (3*a-B)]

#print axioms three_light_cost
end Lemora.Erdos128

namespace Lemora.Erdos128

/-- A high-total region of the three-exception family. -/
theorem three_very_heavy_cost (a B : ℝ) (ha : 0 ≤ a)
    (hB : 26*a ≤ B) :
    50*(2*a^2+3*a*B/4) ≤ (7*a+B)^2 := by
  have h := mul_nonneg ha (sub_nonneg.mpr hB)
  nlinarith [sq_nonneg (B-26*a), sq_nonneg a]

def exceptionTriples : List (List Nat) :=
  (List.range 10).flatMap (fun i =>
    (List.range 10).flatMap (fun j =>
      ((List.range 10).filter (fun k => decide (i < j) && decide (j < k))).map (fun k => [i,j,k])))

def matchingSupports : List (List Nat) :=
  [[3,4,6,7,9],
   [2,4,5,7,8],
   [3,5,6,8,9],
   [3,4,6,7,9],
   [2,4,5,7,8],
   [2,4,5,8,9],
   [2,4,5,7,9],
   [2,4,5,7,8],
   [1,5,6,8,9],
   [1,3,5,6,8],
   [3,4,6,7,9],
   [1,3,5,8,9],
   [1,3,5,6,8],
   [1,3,5,6,9],
   [1,3,5,6,8],
   [1,2,6,7,8],
   [1,2,6,7,8],
   [2,4,5,7,8],
   [2,4,5,8,9],
   [2,4,5,7,9],
   [2,4,5,7,8],
   [1,2,6,7,8],
   [1,3,5,8,9],
   [1,3,5,6,8],
   [1,3,5,6,9],
   [1,3,5,6,8],
   [2,4,7,8,9],
   [1,3,6,8,9],
   [3,4,6,7,9],
   [1,2,6,7,8],
   [1,2,3,4,5],
   [1,2,3,4,5],
   [1,2,3,4,5],
   [1,2,3,4,5],
   [1,2,3,4,5],
   [1,2,3,4,5],
   [0,4,6,7,9],
   [0,3,6,7,9],
   [0,3,4,6,7],
   [0,3,4,7,9],
   [0,3,4,6,9],
   [0,3,4,6,7],
   [0,3,4,6,7],
   [0,2,6,7,8],
   [0,2,6,7,8],
   [2,4,5,7,8],
   [2,4,5,8,9],
   [2,4,5,7,9],
   [2,4,5,7,8],
   [0,2,6,7,8],
   [2,5,7,8,9],
   [3,5,6,8,9],
   [0,3,6,7,9],
   [0,2,6,7,8],
   [0,3,4,7,9],
   [0,3,4,6,9],
   [0,3,4,6,7],
   [0,3,4,6,7],
   [0,2,3,4,5],
   [0,2,3,4,5],
   [0,2,3,4,5],
   [0,2,3,4,5],
   [0,2,3,4,5],
   [0,2,3,4,5],
   [0,1,6,7,8],
   [0,1,6,7,8],
   [4,5,7,8,9],
   [1,5,6,8,9],
   [0,4,6,7,9],
   [0,1,6,7,8],
   [0,1,6,7,8],
   [1,3,5,8,9],
   [1,3,5,6,8],
   [1,3,5,6,9],
   [1,3,5,6,8],
   [0,3,4,7,9],
   [0,3,4,6,9],
   [0,3,4,6,7],
   [0,3,4,6,7],
   [0,1,3,4,5],
   [0,1,3,4,5],
   [0,1,3,4,5],
   [0,1,3,4,5],
   [0,1,3,4,5],
   [0,1,3,4,5],
   [0,1,2,6,7],
   [0,1,2,7,8],
   [0,1,2,6,8],
   [0,1,2,6,7],
   [0,1,2,6,7],
   [0,1,2,7,8],
   [0,1,2,6,8],
   [0,1,2,6,7],
   [0,1,2,6,7],
   [0,1,2,4,5],
   [0,1,2,4,5],
   [0,1,2,4,5],
   [0,1,2,4,5],
   [0,1,2,4,5],
   [0,1,2,4,5],
   [0,1,2,7,8],
   [0,1,2,6,8],
   [0,1,2,6,7],
   [0,1,2,6,7],
   [0,1,2,3,5],
   [0,1,2,3,5],
   [0,1,2,3,5],
   [0,1,2,3,5],
   [0,1,2,3,5],
   [0,1,2,3,5],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4],
   [0,1,2,3,4]]

def validMatchingSupport (x s : List Nat) : Bool :=
  let es := supportEdges s
  s.length == 5 &&
  s.all (fun i => decide (i < 10) && !(x.contains i)) &&
  decide s.Nodup && es.length == 2 &&
  decide ((es.flatMap (fun p => [p.1,p.2])).Nodup)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- Finite certificate: all generated triples have a disjoint 2-edge matching support. -/
theorem three_matching_support_table :
    exceptionTriples.length = 120 ∧
    matchingSupports.length = 120 ∧
    (exceptionTriples.zip matchingSupports).all
      (fun p => validMatchingSupport p.1 p.2) = true := by decide

#print axioms three_very_heavy_cost
#print axioms three_matching_support_table
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Five star weights sum to twice the Petersen blow-up mass.
    At least one star has weight >= 2/5 of the total.
    This is the arithmetic reduction to Razborov's Corollary 3.7,
    not a formalization of that published theorem. -/
theorem petersen_star_average (n s0 s1 s2 s3 s4 : ℝ)
    (hs : s0+s1+s2+s3+s4 = 2*n) :
    2*n ≤ 5*s0 ∨ 2*n ≤ 5*s1 ∨ 2*n ≤ 5*s2 ∨
      2*n ≤ 5*s3 ∨ 2*n ≤ 5*s4 := by
  by_contra! h
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  linarith

#print axioms petersen_star_average
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- Uniformly scaling a heavy matching side to half the total mass. -/
theorem matching_side_cost (s q t n : ℝ)
    (hq : 25*q ≤ 2*s^2) (h : 2*t*s = n) :
    50*t^2*q ≤ n^2 := by
  have h1 := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hq)
  have h2 := congrArg (fun x : ℝ => x^2) h
  nlinarith only [h1, h2]

#print axioms matching_side_cost
end Lemora.Erdos128

namespace Lemora.Erdos128
/-- For a single matching edge, filling the larger capacity first
    minimizes the product at a fixed combined mass above that capacity. -/
theorem matching_pair_min (a b m x y : ℝ)
    (hab : b ≤ a) (hxa : x ≤ a) (hyb : y ≤ b)
    (hm : x+y=m) (hma : a ≤ m) :
    a*(m-a) ≤ x*y := by
  have hyx : y ≤ a := le_trans hyb hab
  have hp := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr hyx)
  nlinarith only [hp, congrArg (fun t : ℝ => a*t) hm]

#print axioms matching_pair_min
end Lemora.Erdos128

namespace Lemora.Erdos128

/-- Four matching pairs with each endpoint in [a,b].
The aggregate pair-product upper bound and range ratio imply
the uniform matching-side certificate. -/
theorem matching_range_bound (a b s q : ℝ)
    (hprod : 4*q ≤ 2*(a+b)*s-16*a*b)
    (hrange : 25*(a+b)^2 ≤ 128*a*b) :
    25*q ≤ 2*s^2 := by
  nlinarith only [hprod, hrange, sq_nonneg (8*s-25*(a+b))]

theorem matching_ratio_eleven_fourths (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hr : 4*b ≤ 11*a) :
    25*(a+b)^2 ≤ 128*a*b := by
  have h1 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hr)
  have h2 := mul_nonneg ha (sub_nonneg.mpr hr)
  nlinarith only [h1, h2, sq_nonneg a]

#print axioms matching_range_bound
#print axioms matching_ratio_eleven_fourths
end Lemora.Erdos128
