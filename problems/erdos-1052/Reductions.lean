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
  constructor
  · by_contra! hc
    have hb := mul_le_mul_of_nonneg_right hc hq.le
    nlinarith only [hb,h1,h]
  · by_contra! hc
    have hb := mul_le_mul_of_nonneg_right hc hq.le
    nlinarith only [hb,h2,h]

theorem even_cut_order (incoming outgoing q s : ℚ)
    (hi : 0 < incoming) (hq : 0 < q) (hlo : q < s) (hhi : s < 2*q)
    (h : incoming*s = 2*outgoing*q) : outgoing < incoming ∧ incoming < 2*outgoing := by
  have h1 := mul_lt_mul_of_pos_left hlo hi
  have h2 := mul_lt_mul_of_pos_left hhi hi
  constructor
  · by_contra! hc
    have hb0 : 2*incoming ≤ 2*outgoing := by linarith
    have hb := mul_le_mul_of_nonneg_right hb0 hq.le
    nlinarith only [hb,h2,h]
  · by_contra! hc
    have hb := mul_le_mul_of_nonneg_right hc hq.le
    nlinarith only [hb,h1,h]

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

namespace Lemora.Erdos1052

/-- There is no multiple of q strictly between q and 2q. -/
theorem basin_no_full_self_supply (q m k : ℕ)
    (hq : 0 < q) (hlo : q < m) (hhi : m < 2*q)
    (he : m=q*k) : False := by
  have hk : 2 ≤ k := by
    by_contra! hc
    have h1 : q*k ≤ q*1 := Nat.mul_le_mul_left q (by omega)
    omega
  have h2 : q*2 ≤ q*k := Nat.mul_le_mul_left q hk
  omega

#print axioms basin_no_full_self_supply

/-- A basin integer below 2^(a+1) has 2-adic valuation at most a. -/
theorem basin_two_adic_local_bound (a m : ℕ) (hm : 0 < m)
    (hbound : m < 2^(a+1)) : padicValNat 2 m ≤ a := by
  by_contra! h
  have hp : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hd : 2^(a+1) ∣ m :=
    (padicValNat_dvd_iff_le (p := 2) hm.ne').2 (by omega)
  have hl : 2^(a+1) ≤ m := Nat.le_of_dvd hm hd
  omega

/-- If the full product has valuation a+1 and one basin supplies at most a,
the remaining basins collectively supply at least one factor of 2. -/
theorem basin_external_two_adic_supply (a basin rest : ℕ)
    (hbasin : 0 < basin) (hrest : 0 < rest)
    (hlocal : padicValNat 2 basin ≤ a)
    (htotal : padicValNat 2 (basin * rest) = a+1) :
    1 ≤ padicValNat 2 rest := by
  rw [padicValNat.mul hbasin.ne' hrest.ne'] at htotal
  omega

#print axioms basin_two_adic_local_bound
#print axioms basin_external_two_adic_supply
end Lemora.Erdos1052

namespace Lemora.Erdos1052

/-- A one-node 3-power basin cannot satisfy the relaxed factor equation
once its internal parameter is at least nine. This is only the scalar
arithmetic step; the basin hypotheses are recorded in the research note. -/
theorem three_basin_no_large_factor (t r : ℕ) (ht : 9 ≤ t)
    (h : (3*t+1)*(r+1)=4*t*r) : False := by
  have hz : ((3:ℤ)*(t:ℤ)+1)*((r:ℤ)+1)=4*(t:ℤ)*(r:ℤ) := by
    exact_mod_cast h
  have heq : (r:ℤ)*((t:ℤ)-1)=3*(t:ℤ)+1 := by
    nlinarith only [hz]
  have htZ : (9:ℤ) ≤ (t:ℤ) := by exact_mod_cast ht
  by_cases hr : (r:ℤ) ≤ 3
  · have hprod : (r:ℤ)*((t:ℤ)-1) ≤ 3*((t:ℤ)-1) :=
      mul_le_mul_of_nonneg_right hr (by linarith)
    nlinarith only [heq, hprod]
  · have hr4 : (4:ℤ) ≤ (r:ℤ) := by omega
    have hprod : 4*((t:ℤ)-1) ≤ (r:ℤ)*((t:ℤ)-1) :=
      mul_le_mul_of_nonneg_right hr4 (by linarith)
    nlinarith only [heq, hprod, htZ]

/-- At the remaining parameter t=3, the one-node relaxed factor equation
forces the squarefree prime to be 5. -/
theorem three_basin_small_factor (r : ℕ)
    (h : (3*3+1)*(r+1)=4*3*r) : r=5 := by
  norm_num at h
  omega

theorem basin_two_adic_strict_interval (a m : ℕ) (hm : 0 < m)
    (hlo : 2^a < m) (hhi : m < 2^(a+1)) : padicValNat 2 m < a := by
  by_contra! h
  have hp : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hd : 2^a ∣ m :=
    (padicValNat_dvd_iff_le (p := 2) hm.ne').2 (by omega)
  rcases hd with ⟨k, hk⟩
  have hpow : 2^(a+1) = 2^a*2 := by rw [pow_succ]
  have hkgt : 1 < k := by
    by_contra! hklt
    have hmul : 2^a*k ≤ 2^a*1 := Nat.mul_le_mul_left (2^a) (by omega)
    omega
  have hkge : 2 ≤ k := by omega
  have hmul : 2^(a+1) ≤ 2^a*k := by
    rw [hpow]
    exact Nat.mul_le_mul_left (2^a) hkge
  omega

theorem basin_external_two_adic_supply_two (a basin rest : ℕ)
    (hbasin : 0 < basin) (hrest : 0 < rest)
    (hlocal : padicValNat 2 basin < a)
    (htotal : padicValNat 2 (basin * rest) = a+1) :
    2 ≤ padicValNat 2 rest := by
  rw [padicValNat.mul hbasin.ne' hrest.ne'] at htotal
  omega

#print axioms three_basin_no_large_factor
#print axioms three_basin_small_factor
#print axioms basin_two_adic_strict_interval
#print axioms basin_external_two_adic_supply_two
end Lemora.Erdos1052
