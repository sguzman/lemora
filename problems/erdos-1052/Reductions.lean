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

namespace Lemora.Erdos1052

/-- Powers of two modulo three alternate with the exponent parity. -/
theorem two_pow_mod_three (b : ℕ) :
    2^b % 3 = if b % 2 = 0 then 1 else 2 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hb with hb | hb
    · have hs : (b+1) % 2 = 1 := by omega
      simp [pow_succ, Nat.mul_mod, hb, hs, ih]
    · have hs : (b+1) % 2 = 0 := by omega
      simp [pow_succ, Nat.mul_mod, hb, hs, ih]

/-- If an odd cofactor of p+1 is 1 modulo 3 and p is 1 modulo 3,
then the exponent of two in this factorization is odd. In a genuine
2-adic factorization, this is the parity of v_2(p+1). -/
theorem successor_two_exponent_odd (p b m : ℕ)
    (hp : p % 3 = 1) (hm : m % 3 = 1)
    (hfactor : 2^b * m = p+1) : b % 2 = 1 := by
  have hmod : (2^b * m) % 3 = (p+1) % 3 := by rw [hfactor]
  have hrhs : (p+1) % 3 = 2 := by simp [Nat.add_mod, hp]
  rw [hrhs, Nat.mul_mod, hm] at hmod
  norm_num at hmod
  have hpow : 2^b % 3 = 2 := by omega
  have hpar := two_pow_mod_three b
  rw [hpow] at hpar
  by_cases hb : b % 2 = 0
  · simp [hb] at hpar
  · have hne : b % 2 ≠ 0 := hb
    simp [hne] at hpar
    omega

/-- A successor p ≡ 3 mod 8 has 2-adic valuation exactly two. -/
theorem successor_two_exponent_of_mod_eight (p b m : ℕ)
    (hp : p % 8 = 3) (hm : m % 2 = 1)
    (hfactor : 2^b * m = p+1) : b = 2 := by
  have hmod : (2^b * m) % 8 = 4 := by
    rw [hfactor, Nat.add_mod, hp]
  have hbig : ¬ 3 ≤ b := by
    intro hb
    have hdiv : 8 ∣ 2^b * m := by
      refine ⟨2^(b-3) * m, ?_⟩
      rw [show b = 3+(b-3) by omega, pow_add]
      norm_num [mul_assoc]
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    omega
  by_cases hb0 : b = 0
  · subst b
    have hm8 : m % 8 % 2 = 1 := by omega
    norm_num [pow_zero] at hmod
    omega
  by_cases hb1 : b = 1
  · subst b
    have hm8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hm8odd : m % 8 % 2 = 1 := by omega
    have hmod' : (2 * (m % 8)) % 8 = 4 := by
      simpa [pow_one, Nat.mul_mod] using hmod
    omega
  · omega

theorem successor_two_exponent_of_mod_eight_five (p b m : ℕ)
    (hp : p % 8 = 5) (hm : m % 2 = 1)
    (hfactor : 2^b * m = p+1) : b = 1 := by
  have hmod : (2^b * m) % 8 = 6 := by
    rw [hfactor, Nat.add_mod, hp]
  by_cases hb0 : b = 0
  · subst b
    have hm8 : m % 8 % 2 = 1 := by omega
    norm_num [pow_zero] at hmod
    omega
  by_cases hb2 : 2 ≤ b
  · have hdiv : 4 ∣ 2^b * m := by
      refine ⟨2^(b-2) * m, ?_⟩
      rw [show b = 2+(b-2) by omega, pow_add]
      norm_num [mul_assoc]
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    omega
  · omega

/-- The odd-a basin cannot contain a node p ≡ 19 mod 24: its required
odd cofactor is 1 modulo 3, but p+1 has 2-adic valuation two. -/
theorem successor_modular_closure_obstruction (p b m : ℕ)
    (hp3 : p % 3 = 1) (hp8 : p % 8 = 3)
    (hm3 : m % 3 = 1) (hm2 : m % 2 = 1)
    (hfactor : 2^b * m = p+1) : False := by
  have hbodd := successor_two_exponent_odd p b m hp3 hm3 hfactor
  have hbtwo := successor_two_exponent_of_mod_eight p b m hp8 hm2 hfactor
  omega

theorem no_successor_cofactor_at_residue_nineteen (p b m : ℕ)
    (hp : p % 24 = 19) (hm3 : m % 3 = 1) (hm2 : m % 2 = 1)
    (hfactor : 2^b * m = p+1) : False := by
  have hp3 : p % 3 = 1 := by omega
  have hp8 : p % 8 = 3 := by omega
  exact successor_modular_closure_obstruction p b m hp3 hp8 hm3 hm2 hfactor

theorem successor_residue_class_of_odd_exponent (p b m : ℕ)
    (hm : m % 2 = 1) (hb : b % 2 = 1)
    (hfactor : 2^b * m = p+1) :
    p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hmod : (2^b * m) % 8 = (p+1) % 8 := by rw [hfactor]
  by_cases hb1 : b = 1
  · subst b
    have hm8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hm8odd : m % 8 % 2 = 1 := by omega
    norm_num [pow_one, Nat.mul_mod] at hmod
    omega
  · have hb3 : 3 ≤ b := by omega
    have hdiv : 8 ∣ 2^b * m := by
      refine ⟨2^(b-3) * m, ?_⟩
      rw [show b = 3+(b-3) by omega, pow_add]
      norm_num [mul_assoc]
    have hzero := Nat.mod_eq_zero_of_dvd hdiv
    have hpzero : (p+1) % 8 = 0 := by omega
    omega

theorem successor_v2_positive (p : ℕ) (hp : p % 2 = 1) :
    1 ≤ padicValNat 2 (p+1) := by
  have hpFact : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hdiv : 2^1 ∣ p+1 := by
    norm_num
    omega
  have hpos : p+1 ≠ 0 := by omega
  have hval := (padicValNat_dvd_iff_le (p := 2) hpos).1 hdiv
  omega

theorem successor_v2_at_least_three_of_mod_eight (p : ℕ)
    (hp : p % 8 = 7) : 3 ≤ padicValNat 2 (p+1) := by
  have hpFact : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hmod : (p+1) % 8 = 0 := by omega
  have hdiv8 : 8 ∣ p+1 := Nat.dvd_of_mod_eq_zero hmod
  have hdiv : 2^3 ∣ p+1 := by norm_num at hdiv8 ⊢; exact hdiv8
  have hpos : p+1 ≠ 0 := by omega
  have hval := (padicValNat_dvd_iff_le (p := 2) hpos).1 hdiv
  omega

theorem two_pow_mod_eight_zero_of_large_exponent (a : ℕ)
    (ha : 3 ≤ a) : 2^a % 8 = 0 := by
  have hdiv : 8 ∣ 2^a := by
    refine ⟨2^(a-3), ?_⟩
    rw [show a = 3+(a-3) by omega, pow_add]
    norm_num [mul_assoc]
  exact Nat.mod_eq_zero_of_dvd hdiv

theorem finset_prod_mod_eight_one_five (s : Finset ℕ)
    (hclass : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 5) :
    (∏ p ∈ s, p) % 8 = 1 ∨ (∏ p ∈ s, p) % 8 = 5 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hA := hclass a (by simp)
    have hS : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 5 := by
      intro p hp
      exact hclass p (by simp [hp])
    obtain hprod | hprod := ih hS
    · rcases hA with h1 | h5
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h1, hprod]
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h5, hprod]
    · rcases hA with h1 | h5
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h1, hprod]
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h5, hprod]

theorem finset_prod_mod_eight_one_seven (s : Finset ℕ)
    (hclass : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 7) :
    (∏ p ∈ s, p) % 8 = 1 ∨ (∏ p ∈ s, p) % 8 = 7 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hA := hclass a (by simp)
    have hS : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 7 := by
      intro p hp
      exact hclass p (by simp [hp])
    obtain hprod | hprod := ih hS
    · rcases hA with h1 | h7
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h1, hprod]
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h7, hprod]
    · rcases hA with h1 | h7
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h1, hprod]
      · norm_num [Finset.prod_insert ha, Nat.mul_mod, h7, hprod]

theorem finset_prod_mod_eight_three_support (s : Finset ℕ)
    (hclass : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7)
    (hprod : (∏ p ∈ s, p) % 8 = 3) :
    (∃ p ∈ s, p % 8 = 5) ∧ (∃ p ∈ s, p % 8 = 7) := by
  constructor
  · by_contra hnot
    push Not at hnot
    have hclass' : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 7 := by
      intro p hp
      rcases hclass p hp with h1 | h5 | h7
      · exact Or.inl h1
      · exact False.elim (hnot p hp h5)
      · exact Or.inr h7
    have hres := finset_prod_mod_eight_one_seven s hclass'
    rcases hres with h1 | h7 <;> omega
  · by_contra hnot
    push Not at hnot
    have hclass' : ∀ p ∈ s, p % 8 = 1 ∨ p % 8 = 5 := by
      intro p hp
      rcases hclass p hp with h1 | h5 | h7
      · exact Or.inl h1
      · exact Or.inr h5
      · exact False.elim (hnot p hp h7)
    have hres := finset_prod_mod_eight_one_five s hclass'
    rcases hres with h1 | h5 <;> omega

theorem finset_prod_mod_four_one (s : Finset ℕ)
    (hclass : ∀ p ∈ s, p % 4 = 1) : (∏ p ∈ s, p) % 4 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hA := hclass a (by simp)
    have hS : ∀ p ∈ s, p % 4 = 1 := by
      intro p hp
      exact hclass p (by simp [hp])
    rw [Finset.prod_insert ha, Nat.mul_mod, hA, ih hS]

theorem finset_prod_mod_four_three_support (s : Finset ℕ)
    (hodd : ∀ p ∈ s, p % 2 = 1)
    (hprod : (∏ p ∈ s, p) % 4 = 3) : ∃ p ∈ s, p % 4 = 3 := by
  by_contra hnone
  push Not at hnone
  have hclass : ∀ p ∈ s, p % 4 = 1 := by
    intro p hp
    have hpOdd := hodd p hp
    have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hpmod with hp1 | hp3
    · exact hp1
    · exact False.elim (hnone p hp hp3)
  have hres := finset_prod_mod_four_one s hclass
  omega

theorem prod_primeFactors_eq_self_of_squarefree {n : ℕ}
    (hn : n ≠ 0) (hsq : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n := by
  calc
    (∏ p ∈ n.primeFactors, p) =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hsupport : p ∈ n.factorization.support := by simpa using hp
      have hfacne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hsupport
      have hfacpos : 0 < n.factorization p := Nat.pos_of_ne_zero hfacne
      have hfacle := (Nat.squarefree_iff_factorization_le_one hn).mp hsq p
      have hfaceq : n.factorization p = 1 := by omega
      simp [hfaceq]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem padicValNat_prod_eq_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (p : ℕ) [Fact p.Prime]
    (hzero : ∀ x ∈ s, f x ≠ 0) :
    padicValNat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := hzero a (by simp)
    have hzeroTail : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx
      exact hzero x (by simp [hx])
    have htail : (∏ x ∈ s, f x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hzeroTail
    rw [Finset.prod_insert ha, padicValNat.mul hfa htail, ih hzeroTail,
      Finset.sum_insert ha]

/-- The exact compressed product identity for a basin rooted at `2^a+1`
forces the sum of successor 2-adic valuations to be `a-1`. The graph
argument still has to establish this product identity for an actual basin. -/
theorem compressed_basin_identity_implies_v2_sum
    (a : ℕ) (basin : Finset ℕ) (ha : 1 ≤ a)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hcompressed : (2^a+1) * (∏ p ∈ basin, (p+1)) =
      (3 * 2^(a-1)) * (∏ p ∈ basin, p)) :
    (∑ p ∈ basin, padicValNat 2 (p+1)) = a-1 := by
  haveI : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hpow : 2^a = 2 * 2^(a-1) := by
    calc
      2^a = 2^((a-1)+1) := by congr 1; omega
      _ = 2^(a-1) * 2 := by rw [pow_succ]
      _ = 2 * 2^(a-1) := by omega
  have hrootOdd : (2^a+1) % 2 = 1 := by
    rw [hpow]
    norm_num [Nat.add_mod, Nat.mul_mod]
  have hrootNe : 2^a+1 ≠ 0 := by omega
  have hrootVal : padicValNat 2 (2^a+1) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hsuccZero : ∀ p ∈ basin, p+1 ≠ 0 := by
    intro p hp
    omega
  have hbaseZero : ∀ p ∈ basin, p ≠ 0 := by
    intro p hp
    have hpOdd := hodd p hp
    omega
  have hsuccProductNe : (∏ p ∈ basin, (p+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsuccZero
  have hbaseProductNe : (∏ p ∈ basin, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hbaseZero
  have hsuccVal := padicValNat_prod_eq_sum basin (fun p => p+1) 2
    hsuccZero
  have hbaseVal := padicValNat_prod_eq_sum basin (fun p => p) 2 hbaseZero
  have hbaseSum : (∑ p ∈ basin, padicValNat 2 p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpOdd := hodd p hp
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hthreeVal : padicValNat 2 3 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hthreePowVal : padicValNat 2 (3 * 2^(a-1)) = a-1 := by
    rw [padicValNat.mul (by norm_num : 3 ≠ 0)
      (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)), hthreeVal,
      padicValNat.prime_pow]
    simp
  have hrightVal :
      padicValNat 2 ((3 * 2^(a-1)) * (∏ p ∈ basin, p)) = a-1 := by
    rw [padicValNat.mul
      (mul_ne_zero (by norm_num : 3 ≠ 0)
        (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))) hbaseProductNe,
      hbaseVal, hthreePowVal, hbaseSum]
    simp
  have hval := congrArg (padicValNat 2) hcompressed
  rw [padicValNat.mul hrootNe hsuccProductNe, hrootVal, hsuccVal] at hval
  rw [hrightVal] at hval
  omega

/-- If the full component set is the two exceptional bases 2 and 3, the
simple 3-basin node 5, and an odd residual basin, global 2-adic balance
forces the residual basin's exact successor-valuation budget. This isolates
the graph partition still needed in the actual component system. -/
theorem odd_basin_v2_sum_of_component_partition
    (s basin : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 1 ≤ a)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2 : e 2 = a) (h3 : e 3 = 2) (h5 : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    (∑ p ∈ basin, padicValNat 2 (p+1)) = a-1 := by
  haveI : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have h2notB : 2 ∉ basin := by
    intro hp
    exact (hdisjoint 2 hp).1 rfl
  have h3notB : 3 ∉ basin := by
    intro hp
    exact (hdisjoint 3 hp).2.1 rfl
  have h5notB : 5 ∉ basin := by
    intro hp
    exact (hdisjoint 5 hp).2.2 rfl
  have h3not : 3 ∉ insert 5 basin := by simp [h3notB]
  have h2not : 2 ∉ insert 3 (insert 5 basin) := by
    simp [h2notB, h3notB, h5notB]
  have hs : s = insert 2 (insert 3 (insert 5 basin)) := by
    ext p
    constructor
    · intro hp
      rcases hpartition p hp with hp2 | hp3 | hp5 | hpB
      · subst p
        simp
      · subst p
        simp [h2notB, h5notB]
      · subst p
        simp [h2notB, h3notB]
      · simp [h2notB, h3notB, h5notB, hpB]
    · intro hp
      simp only [Finset.mem_insert] at hp
      rcases hp with hp2 | hp3 | hp5 | hpB
      · subst p
        exact h2mem
      · subst p
        exact h3mem
      · subst p
        exact h5mem
      · exact hbasinSubset hpB
  have hleft := padicValNat_prod_eq_sum s
    (fun p => p ^ e p + 1) 2 (by intro p hp; omega)
  have hright := padicValNat_prod_eq_sum s
    (fun p => p ^ e p) 2 (by
      intro p hp
      exact pow_ne_zero _ (hprime p hp).ne_zero)
  have hprodNe : (∏ p ∈ s, p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by
      intro p hp
      exact pow_ne_zero _ (hprime p hp).ne_zero)
  have hbalance := congrArg (padicValNat 2) hidentity
  rw [hleft, padicValNat.mul (by norm_num) hprodNe, hright] at hbalance
  rw [hs] at hbalance
  simp only [Finset.sum_insert h2not, Finset.sum_insert h3not,
    Finset.sum_insert h5notB] at hbalance
  have hrootVal : padicValNat 2 (2^a+1) = 0 := by
    have hpow : 2^a = 2 * 2^(a-1) := by
      calc
        2^a = 2^((a-1)+1) := by congr 1; omega
        _ = 2^(a-1) * 2 := by rw [pow_succ]
        _ = 2 * 2^(a-1) := by omega
    have hoddRoot : (2^a+1) % 2 = 1 := by
      rw [hpow]
      norm_num [Nat.add_mod, Nat.mul_mod]
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hvalTen : padicValNat 2 10 = 1 := by
    have hpos : 10 ≠ 0 := by norm_num
    have hdiv : 2^1 ∣ 10 := by norm_num
    have hge := (padicValNat_dvd_iff_le (p := 2) hpos).1 hdiv
    have hnotfour : ¬ 2^2 ∣ 10 := by norm_num
    have hlt : padicValNat 2 10 < 2 := by
      by_contra h
      have hle : 2 ≤ padicValNat 2 10 := by omega
      have hdvd := (padicValNat_dvd_iff_le (p := 2) hpos).2 hle
      exact hnotfour hdvd
    omega
  have hvalSix : padicValNat 2 6 = 1 := by
    have hpos : 6 ≠ 0 := by norm_num
    have hdiv : 2^1 ∣ 6 := by norm_num
    have hge := (padicValNat_dvd_iff_le (p := 2) hpos).1 hdiv
    have hnotfour : ¬ 2^2 ∣ 6 := by norm_num
    have hlt : padicValNat 2 6 < 2 := by
      by_contra h
      have hle : 2 ≤ padicValNat 2 6 := by omega
      have hdvd := (padicValNat_dvd_iff_le (p := 2) hpos).2 hle
      exact hnotfour hdvd
    omega
  have hleft2 : padicValNat 2 (2 ^ e 2 + 1) = 0 := by
    simpa [h2] using hrootVal
  have hleft3 : padicValNat 2 (3 ^ e 3 + 1) = 1 := by
    rw [h3]
    norm_num at hvalTen ⊢
    exact hvalTen
  have hleft5 : padicValNat 2 (5 ^ e 5 + 1) = 1 := by
    rw [h5, pow_one]
    norm_num at hvalSix ⊢
    exact hvalSix
  have hright2 : padicValNat 2 (2 ^ e 2) = a := by
    rw [h2, padicValNat.prime_pow]
  have hright3 : padicValNat 2 (3 ^ e 3) = 0 := by
    rw [h3]
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hright5 : padicValNat 2 (5 ^ e 5) = 0 := by
    rw [h5]
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hleftB : (∑ p ∈ basin, padicValNat 2 (p ^ e p + 1)) =
      ∑ p ∈ basin, padicValNat 2 (p+1) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hbasinExp p hp, pow_one]
  have hrightB : (∑ p ∈ basin, padicValNat 2 (p ^ e p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [hbasinExp p hp, pow_one]
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    have hzero := Nat.mod_eq_zero_of_dvd hdvd
    have hpOdd := hodd p hp
    omega
  have htwoVal : padicValNat 2 2 = 1 := by norm_num
  rw [hleft2, hleft3, hleft5, hleftB, htwoVal, hright2, hright3,
    hright5, hrightB] at hbalance
  omega

/-- Applying a prime valuation to the exact unitary-perfect product identity
balances incoming successor valuations against the component product. -/
theorem unitary_product_identity_valuation_balance {α : Type*}
    [DecidableEq α] (s : Finset α) (q : α → ℕ) (p : ℕ) [Fact p.Prime]
    (hqzero : ∀ i ∈ s, q i ≠ 0)
    (hidentity : (∏ i ∈ s, (q i + 1)) = 2 * (∏ i ∈ s, q i)) :
    (∑ i ∈ s, padicValNat p (q i + 1)) =
      padicValNat p 2 + (∑ i ∈ s, padicValNat p (q i)) := by
  have hleft := padicValNat_prod_eq_sum s (fun i => q i + 1) p
    (by intro i hi; omega)
  have hright := padicValNat_prod_eq_sum s q p hqzero
  have hprodNe : (∏ i ∈ s, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hqzero
  have hval := congrArg (padicValNat p) hidentity
  rw [hleft, padicValNat.mul (by norm_num) hprodNe, hright] at hval
  exact hval

/-- In the odd-exponent case, if the components are exactly `2`, `3`, `5`
and an exponent-one residual set, global 3-adic balance shows that the root
has valuation one and every residual prime base is 1 modulo 3. -/
theorem odd_basin_three_adic_profile_of_component_partition
    (s basin : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2 : e 2 = a) (h3 : e 3 = 2) (h5 : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    padicValNat 3 (2^a+1) = 1 ∧ ∀ p ∈ basin, p % 3 = 1 := by
  haveI : Fact (3 : ℕ).Prime := ⟨by norm_num⟩
  have h2notB : 2 ∉ basin := by
    intro hp
    exact (hdisjoint 2 hp).1 rfl
  have h3notB : 3 ∉ basin := by
    intro hp
    exact (hdisjoint 3 hp).2.1 rfl
  have h5notB : 5 ∉ basin := by
    intro hp
    exact (hdisjoint 5 hp).2.2 rfl
  have h3not : 3 ∉ insert 5 basin := by simp [h3notB]
  have h2not : 2 ∉ insert 3 (insert 5 basin) := by
    simp [h2notB, h3notB, h5notB]
  have hs : s = insert 2 (insert 3 (insert 5 basin)) := by
    ext p
    constructor
    · intro hp
      rcases hpartition p hp with hp2 | hp3 | hp5 | hpB
      · subst p
        simp
      · subst p
        simp [h2notB, h5notB]
      · subst p
        simp [h2notB, h3notB]
      · simp [h2notB, h3notB, h5notB, hpB]
    · intro hp
      simp only [Finset.mem_insert] at hp
      rcases hp with hp2 | hp3 | hp5 | hpB
      · subst p
        exact h2mem
      · subst p
        exact h3mem
      · subst p
        exact h5mem
      · exact hbasinSubset hpB
  have hleft := padicValNat_prod_eq_sum s
    (fun p => p ^ e p + 1) 3 (by intro p hp; omega)
  have hright := padicValNat_prod_eq_sum s
    (fun p => p ^ e p) 3 (by
      intro p hp
      exact pow_ne_zero _ (hprime p hp).ne_zero)
  have hprodNe : (∏ p ∈ s, p ^ e p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (by
      intro p hp
      exact pow_ne_zero _ (hprime p hp).ne_zero)
  have hbalance := congrArg (padicValNat 3) hidentity
  rw [hleft, padicValNat.mul (by norm_num) hprodNe, hright] at hbalance
  rw [hs] at hbalance
  simp only [Finset.sum_insert h2not, Finset.sum_insert h3not,
    Finset.sum_insert h5notB] at hbalance
  have hpowMod : 2^a % 3 = 2 := by
    rw [two_pow_mod_three]
    simp [haOdd]
  have hrootMod : (2^a+1) % 3 = 0 := by
    rw [Nat.add_mod, hpowMod]
  have hrootDvd : 3 ∣ 2^a+1 := Nat.dvd_of_mod_eq_zero hrootMod
  have hrootNe : 2^a+1 ≠ 0 := by
    have hpowPos : 0 < 2^a := Nat.pow_pos (by norm_num)
    omega
  have hrootLower : 1 ≤ padicValNat 3 (2^a+1) := by
    have hdiv : 3^1 ∣ 2^a+1 := by simpa using hrootDvd
    exact (padicValNat_dvd_iff_le (p := 3) hrootNe).1 hdiv
  have hvalSix : padicValNat 3 6 = 1 := by
    have hpos : 6 ≠ 0 := by norm_num
    have hdiv : 3^1 ∣ 6 := by norm_num
    have hge := (padicValNat_dvd_iff_le (p := 3) hpos).1 hdiv
    have hnotNine : ¬ 3^2 ∣ 6 := by norm_num
    have hlt : padicValNat 3 6 < 2 := by
      by_contra h
      have hle : 2 ≤ padicValNat 3 6 := by omega
      have hdvd := (padicValNat_dvd_iff_le (p := 3) hpos).2 hle
      exact hnotNine hdvd
    omega
  have hleft2 : padicValNat 3 (2 ^ e 2 + 1) = padicValNat 3 (2^a+1) := by
    rw [h2]
  have hleft3 : padicValNat 3 (3 ^ e 3 + 1) = 0 := by
    rw [h3]
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hleft5 : padicValNat 3 (5 ^ e 5 + 1) = 1 := by
    rw [h5, pow_one]
    exact hvalSix
  have hright2 : padicValNat 3 (2 ^ e 2) = 0 := by
    rw [h2, padicValNat.pow]
    have hvalTwo : padicValNat 3 2 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      norm_num
    rw [hvalTwo]
    simp
  have hright3 : padicValNat 3 (3 ^ e 3) = 2 := by
    rw [h3, padicValNat.prime_pow]
  have hright5 : padicValNat 3 (5 ^ e 5) = 0 := by
    rw [h5]
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hleftB : (∑ p ∈ basin, padicValNat 3 (p ^ e p + 1)) =
      ∑ p ∈ basin, padicValNat 3 (p+1) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hbasinExp p hp, pow_one]
  have hrightB : (∑ p ∈ basin, padicValNat 3 (p ^ e p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpNot3 : ¬ 3 ∣ p := by
      intro hdvd
      have hpEq3 := (hprime p (hbasinSubset hp)).dvd_iff_eq (by norm_num : 3 ≠ 1)
        |>.mp hdvd
      exact (hdisjoint p hp).2.1 hpEq3
    rw [hbasinExp p hp, pow_one]
    exact padicValNat.eq_zero_of_not_dvd hpNot3
  have hthreeVal : padicValNat 3 3 = 1 := by norm_num
  have htwoVal : padicValNat 3 2 = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    norm_num
  have hrootBudget :
      padicValNat 3 (2^a+1) + ∑ p ∈ basin, padicValNat 3 (p+1) = 1 := by
    rw [hleft2, hleft3, hleft5, hleftB, htwoVal, hright2, hright3,
      hright5, hrightB] at hbalance
    omega
  have hbasinSum : (∑ p ∈ basin, padicValNat 3 (p+1)) = 0 := by
    omega
  have hrootVal : padicValNat 3 (2^a+1) = 1 := by omega
  refine ⟨hrootVal, ?_⟩
  intro p hp
  have hvalZero : padicValNat 3 (p+1) = 0 := by
    have hsingle := Finset.single_le_sum
      (f := fun q => padicValNat 3 (q+1))
      (fun q _ => Nat.zero_le _) hp
    rw [hbasinSum] at hsingle
    omega
  have hnotDvdSucc : ¬ 3 ∣ p+1 := by
    have hzero := (padicValNat.eq_zero_iff (p := 3) (n := p+1)).1 hvalZero
    rcases hzero with h3one | hp1 | hnot
    · norm_num at h3one
    · omega
    · exact hnot
  have hpModLt : p % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hpCases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hpCases with hp0 | hp1 | hp2
  · have hpDvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
    have hpNot3 : ¬ 3 ∣ p := by
      intro hdvd
      have hpEq3 := (hprime p (hbasinSubset hp)).dvd_iff_eq (by norm_num : 3 ≠ 1)
        |>.mp hdvd
      exact (hdisjoint p hp).2.1 hpEq3
    exact False.elim (hpNot3 hpDvd)
  · exact hp1
  · have hsMod : (p+1) % 3 = 0 := by rw [Nat.add_mod, hp2]
    exact False.elim (hnotDvdSucc (Nat.dvd_of_mod_eq_zero hsMod))

/-- The residual bases are 1 modulo 3 in the odd-exponent partition case. -/
theorem odd_basin_one_mod_three_of_component_partition
    (s basin : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2 : e 2 = a) (h3 : e 3 = 2) (h5 : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    ∀ p ∈ basin, p % 3 = 1 :=
  (odd_basin_three_adic_profile_of_component_partition s basin e a haOdd
    h2mem h3mem h5mem hpartition hbasinSubset hdisjoint hprime h2 h3 h5
    hbasinExp hidentity).2

theorem squarefree_component_power_valuation_sum
    (s : Finset ℕ) (p : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ q ∈ s, Nat.Prime q)
    (he : e p = 1) :
    (∑ q ∈ s, padicValNat p (q ^ e q)) = 1 := by
  classical
  rw [Finset.sum_eq_single p]
  · simp [he]
  · intro q hq hqp
    haveI : Fact q.Prime := ⟨hprime q hq⟩
    exact padicValNat_prime_prime_pow (e q) (Ne.symm hqp)
  · intro hnot
    exact False.elim (hnot hp)

/-- For an odd exponent-one prime base in a finite prime-power product
identity, the total valuation arriving from all successors is exactly one. -/
theorem squarefree_component_incoming_valuation_sum
    (s : Finset ℕ) (p : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ q ∈ s, Nat.Prime q)
    (he : e p = 1) (hp2 : p ≠ 2)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q)) :
    (∑ q ∈ s, padicValNat p (q ^ e q + 1)) = 1 := by
  have hbalance := unitary_product_identity_valuation_balance s
    (fun q => q ^ e q) p (by
      intro q hq
      exact pow_ne_zero _ (hprime q hq).ne_zero) hidentity
  have hnotdvd : ¬ p ∣ 2 := by
    intro hdvd
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hpge : 2 ≤ p := (hprime p hp).two_le
    omega
  have hpval : padicValNat p 2 = 0 :=
    padicValNat.eq_zero_of_not_dvd hnotdvd
  have hright := squarefree_component_power_valuation_sum s p e hp hprime he
  rw [hpval, hright] at hbalance
  exact hbalance

/-- No one successor can contribute more than the full incoming unit to an
exponent-one odd component. -/
theorem squarefree_component_parent_valuation_le_one
    (s : Finset ℕ) (p q : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ r ∈ s, Nat.Prime r)
    (he : e p = 1) (hp2 : p ≠ 2)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r)) (hq : q ∈ s) :
    padicValNat p (q ^ e q + 1) ≤ 1 := by
  have hsum := squarefree_component_incoming_valuation_sum s p e
    hp hprime he hp2 hidentity
  have hle := Finset.single_le_sum
    (f := fun r => padicValNat p (r ^ e r + 1))
    (fun r _ => Nat.zero_le _) hq
  omega

theorem squarefree_component_parent_factor_valuation_eq_one
    (s : Finset ℕ) (p q : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ r ∈ s, Nat.Prime r)
    (he : e p = 1) (hp2 : p ≠ 2)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r)) (hq : q ∈ s)
    (hdiv : p ∣ q ^ e q + 1) :
    padicValNat p (q ^ e q + 1) = 1 := by
  have hle := squarefree_component_parent_valuation_le_one s p q e
    hp hprime he hp2 hidentity hq
  have hnz : q ^ e q + 1 ≠ 0 := by omega
  have hdiv' : p ^ 1 ∣ q ^ e q + 1 := by simpa using hdiv
  have hge := (padicValNat_dvd_iff_le (p := p) hnz).1 hdiv'
  omega

/-- Two distinct components cannot both send a prime factor to the same
exponent-one odd component. -/
theorem squarefree_component_has_unique_incoming_parent
    (s : Finset ℕ) (p q₁ q₂ : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ r ∈ s, Nat.Prime r)
    (he : e p = 1) (hp2 : p ≠ 2)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r))
    (hq₁ : q₁ ∈ s) (hq₂ : q₂ ∈ s) (hne : q₁ ≠ q₂)
    (hdiv₁ : p ∣ q₁ ^ e q₁ + 1) (hdiv₂ : p ∣ q₂ ^ e q₂ + 1) :
    False := by
  have hv₁ := squarefree_component_parent_factor_valuation_eq_one s p q₁ e
    hp hprime he hp2 hidentity hq₁ hdiv₁
  have hv₂ := squarefree_component_parent_factor_valuation_eq_one s p q₂ e
    hp hprime he hp2 hidentity hq₂ hdiv₂
  have hsum := squarefree_component_incoming_valuation_sum s p e
    hp hprime he hp2 hidentity
  have hpoint : ∀ r ∈ s,
      (if r = q₁ then 1 else 0) + (if r = q₂ then 1 else 0) ≤
        padicValNat p (r ^ e r + 1) := by
    intro r hr
    by_cases hr₁ : r = q₁
    · subst r
      simp [hne, hv₁]
    · by_cases hr₂ : r = q₂
      · subst r
        simp [Ne.symm hne, hv₂]
      · simp [hr₁, hr₂]
  have hsumLower := Finset.sum_le_sum hpoint
  have hsumEq :
      (∑ r ∈ s, ((if r = q₁ then 1 else 0) +
        (if r = q₂ then 1 else 0))) = 2 := by
    simp [Finset.sum_add_distrib, hq₁, hq₂]
  omega

/-- Every odd exponent-one component has an incoming successor divisibility
edge, since the exact valuation balance assigns it one unit in total. -/
theorem squarefree_component_has_incoming_parent
    (s : Finset ℕ) (p : ℕ) (e : ℕ → ℕ) [Fact p.Prime]
    (hp : p ∈ s) (hprime : ∀ q ∈ s, Nat.Prime q)
    (he : e p = 1) (hp2 : p ≠ 2)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q)) :
    ∃ q ∈ s, p ∣ q ^ e q + 1 := by
  have hsum := squarefree_component_incoming_valuation_sum s p e
    hp hprime he hp2 hidentity
  by_contra hnone
  have hzero : ∀ q ∈ s, padicValNat p (q ^ e q + 1) = 0 := by
    intro q hq
    apply padicValNat.eq_zero_of_not_dvd
    intro hdvd
    exact hnone ⟨q, hq, hdvd⟩
  have hsumZero :
      (∑ q ∈ s, padicValNat p (q ^ e q + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro q hq
    exact hzero q hq
  omega

theorem odd_cofactor_squarefree_of_incoming_balance
    (s : Finset ℕ) (e : ℕ → ℕ) (parent b m : ℕ)
    (hparent : parent ∈ s)
    (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q))
    (hmOdd : m % 2 = 1)
    (hfactor : 2^b * m = parent ^ e parent + 1)
    (hchildrenClass : ∀ r ∈ m.primeFactors, r ∈ s ∧ e r = 1) :
    Squarefree m := by
  have hmNe : m ≠ 0 := by omega
  apply (Nat.squarefree_iff_prime_squarefree (n := m)).2
  intro r hrPrime hrSquare
  have hrDivM : r ∣ m := by
    apply dvd_trans ?_ hrSquare
    refine ⟨r, ?_⟩
    simp
  have hrInPrimeFactors : r ∈ m.primeFactors := by
    have hrFactorization := hrPrime.dvd_iff_one_le_factorization hmNe
    have hrPos : 0 < m.factorization r := by
      have hfac := hrFactorization.mp hrDivM
      omega
    have hrSupport : r ∈ m.factorization.support :=
      Finsupp.mem_support_iff.mpr (by omega)
    simpa using hrSupport
  obtain ⟨hrMem, hrExp⟩ := hchildrenClass r hrInPrimeFactors
  have hrNeTwo : r ≠ 2 := by
    intro hrEq
    subst r
    have hmodZero := Nat.mod_eq_zero_of_dvd hrDivM
    omega
  have hmDvdSucc : m ∣ parent ^ e parent + 1 := by
    refine ⟨2^b, ?_⟩
    simpa [Nat.mul_comm] using hfactor.symm
  have hrDvdSucc : r ∣ parent ^ e parent + 1 := dvd_trans hrDivM hmDvdSucc
  haveI : Fact r.Prime := ⟨hrPrime⟩
  have hparentVal := squarefree_component_parent_factor_valuation_eq_one
    s r parent e hrMem hprime hrExp hrNeTwo hidentity hparent hrDvdSucc
  have hrSquareM : r^2 ∣ m := by simpa [pow_two] using hrSquare
  have hrSquareSucc : r^2 ∣ parent ^ e parent + 1 :=
    dvd_trans hrSquareM hmDvdSucc
  have hsuccNe : parent ^ e parent + 1 ≠ 0 := by omega
  have hvalLarge := (padicValNat_dvd_iff_le (p := r) hsuccNe).1 hrSquareSucc
  omega

/-- In the two-exception profile with exceptional bases 2 and 3, every
prime factor of an odd cofactor not divisible by 3 must be one of the
exponent-one component bases. The exact global product identity supplies
the needed support classification. -/
theorem odd_cofactor_children_classified_of_two_exception_identity
    (s : Finset ℕ) (e : ℕ → ℕ) (parent b m : ℕ)
    (hparent : parent ∈ s)
    (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q))
    (hmOdd : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (hfactor : 2^b * m = parent ^ e parent + 1)
    (hsimple : ∀ q ∈ s, q = 2 ∨ q = 3 ∨ e q = 1) :
    ∀ r ∈ m.primeFactors, r ∈ s ∧ e r = 1 := by
  intro r hr
  have hmNe : m ≠ 0 := by omega
  have hrPrime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrDvdM : r ∣ m := (Nat.mem_primeFactors_of_ne_zero hmNe).mp hr |>.2
  have hrNeTwo : r ≠ 2 := by
    intro hrEq
    subst r
    have hmMod := Nat.mod_eq_zero_of_dvd hrDvdM
    omega
  have hrNeThree : r ≠ 3 := by
    intro hrEq
    subst r
    exact hm3 (Nat.mod_eq_zero_of_dvd hrDvdM)
  have hrNotDvdTwo : ¬ r ∣ 2 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hrPrime.two_le
    exact hrNeTwo (by omega)
  have hrNotDvdThree : ¬ r ∣ 3 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hrPrime.two_le
    rcases (show r = 2 ∨ r = 3 by omega) with heq | heq
    · exact hrNeTwo heq
    · exact hrNeThree heq
  have hmDvdSucc : m ∣ parent ^ e parent + 1 := by
    refine ⟨2^b, ?_⟩
    simpa [Nat.mul_comm] using hfactor.symm
  have hrDvdSucc : r ∣ parent ^ e parent + 1 := dvd_trans hrDvdM hmDvdSucc
  have hrDvdSuccessorProduct : r ∣ ∏ q ∈ s, (q ^ e q + 1) :=
    dvd_trans hrDvdSucc (Finset.dvd_prod_of_mem _ hparent)
  have hrDvdIdentityRhs : r ∣ 2 * (∏ q ∈ s, q ^ e q) := by
    rw [← hidentity]
    exact hrDvdSuccessorProduct
  have hrDvdComponentProduct : r ∣ ∏ q ∈ s, q ^ e q := by
    rcases (Nat.Prime.dvd_mul hrPrime).mp hrDvdIdentityRhs with h2 | hprod
    · exact False.elim (hrNotDvdTwo h2)
    · exact hprod
  obtain ⟨q, hq, hrDvdPow⟩ :=
    (hrPrime.prime.dvd_finsetProd_iff (fun q => q ^ e q)).mp hrDvdComponentProduct
  have hrEqQ : r = q :=
    Nat.prime_eq_prime_of_dvd_pow hrPrime (hprime q hq) hrDvdPow
  have hrMem : r ∈ s := by simpa [hrEqQ] using hq
  have hrSimple := hsimple r hrMem
  rcases hrSimple with hr2 | hr3 | hre
  · exact False.elim (hrNeTwo hr2)
  · exact False.elim (hrNeThree hr3)
  · exact ⟨hrMem, hre⟩

/-- Under the complete two-exception component partition, an odd cofactor
of a residual base has all its prime factors in that residual basin, once
the residual bases are 1 modulo 3. The exceptional child 5 is ruled out by
its already known incoming parent 3 and the unique-parent budget. -/
theorem odd_basin_children_stay_in_residual_partition
    (s basin : Finset ℕ) (e b m : ℕ → ℕ)
    (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ r ∈ s, r = 2 ∨ r = 3 ∨ r = 5 ∨ r ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h3 : e 3 = 2) (h5 : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hbasinMod3 : ∀ p ∈ basin, p % 3 = 1)
    (hmOdd : ∀ p ∈ basin, m p % 2 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p+1)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r)) :
    ∀ p ∈ basin, (m p).primeFactors ⊆ basin := by
  intro p hp
  have hmNe : m p ≠ 0 := by
    have hm := hmOdd p hp
    omega
  have hmDivSucc : m p ∣ p+1 := by
    refine ⟨2^(b p), ?_⟩
    simpa [Nat.mul_comm] using (hfactor p hp).symm
  have hpSuccNotThree : ¬ 3 ∣ p+1 := by
    intro hdvd
    have hz := Nat.mod_eq_zero_of_dvd hdvd
    have hpmod := hbasinMod3 p hp
    have hmod : (p+1) % 3 = 2 := by simp [Nat.add_mod, hpmod]
    omega
  have hmNotThree : ¬ 3 ∣ m p := by
    intro hdvd
    exact hpSuccNotThree (dvd_trans hdvd hmDivSucc)
  have hmModThree : m p % 3 ≠ 0 := by
    intro hmod
    exact hmNotThree (Nat.dvd_of_mod_eq_zero hmod)
  have hsimple : ∀ q ∈ s, q = 2 ∨ q = 3 ∨ e q = 1 := by
    intro q hq
    rcases hpartition q hq with h2 | h3' | h5' | hqB
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3')
    · subst q
      exact Or.inr (Or.inr h5)
    · exact Or.inr (Or.inr (hbasinExp q hqB))
  have hchildren := odd_cofactor_children_classified_of_two_exception_identity
    s e p (b p) (m p) (hbasinSubset hp) hprime hidentity
    (hmOdd p hp) hmModThree (by
      simpa [hbasinExp p hp] using hfactor p hp) hsimple
  intro r hr
  obtain ⟨hrMem, hrExp⟩ := hchildren r hr
  have hrDvdM : r ∣ m p := by
    exact (Nat.mem_primeFactors_of_ne_zero hmNe).mp hr |>.2
  rcases hpartition r hrMem with hr2 | hr3 | hr5 | hrBasin
  · subst r
    have hz := Nat.mod_eq_zero_of_dvd hrDvdM
    have hm := hmOdd p hp
    omega
  · subst r
    exact False.elim (hmNotThree hrDvdM)
  · subst r
    have h5DivParent : 5 ∣ p ^ e p + 1 := by
      have h5DivSucc : 5 ∣ p+1 := dvd_trans hrDvdM hmDivSucc
      simpa [hbasinExp p hp] using h5DivSucc
    have h5DivThree : 5 ∣ 3 ^ e 3 + 1 := by
      rw [h3]
      norm_num
    haveI : Fact (5 : ℕ).Prime := ⟨by norm_num⟩
    exact False.elim (squarefree_component_has_unique_incoming_parent s 5 p 3 e
      h5mem hprime (by rw [h5]) (by norm_num) hidentity
      (hbasinSubset hp) h3mem (hdisjoint p hp).2.1 h5DivParent h5DivThree)
  · exact hrBasin

/-- A finite product of factors that are 1 modulo 3 is itself 1 modulo 3. -/
theorem finset_prod_mod_three_one (t : Finset ℕ)
    (hclass : ∀ p ∈ t, p % 3 = 1) :
    (∏ p ∈ t, p) % 3 = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert p t hp ih =>
      rw [Finset.prod_insert hp, Nat.mul_mod]
      have hclassRest : ∀ q ∈ t, q % 3 = 1 := by
        intro q hq
        exact hclass q (by simp [hq])
      rw [hclass p (by simp), ih hclassRest]

/-- In the complete two-exception partition, every odd cofactor of a
residual successor is 1 modulo 3. Its prime factors stay in the basin, and
the incoming-unit identity makes the cofactor squarefree, so its residue is
the product of distinct basin primes. -/
theorem odd_basin_cofactor_one_mod_three
    (s basin : Finset ℕ) (e b m : ℕ → ℕ) (p : ℕ)
    (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ r ∈ s, r = 2 ∨ r = 3 ∨ r = 5 ∨ r ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ r ∈ basin, r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5)
    (hprime : ∀ r ∈ s, Nat.Prime r)
    (h3exp : e 3 = 2) (h5exp : e 5 = 1)
    (hbasinExp : ∀ r ∈ basin, e r = 1)
    (hbasinMod3 : ∀ r ∈ basin, r % 3 = 1)
    (hmOdd : ∀ r ∈ basin, m r % 2 = 1)
    (hfactor : ∀ r ∈ basin, 2^(b r) * m r = r ^ e r + 1)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r))
    (hp : p ∈ basin) :
    m p % 3 = 1 := by
  have hfactorSimple : ∀ r ∈ basin, 2^(b r) * m r = r+1 := by
    intro r hr
    simpa [hbasinExp r hr] using hfactor r hr
  have hchildren := odd_basin_children_stay_in_residual_partition
    s basin e b m h3mem h5mem hpartition hbasinSubset hdisjoint hprime
    h3exp h5exp hbasinExp hbasinMod3 hmOdd hfactorSimple hidentity
  have hmNe : m p ≠ 0 := by
    have hm := hmOdd p hp
    omega
  have hmDivSucc : m p ∣ p+1 := by
    refine ⟨2^(b p), ?_⟩
    have hfactor' := hfactor p hp
    simpa [hbasinExp p hp, Nat.mul_comm] using hfactor'.symm
  have hpSuccNotThree : ¬ 3 ∣ p+1 := by
    intro hdvd
    have hmodzero := Nat.mod_eq_zero_of_dvd hdvd
    have hpmod := hbasinMod3 p hp
    have hmod : (p+1) % 3 = 2 := by simp [Nat.add_mod, hpmod]
    omega
  have hmNotThree : ¬ 3 ∣ m p := by
    intro hdvd
    exact hpSuccNotThree (dvd_trans hdvd hmDivSucc)
  have hsimple : ∀ r ∈ s, r = 2 ∨ r = 3 ∨ e r = 1 := by
    intro r hr
    rcases hpartition r hr with h2 | h3 | h5 | hrBasin
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
    · subst r
      exact Or.inr (Or.inr h5exp)
    · exact Or.inr (Or.inr (hbasinExp r hrBasin))
  have hchildrenClass := odd_cofactor_children_classified_of_two_exception_identity
    s e p (b p) (m p) (hbasinSubset hp) hprime hidentity (hmOdd p hp)
    (by intro hz; exact hmNotThree (Nat.dvd_of_mod_eq_zero hz))
    (by simpa [hbasinExp p hp] using hfactor p hp) hsimple
  have hcofactorSquarefree := odd_cofactor_squarefree_of_incoming_balance
    s e p (b p) (m p) (hbasinSubset hp) hprime hidentity (hmOdd p hp)
    (by simpa [hbasinExp p hp] using hfactor p hp) hchildrenClass
  have hprodEq := prod_primeFactors_eq_self_of_squarefree hmNe hcofactorSquarefree
  have hprodMod := finset_prod_mod_three_one (m p).primeFactors (by
    intro r hr
    exact hbasinMod3 r (hchildren p hp hr))
  rw [hprodEq] at hprodMod
  exact hprodMod

/-- Under the complete two-exception partition, every prime divisor of the
odd root quotient `(2^a+1)/3` belongs to the residual basin. The exact
3-adic valuation excludes another factor of 3, while the global
incoming-unit budget excludes 5 because 5 already has parent 3. -/
theorem odd_root_quotient_prime_factors_in_residual_basin
    (s basin : Finset ℕ) (e : ℕ → ℕ) (a q : ℕ)
    (hquotient : 3*q = 2^a+1)
    (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ r ∈ s, r = 2 ∨ r = 3 ∨ r = 5 ∨ r ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2) (h5exp : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r)) :
    q.primeFactors ⊆ basin := by
  have hrootVal := (odd_basin_three_adic_profile_of_component_partition
    s basin e a haOdd h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
    hprime h2exp h3exp h5exp hbasinExp hidentity).1
  intro r hr
  have hqNe : q ≠ 0 := by
    have hpowPos : 0 < 2^a := Nat.pow_pos (by norm_num)
    omega
  have hrPrime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrDvdQ : r ∣ q :=
    (Nat.mem_primeFactors_of_ne_zero hqNe).mp hr |>.2
  have hqDvdRoot : q ∣ 2^a+1 := by
    refine ⟨3, ?_⟩
    simpa [Nat.mul_comm] using hquotient.symm
  have hrDvdRoot : r ∣ 2^a+1 := dvd_trans hrDvdQ hqDvdRoot
  have hrNeTwo : r ≠ 2 := by
    intro hrEq
    subst r
    have haPos : 0 < a := by
      by_contra h
      have haZero : a = 0 := by omega
      subst a
      norm_num at hquotient
      omega
    have hrootOdd : (2^a+1) % 2 = 1 := by
      norm_num [Nat.add_mod, Nat.pow_mod, haPos.ne']
    have hzero := Nat.mod_eq_zero_of_dvd hrDvdRoot
    omega
  have hrDvdSuccessorProduct : r ∣ ∏ t ∈ s, (t ^ e t + 1) := by
    have hterm : r ∣ 2 ^ e 2 + 1 := by simpa [h2exp] using hrDvdRoot
    exact dvd_trans hterm (Finset.dvd_prod_of_mem _ h2mem)
  have hrDvdIdentityRhs : r ∣ 2 * (∏ t ∈ s, t ^ e t) := by
    rw [← hidentity]
    exact hrDvdSuccessorProduct
  have hrDvdComponentProduct : r ∣ ∏ t ∈ s, t ^ e t := by
    rcases (Nat.Prime.dvd_mul hrPrime).mp hrDvdIdentityRhs with htwo | hprod
    · have hrLeTwo := Nat.le_of_dvd (by norm_num : 0 < 2) htwo
      have hrGeTwo := hrPrime.two_le
      have hrEqTwo : r = 2 := by omega
      exact False.elim (hrNeTwo hrEqTwo)
    · exact hprod
  obtain ⟨t, ht, hrDvdPow⟩ :=
    (hrPrime.prime.dvd_finsetProd_iff (fun t => t ^ e t)).mp hrDvdComponentProduct
  have hrEqT : r = t :=
    Nat.prime_eq_prime_of_dvd_pow hrPrime (hprime t ht) hrDvdPow
  have htClass := hpartition t ht
  rcases htClass with ht2 | ht3 | ht5 | htBasin
  · have hrEqTwo : r = 2 := hrEqT.trans ht2
    exact False.elim (hrNeTwo hrEqTwo)
  · have hrEqThree : r = 3 := hrEqT.trans ht3
    have hthreeDvdQ : 3 ∣ q := by
      simpa [hrEqThree] using hrDvdQ
    have hthreeSquareRoot : 3^2 ∣ 2^a+1 := by
      obtain ⟨k, hk⟩ := hthreeDvdQ
      refine ⟨k, ?_⟩
      calc
        2^a+1 = 3 * q := hquotient.symm
        _ = 3 * (3 * k) := by rw [hk]
        _ = 3^2 * k := by ring
    have hrootNe : 2^a+1 ≠ 0 := by
      have hpowPos : 0 < 2^a := Nat.pow_pos (by norm_num)
      omega
    have hvalLe := (padicValNat_dvd_iff_le (p := 3) hrootNe).1 hthreeSquareRoot
    have hvalTwo : 2 ≤ padicValNat 3 (2^a+1) := by
      simpa using hvalLe
    omega
  · have hrEqFive : r = 5 := hrEqT.trans ht5
    have h5exp' : e 5 = 1 := h5exp
    have h5DvdRoot : 5 ∣ 2^a+1 := by
      rw [← hrEqFive]
      exact hrDvdRoot
    haveI : Fact (5 : ℕ).Prime := ⟨by norm_num⟩
    exact False.elim (squarefree_component_has_unique_incoming_parent s 5 2 3 e
      h5mem hprime h5exp' (by norm_num) hidentity h2mem h3mem (by norm_num)
      (by simpa [h2exp] using h5DvdRoot) (by rw [h3exp]; norm_num))
  · simpa [hrEqT] using htBasin

/-- The same complete partition makes the odd root quotient squarefree:
each root prime is an exponent-one component and can receive only one
incoming valuation unit. -/
theorem odd_root_quotient_squarefree_of_component_partition
    (s basin : Finset ℕ) (e : ℕ → ℕ) (a q : ℕ)
    (hquotient : 3*q = 2^a+1)
    (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ r ∈ s, r = 2 ∨ r = 3 ∨ r = 5 ∨ r ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2) (h5exp : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hidentity : (∏ r ∈ s, (r ^ e r + 1)) =
      2 * (∏ r ∈ s, r ^ e r)) :
    Squarefree q := by
  have hqNe : q ≠ 0 := by
    have hpowPos : 0 < 2^a := Nat.pow_pos (by norm_num)
    omega
  have hrootSupport := odd_root_quotient_prime_factors_in_residual_basin
    s basin e a q hquotient haOdd h2mem h3mem h5mem hpartition
    hbasinSubset hdisjoint hprime h2exp h3exp h5exp hbasinExp hidentity
  apply (Nat.squarefree_iff_prime_squarefree (n := q)).2
  intro r hrPrime hrSquare
  have hrDvdSelfSquare : r ∣ r^2 := by
    refine ⟨r, ?_⟩
    simp [pow_two]
  have hrSquarePow : r^2 ∣ q := by simpa [pow_two] using hrSquare
  have hrDvdQ : r ∣ q := dvd_trans hrDvdSelfSquare hrSquarePow
  have hrMemQ : r ∈ q.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hqNe).mpr ⟨hrPrime, hrDvdQ⟩
  have hrBasin : r ∈ basin := hrootSupport hrMemQ
  have hrMemS : r ∈ s := hbasinSubset hrBasin
  have hrNeTwo := (hdisjoint r hrBasin).1
  have hrNeThree := (hdisjoint r hrBasin).2.1
  haveI : Fact r.Prime := ⟨hrPrime⟩
  have hrRootDvd : r ∣ 2^a+1 := by
    have hqDvdRoot : q ∣ 2^a+1 := by
      refine ⟨3, ?_⟩
      simpa [Nat.mul_comm] using hquotient.symm
    exact dvd_trans hrDvdQ hqDvdRoot
  have hrIncoming := squarefree_component_parent_factor_valuation_eq_one
    s r 2 e hrMemS hprime (hbasinExp r hrBasin) hrNeTwo hidentity h2mem
    (by simpa [h2exp] using hrRootDvd)
  have hrNotDvdThree : ¬ r ∣ 3 := by
    intro hdvd
    have hrLeThree := Nat.le_of_dvd (by norm_num : 0 < 3) hdvd
    have hrGeTwo := hrPrime.two_le
    omega
  have hrValThree : padicValNat r 3 = 0 :=
    padicValNat.eq_zero_of_not_dvd hrNotDvdThree
  have hvalQuotient := congrArg (padicValNat r) hquotient
  rw [padicValNat.mul (by norm_num : 3 ≠ 0) hqNe, hrValThree] at hvalQuotient
  have hrRootValOne : padicValNat r (2^a+1) = 1 := by
    simpa [h2exp] using hrIncoming
  rw [hrRootValOne] at hvalQuotient
  have hrValQ : padicValNat r q = 1 := by omega
  have hvalSquare := (padicValNat_dvd_iff_le (p := r) hqNe).1 hrSquarePow
  omega

/-- The previous support classification plus the incoming valuation budget
proves squarefreeness of the odd cofactor in the relaxed 2/3-exception
profile. Same-basin membership is still a separate graph obligation. -/
theorem odd_cofactor_squarefree_of_two_exception_identity
    (s : Finset ℕ) (e : ℕ → ℕ) (parent b m : ℕ)
    (hparent : parent ∈ s)
    (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q))
    (hmOdd : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (hfactor : 2^b * m = parent ^ e parent + 1)
    (hsimple : ∀ q ∈ s, q = 2 ∨ q = 3 ∨ e q = 1) :
    Squarefree m := by
  apply odd_cofactor_squarefree_of_incoming_balance s e parent b m
    hparent hprime hidentity hmOdd hfactor
  exact odd_cofactor_children_classified_of_two_exception_identity
    s e parent b m hparent hprime hidentity hmOdd hm3 hfactor hsimple

/-- In the two-exception profile, a prime child of an odd-basin node cannot
also be a root prime supplied by the exceptional component with base 2:
the global incoming-unit budget would give it two distinct parents. -/
theorem odd_cofactor_children_disjoint_from_two_root_support
    (s roots : Finset ℕ) (e : ℕ → ℕ) (parent b m a : ℕ)
    (hparent : parent ∈ s)
    (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q))
    (hmOdd : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (hfactor : 2^b * m = parent ^ e parent + 1)
    (hsimple : ∀ q ∈ s, q = 2 ∨ q = 3 ∨ e q = 1)
    (hparentOdd : parent % 2 = 1)
    (hrootBase : 2 ∈ s) (hrootExp : e 2 = a)
    (hrootSupport : ∀ p ∈ roots, p ∣ 2^a + 1) :
    ∀ p ∈ m.primeFactors, p ∉ roots := by
  intro p hp hroot
  have hchildren := odd_cofactor_children_classified_of_two_exception_identity
    s e parent b m hparent hprime hidentity hmOdd hm3 hfactor hsimple
  obtain ⟨hpMem, hpExp⟩ := hchildren p hp
  have hpPrime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hpNeTwo : p ≠ 2 := by
    intro hpEq
    subst p
    have hmNe : m ≠ 0 := by omega
    have hdiv : 2 ∣ m := (Nat.mem_primeFactors_of_ne_zero hmNe).mp hp |>.2
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have hpDvdM : p ∣ m := by
    have hmNe : m ≠ 0 := by omega
    exact (Nat.mem_primeFactors_of_ne_zero hmNe).mp hp |>.2
  have hmDvdSucc : m ∣ parent ^ e parent + 1 := by
    refine ⟨2^b, ?_⟩
    simpa [Nat.mul_comm] using hfactor.symm
  have hpDvdParentSucc : p ∣ parent ^ e parent + 1 :=
    dvd_trans hpDvdM hmDvdSucc
  have hpDvdRootSucc : p ∣ 2 ^ e 2 + 1 := by
    rw [hrootExp]
    exact hrootSupport p hroot
  haveI : Fact p.Prime := ⟨hpPrime⟩
  exact squarefree_component_has_unique_incoming_parent s p parent 2 e
    hpMem hprime hpExp hpNeTwo hidentity hparent hrootBase
    (by intro heq; subst parent; norm_num at hparentOdd)
    hpDvdParentSucc hpDvdRootSucc

theorem finset_sum_ge_card_plus_two {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (t : α) (ht : t ∈ s)
    (hbase : ∀ x ∈ s, 1 ≤ f x) (hlarge : 3 ≤ f t) :
    s.card + 2 ≤ ∑ x ∈ s, f x := by
  classical
  have hpoint : ∀ x ∈ s, 1 + (if x = t then 2 else 0) ≤ f x := by
    intro x hx
    by_cases hxt : x = t
    · subst x
      simpa using hlarge
    · simpa [hxt] using hbase x hx
  have hsum := Finset.sum_le_sum hpoint
  have hsumEq : (∑ x ∈ s, (1 + (if x = t then 2 else 0))) = s.card + 2 := by
    simp [Finset.sum_add_distrib, ht]
  omega

theorem finset_sum_ge_card_plus_four {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (t₁ t₂ : α)
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂)
    (hbase : ∀ x ∈ s, 1 ≤ f x)
    (hlarge₁ : 3 ≤ f t₁) (hlarge₂ : 3 ≤ f t₂) :
    s.card + 4 ≤ ∑ x ∈ s, f x := by
  classical
  have hpoint : ∀ x ∈ s,
      1 + (if x = t₁ then 2 else 0) + (if x = t₂ then 2 else 0) ≤ f x := by
    intro x hx
    by_cases hx₁ : x = t₁
    · subst x
      simp [hne]
      omega
    · by_cases hx₂ : x = t₂
      · subst x
        have hne' : t₂ ≠ t₁ := Ne.symm hne
        simp [hne']
        omega
      · simp [hx₁, hx₂]
        exact hbase x hx
  have hsum := Finset.sum_le_sum hpoint
  have hsumEq :
      (∑ x ∈ s,
        (1 + (if x = t₁ then 2 else 0) + (if x = t₂ then 2 else 0))) =
        s.card + 4 := by
    simp [Finset.sum_add_distrib, ht₁, ht₂]
  omega

theorem finset_root_residues_imply_basin_size_bound
    (roots basin : Finset ℕ) (v2succ : ℕ → ℕ) (a : ℕ)
    (hsubset : roots ⊆ basin)
    (hclass : ∀ p ∈ roots, p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7)
    (hrootprod : (∏ p ∈ roots, p) % 8 = 3)
    (hpositive : ∀ p ∈ basin, 1 ≤ v2succ p)
    (hlarge : ∀ p ∈ basin, p % 8 = 7 → 3 ≤ v2succ p)
    (htotal : (∑ p ∈ basin, v2succ p) = a-1) :
    basin.card + 3 ≤ a := by
  obtain ⟨_, ⟨p, hpRoot, hp7⟩⟩ :=
    finset_prod_mod_eight_three_support roots hclass hrootprod
  have hpBasin : p ∈ basin := hsubset hpRoot
  have hsum := finset_sum_ge_card_plus_two basin v2succ p hpBasin
    hpositive (hlarge p hpBasin hp7)
  omega

theorem odd_basin_card_bound_of_closed_profile
    (a q : ℕ) (basin roots : Finset ℕ)
    (b m : ℕ → ℕ)
    (ha : 3 ≤ a) (hq : 3*q = 2^a+1)
    (hrootProd : (∏ p ∈ roots, p) = q)
    (hsubset : roots ⊆ basin)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hp3 : ∀ p ∈ basin, p % 3 = 1)
    (hm2 : ∀ p ∈ basin, m p % 2 = 1)
    (hm3 : ∀ p ∈ basin, m p % 3 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p+1)
    (htotal : (∑ p ∈ basin, padicValNat 2 (p+1)) = a-1) :
    basin.card + 3 ≤ a := by
  have hpow := two_pow_mod_eight_zero_of_large_exponent a ha
  have hqMod8 : q % 8 = 3 := by
    have hmod : (3*q) % 8 = (2^a+1) % 8 := by rw [hq]
    have hrhs : (2^a+1) % 8 = 1 := by
      rw [Nat.add_mod, hpow]
    rw [hrhs, Nat.mul_mod] at hmod
    norm_num at hmod
    omega
  have hrootMod8 : (∏ p ∈ roots, p) % 8 = 3 := by
    rw [hrootProd]
    exact hqMod8
  have hclass : ∀ p ∈ roots, p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    intro p hp
    have hpBasin := hsubset hp
    have hb := successor_two_exponent_odd p (b p) (m p)
      (hp3 p hpBasin) (hm3 p hpBasin) (hfactor p hpBasin)
    exact successor_residue_class_of_odd_exponent p (b p) (m p)
      (hm2 p hpBasin) hb (hfactor p hpBasin)
  apply finset_root_residues_imply_basin_size_bound roots basin
    (fun p => padicValNat 2 (p+1)) a hsubset hclass hrootMod8
  · intro p hp
    exact successor_v2_positive p (hodd p hp)
  · intro p hp hp7
    exact successor_v2_at_least_three_of_mod_eight p hp7
  · exact htotal

/-- A child-product and root-disjointness profile yields a second high
2-adic successor valuation in the odd basin. The profile bridge itself is
not asserted here. -/
theorem odd_basin_card_bound_of_child_profile
    (a q : ℕ) (basin roots : Finset ℕ)
    (b m : ℕ → ℕ)
    (ha : 3 ≤ a) (hq : 3*q = 2^a+1)
    (hrootProd : (∏ p ∈ roots, p) = q)
    (hsubset : roots ⊆ basin)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hp3 : ∀ p ∈ basin, p % 3 = 1)
    (hm2 : ∀ p ∈ basin, m p % 2 = 1)
    (hm3 : ∀ p ∈ basin, m p % 3 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p+1)
    (hcofactorSquarefree : ∀ p ∈ basin, Squarefree (m p))
    (hchildrenSubset : ∀ p ∈ basin, (m p).primeFactors ⊆ basin)
    (hchildrenDisjointRoots : ∀ p ∈ basin,
      ∀ u ∈ (m p).primeFactors, u ∉ roots)
    (htotal : (∑ p ∈ basin, padicValNat 2 (p+1)) = a-1) :
    basin.card + 5 ≤ a := by
  have hpow := two_pow_mod_eight_zero_of_large_exponent a ha
  have hqMod8 : q % 8 = 3 := by
    have hmod : (3*q) % 8 = (2^a+1) % 8 := by rw [hq]
    have hrhs : (2^a+1) % 8 = 1 := by rw [Nat.add_mod, hpow]
    rw [hrhs, Nat.mul_mod] at hmod
    norm_num at hmod
    omega
  have hrootMod8 : (∏ p ∈ roots, p) % 8 = 3 := by
    rw [hrootProd]
    exact hqMod8
  have hrootClass : ∀ p ∈ roots, p % 8 = 1 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    intro p hp
    have hpBasin := hsubset hp
    have hbodd := successor_two_exponent_odd p (b p) (m p)
      (hp3 p hpBasin) (hm3 p hpBasin) (hfactor p hpBasin)
    exact successor_residue_class_of_odd_exponent p (b p) (m p)
      (hm2 p hpBasin) hbodd (hfactor p hpBasin)
  obtain ⟨⟨r5, hr5, hr5mod⟩, ⟨r7, hr7, hr7mod⟩⟩ :=
    finset_prod_mod_eight_three_support roots hrootClass hrootMod8
  have hr5Basin : r5 ∈ basin := hsubset hr5
  have hr7Basin : r7 ∈ basin := hsubset hr7
  have hb1 : b r5 = 1 := successor_two_exponent_of_mod_eight_five
    r5 (b r5) (m r5) hr5mod (hm2 r5 hr5Basin) (hfactor r5 hr5Basin)
  have hfactor5 : 2 * m r5 = r5+1 := by
    simpa [hb1] using hfactor r5 hr5Basin
  have hcofactorMod : m r5 % 4 = 3 := by
    have hmod : (2 * m r5) % 8 = 6 := by
      rw [hfactor5, Nat.add_mod, hr5mod]
    have hmod' : (2 * (m r5 % 8)) % 8 = 6 := by
      simpa [Nat.mul_mod] using hmod
    have hm8 : m r5 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hm8odd : (m r5 % 8) % 2 = 1 := by omega
    omega
  have hm5 : m r5 ≠ 0 := by omega
  have hchildProduct : (∏ u ∈ (m r5).primeFactors, u) = m r5 :=
    prod_primeFactors_eq_self_of_squarefree hm5 (hcofactorSquarefree r5 hr5Basin)
  have hchildProductMod : (∏ u ∈ (m r5).primeFactors, u) % 4 = 3 := by
    rw [hchildProduct, hcofactorMod]
  obtain ⟨u, huChild, huMod4⟩ := finset_prod_mod_four_three_support
    (m r5).primeFactors (by
      intro v hv
      exact hodd v (hchildrenSubset r5 hr5Basin hv)) hchildProductMod
  have huBasin : u ∈ basin := hchildrenSubset r5 hr5Basin huChild
  have huMod8 : u % 8 = 3 ∨ u % 8 = 7 := by omega
  have huMod8seven : u % 8 = 7 := by
    rcases huMod8 with hu3 | hu7
    · have hu24mod8 : (u % 24) % 8 = 3 := by
        rw [Nat.mod_mod_of_dvd u (by norm_num : 8 ∣ 24)]
        exact hu3
      have hu24mod3 : (u % 24) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd u (by norm_num : 3 ∣ 24)]
        exact hp3 u huBasin
      have hu24lt : u % 24 < 24 := Nat.mod_lt _ (by norm_num)
      have hu19 : u % 24 = 19 := by omega
      have hbad := no_successor_cofactor_at_residue_nineteen u (b u) (m u)
        hu19 (hm3 u huBasin) (hm2 u huBasin) (hfactor u huBasin)
      exact False.elim hbad
    · exact hu7
  have hr7large : 3 ≤ padicValNat 2 (r7+1) :=
    successor_v2_at_least_three_of_mod_eight r7 hr7mod
  have hularge : 3 ≤ padicValNat 2 (u+1) :=
    successor_v2_at_least_three_of_mod_eight u huMod8seven
  have hdistinct : r7 ≠ u := by
    intro heq
    subst u
    exact hchildrenDisjointRoots r5 hr5Basin r7 huChild hr7
  have hsum := finset_sum_ge_card_plus_four basin
    (fun p => padicValNat 2 (p+1)) r7 u hr7Basin huBasin hdistinct
    (by intro p hp; exact successor_v2_positive p (hodd p hp))
    hr7large hularge
  omega

/-- The odd-basin size bound needs only successor closure, the exact basin
valuation sum, and the root quotient equation once the global component
identity and the 2/3 exceptional-base profile are available. Cofactor
squarefreeness and child/root disjointness are derived here. -/
theorem odd_basin_card_bound_of_two_exception_profile
    (s basin roots : Finset ℕ) (e b m : ℕ → ℕ) (a q : ℕ)
    (ha : 3 ≤ a) (hq : 3*q = 2^a+1)
    (hrootProd : (∏ p ∈ roots, p) = q)
    (hrootsInBasin : roots ⊆ basin) (hbasinInComponents : basin ⊆ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p))
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hp3 : ∀ p ∈ basin, p % 3 = 1)
    (hm2 : ∀ p ∈ basin, m p % 2 = 1)
    (hm3 : ∀ p ∈ basin, m p % 3 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1)
    (hchildrenInBasin : ∀ p ∈ basin, (m p).primeFactors ⊆ basin)
    (htotal : (∑ p ∈ basin, padicValNat 2 (p+1)) = a-1)
    (hrootBase : 2 ∈ s) (hrootExp : e 2 = a) :
    basin.card + 5 ≤ a := by
  have hqDvd : q ∣ 2^a+1 := by
    refine ⟨3, ?_⟩
    simpa [Nat.mul_comm] using hq.symm
  have hrootSupport : ∀ p ∈ roots, p ∣ 2^a+1 := by
    intro p hp
    have hpDvdProd : p ∣ ∏ r ∈ roots, r := Finset.dvd_prod_of_mem _ hp
    rw [hrootProd] at hpDvdProd
    exact dvd_trans hpDvdProd hqDvd
  have hcofactorSquarefree : ∀ p ∈ basin, Squarefree (m p) := by
    intro p hp
    exact odd_cofactor_squarefree_of_two_exception_identity
      s e p (b p) (m p) (hbasinInComponents hp) hprime hidentity
      (hm2 p hp) (by have hm := hm3 p hp; omega) (hfactor p hp) hsimple
  have hchildrenDisjointRoots : ∀ p ∈ basin,
      ∀ u ∈ (m p).primeFactors, u ∉ roots := by
    intro p hp u hu
    exact odd_cofactor_children_disjoint_from_two_root_support
      s roots e p (b p) (m p) a (hbasinInComponents hp) hprime hidentity
      (hm2 p hp) (by have hm := hm3 p hp; omega) (hfactor p hp) hsimple (hodd p hp)
      hrootBase hrootExp hrootSupport u hu
  have hfactorSimple : ∀ p ∈ basin, 2^(b p) * m p = p+1 := by
    intro p hp
    rcases hsimple p (hbasinInComponents hp) with hp2 | hp3exception | he
    · have hmod := hodd p hp
      omega
    · have hmod := hp3 p hp
      omega
    · simpa [he] using hfactor p hp
  exact odd_basin_card_bound_of_child_profile a q basin roots b m ha hq
    hrootProd hrootsInBasin hodd hp3 hm2 hm3 hfactorSimple hcofactorSquarefree
    hchildrenInBasin hchildrenDisjointRoots htotal

/-- The complete two-exception component partition derives the hypotheses of
the conditional odd-basin size bound: the exact valuation sum, all required
residues, child closure, and the root quotient's squarefree product. Only the
actual component partition and the elementary odd-cofactor factorizations
remain explicit assumptions. -/
theorem odd_basin_card_bound_of_component_partition
    (s basin : Finset ℕ) (e b m : ℕ → ℕ) (a q : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (hquotient : 3*q = 2^a+1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2) (h5exp : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hmOdd : ∀ p ∈ basin, m p % 2 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    basin.card + 5 ≤ a := by
  have hodd : ∀ p ∈ basin, p % 2 = 1 := by
    intro p hp
    have hpPrime := hprime p (hbasinSubset hp)
    have hpNeTwo := (hdisjoint p hp).1
    have hpModLt := Nat.mod_lt p (by norm_num : 0 < 2)
    have hpCases : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases hpCases with hp0 | hp1
    · have hpDvdTwo : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp0
      have hpEqTwo := hpPrime.dvd_iff_eq (by norm_num : 2 ≠ 1) |>.mp hpDvdTwo
      exact False.elim (hpNeTwo hpEqTwo)
    · exact hp1
  have hbasinThreeProfile := odd_basin_three_adic_profile_of_component_partition
    s basin e a haOdd h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
    hprime h2exp h3exp h5exp hbasinExp hidentity
  have hbasinMod3 : ∀ p ∈ basin, p % 3 = 1 := hbasinThreeProfile.2
  have hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1 := by
    intro p hp
    rcases hpartition p hp with hp2 | hp3 | hp5 | hpBasin
    · exact Or.inl hp2
    · exact Or.inr (Or.inl hp3)
    · subst p
      exact Or.inr (Or.inr h5exp)
    · exact Or.inr (Or.inr (hbasinExp p hpBasin))
  have hrootsInBasin : q.primeFactors ⊆ basin :=
    odd_root_quotient_prime_factors_in_residual_basin s basin e a q
      hquotient haOdd h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
      hprime h2exp h3exp h5exp hbasinExp hidentity
  have hqNe : q ≠ 0 := by
    have hpowPos : 0 < 2^a := Nat.pow_pos (by norm_num)
    omega
  have hrootSquarefree := odd_root_quotient_squarefree_of_component_partition
    s basin e a q hquotient haOdd h2mem h3mem h5mem hpartition hbasinSubset
    hdisjoint hprime h2exp h3exp h5exp hbasinExp hidentity
  have hrootProduct := prod_primeFactors_eq_self_of_squarefree hqNe hrootSquarefree
  have htotal := odd_basin_v2_sum_of_component_partition s basin e a (by omega)
    h2mem h3mem h5mem hpartition hbasinSubset hdisjoint hodd hprime
    h2exp h3exp h5exp hbasinExp hidentity
  have hfactorSimple : ∀ p ∈ basin, 2^(b p) * m p = p+1 := by
    intro p hp
    simpa [hbasinExp p hp] using hfactor p hp
  have hchildren := odd_basin_children_stay_in_residual_partition
    s basin e b m h3mem h5mem hpartition hbasinSubset hdisjoint hprime
    h3exp h5exp hbasinExp hbasinMod3 hmOdd hfactorSimple hidentity
  have hmThree : ∀ p ∈ basin, m p % 3 = 1 := by
    intro p hp
    exact odd_basin_cofactor_one_mod_three s basin e b m p h3mem h5mem
      hpartition hbasinSubset hdisjoint hprime h3exp h5exp hbasinExp
      hbasinMod3 hmOdd hfactor hidentity hp
  exact odd_basin_card_bound_of_two_exception_profile s basin q.primeFactors
    e b m a q ha hquotient hrootProduct hrootsInBasin hbasinSubset hprime
    hidentity hsimple hodd hbasinMod3 hmOdd hmThree hfactor hchildren htotal
    h2mem h2exp

/-- Summing an odd-valued function over a finite set has the same parity as
the set's cardinality. -/
theorem finset_sum_mod_two_eq_card_mod_two {α : Type*} [DecidableEq α]
    (t : Finset α) (f : α → ℕ) (hodd : ∀ x ∈ t, f x % 2 = 1) :
    (∑ x ∈ t, f x) % 2 = t.card % 2 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
      have hoddTail : ∀ y ∈ t, f y % 2 = 1 := by
        intro y hy
        exact hodd y (by simp [hy])
      simp only [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      rw [Nat.add_mod, hodd x (by simp), ih hoddTail]
      omega

/-- An odd factorization `n=2^b m` with `m` odd has exact 2-adic valuation
`b`. -/
theorem padicValNat_two_of_factorization {b m n : ℕ}
    (hmOdd : m % 2 = 1) (hfactor : 2^b * m = n) :
    padicValNat 2 n = b := by
  haveI : Fact (2 : ℕ).Prime := ⟨by norm_num⟩
  have hmNe : m ≠ 0 := by
    intro hm
    subst m
    norm_num at hmOdd
  have hpowNe : 2^b ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmVal : padicValNat 2 m = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    rw [hmOdd] at hmod
    omega
  rw [← hfactor, padicValNat.mul hpowNe hmNe, padicValNat.prime_pow,
    hmVal]
  simp

/-- If both a residual prime and its odd successor cofactor are 1 modulo
three, the 2-adic successor exponent is odd. -/
theorem successor_v2_odd_of_three_residues (p b m : ℕ)
    (hpMod3 : p % 3 = 1) (hmMod3 : m % 3 = 1)
    (hfactor : 2^b * m = p+1) :
    b % 2 = 1 := by
  have hsuccMod3 : (p+1) % 3 = 2 := by
    rw [Nat.add_mod, hpMod3]
  have hmulMod3 : ((2^b % 3) * (m % 3)) % 3 = 2 := by
    calc
      ((2^b % 3) * (m % 3)) % 3 = (2^b * m) % 3 := by
        rw [← Nat.mul_mod]
      _ = (p+1) % 3 := by rw [hfactor]
      _ = 2 := hsuccMod3
  have hpowMod3 : 2^b % 3 = 2 := by
    rw [hmMod3] at hmulMod3
    omega
  have hpowFormula := two_pow_mod_three b
  by_cases hbEven : b % 2 = 0
  · rw [hbEven] at hpowFormula
    rw [hpowMod3] at hpowFormula
    simp at hpowFormula
  · have hbLt : b % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

/-- Under the complete odd two-exception component partition, the residual
basin has even cardinality: every successor 2-adic valuation is odd, while
their exact sum is `a-1`, which is even. -/
theorem odd_basin_card_even_of_component_partition
    (s basin : Finset ℕ) (e b m : ℕ → ℕ) (a : ℕ)
    (ha : 1 ≤ a) (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s) (h5mem : 5 ∈ s)
    (hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin)
    (hbasinSubset : basin ⊆ s)
    (hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2) (h5exp : e 5 = 1)
    (hbasinExp : ∀ p ∈ basin, e p = 1)
    (hmOdd : ∀ p ∈ basin, m p % 2 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    basin.card % 2 = 0 := by
  have htotal := odd_basin_v2_sum_of_component_partition s basin e a ha
    h2mem h3mem h5mem hpartition hbasinSubset hdisjoint hodd hprime
    h2exp h3exp h5exp hbasinExp hidentity
  have hprofile := odd_basin_three_adic_profile_of_component_partition
    s basin e a haOdd h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
    hprime h2exp h3exp h5exp hbasinExp hidentity
  have hfactorSimple : ∀ p ∈ basin, 2^(b p) * m p = p+1 := by
    intro p hp
    simpa [hbasinExp p hp] using hfactor p hp
  have hmThree : ∀ p ∈ basin, m p % 3 = 1 := by
    intro p hp
    exact odd_basin_cofactor_one_mod_three s basin e b m p h3mem h5mem
      hpartition hbasinSubset hdisjoint hprime h3exp h5exp hbasinExp
      hprofile.2 hmOdd (by
        intro q hq
        simpa [hbasinExp q hq] using hfactor q hq) hidentity hp
  have hval : ∀ p ∈ basin, padicValNat 2 (p+1) = b p := by
    intro p hp
    exact padicValNat_two_of_factorization (hmOdd p hp) (hfactorSimple p hp)
  have hbOdd : ∀ p ∈ basin, b p % 2 = 1 := by
    intro p hp
    exact successor_v2_odd_of_three_residues p (b p) (m p)
      (hprofile.2 p hp) (hmThree p hp) (hfactorSimple p hp)
  have hsumB : (∑ p ∈ basin, b p) = a-1 := by
    calc
      (∑ p ∈ basin, b p) = ∑ p ∈ basin, padicValNat 2 (p+1) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (hval p hp).symm
      _ = a-1 := htotal
  have hsumParity : (∑ p ∈ basin, b p) % 2 = basin.card % 2 :=
    finset_sum_mod_two_eq_card_mod_two basin b hbOdd
  rw [hsumB] at hsumParity
  omega

/-- An odd prime divisor of a component successor must itself be a component
base. This is the basic support propagation forced by the global product
identity. -/
theorem prime_dvd_successor_is_component_base
    (s : Finset ℕ) (e : ℕ → ℕ) (parent r : ℕ)
    (hparent : parent ∈ s) (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q))
    (hrPrime : Nat.Prime r) (hrNeTwo : r ≠ 2)
    (hdiv : r ∣ parent ^ e parent + 1) : r ∈ s := by
  have hrDvdSuccessorProduct : r ∣ ∏ q ∈ s, (q ^ e q + 1) :=
    dvd_trans hdiv (Finset.dvd_prod_of_mem _ hparent)
  have hrDvdIdentityRhs : r ∣ 2 * (∏ q ∈ s, q ^ e q) := by
    rw [← hidentity]
    exact hrDvdSuccessorProduct
  have hrNotDvdTwo : ¬ r ∣ 2 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
    have hge := hrPrime.two_le
    exact hrNeTwo (by omega)
  have hrDvdComponentProduct : r ∣ ∏ q ∈ s, q ^ e q := by
    rcases (Nat.Prime.dvd_mul hrPrime).mp hrDvdIdentityRhs with htwo | hprod
    · exact False.elim (hrNotDvdTwo htwo)
    · exact hprod
  obtain ⟨q, hq, hrDvdPow⟩ :=
    (hrPrime.prime.dvd_finsetProd_iff (fun q => q ^ e q)).mp
      hrDvdComponentProduct
  have hrEqQ : r = q :=
    Nat.prime_eq_prime_of_dvd_pow hrPrime (hprime q hq) hrDvdPow
  simpa [hrEqQ] using hq

/-- In the two-exception exponent profile with the 3-component equal to 9,
the global identity forces 5 to be a component: it is the odd prime factor
of 3^2+1. -/
theorem five_mem_of_two_exception_profile
    (s : Finset ℕ) (e : ℕ → ℕ)
    (h3mem : 3 ∈ s) (h3exp : e 3 = 2)
    (hprime : ∀ q ∈ s, Nat.Prime q)
    (hidentity : (∏ q ∈ s, (q ^ e q + 1)) =
      2 * (∏ q ∈ s, q ^ e q)) : 5 ∈ s := by
  have hfivePrime : Nat.Prime 5 := by norm_num
  have hfiveDiv : 5 ∣ 3 ^ e 3 + 1 := by rw [h3exp]; norm_num
  exact prime_dvd_successor_is_component_base s e 3 5 h3mem hprime
    hidentity hfivePrime (by norm_num) hfiveDiv

/-- Once the exact two-exception exponent profile is known, the residual
basin can be defined canonically as all component bases outside {2,3,5}.
The global identity supplies 5 from the successor of 3, so the component
partition needed by the conditional basin bound is no longer an independent
assumption. -/
theorem odd_basin_card_bound_of_two_exception_profile_with_factorizations
    (s : Finset ℕ) (e b m : ℕ → ℕ) (a q : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (hquotient : 3*q = 2^a+1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2)
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hmOdd : ∀ p ∈ s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5),
      m p % 2 = 1)
    (hfactor : ∀ p ∈ s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5),
      2^(b p) * m p = p ^ e p + 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    (s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)).card + 5 ≤ a := by
  let basin := s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
  have h5mem : 5 ∈ s :=
    five_mem_of_two_exception_profile s e h3mem h3exp hprime hidentity
  have h5exp : e 5 = 1 := by
    rcases hsimple 5 h5mem with h2 | h3 | h1
    · norm_num at h2
    · norm_num at h3
    · exact h1
  have hbasinSubset : basin ⊆ s := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin := by
    intro p hp
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · by_cases hp3 : p = 3
      · exact Or.inr (Or.inl hp3)
      · by_cases hp5 : p = 5
        · exact Or.inr (Or.inr (Or.inl hp5))
        · exact Or.inr (Or.inr (Or.inr
            (Finset.mem_filter.mpr ⟨hp, ⟨hp2, hp3, hp5⟩⟩)))
  have hbasinExp : ∀ p ∈ basin, e p = 1 := by
    intro p hp
    rcases hsimple p (hbasinSubset hp) with h2 | h3 | h1
    · exact False.elim ((hdisjoint p hp).1 h2)
    · exact False.elim ((hdisjoint p hp).2.1 h3)
    · exact h1
  have hmOdd' : ∀ p ∈ basin, m p % 2 = 1 := by
    intro p hp
    exact hmOdd p (by simpa [basin] using hp)
  have hfactor' : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1 := by
    intro p hp
    exact hfactor p (by simpa [basin] using hp)
  have hbound := odd_basin_card_bound_of_component_partition s basin e b m a q
    ha haOdd hquotient h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
    hprime h2exp h3exp h5exp hbasinExp hmOdd' hfactor' hidentity
  simpa [basin] using hbound

/-- Every nonzero natural number has a canonical odd part after removing its
full power of two. -/
theorem nat_two_adic_factorization (n : ℕ) (hn : n ≠ 0) :
    2^(padicValNat 2 n) * (n / 2^(padicValNat 2 n)) = n ∧
      (n / 2^(padicValNat 2 n)) % 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  let b := padicValNat 2 n
  let m := n / 2^b
  have hdiv : 2^b ∣ n :=
    (padicValNat_dvd_iff_le (p := 2) hn).2 le_rfl
  have hfactor : 2^b * m = n := by
    dsimp [m]
    exact Nat.mul_div_cancel' hdiv
  have hmNe : m ≠ 0 := by
    intro hm
    rw [hm] at hfactor
    simp at hfactor
    exact hn hfactor.symm
  have hmVal : padicValNat 2 m = 0 := by
    dsimp [m, b]
    rw [padicValNat.div_pow hdiv]
    exact Nat.sub_self _
  have hnotdvd : ¬ 2 ∣ m := by
    intro hmdiv
    have hlow : 1 ≤ padicValNat 2 m :=
      (padicValNat_dvd_iff_le (p := 2) hmNe).1 (by simpa using hmdiv)
    rw [hmVal] at hlow
    omega
  have hmodNe : m % 2 ≠ 0 := by
    intro hzero
    exact hnotdvd (Nat.dvd_of_mod_eq_zero hzero)
  have hmodCases := Nat.mod_two_eq_zero_or_one m
  constructor
  · simpa [b, m] using hfactor
  · rcases hmodCases with hzero | hone
    · exact False.elim (hmodNe hzero)
    · exact hone

/-- Under the two-exception exponent profile, the canonical residual set
outside {2,3,5} satisfies the conditional basin bound. All successor
factorizations are chosen from the 2-adic valuation, so they are not extra
existence assumptions. The profile itself is still assumed. -/
theorem odd_basin_card_bound_of_two_exception_profile_with_quotient
    (s : Finset ℕ) (e : ℕ → ℕ) (a q : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (hquotient : 3*q = 2^a+1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2)
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    (s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)).card + 5 ≤ a := by
  let basin := s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
  let b := fun p => padicValNat 2 (p+1)
  let m := fun p => (p+1) / 2^(b p)
  have hmOdd : ∀ p ∈ basin, m p % 2 = 1 := by
    intro p hp
    have hpNonzero : p+1 ≠ 0 := by omega
    have hcanon := nat_two_adic_factorization (p+1) hpNonzero
    simpa [basin, b, m] using hcanon.2
  have hfactor : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1 := by
    intro p hp
    have hpNonzero : p+1 ≠ 0 := by omega
    have hcanon := nat_two_adic_factorization (p+1) hpNonzero
    have he := hsimple p ((Finset.mem_filter.mp hp).1)
    rcases he with hp2 | hp3 | heOne
    · exact False.elim ((Finset.mem_filter.mp hp).2.1 hp2)
    · exact False.elim ((Finset.mem_filter.mp hp).2.2.1 hp3)
    · simpa [b, m, heOne, pow_one] using hcanon.1
  have hbound := odd_basin_card_bound_of_two_exception_profile_with_factorizations
    s e b m a q ha haOdd hquotient h2mem h3mem hprime h2exp h3exp hsimple
    hmOdd hfactor hidentity
  simpa [basin] using hbound

/-- Canonical specialization of the odd-basin bound: for an odd exponent
`a`, the quotient `(2^a+1)/3` is defined by exact divisibility, and the
successor cofactors use their canonical 2-adic valuations. Only the explicit
two-exception exponent profile remains as a structural hypothesis. -/
theorem odd_basin_card_bound_of_two_exception_profile_canonical
    (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2)
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    (s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)).card + 5 ≤ a := by
  have hpowMod : 2^a % 3 = 2 := by
    simpa [haOdd] using two_pow_mod_three a
  have hrootMod : (2^a+1) % 3 = 0 := by
    simp [Nat.add_mod, hpowMod]
  have hquotient : 3 * ((2^a+1)/3) = 2^a+1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrootMod)
  exact odd_basin_card_bound_of_two_exception_profile_with_quotient
    s e a ((2^a+1)/3) ha haOdd hquotient h2mem h3mem hprime h2exp
    h3exp hsimple hidentity

/-- In the canonical residual set of the two-exception profile, the basin
cardinality is even. This composes the component-partition parity theorem
with the canonical 2-adic successor factorization. -/
theorem odd_basin_card_even_of_two_exception_profile_canonical
    (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2)
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    (s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)).card % 2 = 0 := by
  let basin := s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
  let b := fun p => padicValNat 2 (p+1)
  let m := fun p => (p+1) / 2^(b p)
  have h5mem : 5 ∈ s :=
    five_mem_of_two_exception_profile s e h3mem h3exp hprime hidentity
  have h5exp : e 5 = 1 := by
    rcases hsimple 5 h5mem with h2 | h3 | h5
    · norm_num at h2
    · norm_num at h3
    · exact h5
  have hbasinSubset : basin ⊆ s := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin := by
    intro p hp
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · by_cases hp3 : p = 3
      · exact Or.inr (Or.inl hp3)
      · by_cases hp5 : p = 5
        · exact Or.inr (Or.inr (Or.inl hp5))
        · exact Or.inr (Or.inr (Or.inr
            (Finset.mem_filter.mpr ⟨hp, ⟨hp2, hp3, hp5⟩⟩)))
  have hbasinExp : ∀ p ∈ basin, e p = 1 := by
    intro p hp
    rcases hsimple p (hbasinSubset hp) with h2 | h3 | h1
    · exact False.elim ((hdisjoint p hp).1 h2)
    · exact False.elim ((hdisjoint p hp).2.1 h3)
    · exact h1
  have hodd : ∀ p ∈ basin, p % 2 = 1 := by
    intro p hp
    have hpPrime := hprime p (hbasinSubset hp)
    have hpNotTwo := (hdisjoint p hp).1
    have hpModLt := Nat.mod_lt p (by norm_num : 0 < 2)
    have hpCases : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases hpCases with hp0 | hp1
    · have hpDvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hp0
      have hpEqTwo := hpPrime.dvd_iff_eq (by norm_num : 2 ≠ 1) |>.mp hpDvd
      exact False.elim (hpNotTwo hpEqTwo)
    · exact hp1
  have hmOdd : ∀ p ∈ basin, m p % 2 = 1 := by
    intro p hp
    have hpNonzero : p+1 ≠ 0 := by omega
    exact (nat_two_adic_factorization (p+1) hpNonzero).2
  have hfactor : ∀ p ∈ basin, 2^(b p) * m p = p ^ e p + 1 := by
    intro p hp
    have hpNonzero : p+1 ≠ 0 := by omega
    have hcanon := nat_two_adic_factorization (p+1) hpNonzero
    rcases hsimple p (hbasinSubset hp) with hp2 | hp3 | hpOne
    · exact False.elim ((hdisjoint p hp).1 hp2)
    · exact False.elim ((hdisjoint p hp).2.1 hp3)
    · simpa [b, m, hpOne, pow_one] using hcanon.1
  have hparity := odd_basin_card_even_of_component_partition
    s basin e b m a (by omega) haOdd h2mem h3mem h5mem hpartition
    hbasinSubset hdisjoint hodd hprime h2exp h3exp h5exp hbasinExp hmOdd
    hfactor hidentity
  simpa [basin] using hparity

/-- The powers of two modulo nine have period six, expressed in a form
useful for an exponent split. -/
theorem two_pow_six_mul_add_mod_nine (k r : ℕ) :
    2^(6*k+r) % 9 = 2^r % 9 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hexp : 6*(k+1)+r = (6*k+r)+6 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_mod]
      rw [ih]
      norm_num

/-- In the exact two-exception profile, the root quotient is a product of
residual primes, each 1 modulo 3. Its residue forces `a = 1 mod 6`, not
merely the weaker exclusion `a ≠ 3 mod 6` obtained from the 3-adic valuation
alone. -/
theorem exponent_eq_one_mod_six_of_two_exception_profile
    (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 3 ≤ a) (haOdd : a % 2 = 1)
    (h2mem : 2 ∈ s) (h3mem : 3 ∈ s)
    (hprime : ∀ p ∈ s, Nat.Prime p)
    (h2exp : e 2 = a) (h3exp : e 3 = 2)
    (hsimple : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ e p = 1)
    (hidentity : (∏ p ∈ s, (p ^ e p + 1)) =
      2 * (∏ p ∈ s, p ^ e p)) :
    a % 6 = 1 := by
  let basin := s.filter (fun p => p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5)
  have h5mem : 5 ∈ s :=
    five_mem_of_two_exception_profile s e h3mem h3exp hprime hidentity
  have h5exp : e 5 = 1 := by
    rcases hsimple 5 h5mem with h2 | h3 | h5
    · norm_num at h2
    · norm_num at h3
    · exact h5
  have hbasinSubset : basin ⊆ s := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  have hdisjoint : ∀ p ∈ basin, p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hpartition : ∀ p ∈ s, p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ basin := by
    intro p hp
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · by_cases hp3 : p = 3
      · exact Or.inr (Or.inl hp3)
      · by_cases hp5 : p = 5
        · exact Or.inr (Or.inr (Or.inl hp5))
        · exact Or.inr (Or.inr (Or.inr
            (Finset.mem_filter.mpr ⟨hp, ⟨hp2, hp3, hp5⟩⟩)))
  have hbasinExp : ∀ p ∈ basin, e p = 1 := by
    intro p hp
    rcases hsimple p (hbasinSubset hp) with h2 | h3 | h1
    · exact False.elim ((hdisjoint p hp).1 h2)
    · exact False.elim ((hdisjoint p hp).2.1 h3)
    · exact h1
  have hbasinMod3 : ∀ p ∈ basin, p % 3 = 1 := by
    intro p hp
    exact (odd_basin_three_adic_profile_of_component_partition
      s basin e a haOdd h2mem h3mem h5mem hpartition hbasinSubset hdisjoint
      hprime h2exp h3exp h5exp hbasinExp hidentity).2 p hp
  have hrootDiv : 3 ∣ 2^a+1 := by
    have hpowMod : 2^a % 3 = 2 := by
      rw [two_pow_mod_three]
      simp [haOdd]
    have hrootMod : (2^a+1) % 3 = 0 := by
      rw [Nat.add_mod, hpowMod]
    exact Nat.dvd_of_mod_eq_zero hrootMod
  have hquotient : 3*((2^a+1)/3) = 2^a+1 :=
    Nat.mul_div_cancel' hrootDiv
  have hqNe : (2^a+1)/3 ≠ 0 := by
    have hrootPos : 0 < 2^a+1 := by positivity
    intro hqZero
    rw [hqZero] at hquotient
    omega
  have hrootSupport := odd_root_quotient_prime_factors_in_residual_basin
    s basin e a ((2^a+1)/3) hquotient haOdd h2mem h3mem h5mem
    hpartition hbasinSubset hdisjoint hprime h2exp h3exp h5exp hbasinExp
    hidentity
  have hrootSquarefree := odd_root_quotient_squarefree_of_component_partition
    s basin e a ((2^a+1)/3) hquotient haOdd h2mem h3mem h5mem
    hpartition hbasinSubset hdisjoint hprime h2exp h3exp h5exp hbasinExp
    hidentity
  have hrootProd := prod_primeFactors_eq_self_of_squarefree hqNe hrootSquarefree
  have hquotientMod3 : ((2^a+1)/3) % 3 = 1 := by
    have hprodMod := finset_prod_mod_three_one
      ((2^a+1)/3).primeFactors (by
        intro p hp
        exact hbasinMod3 p (hrootSupport hp))
    rw [hrootProd] at hprodMod
    exact hprodMod
  have hqForm : (2^a+1)/3 = 3*((2^a+1)/3/3)+1 := by
    have hmoddiv := Nat.mod_add_div ((2^a+1)/3) 3
    rw [hquotientMod3] at hmoddiv
    omega
  have hrootMod9 : (2^a+1) % 9 = 3 := by
    rw [← hquotient, hqForm]
    omega
  have hpowMod9 : 2^a % 9 = 2^(a%6) % 9 := by
    have haDecomp : a = 6*(a/6) + a%6 := by omega
    calc
      2^a % 9 = 2^(6*(a/6)+a%6) % 9 :=
        congrArg (fun n => 2^n % 9) haDecomp
      _ = 2^(a%6) % 9 :=
        two_pow_six_mul_add_mod_nine (a/6) (a%6)
  have hrootMod9' : ((2^a % 9)+1) % 9 = 3 := by
    simpa [Nat.add_mod] using hrootMod9
  have haRemLt : a%6 < 6 := Nat.mod_lt _ (by norm_num)
  have haRemOdd : a%6 = 1 ∨ a%6 = 3 ∨ a%6 = 5 := by
    omega
  rcases haRemOdd with h1 | h3 | h5
  · exact h1
  · rw [hpowMod9, h3] at hrootMod9'
    norm_num at hrootMod9'
  · rw [hpowMod9, h5] at hrootMod9'
    norm_num at hrootMod9'

#print axioms two_pow_mod_three
#print axioms successor_two_exponent_odd
#print axioms successor_two_exponent_of_mod_eight
#print axioms successor_two_exponent_of_mod_eight_five
#print axioms successor_modular_closure_obstruction
#print axioms no_successor_cofactor_at_residue_nineteen
#print axioms successor_residue_class_of_odd_exponent
#print axioms successor_v2_positive
#print axioms successor_v2_at_least_three_of_mod_eight
#print axioms two_pow_mod_eight_zero_of_large_exponent
#print axioms finset_prod_mod_eight_one_five
#print axioms finset_prod_mod_eight_one_seven
#print axioms finset_prod_mod_eight_three_support
#print axioms finset_prod_mod_four_one
#print axioms finset_prod_mod_four_three_support
#print axioms prod_primeFactors_eq_self_of_squarefree
#print axioms padicValNat_prod_eq_sum
#print axioms unitary_product_identity_valuation_balance
#print axioms squarefree_component_power_valuation_sum
#print axioms squarefree_component_incoming_valuation_sum
#print axioms squarefree_component_parent_valuation_le_one
#print axioms squarefree_component_parent_factor_valuation_eq_one
#print axioms squarefree_component_has_unique_incoming_parent
#print axioms squarefree_component_has_incoming_parent
#print axioms odd_cofactor_squarefree_of_incoming_balance
#print axioms odd_cofactor_children_classified_of_two_exception_identity
#print axioms odd_cofactor_squarefree_of_two_exception_identity
#print axioms odd_cofactor_children_disjoint_from_two_root_support
#print axioms odd_basin_card_bound_of_two_exception_profile
#print axioms finset_sum_ge_card_plus_two
#print axioms finset_sum_ge_card_plus_four
#print axioms finset_root_residues_imply_basin_size_bound
#print axioms odd_basin_card_bound_of_closed_profile
#print axioms odd_basin_card_bound_of_child_profile
#print axioms compressed_basin_identity_implies_v2_sum
#print axioms odd_basin_v2_sum_of_component_partition
#print axioms odd_basin_three_adic_profile_of_component_partition
#print axioms odd_basin_one_mod_three_of_component_partition
#print axioms odd_basin_children_stay_in_residual_partition
#print axioms finset_prod_mod_three_one
#print axioms odd_basin_cofactor_one_mod_three
#print axioms odd_root_quotient_prime_factors_in_residual_basin
#print axioms odd_root_quotient_squarefree_of_component_partition
#print axioms odd_basin_card_bound_of_component_partition
#print axioms prime_dvd_successor_is_component_base
#print axioms five_mem_of_two_exception_profile
#print axioms odd_basin_card_bound_of_two_exception_profile_with_factorizations
#print axioms nat_two_adic_factorization
#print axioms odd_basin_card_bound_of_two_exception_profile_with_quotient
#print axioms odd_basin_card_bound_of_two_exception_profile_canonical
#print axioms two_pow_six_mul_add_mod_nine
#print axioms exponent_eq_one_mod_six_of_two_exception_profile
#print axioms finset_sum_mod_two_eq_card_mod_two
#print axioms padicValNat_two_of_factorization
#print axioms successor_v2_odd_of_three_residues
#print axioms odd_basin_card_even_of_component_partition
#print axioms odd_basin_card_even_of_two_exception_profile_canonical
end Lemora.Erdos1052
