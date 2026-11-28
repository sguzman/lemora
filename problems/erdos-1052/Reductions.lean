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
    (b m : ℕ → ℕ) (children : ℕ → Finset ℕ)
    (ha : 3 ≤ a) (hq : 3*q = 2^a+1)
    (hrootProd : (∏ p ∈ roots, p) = q)
    (hsubset : roots ⊆ basin)
    (hodd : ∀ p ∈ basin, p % 2 = 1)
    (hp3 : ∀ p ∈ basin, p % 3 = 1)
    (hm2 : ∀ p ∈ basin, m p % 2 = 1)
    (hm3 : ∀ p ∈ basin, m p % 3 = 1)
    (hfactor : ∀ p ∈ basin, 2^(b p) * m p = p+1)
    (hchildrenSubset : ∀ p ∈ basin, children p ⊆ basin)
    (hchildrenProduct : ∀ p ∈ basin,
      (∏ u ∈ children p, u) = m p)
    (hchildrenDisjointRoots : ∀ p ∈ basin, ∀ u ∈ children p, u ∉ roots)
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
  have hchildProductMod : (∏ u ∈ children r5, u) % 4 = 3 := by
    rw [hchildrenProduct r5 hr5Basin, hcofactorMod]
  obtain ⟨u, huChild, huMod4⟩ := finset_prod_mod_four_three_support
    (children r5) (by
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
#print axioms finset_sum_ge_card_plus_two
#print axioms finset_sum_ge_card_plus_four
#print axioms finset_root_residues_imply_basin_size_bound
#print axioms odd_basin_card_bound_of_closed_profile
#print axioms odd_basin_card_bound_of_child_profile
end Lemora.Erdos1052
