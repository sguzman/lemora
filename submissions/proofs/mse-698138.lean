import OMAStatements.S_mse_698138

namespace TwinCriterion

private theorem prime_of_no_factors (z : ℤ) (hz : 1 < z)
    (h : ¬ ∃ x y : ℤ, 1 < x ∧ 1 < y ∧ z = x*y) : Prime z := by
  have hc : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
  have hp : Nat.Prime z.natAbs := by
    apply Nat.prime_def_lt.mpr
    constructor
    · omega
    · intro m hm hd
      by_contra hm1
      obtain ⟨d, hd⟩ := hd
      have hmpos : 0 < m := by
        by_contra hn
        have : m = 0 := by omega
        simp [this] at hd
        omega
      have hd1 : 1 < d := by
        by_contra hn
        have : d = 0 ∨ d = 1 := by omega
        rcases this with rfl | rfl <;> simp_all
      apply h
      refine ⟨(m : ℤ), (d : ℤ), by omega, by omega, ?_⟩
      rw [← hc, hd]
      push_cast
      rfl
  exact Int.prime_iff_natAbs_prime.mpr hp

private theorem not_prime_of_factors (z x y : ℤ) (hx : 1 < x)
    (hy : 1 < y) (hz : z = x*y) : ¬ Prime z := by
  intro hp
  have hd : z ∣ x*y := by rw [← hz]
  rcases hp.dvd_mul.mp hd with h | h
  · obtain ⟨t, ht⟩ := h
    rw [hz] at ht
    have ht' : y*t = 1 := by
      have he : x*(y*t-1) = 0 := by linear_combination -ht
      rcases mul_eq_zero.mp he with he | he <;> omega
    have : IsUnit y := isUnit_iff_dvd_one.mpr ⟨t, ht'.symm⟩
    have := Int.isUnit_iff.mp this
    omega
  · obtain ⟨t, ht⟩ := h
    rw [hz] at ht
    have ht' : x*t = 1 := by
      have he : y*(x*t-1) = 0 := by linear_combination -ht
      rcases mul_eq_zero.mp he with he | he <;> omega
    have : IsUnit x := isUnit_iff_dvd_one.mpr ⟨t, ht'.symm⟩
    have := Int.isUnit_iff.mp this
    omega

private theorem residue (x y z : ℤ) (hz : z = x*y)
    (hr : z % 6 = 1 ∨ z % 6 = 5) :
    (x % 6 = 1 ∨ x % 6 = 5) ∧ (y % 6 = 1 ∨ y % 6 = 5) := by
  rw [hz, Int.mul_emod] at hr
  have hx0 := Int.emod_nonneg x (by decide : (6 : ℤ) ≠ 0)
  have hx6 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 6)
  have hy0 := Int.emod_nonneg y (by decide : (6 : ℤ) ≠ 0)
  have hy6 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 6)
  interval_cases (x % 6) <;> interval_cases (y % 6) <;> norm_num at *

private theorem signed_form (x : ℤ) (hx : 1 < x)
    (hr : x % 6 = 1 ∨ x % 6 = 5) :
    ∃ a : ℤ, 0 < a ∧ (x = 6*a+1 ∨ x = 6*a-1) := by
  rcases hr with h | h
  · refine ⟨x/6, by omega, Or.inl (by omega)⟩
  · refine ⟨x/6+1, by omega, Or.inr (by omega)⟩

private theorem excluded_of_factors (k z x y : ℤ)
    (hx : 1 < x) (hy : 1 < y) (hz : z = x*y)
    (hk : z = 6*k-1 ∨ z = 6*k+1) :
    OMA.S_mse_698138.excluded k := by
  have hr : z % 6 = 1 ∨ z % 6 = 5 := by omega
  obtain ⟨rx, ry⟩ := residue x y z hz hr
  obtain ⟨a, ha, ea⟩ := signed_form x hx rx
  obtain ⟨b, hb, eb⟩ := signed_form y hy ry
  refine ⟨a,b,ha,hb,?_⟩
  rcases ea with ea | ea <;> rcases eb with eb | eb <;>
    rcases hk with hk | hk <;> rw [ea, eb] at hz <;>
    rw [hk] at hz <;>
    ring_nf at hz ⊢ <;> omega

end TwinCriterion

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · rintro ⟨hp, hq⟩ ⟨a,b,ha,hb,h⟩
    rcases h with h | h | h | h
    · exact TwinCriterion.not_prime_of_factors _ (6*a+1) (6*b+1)
        (by omega) (by omega) (by rw [h]; ring) hq
    · exact TwinCriterion.not_prime_of_factors _ (6*a-1) (6*b-1)
        (by omega) (by omega) (by rw [h]; ring) hq
    · exact TwinCriterion.not_prime_of_factors _ (6*a-1) (6*b+1)
        (by omega) (by omega) (by rw [h]; ring) hp
    · exact TwinCriterion.not_prime_of_factors _ (6*a+1) (6*b-1)
        (by omega) (by omega) (by rw [h]; ring) hp
  · intro h
    constructor <;> apply TwinCriterion.prime_of_no_factors _ (by omega) <;>
      rintro ⟨x,y,hx,hy,hz⟩ <;>
      exact h (TwinCriterion.excluded_of_factors k _ x y hx hy hz (by simp))
