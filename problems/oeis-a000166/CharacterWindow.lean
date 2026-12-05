import Mathlib

namespace Lemora.A000166

open NumberTheorySymbols

/-- The signed modular-period statement already proved for derangements in
upstream `A000166.signed_mod_reduce` (credit: @Heart-galaxy). Abstracting it
keeps this internal lemma independent of the live reduction module. -/
def SignedPeriodic (D : ℕ → ℤ) : Prop :=
  ∀ m n : ℕ,
    ((-1 : ℤ) ^ n * D n) ≡
      ((-1 : ℤ) ^ (n % m) * D (n % m)) [ZMOD (m : ℤ)]

/-- Geometry theorem supplied by the internal PrimeWindow.lean proof. -/
def OffsetGeometry : Prop :=
  ∀ n q : ℕ, Even n → Odd q → 0 < q →
    ((∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q ∣ n - r) ↔
      3 * q < n ∨ (n < 2 * q ∧ q < n))

/-- Transfer the Jacobi symbol from any admissible offset to the even
index itself, using the already established signed modular periodicity.
The modular reduction argument follows the merged H1 proof
`proofs/oeis-a000166.R1.H2.R4.H1.lean`. -/
theorem character_transfer (D : ℕ → ℤ) (periodic : SignedPeriodic D)
    {n r q : ℕ} (hn : Even n) (hr : Odd r) (hsize : 2 * r < n)
    (hd : q ∣ n - r) :
    jacobiSym (D n) q = jacobiSym (-D r) q := by
  have hper : D n ≡ -D r [ZMOD ((n - r : ℕ) : ℤ)] := by
    have h := periodic (n - r) n
    have hm : n % (n - r) = r := by
      have hn' : n = r + (n - r) * 1 := by omega
      nth_rewrite 1 [hn']
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at h
    rwa [hn.neg_one_pow, hr.neg_one_pow, one_mul, neg_one_mul] at h
  obtain ⟨k, hk⟩ := hd
  have hdvd : (q : ℤ) ∣ ((n - r : ℕ) : ℤ) := by
    refine ⟨(k : ℤ), ?_⟩
    rw [hk]
    push_cast
    ring
  have hmod : D n % (q : ℤ) = (-D r) % (q : ℤ) :=
    Int.ModEq.of_dvd hdvd hper
  apply jacobiSym.mod_left'
  simpa using hmod

/-- For a fixed odd modulus the full character-witness condition is
equivalent to the exact admissible-window condition and a single character
evaluation at the original even index. -/
theorem character_offset_iff_window (D : ℕ → ℤ) (periodic : SignedPeriodic D)
    (geometry : OffsetGeometry) (n q : ℕ) (hn : Even n) (hq : Odd q)
    (hqpos : 0 < q) :
    (∃ r : ℕ, Odd r ∧ 2 * r < n ∧ q ∣ n - r ∧ jacobiSym (-D r) q = -1) ↔
      (3 * q < n ∨ (n < 2 * q ∧ q < n)) ∧ jacobiSym (D n) q = -1 := by
  constructor
  · rintro ⟨r, hr, hs, hd, hc⟩
    exact ⟨(geometry n q hn hq hqpos).mp ⟨r, hr, hs, hd⟩,
      (character_transfer D periodic hn hr hs hd).trans hc⟩
  · rintro ⟨hw, hc⟩
    obtain ⟨r, hr, hs, hd⟩ := (geometry n q hn hq hqpos).mpr hw
    exact ⟨r, hr, hs, hd, (character_transfer D periodic hn hr hs hd).symm.trans hc⟩

/-- Any divisor of the difference between an even and a smaller odd index
is odd. This excludes the prime 2 without a special character calculation. -/
theorem odd_divisor_of_offset {n r q : ℕ} (hn : Even n) (hr : Odd r)
    (hs : 2 * r < n) (hd : q ∣ n - r) : Odd q := by
  have hn2 := Nat.even_iff.mp hn
  have hr2 := Nat.odd_iff.mp hr
  obtain ⟨k, hk⟩ := hd
  have hmod : (q * k) % 2 = 1 := by
    rw [← hk]
    omega
  rw [Nat.mul_mod] at hmod
  apply Nat.odd_iff.mpr
  by_contra h
  have hzero : q % 2 = 0 := by omega
  simp [hzero] at hmod

/-- Exact pointwise H2 reformulation, conditional only on the separately
stated signed-periodicity and elementary offset-geometry theorems. -/
theorem prime_witness_iff_window (D : ℕ → ℤ) (periodic : SignedPeriodic D)
    (geometry : OffsetGeometry) (n : ℕ) (hn : Even n) :
    (∃ r q : ℕ, Odd r ∧ 2 * r < n ∧ q.Prime ∧ q ∣ n - r ∧
      jacobiSym (-D r) q = -1) ↔
    (∃ q : ℕ, q.Prime ∧ Odd q ∧
      (3 * q < n ∨ (n < 2 * q ∧ q < n)) ∧ jacobiSym (D n) q = -1) := by
  constructor
  · rintro ⟨r, q, hr, hs, hp, hd, hc⟩
    have hq := odd_divisor_of_offset hn hr hs hd
    obtain ⟨hw, hchar⟩ :=
      (character_offset_iff_window D periodic geometry n q hn hq hp.pos).mp
        ⟨r, hr, hs, hd, hc⟩
    exact ⟨q, hp, hq, hw, hchar⟩
  · rintro ⟨q, hp, hq, hw, hc⟩
    obtain ⟨r, hr, hs, hd, hchar⟩ :=
      (character_offset_iff_window D periodic geometry n q hn hq hp.pos).mpr
        ⟨hw, hc⟩
    exact ⟨r, q, hr, hs, hp, hd, hchar⟩

#print axioms Lemora.A000166.character_transfer
#print axioms Lemora.A000166.prime_witness_iff_window

end Lemora.A000166
