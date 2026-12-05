import OMAReductions.R_oeis_a000166_R1_H2_R4

namespace Lemora.A000166

/-- Exact official H2 is equivalent to the universal character-window condition.
This is a research equivalence, not a proof of either side. -/
theorem official_h2_iff_window :
    OMA.R_oeis_a000166_R1_H2_R4.H2 ↔
    ∀ n : ℕ, 10000 < n → Even n →
      ∃ q : ℕ, q.Prime ∧ Odd q ∧
        (3 * q < n ∨ (n < 2 * q ∧ q < n)) ∧
        jacobiSym (numDerangements n : ℤ) q = -1 := by
  have hp : SignedPeriodic (fun n => (numDerangements n : ℤ)) := by
    intro m n
    exact A000166.signed_mod_reduce m n
  have hg : OffsetGeometry := offset_iff_windows
  constructor
  · intro h n hn he
    exact (prime_witness_iff_window _ hp hg n he).mp (h n hn he)
  · intro h n hn he
    exact (prime_witness_iff_window _ hp hg n he).mpr (h n hn he)

#print axioms Lemora.A000166.official_h2_iff_window
end Lemora.A000166
