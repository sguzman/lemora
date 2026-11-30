import Mathlib
namespace Lemora.Erdos1191

theorem parity_variance (a b : ℝ) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) := by ring

theorem parity_penalty (a b H n : ℝ)
    (h : 2*(a^2+b^2) ≤ H^2+2*n) :
    (a+b)^2+(a-b)^2 ≤ H^2+2*n := by
  rw [parity_variance]
  exact h

theorem budget_split (E V cap : ℝ) (h : E+V ≤ cap) (hV : 0 ≤ V) :
    E ≤ cap ∧ V ≤ cap-E := by constructor <;> linarith

#print axioms parity_variance
#print axioms parity_penalty
#print axioms budget_split
end Lemora.Erdos1191
