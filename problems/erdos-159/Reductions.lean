import Mathlib

namespace Lemora.Erdos159

variable {V : Type*} (adj : V → V → Prop)

def NoFourCycle : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d →
    adj a b → adj b c → adj c d → adj d a → False

theorem common_neighbor_unique
    (hs : ∀ a b, adj a b → adj b a)
    (hl : ∀ a, ¬ adj a a) (hf : NoFourCycle adj)
    {u v x y : V} (huv : u ≠ v)
    (hux : adj u x) (hvx : adj v x)
    (huy : adj u y) (hvy : adj v y) : x = y := by
  by_contra hxy
  have hux' : u ≠ x := by
    intro h
    subst x
    exact hl u hux
  have huy' : u ≠ y := by
    intro h
    subst y
    exact hl u huy
  have hxv : x ≠ v := by
    intro h
    subst x
    exact hl v hvx
  have hvy' : v ≠ y := by
    intro h
    subst y
    exact hl v hvy
  exact hf u x v y hux' huv huy' hxv hxy hvy'
    hux (hs v x hvx) hvy (hs u y huy)

theorem degree_budget (n a d : ℕ) (h : n ≤ a * (d + 1))
    (h' : d + 1 ≤ 2 * a) : n ≤ 2 * a * a := by
  calc
    n ≤ a * (d + 1) := h
    _ ≤ a * (2 * a) := Nat.mul_le_mul_left a h'
    _ = 2 * a * a := by ring

#print axioms common_neighbor_unique
#print axioms degree_budget

end Lemora.Erdos159
