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

namespace Lemora.Erdos159

/-- The independent rectangle certificate, without assuming planarity. -/
theorem grid_no_edges {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (Q : V → V) (ell : V →+ W) (H Y : Set V)
    (hzero : ∀ x ∈ H, ∀ z ∈ H, ell (Q (x + z)) = 0)
    (havoid : ∀ y ∈ Y, ∀ w ∈ Y, ell y + ell w ≠ 0) :
    ∀ x ∈ H, ∀ z ∈ H, ∀ y ∈ Y, ∀ w ∈ Y,
      y + w ≠ Q (x + z) := by
  intro x hx z hz y hy w hw he
  apply havoid y hy w hw
  calc
    ell y + ell w = ell (y + w) := (map_add ell y w).symm
    _ = ell (Q (x + z)) := congrArg (fun t => ell t) he
    _ = 0 := hzero x hx z hz

theorem grid_cardinality {V : Type*} (H Y : Finset V) :
    (H.product Y).card = H.card * Y.card := by
  simp

theorem isotropic_dimension_exponent (n h : ℕ)
    (hn : 3 ≤ n) (hh : (n - 1) / 2 ≤ h) : n ≤ 4 * h := by
  omega

#print axioms grid_no_edges
#print axioms grid_cardinality
#print axioms isotropic_dimension_exponent

end Lemora.Erdos159
