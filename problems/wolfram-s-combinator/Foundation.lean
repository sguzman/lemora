import Mathlib

namespace Lemora.PureS

inductive Term where
  | s : Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

open Term

def leaves : Term → ℕ
  | s => 1
  | app l r => leaves l + leaves r

inductive Step : Term → Term → Prop where
  | root (x y z : Term) :
      Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Term} (r : Term) : Step a b → Step (app a r) (app b r)
  | right (l : Term) {a b : Term} : Step a b → Step (app l a) (app l b)

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | next {a b c : Term} : Step a b → Steps b c → Steps a c

theorem leaves_pos (t : Term) : 0 < leaves t := by
  induction t with
  | s => decide
  | app l r hl hr => simp only [leaves]; omega

theorem root_leaf_delta (x y z : Term) :
    leaves (app (app x z) (app y z)) + 1 =
      leaves (app (app (app s x) y) z) + leaves z := by
  simp only [leaves]
  omega

theorem step_leaves_mono {a b : Term} (h : Step a b) :
    leaves a ≤ leaves b := by
  induction h with
  | root x y z =>
    have hz := leaves_pos z
    simp only [leaves]
    omega
  | left r _ ih => simp only [leaves]; omega
  | right l _ ih => simp only [leaves]; omega

theorem steps_leaves_mono {a b : Term} (h : Steps a b) :
    leaves a ≤ leaves b := by
  induction h with
  | refl t => exact le_rfl
  | next hstep _ ih => exact le_trans (step_leaves_mono hstep) ih

/-- Any intermediate term on a path to a bounded target is itself bounded. -/
theorem intermediate_bound {a b c : Term} (_ : Steps a b) (h : Steps b c)
    (N : ℕ) (hc : leaves c ≤ N) : leaves b ≤ N :=
  le_trans (steps_leaves_mono h) hc

inductive Split : Term → Term → Prop where
  | root : Split s (app s s)
  | left {a b : Term} (r : Term) : Split a b → Split (app a r) (app b r)
  | right (l : Term) {a b : Term} : Split a b → Split (app l a) (app l b)

inductive Splits : Term → Term → Prop where
  | refl (t : Term) : Splits t t
  | next {a b c : Term} : Split a b → Splits b c → Splits a c

theorem split_adds_one {a b : Term} (h : Split a b) :
    leaves b = leaves a + 1 := by
  induction h with
  | root => decide
  | left r _ ih => simp only [leaves]; omega
  | right l _ ih => simp only [leaves]; omega

theorem splits_trans {a b c : Term} (h : Splits a b) (k : Splits b c) :
    Splits a c := by
  induction h with
  | refl _ => exact k
  | next hstep _ ih => exact Splits.next hstep (ih k)

theorem splits_left {a b : Term} (h : Splits a b) (r : Term) :
    Splits (app a r) (app b r) := by
  induction h with
  | refl _ => exact Splits.refl _
  | next hstep _ ih => exact Splits.next (Split.left r hstep) ih

theorem splits_right (l : Term) {a b : Term} (h : Splits a b) :
    Splits (app l a) (app l b) := by
  induction h with
  | refl _ => exact Splits.refl _
  | next hstep _ ih => exact Splits.next (Split.right l hstep) ih

theorem split_leaf_reaches_all (t : Term) : Splits s t := by
  induction t with
  | s => exact Splits.refl _
  | app l r hl hr =>
    exact Splits.next Split.root (splits_trans (splits_left hl s) (splits_right l hr))

#print axioms leaves_pos
#print axioms root_leaf_delta
#print axioms step_leaves_mono
#print axioms steps_leaves_mono
#print axioms intermediate_bound
#print axioms split_adds_one
#print axioms splits_trans
#print axioms splits_left
#print axioms splits_right
#print axioms split_leaf_reaches_all


/-- A deterministic bottom-up algebra on the closed S trees. -/
def eval {Q : Type} (s0 : Q) (op : Q → Q → Q) : Term → Q
  | s => s0
  | app l r => op (eval s0 op l) (eval s0 op r)

/-- Contextual closure of the diagonal root-state pairs, using realizable
    states as siblings. Terms in these constructors witness realizability. -/
inductive StateStep {Q : Type} (s0 : Q) (op : Q → Q → Q) : Q → Q → Prop where
  | root (x y z : Term) :
      StateStep s0 op
        (op (op (op s0 (eval s0 op x)) (eval s0 op y)) (eval s0 op z))
        (op (op (eval s0 op x) (eval s0 op z))
            (op (eval s0 op y) (eval s0 op z)))
  | left {a b : Q} (r : Term) : StateStep s0 op a b →
      StateStep s0 op (op a (eval s0 op r)) (op b (eval s0 op r))
  | right (l : Term) {a b : Q} : StateStep s0 op a b →
      StateStep s0 op (op (eval s0 op l) a) (op (eval s0 op l) b)

theorem state_step_sound {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {a b : Term} (h : Step a b) :
    StateStep s0 op (eval s0 op a) (eval s0 op b) := by
  induction h with
  | root x y z => exact StateStep.root x y z
  | left r _ ih => exact StateStep.left r ih
  | right l _ ih => exact StateStep.right l ih

theorem state_step_complete {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {a b : Q} (h : StateStep s0 op a b) :
    ∃ t u : Term, Step t u ∧ eval s0 op t = a ∧ eval s0 op u = b := by
  induction h with
  | root x y z =>
    exact ⟨app (app (app s x) y) z, app (app x z) (app y z), Step.root x y z, rfl, rfl⟩
  | left r _ ih =>
    obtain ⟨t,u,hs,ht,hu⟩ := ih
    exact ⟨app t r, app u r, Step.left r hs, by simp only [eval, ht], by simp only [eval, hu]⟩
  | right l _ ih =>
    obtain ⟨t,u,hs,ht,hu⟩ := ih
    exact ⟨app l t, app l u, Step.right l hs, by simp only [eval, ht], by simp only [eval, hu]⟩

theorem regular_invariant {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (P : Q → Prop) (hc : ∀ a b, StateStep s0 op a b → P a → P b)
    {t u : Term} (h : Steps t u) :
    P (eval s0 op t) → P (eval s0 op u) := by
  induction h with
  | refl _ => exact fun hp => hp
  | next hs _ ih =>
    exact fun hp => ih (hc _ _ (state_step_sound s0 op hs) hp)

#print axioms state_step_sound
#print axioms state_step_complete
#print axioms regular_invariant


/-- Number of arguments on the left application spine. -/
def spine : Term → ℕ
  | s => 0
  | app l _ => spine l + 1

/-- Underapplied head skeletons cannot change their head arity. -/
theorem step_spine_under_three {a b : Term} (h : Step a b)
    (ha : spine a < 3) : spine b = spine a := by
  induction h with
  | root x y z => simp [spine] at ha
  | left r hs ih =>
    simp only [spine] at ha ⊢
    rw [ih (by omega)]
  | right l hs ih => rfl

theorem steps_spine_under_three {a b : Term} (h : Steps a b)
    (ha : spine a < 3) : spine b = spine a := by
  induction h with
  | refl t => rfl
  | next hs ht ih =>
    have he := step_spine_under_three hs ha
    exact (ih (by omega)).trans he

#print axioms step_spine_under_three
#print axioms steps_spine_under_three


def Normal (t : Term) : Prop := ∀ u, ¬ Step t u

theorem normal_leaf : Normal s := by
  intro u h
  cases h

theorem normal_one {t : Term} (ht : Normal t) : Normal (app s t) := by
  intro u h
  cases h with
  | left r hs => cases hs
  | right l hs => exact ht _ hs

theorem normal_two {t u : Term} (ht : Normal t) (hu : Normal u) :
    Normal (app (app s t) u) := by
  intro v h
  cases h with
  | left r hs => exact normal_one ht _ hs
  | right l hs => exact hu _ hs

def zB : Term := app s s
def zA : Term := app (app s zB) zB
def zTower : ℕ → Term
  | 0 => zA
  | n+1 => app zB (zTower n)

theorem ztower_normal (n : ℕ) : Normal (zTower n) := by
  induction n with
  | zero => exact normal_two (normal_one normal_leaf) (normal_one normal_leaf)
  | succ n ih => exact normal_two normal_leaf ih

theorem ztower_grow (n : ℕ) :
    Step (app zA (zTower n)) (app (zTower (n+1)) (zTower (n+1))) :=
  Step.root zB zB (zTower n)

theorem ztower_countdown (n : ℕ) (t : Term) :
    Step (app (zTower (n+1)) t)
      (app (app s t) (app (zTower n) t)) :=
  Step.root s (zTower n) t

#print axioms normal_leaf
#print axioms normal_one
#print axioms normal_two
#print axioms ztower_normal
#print axioms ztower_grow
#print axioms ztower_countdown


/-- A root redex with three normal arguments has no alternative contraction. -/
theorem normal_args_root_unique {x y z v : Term}
    (hx : Normal x) (hy : Normal y) (hz : Normal z)
    (h : Step (app (app (app s x) y) z) v) :
    v = app (app x z) (app y z) := by
  cases h with
  | root => rfl
  | left r hs => exact False.elim (normal_two hx hy _ hs)
  | right l hs => exact False.elim (hz _ hs)

inductive ZConfig : Term → Prop where
  | active (k l : ℕ) : ZConfig (app (zTower k) (zTower l))
  | wrap (r : ℕ) {t : Term} : ZConfig t → ZConfig (app (app s (zTower r)) t)

theorem zconfig_step_closed {t u : Term} (hc : ZConfig t) (hs : Step t u) :
    ZConfig u := by
  induction hc generalizing u with
  | active k l =>
    cases k with
    | zero =>
      have he := normal_args_root_unique
        (normal_one normal_leaf) (normal_one normal_leaf) (ztower_normal l) hs
      rw [he]
      exact ZConfig.active (l+1) (l+1)
    | succ k =>
      have he := normal_args_root_unique normal_leaf (ztower_normal k) (ztower_normal l) hs
      rw [he]
      exact ZConfig.wrap l (ZConfig.active k l)
  | wrap r ht ih =>
    cases hs with
    | left v hleft => exact False.elim (normal_one (ztower_normal r) _ hleft)
    | right v hright => exact ZConfig.wrap r (ih hright)

theorem zconfig_has_step {t : Term} (hc : ZConfig t) : ∃ u, Step t u := by
  induction hc with
  | active k l =>
    cases k with
    | zero => exact ⟨_, ztower_grow l⟩
    | succ k => exact ⟨_, ztower_countdown k (zTower l)⟩
  | wrap r ht ih =>
    obtain ⟨u,hs⟩ := ih
    exact ⟨_, Step.right _ hs⟩

#print axioms normal_args_root_unique
#print axioms zconfig_step_closed
#print axioms zconfig_has_step


theorem steps_trans {a b c : Term} (h : Steps a b) (k : Steps b c) :
    Steps a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact Steps.next hs (ih k)

theorem steps_left {a b : Term} (h : Steps a b) (r : Term) :
    Steps (app a r) (app b r) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs ht ih => exact Steps.next (Step.left r hs) ih

theorem steps_right (l : Term) {a b : Term} (h : Steps a b) :
    Steps (app l a) (app l b) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs ht ih => exact Steps.next (Step.right l hs) ih

theorem independent_pair {a b c d : Term} (ha : Steps a b) (hc : Steps c d) :
    Steps (app (app s a) c) (app (app s b) d) :=
  steps_trans (steps_left (steps_right s ha) c) (steps_right (app s b) hc)

/-- After one root contraction the copies can evolve independently. -/
theorem duplicator_independent {z u v : Term}
    (hu : Steps z u) (hv : Steps z v) :
    Steps (app (app (app s s) s) z)
      (app (app s u) (app s v)) :=
  Steps.next (Step.root s s z) (independent_pair hu (steps_right s hv))

#print axioms steps_trans
#print axioms steps_left
#print axioms steps_right
#print axioms independent_pair
#print axioms duplicator_independent


/-- A root contraction can create a second active head without inspecting
    either of its two input subtrees. -/
theorem activate_first (y z : Term) :
    Step (app (app (app s (app s s)) y) z)
      (app (app (app s s) z) (app y z)) :=
  Step.root (app s s) y z

theorem activate_second (y z : Term) :
    Step (app (app (app s s) z) (app y z))
      (app (app s (app y z)) (app z (app y z))) :=
  Step.root s z (app y z)

theorem activation_two_steps (y z : Term) :
    Steps (app (app (app s (app s s)) y) z)
      (app (app s (app y z)) (app z (app y z))) :=
  Steps.next (activate_first y z) (Steps.next (activate_second y z) (Steps.refl _))

#print axioms activate_first
#print axioms activate_second
#print axioms activation_two_steps


/-- Symbolic syntax with inert labeled holes. -/
inductive Template where
  | s : Template
  | hole : ℕ → Template
  | app : Template → Template → Template

def eraseTemplate : Template → Term
  | .s => s
  | .hole _ => s
  | .app l r => app (eraseTemplate l) (eraseTemplate r)

inductive SymbolicStep : Template → Template → Prop where
  | root (x y z : Template) :
      SymbolicStep (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z))
  | left {a b : Template} (r : Template) :
      SymbolicStep a b → SymbolicStep (.app a r) (.app b r)
  | right (l : Template) {a b : Template} :
      SymbolicStep a b → SymbolicStep (.app l a) (.app l b)

theorem erase_symbolic_step {a b : Template} (h : SymbolicStep a b) :
    Step (eraseTemplate a) (eraseTemplate b) := by
  induction h with
  | root x y z => exact Step.root (eraseTemplate x) (eraseTemplate y) (eraseTemplate z)
  | left r hs ih => exact Step.left (eraseTemplate r) ih
  | right l hs ih => exact Step.right (eraseTemplate l) ih

def depthSum : Term → ℕ
  | s => 0
  | app l r => depthSum l + depthSum r + leaves l + leaves r

/-- At fixed leaf count a contraction strictly decreases total leaf depth. -/
theorem equal_size_depth_decreases {a b : Term} (h : Step a b)
    (he : leaves a = leaves b) : depthSum b < depthSum a := by
  induction h with
  | root x y z =>
    have hx := leaves_pos x
    cases z with
    | s =>
      simp only [depthSum, leaves] at *
      omega
    | app l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      simp only [leaves] at he
      omega
  | left r hs ih =>
    simp only [leaves, depthSum] at he ⊢
    have hh := ih (by omega)
    omega
  | right l hs ih =>
    simp only [leaves, depthSum] at he ⊢
    have hh := ih (by omega)
    omega

#print axioms erase_symbolic_step
#print axioms equal_size_depth_decreases


/-- A hole is an inert leaf, never a symbolic redex source. -/
def isHole : Template → Prop
  | .hole _ => True
  | _ => False

def Unsafe : Template → Prop
  | .s => False
  | .hole _ => False
  | .app l r => isHole l ∨ Unsafe l ∨ Unsafe r

theorem symbolic_source_not_hole {a b : Template} (h : SymbolicStep a b) :
    ¬ isHole a := by
  cases h <;> simp [isHole]

/-- An exposed inert function-position hole cannot be erased by S rewriting. -/
theorem symbolic_unsafe_persists {a b : Template} (h : SymbolicStep a b) :
    Unsafe a → Unsafe b := by
  induction h with
  | root x y z =>
    simp only [Unsafe, isHole]
    tauto
  | left r hs ih =>
    intro hu
    simp only [Unsafe] at hu ⊢
    rcases hu with hh | hh | hh
    · exact False.elim (symbolic_source_not_hole hs hh)
    · exact Or.inr (Or.inl (ih hh))
    · exact Or.inr (Or.inr hh)
  | right l hs ih =>
    intro hu
    simp only [Unsafe] at hu ⊢
    rcases hu with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (ih hh))

inductive SymbolicSteps : Template → Template → Prop where
  | refl (t : Template) : SymbolicSteps t t
  | next {a b c : Template} : SymbolicStep a b → SymbolicSteps b c → SymbolicSteps a c

theorem symbolic_unsafe_steps {a b : Template} (h : SymbolicSteps a b) :
    Unsafe a → Unsafe b := by
  induction h with
  | refl t => exact id
  | next hs ht ih => exact fun hu => ih (symbolic_unsafe_persists hs hu)

/-- Confluence toward a common normal form is an explicit hypothesis here;
    the orthogonality theorem is not formalized by this declaration. -/
theorem protected_common_descendant {a n : Template}
    (hc : ∀ b, SymbolicSteps a b → SymbolicSteps b n)
    (hn : ¬ Unsafe n) {b : Template} (hb : SymbolicSteps a b) :
    ¬ Unsafe b := by
  intro hu
  exact hn (symbolic_unsafe_steps (hc b hb) hu)

#print axioms symbolic_source_not_hole
#print axioms symbolic_unsafe_persists
#print axioms symbolic_unsafe_steps
#print axioms protected_common_descendant


/-- Parallel reduction: reduce subterms, optionally contracting a root
    redex with the same reduced argument in both copies. -/
inductive Parallel : Template → Template → Prop where
  | s : Parallel .s .s
  | hole (i : ℕ) : Parallel (.hole i) (.hole i)
  | app {a b c d : Template} : Parallel a b → Parallel c d →
      Parallel (.app a c) (.app b d)
  | root {x y z x' y' z' : Template} :
      Parallel x x' → Parallel y y' → Parallel z z' →
      Parallel (.app (.app (.app .s x) y) z) (.app (.app x' z') (.app y' z'))

theorem parallel_refl (t : Template) : Parallel t t := by
  induction t with
  | s => exact Parallel.s
  | hole i => exact Parallel.hole i
  | app l r hl hr => exact Parallel.app hl hr

theorem symbolic_step_parallel {a b : Template} (h : SymbolicStep a b) :
    Parallel a b := by
  induction h with
  | root x y z => exact Parallel.root (parallel_refl x) (parallel_refl y) (parallel_refl z)
  | left r hs ih => exact Parallel.app ih (parallel_refl r)
  | right l hs ih => exact Parallel.app (parallel_refl l) ih

theorem symbolic_steps_trans {a b c : Template}
    (h : SymbolicSteps a b) (k : SymbolicSteps b c) : SymbolicSteps a c := by
  induction h with
  | refl t => exact k
  | next hs ht ih => exact SymbolicSteps.next hs (ih k)

theorem symbolic_steps_left {a b : Template} (h : SymbolicSteps a b)
    (r : Template) : SymbolicSteps (.app a r) (.app b r) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hs ht ih => exact SymbolicSteps.next (SymbolicStep.left r hs) ih

theorem symbolic_steps_right (l : Template) {a b : Template}
    (h : SymbolicSteps a b) : SymbolicSteps (.app l a) (.app l b) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hs ht ih => exact SymbolicSteps.next (SymbolicStep.right l hs) ih

theorem parallel_sequential {a b : Template} (h : Parallel a b) :
    SymbolicSteps a b := by
  induction h with
  | s => exact SymbolicSteps.refl _
  | hole i => exact SymbolicSteps.refl _
  | app hl hr il ir =>
    exact symbolic_steps_trans (symbolic_steps_left il _) (symbolic_steps_right _ ir)
  | root hx hy hz ix iy iz =>
    exact symbolic_steps_trans
      (symbolic_steps_left (symbolic_steps_left (symbolic_steps_right .s ix) _) _)
      (symbolic_steps_trans (symbolic_steps_left (symbolic_steps_right _ iy) _)
        (symbolic_steps_trans (symbolic_steps_right _ iz)
          (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))

#print axioms parallel_refl
#print axioms symbolic_step_parallel
#print axioms symbolic_steps_trans
#print axioms symbolic_steps_left
#print axioms symbolic_steps_right
#print axioms parallel_sequential



/-- The root S contraction or its lift along the left spine. -/
inductive HeadStep : Template → Template → Prop where
  | root (x y z : Template) :
      HeadStep (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z))
  | left {a b : Template} (r : Template) : HeadStep a b → HeadStep (.app a r) (.app b r)

inductive HeadSteps : Template → Template → Prop where
  | refl (t : Template) : HeadSteps t t
  | next {a b c : Template} : HeadStep a b → HeadSteps b c → HeadSteps a c

theorem head_step_symbolic {a b : Template} (h : HeadStep a b) : SymbolicStep a b := by
  induction h with
  | root x y z => exact SymbolicStep.root x y z
  | left r hs ih => exact SymbolicStep.left r ih

theorem head_steps_left {a b : Template} (h : HeadSteps a b) (r : Template) :
    HeadSteps (.app a r) (.app b r) := by
  induction h with
  | refl _ => exact HeadSteps.refl _
  | next hs ht ih => exact HeadSteps.next (HeadStep.left r hs) ih

/-- Identical atomic head and arity, with parallel-related spine arguments. -/
inductive SpineParallel : Template → Template → Prop where
  | s : SpineParallel .s .s
  | hole (i : ℕ) : SpineParallel (.hole i) (.hole i)
  | append {a b r q : Template} : SpineParallel a b → Parallel r q →
      SpineParallel (.app a r) (.app b q)

/-- W2-AG: parallel reduction factors into a finite head prefix followed
    by parallel reduction of the spine arguments. -/
theorem parallel_head_factor {t u : Template} (h : Parallel t u) :
    ∃ v, HeadSteps t v ∧ SpineParallel v u := by
  induction h with
  | s => exact ⟨_, HeadSteps.refl _, SpineParallel.s⟩
  | hole i => exact ⟨_, HeadSteps.refl _, SpineParallel.hole i⟩
  | app hl hr il ir =>
    obtain ⟨v, hv, hp⟩ := il
    exact ⟨_, head_steps_left hv _, SpineParallel.append hp hr⟩
  | root hx hy hz ix iy iz =>
    obtain ⟨v, hv, hp⟩ := ix
    exact ⟨_, HeadSteps.next (HeadStep.root _ _ _)
        (head_steps_left (head_steps_left hv _) _),
      SpineParallel.append (SpineParallel.append hp hz) (Parallel.app hy hz)⟩

inductive SpineArgument : Template → Template → Prop where
  | last (l r : Template) : SpineArgument (.app l r) r
  | earlier {l a : Template} (r : Template) : SpineArgument l a →
      SpineArgument (.app l r) a

inductive BadHead : Template → Prop where
  | applied (i : ℕ) (r : Template) : BadHead (.app (.hole i) r)
  | more {l : Template} (r : Template) : BadHead l → BadHead (.app l r)

theorem spine_parallel_argument {v u a : Template}
    (h : SpineParallel v u) (ha : SpineArgument u a) :
    ∃ b, SpineArgument v b ∧ Parallel b a := by
  induction h generalizing a with
  | s => cases ha
  | hole i => cases ha
  | append hl hr ih =>
    cases ha with
    | last => exact ⟨_, SpineArgument.last _ _, hr⟩
    | earlier r harg =>
      obtain ⟨b, hb, hp⟩ := ih harg
      exact ⟨b, SpineArgument.earlier _ hb, hp⟩

theorem spine_parallel_bad {v u : Template} (h : SpineParallel v u)
    (hu : BadHead u) : BadHead v := by
  induction h with
  | s => cases hu
  | hole i => cases hu
  | append hl hr ih =>
    cases hu with
    | applied i r =>
      cases hl
      exact BadHead.applied _ _
    | more r hb => exact BadHead.more _ (ih hb)

/-- A head step in the parallel-related spine can be matched on the source,
    with parallel-related results. -/
theorem spine_parallel_head {v u u' : Template} (hs : HeadStep u u')
    (h : SpineParallel v u) : ∃ v', HeadStep v v' ∧ Parallel v' u' := by
  induction hs generalizing v with
  | root x y z =>
    cases h with
    | append h1 hz =>
      cases h1 with
      | append h2 hy =>
        cases h2 with
        | append h3 hx =>
          cases h3
          exact ⟨_, HeadStep.root _ _ _, Parallel.app (Parallel.app hx hz) (Parallel.app hy hz)⟩
  | left r hs ih =>
    cases h with
    | append hl hr =>
      obtain ⟨v', hv, hp⟩ := ih hl
      exact ⟨_, HeadStep.left _ hv, Parallel.app hp hr⟩

def ObservationClosed (P : Template → Prop) : Prop :=
  (∀ t, P t → ¬ BadHead t) ∧
  (∀ t u, P t → HeadStep t u → P u) ∧
  (∀ t a, P t → SpineArgument t a → P a)

/-- The union of all good observation-closed predicates. -/
def ObservationSafe (t : Template) : Prop :=
  ∃ P : Template → Prop, ObservationClosed P ∧ P t

theorem observation_safe_closed : ObservationClosed ObservationSafe := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨P, hc, hp⟩ := ht
    exact hc.1 t hp
  · intro t u ht hs
    obtain ⟨P, hc, hp⟩ := ht
    exact ⟨P, hc, hc.2.1 t u hp hs⟩
  · intro t a ht ha
    obtain ⟨P, hc, hp⟩ := ht
    exact ⟨P, hc, hc.2.2 t a hp ha⟩

theorem observation_head_steps {t u : Template} (h : HeadSteps t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  induction h with
  | refl _ => exact ht
  | next hs ht' ih =>
    exact ih (observation_safe_closed.2.1 _ _ ht hs)

/-- The parallel image of the greatest observation-closed predicate is
    itself observation closed. Hence the greatest predicate is parallel closed. -/
theorem observation_parallel_closed {t u : Template} (h : Parallel t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  let R : Template → Prop := fun w => ∃ v, ObservationSafe v ∧ Parallel v w
  have hc : ObservationClosed R := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw hb
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      exact observation_safe_closed.1 q (observation_head_steps hq hv) (spine_parallel_bad hsp hb)
    · intro w w' hw hs
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      obtain ⟨q', hstep, hpar⟩ := spine_parallel_head hs hsp
      exact ⟨q', observation_safe_closed.2.1 _ _ (observation_head_steps hq hv) hstep, hpar⟩
    · intro w a hw ha
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      obtain ⟨b, hb, hpar⟩ := spine_parallel_argument hsp ha
      exact ⟨b, observation_safe_closed.2.2 _ _ (observation_head_steps hq hv) hb, hpar⟩
  exact ⟨R, hc, t, ht, h⟩

#print axioms head_step_symbolic
#print axioms head_steps_left
#print axioms parallel_head_factor
#print axioms spine_parallel_argument
#print axioms spine_parallel_bad
#print axioms spine_parallel_head
#print axioms observation_safe_closed
#print axioms observation_head_steps
#print axioms observation_parallel_closed



/-- A left prefix inherits observation safety: its head steps lift through
    the final argument and all its arguments are also arguments of the whole. -/
theorem observation_safe_left {l r : Template}
    (h : ObservationSafe (.app l r)) : ObservationSafe l := by
  let R : Template → Prop := fun t => ObservationSafe t ∨ ∃ a, ObservationSafe (.app t a)
  have hc : ObservationClosed R := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hb
      rcases ht with ht | ⟨a, ha⟩
      · exact observation_safe_closed.1 t ht hb
      · exact observation_safe_closed.1 _ ha (BadHead.more a hb)
    · intro t u ht hs
      rcases ht with ht | ⟨a, ha⟩
      · exact Or.inl (observation_safe_closed.2.1 _ _ ht hs)
      · exact Or.inr ⟨a, observation_safe_closed.2.1 _ _ ha (HeadStep.left a hs)⟩
    · intro t b ht hb
      rcases ht with ht | ⟨a, ha⟩
      · exact Or.inl (observation_safe_closed.2.2 _ _ ht hb)
      · exact Or.inl (observation_safe_closed.2.2 _ _ ha (SpineArgument.earlier a hb))
  exact ⟨R, hc, Or.inr ⟨r, h⟩⟩

theorem observation_safe_not_unsafe (t : Template) :
    ObservationSafe t → ¬ Unsafe t := by
  induction t with
  | s => simp [Unsafe]
  | hole i => simp [Unsafe]
  | app l r il ir =>
    intro ht hu
    simp only [Unsafe] at hu
    rcases hu with hh | hl | hr
    · cases l with
      | s => simp [isHole] at hh
      | hole i => exact observation_safe_closed.1 _ ht (BadHead.applied i r)
      | app a b => simp [isHole] at hh
    · exact il (observation_safe_left ht) hl
    · exact ir (observation_safe_closed.2.2 _ _ ht (SpineArgument.last l r)) hr

theorem bad_head_unsafe {t : Template} (h : BadHead t) : Unsafe t := by
  induction h with
  | applied i r => exact Or.inl trivial
  | more r hb ih => exact Or.inr (Or.inl ih)

theorem spine_argument_unsafe_lift {t a u : Template}
    (h : SpineArgument t a) (hs : SymbolicSteps a u) (hu : Unsafe u) :
    ∃ v, SymbolicSteps t v ∧ Unsafe v := by
  induction h with
  | last l r => exact ⟨_, symbolic_steps_right l hs, Or.inr (Or.inr hu)⟩
  | earlier r ha ih =>
    obtain ⟨v, hv, hbad⟩ := ih hs
    exact ⟨_, symbolic_steps_left hv r, Or.inr (Or.inl hbad)⟩

def PermanentlyProtected (t : Template) : Prop :=
  ∀ u, SymbolicSteps t u → ¬ Unsafe u

theorem permanently_protected_observation_closed : ObservationClosed PermanentlyProtected := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hb
    exact ht t (SymbolicSteps.refl _) (bad_head_unsafe hb)
  · intro t u ht hs v hv
    exact ht v (SymbolicSteps.next (head_step_symbolic hs) hv)
  · intro t a ht ha u hs hu
    obtain ⟨v, hv, hbad⟩ := spine_argument_unsafe_lift ha hs hu
    exact ht v hv hbad

theorem observation_safe_steps {t u : Template} (hs : SymbolicSteps t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih =>
    exact ih (observation_parallel_closed (symbolic_step_parallel hstep) ht)

/-- Exact observation characterization of arbitrary contextual protection. -/
theorem observation_safe_iff_permanently_protected (t : Template) :
    ObservationSafe t ↔ PermanentlyProtected t := by
  constructor
  · intro ht u hs
    exact observation_safe_not_unsafe u (observation_safe_steps hs ht)
  · intro ht
    exact ⟨PermanentlyProtected, permanently_protected_observation_closed, ht⟩

#print axioms observation_safe_left
#print axioms observation_safe_not_unsafe
#print axioms bad_head_unsafe
#print axioms spine_argument_unsafe_lift
#print axioms permanently_protected_observation_closed
#print axioms observation_safe_steps
#print axioms observation_safe_iff_permanently_protected



/-- Bottom-up evaluation with all inert hole labels interpreted uniformly. -/
def symbolicEval {Q : Type} (s0 h0 : Q) (op : Q → Q → Q) : Template → Q
  | .s => s0
  | .hole _ => h0
  | .app l r => op (symbolicEval s0 h0 op l) (symbolicEval s0 h0 op r)

/-- A certificate need only overapproximate contextual steps and unsafe trees.
    No finiteness, exactness, or realizability hypothesis is needed for soundness. -/
structure SymbolicSafetyCertificate (Q : Type) where
  s0 : Q
  h0 : Q
  op : Q → Q → Q
  rel : Q → Q → Prop
  bad : Q → Prop
  accept : Q → Prop
  root : ∀ x y z, rel (op (op (op s0 x) y) z) (op (op x z) (op y z))
  left : ∀ a b r, rel a b → rel (op a r) (op b r)
  right : ∀ a b l, rel a b → rel (op l a) (op l b)
  applied : ∀ r, bad (op h0 r)
  badLeft : ∀ l r, bad l → bad (op l r)
  badRight : ∀ l r, bad r → bad (op l r)
  closed : ∀ a b, rel a b → accept a → accept b
  disjoint : ∀ a, accept a → ¬ bad a

def SymbolicSafetyCertificate.eval {Q : Type} (c : SymbolicSafetyCertificate Q)
    (t : Template) : Q :=
  symbolicEval c.s0 c.h0 c.op t

theorem certificate_step {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t u : Template} (hs : SymbolicStep t u) : c.rel (c.eval t) (c.eval u) := by
  induction hs with
  | root x y z => exact c.root (c.eval x) (c.eval y) (c.eval z)
  | left r h ih => exact c.left _ _ (c.eval r) ih
  | right l h ih => exact c.right _ _ (c.eval l) ih

theorem certificate_unsafe {Q : Type} (c : SymbolicSafetyCertificate Q)
    (t : Template) : Unsafe t → c.bad (c.eval t) := by
  induction t with
  | s => simp [Unsafe]
  | hole i => simp [Unsafe]
  | app l r il ir =>
    intro hu
    simp only [Unsafe] at hu
    rcases hu with hh | hl | hr
    · cases l with
      | s => simp [isHole] at hh
      | hole i => exact c.applied (c.eval r)
      | app a b => simp [isHole] at hh
    · exact c.badLeft (c.eval l) (c.eval r) (il hl)
    · exact c.badRight (c.eval l) (c.eval r) (ir hr)

theorem certificate_steps {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t u : Template} (hs : SymbolicSteps t u) (ht : c.accept (c.eval t)) :
    c.accept (c.eval u) := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih => exact ih (c.closed _ _ (certificate_step c hstep) ht)

theorem symbolic_certificate_sound {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t : Template} (ht : c.accept (c.eval t)) : PermanentlyProtected t := by
  intro u hs hu
  exact c.disjoint _ (certificate_steps c hs ht) (certificate_unsafe c u hu)

#print axioms certificate_step
#print axioms certificate_unsafe
#print axioms certificate_steps
#print axioms symbolic_certificate_sound


/-- Independently determinized 23-state F3 recurrence certificate (W2-AE). -/
def f3Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 8, 9, 8, 8, 8, 8, 8, 12, 8, 14, 17, 8, 20, 8, 3, 20, 20, 8, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 15, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 3, 3, 18],
  #[10, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[11, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[7, 7, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 21, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 22, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3],
  #[19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3, 19, 3, 3, 3, 19, 19],
  #[16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 16, 3, 3, 3, 16, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3]
]

def f3Op (x y : Fin 23) : Fin 23 := (f3Table[x.val]!)[y.val]!
def f3PairMask : Array Nat := #[0, 0, 0, 8323464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 4194304, 524288, 1048576, 0, 0]
abbrev f3Rel (x y : Fin 23) : Prop := (f3PairMask[x.val]!).testBit y.val = true
abbrev f3Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f3Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f3Certificate : SymbolicSafetyCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f3Op
  rel := f3Rel
  bad := f3Bad
  accept := f3Accept
  root := by decide
  left := by decide
  right := by decide
  applied := by decide
  badLeft := by decide
  badRight := by decide
  closed := by decide
  disjoint := by decide

def f3A : Template := .app (.app .s .s) .s
def f3P : Template := .app (.app .s f3A) .s
def f3D : Template := .app (.app .s f3P) (.app .s (.hole 0))
def f3Seed : Template := .app (.app (.app .s (.app .s .s)) .s) f3D

/-- The explicit twelve-leaf F3 term is permanently protected.
    This does not yet formalize its exclusion from Pre*(G). -/
theorem f3_permanently_protected : PermanentlyProtected f3Seed := by
  apply symbolic_certificate_sound f3Certificate
  change f3Accept (symbolicEval 0 1 f3Op f3Seed)
  decide

#print axioms f3Certificate
#print axioms f3_permanently_protected


/-- The minimized 26-state G table, independently reconstructed from the
    Rust compositional recognizer. The theorem below concerns this literal
    table; correspondence to the high-level recognizer is a separate audit. -/
def gTable : Array (Array (Fin 26)) := #[
  #[2, 4, 6, 3, 4, 7, 11, 16, 16, 16, 16, 21, 16, 4, 16, 16, 16, 16, 4, 16, 16, 21, 16, 16, 16, 4],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 1, 5, 3, 4, 5, 12, 17, 8, 14, 10, 22, 12, 13, 14, 23, 24, 17, 18, 14, 20, 24, 22, 23, 24, 1],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[5, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[10, 1, 8, 3, 13, 8, 8, 8, 8, 14, 8, 8, 8, 13, 14, 14, 8, 8, 18, 14, 8, 8, 8, 14, 8, 1],
  #[15, 1, 9, 3, 18, 9, 9, 9, 9, 9, 9, 9, 9, 18, 9, 9, 9, 9, 18, 9, 9, 9, 9, 9, 9, 1],
  #[14, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 3, 14, 3, 3, 19, 14, 19, 19, 19, 19, 14, 19, 3, 19, 19, 19, 19, 3, 19, 19, 14, 19, 19, 19, 3],
  #[8, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[20, 1, 8, 3, 1, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 1],
  #[10, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[1, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 1, 1, 3, 3, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3],
  #[14, 3, 14, 3, 3, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[8, 3, 14, 3, 3, 19, 14, 19, 19, 19, 19, 14, 19, 3, 19, 19, 19, 19, 3, 19, 19, 14, 19, 19, 19, 3],
  #[9, 1, 9, 3, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1, 9, 9, 9, 9, 1, 9, 9, 9, 9, 9, 9, 1],
  #[23, 1, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[19, 25, 19, 3, 25, 19, 19, 19, 19, 19, 19, 19, 19, 25, 19, 19, 19, 19, 25, 19, 19, 19, 19, 19, 19, 25],
  #[14, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 1, 14, 3, 1, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 1],
  #[20, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[8, 3, 14, 3, 3, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 1, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[25, 25, 25, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]
]
def gOp (x y : Fin 26) : Fin 26 := (gTable[x.val]!)[y.val]!
abbrev gAccept (x : Fin 26) : Prop := (67108855 : Nat).testBit x.val = true

def exclusionTable : Array (Array (Fin 60)) := #[
  #[2, 4, 6, 3, 9, 12, 17, 9, 22, 9, 9, 23, 25, 29, 30, 30, 25, 34, 25, 25, 9, 30, 25, 30, 42, 25, 25, 25, 9, 29, 30, 30, 25, 25, 34, 25, 25, 30, 25, 30, 30, 29, 25, 25, 25, 30, 29, 30, 29, 30, 51, 54, 9, 57, 9, 29, 57, 57, 9, 54],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 7, 8, 3, 10, 8, 19, 7, 8, 10, 10, 11, 27, 13, 14, 21, 32, 35, 18, 19, 20, 21, 27, 40, 43, 44, 36, 27, 28, 29, 47, 21, 32, 33, 44, 35, 36, 37, 43, 45, 40, 41, 44, 43, 44, 45, 46, 47, 13, 49, 52, 10, 7, 53, 10, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 55, 13, 3, 13, 13, 3, 3, 13, 55],
  #[16, 7, 18, 3, 20, 18, 18, 7, 18, 20, 20, 14, 18, 13, 14, 21, 18, 18, 18, 18, 20, 21, 18, 14, 36, 18, 36, 18, 28, 46, 14, 21, 18, 18, 18, 18, 36, 14, 36, 21, 14, 41, 18, 36, 18, 21, 46, 14, 13, 14, 7, 20, 7, 53, 20, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[24, 7, 26, 3, 28, 26, 26, 7, 26, 28, 28, 15, 26, 13, 15, 15, 26, 26, 26, 26, 28, 15, 26, 15, 26, 26, 26, 26, 28, 41, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 41, 26, 26, 26, 15, 41, 15, 13, 15, 7, 28, 7, 53, 28, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 53, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[33, 7, 18, 3, 7, 36, 36, 7, 36, 7, 7, 21, 36, 13, 21, 21, 36, 36, 36, 36, 7, 21, 36, 21, 36, 36, 36, 36, 7, 13, 21, 21, 36, 36, 36, 36, 36, 21, 36, 21, 21, 13, 36, 36, 36, 21, 13, 21, 13, 21, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[37, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 13, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 3, 13, 13, 3, 13, 3, 13, 3, 13, 13, 3, 3, 3, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 13, 3, 3, 13, 3, 3, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[38, 7, 26, 3, 28, 26, 26, 7, 26, 28, 28, 15, 26, 13, 15, 15, 26, 26, 26, 26, 28, 15, 26, 15, 26, 26, 26, 26, 28, 41, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 41, 26, 26, 26, 15, 41, 15, 13, 15, 7, 28, 7, 53, 28, 13, 53, 53, 7, 7],
  #[39, 13, 15, 3, 41, 15, 15, 13, 15, 41, 41, 15, 15, 13, 15, 15, 15, 15, 15, 15, 41, 15, 15, 15, 15, 15, 15, 15, 41, 41, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 41, 15, 15, 15, 15, 41, 15, 13, 15, 13, 41, 13, 3, 41, 13, 3, 3, 13, 13],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[26, 7, 26, 3, 7, 26, 26, 7, 26, 7, 7, 15, 26, 13, 15, 15, 26, 26, 26, 26, 7, 15, 26, 15, 26, 26, 26, 26, 7, 13, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 13, 26, 26, 26, 15, 13, 15, 13, 15, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[21, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[45, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[15, 13, 15, 3, 13, 15, 15, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[31, 48, 31, 3, 48, 31, 31, 48, 31, 48, 48, 31, 31, 48, 31, 31, 31, 31, 31, 31, 48, 31, 31, 31, 31, 31, 31, 31, 48, 48, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 48, 31, 31, 31, 31, 48, 31, 48, 31, 48, 48, 48, 3, 48, 48, 3, 3, 48, 48],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[36, 7, 36, 3, 7, 36, 36, 7, 36, 7, 7, 21, 36, 13, 21, 21, 36, 36, 36, 36, 7, 21, 36, 21, 36, 36, 36, 36, 7, 13, 21, 21, 36, 36, 36, 36, 36, 21, 36, 21, 21, 13, 36, 36, 36, 21, 13, 21, 13, 21, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[49, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[21, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[45, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[26, 7, 26, 3, 50, 26, 26, 7, 26, 7, 7, 15, 26, 13, 15, 15, 26, 26, 26, 26, 7, 15, 26, 15, 26, 26, 26, 26, 7, 13, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 13, 26, 26, 26, 15, 13, 15, 13, 15, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[14, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[21, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[14, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[13, 3, 13, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 3, 13, 13, 3, 13, 3, 13, 3, 13, 13, 3, 3, 3, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 13, 3, 3, 13, 3, 3, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[48, 48, 48, 3, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 3, 48, 48, 3, 3, 48, 48],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 58, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 59, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3],
  #[56, 56, 56, 3, 56, 56, 56, 56, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56, 56, 56, 56, 3, 56, 3, 56, 56, 56, 56, 56, 3, 3, 3, 56, 56, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56, 56, 3, 3, 3, 3, 3, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56],
  #[53, 53, 53, 3, 53, 53, 53, 53, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53, 53, 53, 53, 3, 53, 3, 53, 53, 53, 53, 53, 3, 3, 3, 53, 53, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53, 53, 3, 3, 3, 3, 3, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3]
]
def exclusionOp (x y : Fin 60) : Fin 60 := (exclusionTable[x.val]!)[y.val]!
def exclusionGProjection : Array (Fin 26) := #[0, 1, 2, 3, 4, 5, 6, 1, 5, 4, 4, 5, 7, 1, 8, 9, 10, 11, 8, 12, 13, 14, 7, 7, 15, 16, 9, 17, 18, 4, 16, 19, 10, 20, 21, 22, 14, 10, 15, 15, 17, 18, 16, 23, 24, 23, 13, 24, 25, 20, 1, 4, 1, 3, 4, 1, 3, 3, 1, 1]
def exclusionProject (x : Fin 60) : Fin 26 := exclusionGProjection[x.val]!


/-- The product projection to the already verified F3 recurrence table. -/
def exclusionFProjection : Array (Fin 23) := #[0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 7, 3, 9, 3, 3, 3, 10, 8, 7, 7, 7, 3, 8, 3, 11, 8, 7, 7, 7, 3, 3, 3, 7, 7, 8, 7, 7, 3, 7, 3, 3, 3, 12, 7, 7, 3, 3, 3, 3, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
def exclusionProjectF (x : Fin 60) : Fin 23 := exclusionFProjection[x.val]!
abbrev f3Core (x : Fin 23) : Prop := (1638400 : Nat).testBit x.val = true

theorem symbolic_eval_hom {Q R : Type} (s h : Q) (op : Q → Q → Q)
    (s' h' : R) (op' : R → R → R) (f : Q → R)
    (hs : f s = s') (hh : f h = h')
    (hop : ∀ x y, f (op x y) = op' (f x) (f y)) (t : Template) :
    f (symbolicEval s h op t) = symbolicEval s' h' op' t := by
  induction t with
  | s => exact hs
  | hole i => exact hh
  | app l r il ir => simp only [symbolicEval, hop, il, ir]

theorem f3_core_closed (x y : Fin 23) :
    f3Rel x y → f3Core x → f3Core y := by
  revert x y
  decide

theorem f3_core_steps {t u : Template} (hs : SymbolicSteps t u)
    (ht : f3Core (symbolicEval 0 1 f3Op t)) :
    f3Core (symbolicEval 0 1 f3Op u) := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih =>
    have hr := certificate_step f3Certificate hstep
    change f3Rel (symbolicEval 0 1 f3Op _) (symbolicEval 0 1 f3Op _) at hr
    exact ih (f3_core_closed _ _ hr ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion_project_op (x y : Fin 60) :
    exclusionProject (exclusionOp x y) =
      gOp (exclusionProject x) (exclusionProject y) := by
  revert y
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion_project_f_op (x y : Fin 60) :
    exclusionProjectF (exclusionOp x y) =
      f3Op (exclusionProjectF x) (exclusionProjectF y) := by
  revert y
  fin_cases x <;> decide

theorem exclusion_project_eval (t : Template) :
    exclusionProject (symbolicEval 0 1 exclusionOp t) =
      symbolicEval 0 1 gOp t := by
  exact symbolic_eval_hom 0 1 exclusionOp 0 1 gOp exclusionProject
    (by decide) (by decide) exclusion_project_op t

theorem exclusion_project_f_eval (t : Template) :
    exclusionProjectF (symbolicEval 0 1 exclusionOp t) =
      symbolicEval 0 1 f3Op t := by
  exact symbolic_eval_hom 0 1 exclusionOp 0 1 f3Op exclusionProjectF
    (by decide) (by decide) exclusion_project_f_op t

theorem exclusion_disjoint (x : Fin 60) :
    f3Core (exclusionProjectF x) → ¬ gAccept (exclusionProject x) := by
  revert x
  decide

/-- F3 cannot reach the language of the literal minimized G table.
    The three-state F3 core is closed by the already checked relation;
    the synchronous product is used only for homomorphism checks. -/
theorem f3_no_g_table_descendant {u : Template} (hs : SymbolicSteps f3Seed u) :
    ¬ gAccept (symbolicEval 0 1 gOp u) := by
  have hseed : f3Core (symbolicEval 0 1 f3Op f3Seed) := by decide
  have hu := f3_core_steps hs hseed
  rw [← exclusion_project_f_eval u] at hu
  rw [← exclusion_project_eval u]
  exact exclusion_disjoint _ hu

#print axioms symbolic_eval_hom
#print axioms f3_core_closed
#print axioms f3_core_steps
#print axioms exclusion_project_op
#print axioms exclusion_project_f_op
#print axioms exclusion_project_eval
#print axioms exclusion_project_f_eval
#print axioms exclusion_disjoint
#print axioms f3_no_g_table_descendant


/- W2-AT: compositional G correspondence. The fixed normalization table
   and reconstructed head kernel are the same finite inputs as Rust.
   The head-kernel construction itself is a separate provenance obligation.
   No native_decide or unproved assumptions are used. -/
def gNormTable : Array (Array Nat) := #[
  #[ 1, 2, 3, 4, 5, 6, 6, 8, 5, 10, 5, 12, 5, 4, 5, 10, 5, 5, 5, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 21, 6, 6, 6, 21, 6 ],
  #[ 7, 9, 11, 13, 14, 5, 6, 15, 16, 15, 17, 11, 18, 13, 14, 15, 16, 17, 18, 19, 21, 21, 23, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37 ],
  #[ 19, 22, 24, 25, 25, 25, 25, 26, 25, 26, 25, 25, 25, 25, 25, 26, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 30, 31, 31, 31, 29, 29, 31, 31 ],
  #[ 27, 28, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 31, 31, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 9, 24, 29, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 32, 33, 29, 29, 29, 29, 29, 34, 29, 34, 29, 29, 29, 29, 29, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 15, 26, 29, 29, 30, 30, 30, 34, 30, 35, 30, 29, 30, 29, 30, 35, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 36, 37, 29, 29, 29, 29, 29, 35, 29, 35, 29, 29, 29, 29, 29, 35, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 19, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 37, 31, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 27, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 31, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 15, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 32, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 36, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 37, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 24, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 29, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 29, 29, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 29, 35, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 29, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 26, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 34, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 25, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ]
]
def gHeadFullTable : Array (Array (Fin 37)) := #[
  #[ 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4 ],
  #[ 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5 ],
  #[ 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6 ],
  #[ 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7 ],
  #[ 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9 ],
  #[ 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11 ],
  #[ 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 3, 3, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 10, 10, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19 ],
  #[ 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 12, 12, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6 ],
  #[ 22, 22, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24 ],
  #[ 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 17, 17, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27 ],
  #[ 28, 28, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 10, 10, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 20, 20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11 ],
  #[ 30, 30, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 22, 22, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 25, 25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 32, 32, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 17, 17, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ],
  #[ 28, 28, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 34, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 30, 30, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 32, 32, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 36, 36, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ],
  #[ 34, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 36, 36, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ]
]
def gHeadFullAcceptTable : Array Bool := #[ false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true ]
def gHeadSmallTable : Array (Array (Fin 6)) := #[
  #[ 1, 1, 3, 3, 3, 3 ],
  #[ 2, 2, 2, 2, 2, 2 ],
  #[ 2, 2, 4, 4, 4, 4 ],
  #[ 4, 4, 4, 4, 4, 4 ],
  #[ 2, 2, 5, 5, 5, 5 ],
  #[ 5, 5, 5, 5, 5, 5 ]
]
def gHeadSmallAcceptTable : Array Bool := #[ false, false, false, false, false, true ]
def gHeadProjectionTable : Array (Fin 6) := #[ 0, 1, 2, 2, 3, 2, 4, 4, 4, 4, 2, 4, 2, 5, 5, 2, 5, 2, 5, 4, 2, 5, 5, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5 ]
def gHeadFullOp (x y : Fin 37) : Fin 37 := (gHeadFullTable[x.val]!)[y.val]!
def gHeadFullAccept (x : Fin 37) : Bool := gHeadFullAcceptTable[x.val]!
def gHeadSmallOp (x y : Fin 6) : Fin 6 := (gHeadSmallTable[x.val]!)[y.val]!
def gHeadSmallAccept (x : Fin 6) : Bool := gHeadSmallAcceptTable[x.val]!
def gHeadProjection (x : Fin 37) : Fin 6 := gHeadProjectionTable[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadProjection_op (x y : Fin 37) :
    gHeadProjection (gHeadFullOp x y) =
      gHeadSmallOp (gHeadProjection x) (gHeadProjection y) := by
  revert y
  fin_cases x <;> decide

theorem gHeadProjection_accept (x : Fin 37) :
    gHeadFullAccept x = gHeadSmallAccept (gHeadProjection x) := by
  revert x
  decide

structure GSummary (H : Type) where
  pure : Bool
  mask : Nat
  head : H
  deriving Inhabited, DecidableEq

def gMaskIndices (m : Nat) : List Nat :=
  (List.range 38).filter (fun i => m.testBit i)

def gRawMaskJoin (xs ys : List Nat) : Nat :=
  xs.foldl (fun acc x => ys.foldl (fun acc' y =>
    let q := (gNormTable[x]!)[y]!
    if q < 38 then acc' ||| (2 ^ q) else acc') acc) 0

def gCombineWith {H : Type} (op : H → H → H) (accept : H → Bool)
    (raw : Nat) (l r : GSummary H) : GSummary H :=
  let p := l.pure && r.pure
  let m := if p || (raw != 0) || ((l.mask != 0) && (r.mask != 0) && accept l.head)
    then raw ||| 1073741824 else raw
  ⟨p, m, op l.head r.head⟩

def gFullCombine (l r : GSummary (Fin 37)) : GSummary (Fin 37) :=
  gCombineWith gHeadFullOp gHeadFullAccept
    (gRawMaskJoin (gMaskIndices l.mask) (gMaskIndices r.mask)) l r

def gSmallCombine (l r : GSummary (Fin 6)) : GSummary (Fin 6) :=
  gCombineWith gHeadSmallOp gHeadSmallAccept
    (gRawMaskJoin (gMaskIndices l.mask) (gMaskIndices r.mask)) l r

def gMapHead (x : GSummary (Fin 37)) : GSummary (Fin 6) :=
  ⟨x.pure, x.mask, gHeadProjection x.head⟩

theorem gMapHead_op (l r : GSummary (Fin 37)) :
    gMapHead (gFullCombine l r) = gSmallCombine (gMapHead l) (gMapHead r) := by
  simp [gMapHead, gFullCombine, gSmallCombine, gCombineWith,
    gHeadProjection_op, gHeadProjection_accept]

def gFullS : GSummary (Fin 37) := ⟨true, 1073741825, 0⟩
def gFullHole : GSummary (Fin 37) := ⟨false, 1073741824, 0⟩
def gSmallS : GSummary (Fin 6) := ⟨true, 1073741825, 0⟩
def gSmallHole : GSummary (Fin 6) := ⟨false, 1073741824, 0⟩

theorem gFullEval_project (t : Template) :
    gMapHead (symbolicEval gFullS gFullHole gFullCombine t) =
      symbolicEval gSmallS gSmallHole gSmallCombine t := by
  exact symbolic_eval_hom gFullS gFullHole gFullCombine
    gSmallS gSmallHole gSmallCombine gMapHead (by decide) (by decide) gMapHead_op t

/-- Factor the expensive normalization-mask join from the summary audit. -/
def gMaskTable : Array Nat := #[ 1073741825, 1073741824, 1073741890, 0, 1073741888, 1073741952, 1073741892, 1073742400, 1073742336, 1073742144, 1090519040, 1073774592, 1610612736, 1074266112, 1073741896, 1111490560, 1073743936, 1107296256, 1140850688, 1124073472, 1073742912, 1073774656, 18253611008, 1174405120, 35433480192, 5368709120, 1073741920, 10200547328, 1073807424, 18790481920, 1074790464, 1207959552, 1073741904, 1342177280, 1073750080, 1115684864, 1073745984, 69793218560, 139049566208, 1073872960, 35970351104, 1075839040, 3221225472, 3758096384, 1073758272, 138512695296, 1074004032 ]
def gMask (i : Fin 47) : Nat := gMaskTable[i.val]!
def gRawJoinTable : Array (Array Nat) := #[
  #[ 66, 64, 68, 0, 64, 320, 72, 1088, 1088, 96, 64, 1088, 64, 1048640, 80, 64, 4160, 64, 64, 64, 96, 1088, 64, 64, 64, 2097216, 64, 64, 96, 64, 64, 64, 96, 64, 80, 64, 96, 2097216, 64, 96, 64, 64, 64, 64, 96, 64, 96 ],
  #[ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741952, 1073741824, 1073742400, 0, 1073741888, 1073774592, 1073743936, 1073774656, 1073774592, 1073807424, 1090519040, 1073774592, 1610612736, 1074266112, 1073750080, 1115684864, 1073743936, 1107296256, 1140850688, 1124073472, 1073872960, 1073774656, 18253611008, 1174405120, 35433480192, 5368709120, 1073741920, 10200547328, 1073807424, 18790481920, 1075839040, 1207959552, 1073758272, 1342177280, 1073750080, 1115684864, 1074004032, 69793218560, 139049566208, 1073872960, 35970351104, 1075839040, 3221225472, 3758096384, 1073758272, 138512695296, 1074004032 ],
  #[ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073742336, 1073741824, 1090519040, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1074266112, 1073741824, 1111490560, 0, 1107296256, 1140850688, 1124073472, 1174405120, 1140850688, 1107296256, 1107296256, 1140850688, 1610612736, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1174405120, 1610612736, 1107296256, 1610612736, 3221225472, 1107296256, 3758096384, 1107296256, 1610612736, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 3221225472, 3758096384, 1107296256, 1610612736, 1107296256, 3221225472, 3758096384, 1107296256, 3221225472, 1107296256 ],
  #[ 1073774592, 1073741824, 1140850688, 0, 1073741824, 18253611008, 1610612736, 35433480192, 35433480192, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073774592, 1073741824, 1140850688, 0, 1073741824, 18253611008, 1610612736, 35433480192, 35433480192, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 5368709120, 1073741824, 10200547328, 0, 1610612736, 18253611008, 1610612736, 18790481920, 18253611008, 1610612736, 1610612736, 18253611008, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 18790481920, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1073774592, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 16777216, 0, 1610612736, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1207959552, 1073741824, 1342177280, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 35433480192, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1610612736, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1074266112, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 69793218560, 1073741824, 139049566208, 0, 1610612736, 35433480192, 1610612736, 35970351104, 35433480192, 1610612736, 1610612736, 35433480192, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 35970351104, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736 ],
  #[ 1073774592, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 536870912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 67108864, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 18253611008, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 5368709120, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 35433480192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1610612736, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 3221225472, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1207959552, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 1610612736, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1610612736, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 138512695296, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 33554432, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 69793218560, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1610612736, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741824, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 3221225472, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 138512695296, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ]
]
def gFastJoin (i j : Fin 47) : Nat := (gRawJoinTable[i.val]!)[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gFastJoin_correct (x y : Fin 47) :
    gFastJoin x y = gRawMaskJoin (gMaskIndices (gMask x)) (gMaskIndices (gMask y)) := by
  revert y
  fin_cases x <;> decide

def gSummaryData : Array (Bool × Fin 47 × Fin 6) := #[ (true, 0, 0), (false, 1, 0), (true, 2, 1), (false, 3, 1), (false, 4, 1), (true, 5, 2), (true, 6, 1), (false, 1, 2), (true, 7, 2), (false, 3, 2), (false, 4, 2), (true, 8, 2), (true, 9, 3), (false, 3, 3), (true, 10, 2), (true, 11, 2), (true, 12, 4), (true, 13, 2), (true, 14, 1), (true, 15, 2), (true, 16, 2), (false, 17, 2), (true, 18, 2), (true, 12, 2), (true, 19, 2), (false, 4, 3), (false, 3, 4), (false, 1, 4), (true, 20, 3), (true, 21, 2), (true, 22, 4), (true, 23, 2), (true, 24, 4), (true, 25, 4), (true, 26, 3), (true, 27, 4), (true, 28, 2), (false, 12, 4), (true, 1, 4), (true, 17, 2), (true, 29, 4), (true, 1, 2), (true, 4, 3), (true, 1, 5), (false, 3, 5), (true, 30, 3), (true, 31, 2), (true, 32, 1), (true, 33, 2), (true, 34, 2), (true, 24, 2), (true, 35, 2), (true, 36, 3), (true, 37, 4), (true, 38, 4), (true, 39, 2), (true, 40, 4), (true, 22, 2), (true, 41, 3), (true, 25, 2), (true, 42, 2), (true, 26, 2), (true, 27, 2), (true, 43, 2), (false, 12, 2), (true, 29, 2), (true, 4, 2), (false, 1, 5), (true, 41, 2), (true, 26, 1), (true, 44, 2), (true, 32, 3), (true, 45, 4), (true, 42, 4), (true, 46, 2), (true, 37, 2), (true, 38, 2), (true, 40, 2), (true, 4, 1), (true, 45, 2) ]
def gSummaryMaskId (x : Fin 80) : Fin 47 := gSummaryData[x.val]!.2.1
def gSummaryValue (x : Fin 80) : GSummary (Fin 6) :=
  let v := gSummaryData[x.val]!
  ⟨v.1, gMask v.2.1, v.2.2⟩
def gSummaryTable : Array (Array (Fin 80)) := #[
  #[ 2, 4, 6, 3, 4, 12, 18, 25, 28, 13, 25, 28, 34, 13, 42, 28, 42, 45, 47, 42, 52, 25, 42, 42, 42, 25, 13, 25, 34, 28, 42, 42, 42, 58, 42, 42, 34, 25, 42, 42, 42, 42, 42, 42, 13, 42, 42, 69, 42, 71, 42, 42, 34, 58, 42, 34, 42, 42, 42, 58, 42, 42, 42, 42, 25, 42, 42, 25, 42, 78, 34, 34, 42, 42, 34, 58, 42, 42, 78, 42 ],
  #[ 3, 3, 3, 3, 3, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13 ],
  #[ 5, 7, 8, 9, 10, 15, 20, 7, 29, 9, 10, 15, 36, 9, 14, 15, 23, 17, 49, 51, 20, 21, 22, 23, 24, 10, 9, 7, 55, 29, 57, 31, 50, 59, 61, 62, 36, 64, 41, 39, 65, 41, 66, 41, 9, 68, 46, 70, 48, 49, 50, 51, 74, 75, 76, 55, 77, 57, 68, 59, 60, 61, 62, 63, 64, 65, 66, 7, 68, 61, 70, 70, 79, 60, 74, 75, 76, 77, 66, 79 ],
  #[ 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9 ],
  #[ 7, 7, 7, 9, 7, 7, 7, 7, 7, 9, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7 ],
  #[ 11, 7, 14, 9, 7, 16, 23, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 17, 7, 19, 9, 21, 22, 24, 7, 31, 9, 21, 22, 39, 9, 39, 22, 23, 39, 39, 39, 39, 21, 39, 23, 39, 21, 9, 7, 39, 31, 23, 39, 23, 60, 39, 63, 39, 64, 41, 39, 23, 41, 39, 41, 9, 39, 39, 39, 39, 39, 23, 39, 39, 60, 63, 39, 23, 23, 39, 60, 60, 39, 63, 63, 64, 23, 39, 7, 39, 39, 39, 39, 60, 60, 39, 60, 63, 23, 39, 60 ],
  #[ 9, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 15, 7, 22, 9, 7, 30, 23, 27, 32, 26, 27, 32, 38, 26, 38, 32, 38, 38, 23, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 32, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 9, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 7, 7, 7, 9, 7, 27, 7, 27, 27, 26, 27, 27, 27, 26, 27, 27, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 27, 7, 27 ],
  #[ 15, 7, 22, 9, 7, 30, 23, 27, 32, 26, 27, 32, 38, 26, 38, 32, 38, 38, 23, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 32, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 33, 27, 35, 26, 37, 30, 16, 27, 40, 26, 37, 30, 16, 26, 16, 30, 16, 16, 16, 16, 16, 37, 16, 16, 16, 37, 26, 27, 16, 40, 16, 16, 16, 16, 16, 16, 16, 37, 38, 16, 16, 38, 16, 38, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 37, 16, 16, 27, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 15, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 14, 9, 23, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 46, 7, 48, 9, 7, 23, 23, 7, 23, 9, 7, 23, 41, 9, 41, 23, 41, 23, 23, 41, 23, 7, 41, 41, 41, 7, 9, 7, 41, 23, 41, 41, 41, 23, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 23, 41, 41, 41, 23, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41 ],
  #[ 23, 9, 50, 9, 7, 16, 41, 26, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 16, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 17, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 7, 9, 7, 27, 7, 26, 27, 26, 27, 27, 27, 26, 26, 27, 26, 26, 7, 26, 27, 26, 26, 26, 26, 27, 26, 26, 27, 27, 26, 26, 26, 26, 27, 26, 27, 26, 26, 26, 26, 26, 27, 26, 26, 27, 26, 7, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 26, 26, 27, 26, 27, 7, 27, 27, 26, 26, 27, 26, 26, 26, 7, 26 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 27, 27, 27, 26, 27, 27, 27, 27, 27, 26, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27 ],
  #[ 9, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 9, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 53, 27, 54, 26, 37, 32, 16, 27, 56, 26, 37, 32, 16, 26, 16, 32, 16, 16, 16, 16, 16, 37, 16, 16, 16, 37, 26, 27, 16, 56, 16, 16, 16, 16, 16, 16, 16, 37, 38, 16, 16, 38, 16, 38, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 37, 16, 16, 27, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 15, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 50, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 22, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 16, 27, 38, 26, 27, 38, 38, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 57, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 59, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 50, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 38, 27, 38, 26, 27, 38, 38, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 43, 67, 43, 44, 67, 43, 43, 67, 43, 44, 67, 43, 43, 44, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 43, 67, 44, 67, 43, 43, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 67, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43 ],
  #[ 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44 ],
  #[ 16, 27, 16, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 60, 7, 60, 9, 7, 23, 23, 7, 23, 9, 7, 23, 41, 9, 41, 23, 41, 23, 23, 41, 23, 7, 41, 41, 41, 7, 9, 7, 41, 23, 41, 41, 41, 23, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 23, 41, 41, 41, 23, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41 ],
  #[ 41, 9, 23, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 46, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 23, 9, 7, 16, 41, 26, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 16, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 72, 27, 73, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 16, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 16, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 16, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38 ],
  #[ 39, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 75, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 50, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 16, 27, 16, 26, 27, 16, 38, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 22, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 7, 41, 9, 7, 38, 41, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 57, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 50, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 7, 41, 9, 7, 38, 41, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 67, 67, 67, 44, 67, 67, 67, 67, 67, 44, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67 ],
  #[ 23, 7, 23, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 7, 41, 9, 7, 41, 41, 7, 41, 9, 7, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 7, 9, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41 ],
  #[ 60, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 73, 27, 73, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 16, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 16, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 16, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 79, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 39, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 7, 41, 9, 7, 41, 41, 7, 41, 9, 7, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 7, 9, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ]
]
def gSummaryOp (x y : Fin 80) : Fin 80 := (gSummaryTable[x.val]!)[y.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummaryOp_checked (x y : Fin 80) :
    gSummaryValue (gSummaryOp x y) =
      gCombineWith gHeadSmallOp gHeadSmallAccept
        (gFastJoin (gSummaryMaskId x) (gSummaryMaskId y))
        (gSummaryValue x) (gSummaryValue y) := by
  revert y
  fin_cases x <;> decide

theorem gSummaryOp_hom (x y : Fin 80) :
    gSummaryValue (gSummaryOp x y) =
      gSmallCombine (gSummaryValue x) (gSummaryValue y) := by
  rw [gSummaryOp_checked, gFastJoin_correct] <;> rfl

theorem gSummary_eval (t : Template) :
    gSummaryValue (symbolicEval 0 1 gSummaryOp t) =
      symbolicEval gSmallS gSmallHole gSmallCombine t := by
  exact symbolic_eval_hom 0 1 gSummaryOp gSmallS gSmallHole gSmallCombine
    gSummaryValue (by decide) (by decide) gSummaryOp_hom t

def gSummaryProjectionTable : Array (Fin 26) := #[ 0, 1, 2, 3, 4, 5, 6, 1, 5, 3, 4, 5, 7, 3, 8, 5, 9, 10, 11, 8, 12, 13, 8, 14, 8, 4, 3, 1, 7, 5, 9, 8, 9, 15, 16, 9, 17, 18, 9, 8, 9, 14, 16, 19, 3, 16, 20, 21, 8, 22, 14, 8, 16, 15, 9, 17, 9, 14, 16, 23, 14, 24, 14, 14, 18, 14, 24, 25, 24, 21, 24, 16, 9, 9, 24, 23, 14, 14, 21, 14 ]
def gSummaryProjection (x : Fin 80) : Fin 26 := gSummaryProjectionTable[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummaryProjection_op (x y : Fin 80) :
    gSummaryProjection (gSummaryOp x y) =
      gOp (gSummaryProjection x) (gSummaryProjection y) := by
  revert y
  fin_cases x <;> decide

theorem gSummaryProjection_eval (t : Template) :
    gSummaryProjection (symbolicEval 0 1 gSummaryOp t) = symbolicEval 0 1 gOp t := by
  exact symbolic_eval_hom 0 1 gSummaryOp 0 1 gOp gSummaryProjection
    (by decide) (by decide) gSummaryProjection_op t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummary_accept (x : Fin 80) :
    (gSummaryValue x).mask ≠ 0 ↔ gAccept (gSummaryProjection x) := by
  fin_cases x <;> decide

/-- Exact language equivalence with the compositional G calculation using
    the specified fixed normalization and head-kernel tables. -/
theorem g_high_level_correspondence (t : Template) :
    (symbolicEval gFullS gFullHole gFullCombine t).mask ≠ 0 ↔
      gAccept (symbolicEval 0 1 gOp t) := by
  rw [← gSummaryProjection_eval t, ← gSummary_accept, gSummary_eval,
    ← gFullEval_project t] <;> rfl

theorem f3_no_g_compositional_descendant {u : Template} (hs : SymbolicSteps f3Seed u) :
    ¬ ((symbolicEval gFullS gFullHole gFullCombine u).mask ≠ 0) := by
  intro h
  exact f3_no_g_table_descendant hs ((g_high_level_correspondence u).mp h)

#print axioms gHeadProjection_op
#print axioms gHeadProjection_accept
#print axioms gMapHead_op
#print axioms gFullEval_project
#print axioms gFastJoin_correct
#print axioms gSummaryOp_checked
#print axioms gSummaryOp_hom
#print axioms gSummary_eval
#print axioms gSummaryProjection_op
#print axioms gSummaryProjection_eval
#print axioms gSummary_accept
#print axioms g_high_level_correspondence
#print axioms f3_no_g_compositional_descendant


/- W2-AY: head-shape correspondence and greatest forward-closed head kernel.
   The finite relation supplies sound closure; explicit witnesses establish maximality. -/
structure GHeadShape where
  q : Bool
  arity : Nat
  bits : Nat
  qq : Bool
  hasPrefix : Bool
  deriving Inhabited, DecidableEq

def gHeadShapeOp (l r : GHeadShape) : GHeadShape :=
  ⟨(decide (l.arity > 0)) || l.q || r.q,
    min (l.arity + 1) 3,
    if l.arity < 3 then l.bits ||| (if r.q then 2 ^ l.arity else 0) else l.bits,
    l.q && r.q, l.hasPrefix || (l.qq && r.q)⟩

def gHeadShapeData : Array GHeadShape := #[
  ⟨false, 0, 0, false, false⟩,
  ⟨false, 1, 0, false, false⟩,
  ⟨true, 2, 0, false, false⟩,
  ⟨true, 3, 0, false, false⟩,
  ⟨true, 1, 1, false, false⟩,
  ⟨true, 2, 2, false, false⟩,
  ⟨true, 3, 4, true, false⟩,
  ⟨true, 3, 0, true, false⟩,
  ⟨true, 2, 1, false, false⟩,
  ⟨true, 2, 3, true, false⟩,
  ⟨true, 3, 2, false, false⟩,
  ⟨true, 3, 6, true, false⟩,
  ⟨true, 3, 4, false, false⟩,
  ⟨true, 3, 4, true, true⟩,
  ⟨true, 3, 0, true, true⟩,
  ⟨true, 3, 1, false, false⟩,
  ⟨true, 3, 5, true, false⟩,
  ⟨true, 3, 3, false, false⟩,
  ⟨true, 3, 7, true, true⟩,
  ⟨true, 3, 2, true, false⟩,
  ⟨true, 3, 6, false, false⟩,
  ⟨true, 3, 6, true, true⟩,
  ⟨true, 3, 4, false, true⟩,
  ⟨true, 3, 0, false, true⟩,
  ⟨true, 3, 1, true, false⟩,
  ⟨true, 3, 5, false, false⟩,
  ⟨true, 3, 5, true, true⟩,
  ⟨true, 3, 3, true, false⟩,
  ⟨true, 3, 7, false, true⟩,
  ⟨true, 3, 2, true, true⟩,
  ⟨true, 3, 6, false, true⟩,
  ⟨true, 3, 1, true, true⟩,
  ⟨true, 3, 5, false, true⟩,
  ⟨true, 3, 3, true, true⟩,
  ⟨true, 3, 2, false, true⟩,
  ⟨true, 3, 1, false, true⟩,
  ⟨true, 3, 3, false, true⟩
]
def gHeadShape (x : Fin 37) : GHeadShape := gHeadShapeData[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadShape_op (x y : Fin 37) :
    gHeadShape (gHeadFullOp x y) = gHeadShapeOp (gHeadShape x) (gHeadShape y) := by
  revert y
  fin_cases x <;> decide

theorem gHeadShape_eval (t : Term) :
    gHeadShape (eval 0 gHeadFullOp t) =
      eval ⟨false, 0, 0, false, false⟩ gHeadShapeOp t := by
  induction t with
  | s => decide
  | app l r il ir => simp only [eval, gHeadShape_op, il, ir]

/-- Sound contextual relation on the verified six-state quotient.
    The 37-state maximality proof below still uses concrete witnesses. -/
def gHeadRelMasks : Array Nat := #[0, 0, 52, 8, 48, 32]
abbrev gHeadRel (x y : Fin 6) : Prop := (gHeadRelMasks[x.val]!).testBit y.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_root (x y z : Fin 6) :
    gHeadRel (gHeadSmallOp (gHeadSmallOp (gHeadSmallOp 0 x) y) z)
      (gHeadSmallOp (gHeadSmallOp x z) (gHeadSmallOp y z)) := by
  revert y z
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_left (x y z : Fin 6) :
    gHeadRel x y → gHeadRel (gHeadSmallOp x z) (gHeadSmallOp y z) := by
  revert y z
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_right (x y z : Fin 6) :
    gHeadRel x y → gHeadRel (gHeadSmallOp z x) (gHeadSmallOp z y) := by
  revert y z
  fin_cases x <;> decide

theorem gHeadRel_sound {x y : Fin 37} (h : StateStep 0 gHeadFullOp x y) :
    gHeadRel (gHeadProjection x) (gHeadProjection y) := by
  have hzero : gHeadProjection 0 = 0 := by decide
  induction h with
  | root a b c =>
      simp only [gHeadProjection_op, hzero]
      exact gHeadRel_root _ _ _
  | left t _ ih =>
      simp only [gHeadProjection_op]
      exact gHeadRel_left _ _ _ ih
  | right t _ ih =>
      simp only [gHeadProjection_op]
      exact gHeadRel_right _ _ _ ih

theorem gHeadRel_accept (x y : Fin 6) :
    gHeadRel x y → gHeadSmallAccept x = true → gHeadSmallAccept y = true := by
  revert y
  fin_cases x <;> decide

theorem gHeadKernel_closed (x y : Fin 37) :
    StateStep 0 gHeadFullOp x y → gHeadFullAccept x = true →
      gHeadFullAccept y = true := by
  intro h
  rw [gHeadProjection_accept x, gHeadProjection_accept y]
  exact gHeadRel_accept _ _ (gHeadRel_sound h)

set_option maxRecDepth 100000 in
theorem gHeadKernel_arity (x : Fin 37) :
    gHeadFullAccept x = true → 3 ≤ (gHeadShape x).arity := by
  fin_cases x <;> decide

theorem gHeadWitness_3_2 : StateStep 0 gHeadFullOp 3 2 := by
  exact StateStep.root Term.s Term.s Term.s

theorem gHeadWitness_6_9 : StateStep 0 gHeadFullOp 6 9 := by
  exact StateStep.root Term.s Term.s (Term.app (Term.app Term.s Term.s) Term.s)

theorem gHeadWitness_7_6 : StateStep 0 gHeadFullOp 7 6 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_3_2

theorem gHeadWitness_10_5 : StateStep 0 gHeadFullOp 10 5 := by
  exact StateStep.root Term.s (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_11_9 : StateStep 0 gHeadFullOp 11 9 := by
  exact StateStep.root Term.s (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s)

theorem gHeadWitness_12_17 : StateStep 0 gHeadFullOp 12 17 := by
  exact StateStep.left Term.s gHeadWitness_6_9

theorem gHeadWitness_15_3 : StateStep 0 gHeadFullOp 15 3 := by
  exact StateStep.root (Term.app (Term.app Term.s Term.s) Term.s) Term.s Term.s

theorem gHeadWitness_17_6 : StateStep 0 gHeadFullOp 17 6 := by
  exact StateStep.root (Term.app (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s)) (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_19_11 : StateStep 0 gHeadFullOp 19 11 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_10_5

theorem gHeadWitness_20_17 : StateStep 0 gHeadFullOp 20 17 := by
  exact StateStep.left Term.s gHeadWitness_11_9

theorem gHeadWitness_24_7 : StateStep 0 gHeadFullOp 24 7 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_15_3

theorem gHeadWitness_17_7 : StateStep 0 gHeadFullOp 17 7 := by
  exact StateStep.root (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_17_3 : StateStep 0 gHeadFullOp 17 3 := by
  exact StateStep.left Term.s gHeadWitness_17_7

theorem gHeadWitness_27_7 : StateStep 0 gHeadFullOp 27 7 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_17_3

/- Every forward-closed predicate avoiding arity below three is
    contained in the fixed head kernel. This proves maximality without
    needing exactness of every abstract contextual edge. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadKernel_greatest (P : Fin 37 → Prop)
    (hClosed : ∀ x y, StateStep 0 gHeadFullOp x y → P x → P y)
    (hAvoid : ∀ x, P x → 3 ≤ (gHeadShape x).arity)
    (x : Fin 37) (hx : P x) : gHeadFullAccept x = true := by
  fin_cases x
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (0 : Fin 37)).arity) (hAvoid 0 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (1 : Fin 37)).arity) (hAvoid 1 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 hx))
  · have h0 : P 2 := hClosed 3 2 gHeadWitness_3_2 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 h0))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (4 : Fin 37)).arity) (hAvoid 4 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (5 : Fin 37)).arity) (hAvoid 5 hx))
  · have h0 : P 9 := hClosed 6 9 gHeadWitness_6_9 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h0))
  · have h0 : P 6 := hClosed 7 6 gHeadWitness_7_6 hx
    have h1 : P 9 := hClosed 6 9 gHeadWitness_6_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (8 : Fin 37)).arity) (hAvoid 8 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 hx))
  · have h0 : P 5 := hClosed 10 5 gHeadWitness_10_5 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (5 : Fin 37)).arity) (hAvoid 5 h0))
  · have h0 : P 9 := hClosed 11 9 gHeadWitness_11_9 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h0))
  · have h0 : P 17 := hClosed 12 17 gHeadWitness_12_17 hx
    have h1 : P 6 := hClosed 17 6 gHeadWitness_17_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · have h0 : P 3 := hClosed 15 3 gHeadWitness_15_3 hx
    have h1 : P 2 := hClosed 3 2 gHeadWitness_3_2 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 h1))
  · decide
  · have h0 : P 6 := hClosed 17 6 gHeadWitness_17_6 hx
    have h1 : P 9 := hClosed 6 9 gHeadWitness_6_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · decide
  · have h0 : P 11 := hClosed 19 11 gHeadWitness_19_11 hx
    have h1 : P 9 := hClosed 11 9 gHeadWitness_11_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · have h0 : P 17 := hClosed 20 17 gHeadWitness_20_17 hx
    have h1 : P 6 := hClosed 17 6 gHeadWitness_17_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · decide
  · have h0 : P 7 := hClosed 24 7 gHeadWitness_24_7 hx
    have h1 : P 6 := hClosed 7 6 gHeadWitness_7_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · have h0 : P 7 := hClosed 27 7 gHeadWitness_27_7 hx
    have h1 : P 6 := hClosed 7 6 gHeadWitness_7_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

#print axioms gHeadShape_op
#print axioms gHeadShape_eval
#print axioms gHeadRel_root
#print axioms gHeadRel_left
#print axioms gHeadRel_right
#print axioms gHeadRel_sound
#print axioms gHeadRel_accept
#print axioms gHeadKernel_closed
#print axioms gHeadKernel_arity
#print axioms gHeadWitness_3_2
#print axioms gHeadWitness_6_9
#print axioms gHeadWitness_7_6
#print axioms gHeadWitness_10_5
#print axioms gHeadWitness_11_9
#print axioms gHeadWitness_12_17
#print axioms gHeadWitness_15_3
#print axioms gHeadWitness_17_6
#print axioms gHeadWitness_19_11
#print axioms gHeadWitness_20_17
#print axioms gHeadWitness_24_7
#print axioms gHeadWitness_17_7
#print axioms gHeadWitness_17_3
#print axioms gHeadWitness_27_7
#print axioms gHeadKernel_greatest


/- W2-BH: exact finite head-first factorization of symbolic reachability. -/
theorem head_steps_trans {a b c : Template}
    (h : HeadSteps a b) (k : HeadSteps b c) : HeadSteps a c := by
  induction h with
  | refl t => exact k
  | next hs ht ih => exact HeadSteps.next hs (ih k)

theorem head_steps_sequential {a b : Template}
    (h : HeadSteps a b) : SymbolicSteps a b := by
  induction h with
  | refl t => exact SymbolicSteps.refl t
  | next hs ht ih => exact SymbolicSteps.next (head_step_symbolic hs) ih

/-- A finite head path can be pulled back through one pointwise parallel
    spine reduction, potentially requiring extra head contractions. -/
theorem spine_parallel_pull_head {u w : Template}
    (h : HeadSteps u w) {v : Template} (hp : SpineParallel v u) :
    ∃ v', HeadSteps v v' ∧ SpineParallel v' w := by
  induction h generalizing v with
  | refl t => exact ⟨v, HeadSteps.refl v, hp⟩
  | next hs ht ih =>
    obtain ⟨q, hq, hpar⟩ := spine_parallel_head hs hp
    obtain ⟨r, hr, hsp⟩ := parallel_head_factor hpar
    obtain ⟨v', hv', hfin⟩ := ih hsp
    exact ⟨v', HeadSteps.next hq (head_steps_trans hr hv'), hfin⟩

inductive SpineSteps : Template → Template → Prop where
  | s : SpineSteps .s .s
  | hole (i : ℕ) : SpineSteps (.hole i) (.hole i)
  | append {a b r q : Template} : SpineSteps a b → SymbolicSteps r q →
      SpineSteps (.app a r) (.app b q)

theorem spine_steps_refl (t : Template) : SpineSteps t t := by
  induction t with
  | s => exact SpineSteps.s
  | hole i => exact SpineSteps.hole i
  | app l r il ir => exact SpineSteps.append il (SymbolicSteps.refl r)

theorem spine_parallel_spine_steps {a b : Template} (h : SpineParallel a b) :
    SpineSteps a b := by
  induction h with
  | s => exact SpineSteps.s
  | hole i => exact SpineSteps.hole i
  | append hl hr ih => exact SpineSteps.append ih (parallel_sequential hr)

theorem spine_steps_trans {a b c : Template}
    (h : SpineSteps a b) (k : SpineSteps b c) : SpineSteps a c := by
  induction h generalizing c with
  | s => cases k; exact SpineSteps.s
  | hole i => cases k; exact SpineSteps.hole i
  | append hl hr ih =>
    cases k with
    | append kl kr => exact SpineSteps.append (ih kl) (symbolic_steps_trans hr kr)

theorem spine_steps_sequential {a b : Template} (h : SpineSteps a b) :
    SymbolicSteps a b := by
  induction h with
  | s => exact SymbolicSteps.refl _
  | hole i => exact SymbolicSteps.refl _
  | append hl hr ih =>
    exact symbolic_steps_trans (symbolic_steps_left ih _) (symbolic_steps_right _ hr)

/-- Head-first factorization for arbitrary finite symbolic reduction,
    not only for one parallel round. -/
theorem symbolic_steps_head_factor {t u : Template} (h : SymbolicSteps t u) :
    ∃ v, HeadSteps t v ∧ SpineSteps v u := by
  induction h with
  | refl t => exact ⟨t, HeadSteps.refl t, spine_steps_refl t⟩
  | next hs ht ih =>
    obtain ⟨w, hw, htail⟩ := ih
    obtain ⟨v, hv, hsp⟩ := parallel_head_factor (symbolic_step_parallel hs)
    obtain ⟨q, hq, hsp'⟩ := spine_parallel_pull_head hw hsp
    exact ⟨q, head_steps_trans hv hq,
      spine_steps_trans (spine_parallel_spine_steps hsp') htail⟩

theorem symbolic_steps_iff_head_factor (t u : Template) :
    SymbolicSteps t u ↔ ∃ v, HeadSteps t v ∧ SpineSteps v u := by
  constructor
  · exact symbolic_steps_head_factor
  · rintro ⟨v, hh, hs⟩
    exact symbolic_steps_trans (head_steps_sequential hh) (spine_steps_sequential hs)

#print axioms head_steps_trans
#print axioms head_steps_sequential
#print axioms spine_parallel_pull_head
#print axioms spine_steps_refl
#print axioms spine_parallel_spine_steps
#print axioms spine_steps_trans
#print axioms spine_steps_sequential
#print axioms symbolic_steps_head_factor
#print axioms symbolic_steps_iff_head_factor


/-- Finite observation certificates need only sound head/argument relations,
    not full contextual forward closure. -/
structure ObservationCertificate (Q : Type) where
  s0 : Q
  h0 : Q
  op : Q → Q → Q
  headRel : Q → Q → Prop
  argRel : Q → Q → Prop
  bad : Q → Prop
  accept : Q → Prop
  root : ∀ x y z, headRel (op (op (op s0 x) y) z) (op (op x z) (op y z))
  headLeft : ∀ a b r, headRel a b → headRel (op a r) (op b r)
  argLast : ∀ l r, argRel (op l r) r
  argEarlier : ∀ l a r, argRel l a → argRel (op l r) a
  applied : ∀ r, bad (op h0 r)
  badLeft : ∀ l r, bad l → bad (op l r)
  headClosed : ∀ a b, headRel a b → accept a → accept b
  argClosed : ∀ a b, argRel a b → accept a → accept b
  disjoint : ∀ a, accept a → ¬ bad a

def ObservationCertificate.eval {Q : Type} (c : ObservationCertificate Q)
    (t : Template) : Q := symbolicEval c.s0 c.h0 c.op t

theorem observation_certificate_head {Q : Type} (c : ObservationCertificate Q)
    {t u : Template} (hs : HeadStep t u) : c.headRel (c.eval t) (c.eval u) := by
  induction hs with
  | root x y z => exact c.root (c.eval x) (c.eval y) (c.eval z)
  | left r hs ih => exact c.headLeft _ _ (c.eval r) ih

theorem observation_certificate_arg {Q : Type} (c : ObservationCertificate Q)
    {t a : Template} (hs : SpineArgument t a) : c.argRel (c.eval t) (c.eval a) := by
  induction hs with
  | last l r => exact c.argLast (c.eval l) (c.eval r)
  | earlier r hs ih => exact c.argEarlier _ _ (c.eval r) ih

theorem observation_certificate_bad {Q : Type} (c : ObservationCertificate Q)
    {t : Template} (hs : BadHead t) : c.bad (c.eval t) := by
  induction hs with
  | applied i r => exact c.applied (c.eval r)
  | more r hs ih => exact c.badLeft _ (c.eval r) ih

theorem observation_certificate_closed {Q : Type} (c : ObservationCertificate Q) :
    ObservationClosed (fun t => c.accept (c.eval t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hb
    exact c.disjoint _ ht (observation_certificate_bad c hb)
  · intro t u ht hs
    exact c.headClosed _ _ (observation_certificate_head c hs) ht
  · intro t a ht hs
    exact c.argClosed _ _ (observation_certificate_arg c hs) ht

theorem observation_certificate_sound {Q : Type} (c : ObservationCertificate Q)
    {t : Template} (ht : c.accept (c.eval t)) : PermanentlyProtected t :=
  (observation_safe_iff_permanently_protected t).mp
    ⟨_, observation_certificate_closed c, ht⟩

-- Minimized T14 R/A/E grammar (W2-BP), with exact finite observation masks.
def t14Table : Array (Array (Fin 11)) := #[
  #[2, 3, 5, 3, 4, 6, 4, 4, 4, 8, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[4, 3, 4, 3, 4, 4, 4, 8, 4, 8, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[4, 3, 4, 3, 4, 4, 4, 4, 4, 4, 3],
  #[4, 3, 4, 3, 4, 4, 4, 7, 4, 7, 3],
  #[4, 3, 4, 3, 4, 7, 4, 4, 4, 4, 3],
  #[4, 3, 4, 3, 4, 4, 4, 9, 4, 9, 3],
  #[4, 3, 4, 3, 4, 4, 4, 4, 4, 9, 3],
  #[4, 10, 4, 3, 4, 4, 4, 9, 4, 9, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 10]
]
def t14Op (x y : Fin 11) : Fin 11 := (t14Table[x.val]!)[y.val]!
def t14HeadMask : Array Nat := #[0, 0, 0, 1032, 528, 0, 0, 0, 0, 512, 1024]
def t14ArgMask : Array Nat := #[0, 0, 1, 2047, 1013, 4, 32, 676, 641, 677, 1703]
abbrev t14HeadRel (x y : Fin 11) : Prop := (t14HeadMask[x.val]!).testBit y.val = true
abbrev t14ArgRel (x y : Fin 11) : Prop := (t14ArgMask[x.val]!).testBit y.val = true
abbrev t14Bad (x : Fin 11) : Prop := (8 : Nat).testBit x.val = true
abbrev t14Accept (x : Fin 11) : Prop := (2039 : Nat).testBit x.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def t14Certificate : ObservationCertificate (Fin 11) where
  s0 := 0
  h0 := 1
  op := t14Op
  headRel := t14HeadRel
  argRel := t14ArgRel
  bad := t14Bad
  accept := t14Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def t14V : Template := .app .s (.app .s .s)
def t14X : Template := .app (.app .s t14V) t14V
def t14Reduct : Template := .app (.app t14X t14X) (.hole 0)
def t14Seed : Template :=
  .app (.app (.app (.app .s (.app .s t14V)) (.app .s t14V)) t14V) (.hole 0)

theorem t14_seed_step : HeadStep t14Seed t14Reduct := by
  exact HeadStep.left _ (HeadStep.root _ _ _)

theorem t14_reduct_protected : PermanentlyProtected t14Reduct := by
  apply observation_certificate_sound t14Certificate
  change t14Accept (symbolicEval 0 1 t14Op t14Reduct)
  decide

#print axioms observation_certificate_head
#print axioms observation_certificate_arg
#print axioms observation_certificate_bad
#print axioms observation_certificate_closed
#print axioms observation_certificate_sound
#print axioms t14Certificate
#print axioms t14_seed_step
#print axioms t14_reduct_protected


/-- Contract all redexes of the source in one parallel development. -/
def completeDevelopment : Template → Template
  | .app (.app (.app .s x) y) z =>
      .app (.app (completeDevelopment x) (completeDevelopment z))
        (.app (completeDevelopment y) (completeDevelopment z))
  | .app l r => .app (completeDevelopment l) (completeDevelopment r)
  | .s => .s
  | .hole i => .hole i

theorem development_nonroot (l r : Template)
    (h : ¬ ∃ x y, l = .app (.app .s x) y) :
    completeDevelopment (.app l r) =
      .app (completeDevelopment l) (completeDevelopment r) := by
  cases l with
  | s => rfl
  | hole i => rfl
  | app a b =>
    cases a with
    | s => rfl
    | hole i => rfl
    | app c x =>
      cases c with
      | s => exact False.elim (h ⟨x, b, rfl⟩)
      | hole i => rfl
      | app c d => rfl

theorem parallel_two_prefix {x y u : Template}
    (h : Parallel (.app (.app .s x) y) u) :
    ∃ x' y', u = .app (.app .s x') y' ∧ Parallel x x' ∧ Parallel y y' := by
  cases h with
  | app hleft hy =>
    cases hleft with
    | app hs hx =>
      cases hs
      exact ⟨_, _, rfl, hx, hy⟩

/-- Every parallel reduct reduces in parallel to the complete development
    of the original source (the triangle property). -/
theorem parallel_development_triangle {t u : Template} (h : Parallel t u) :
    Parallel u (completeDevelopment t) := by
  have aux : ∀ n : Nat, ∀ a b : Template, sizeOf a < n →
      Parallel a b → Parallel b (completeDevelopment a) := by
    intro n
    induction n with
    | zero =>
      intro a b hn hab
      omega
    | succ n ih =>
      intro a b hn hab
      cases hab with
      | s => exact Parallel.s
      | hole i => exact Parallel.hole i
      | @app l l' r r' hl hr =>
        by_cases hroot : ∃ x y, l = .app (.app .s x) y
        · obtain ⟨x, y, heq⟩ := hroot
          have hxsmall : sizeOf x < n := by
            rw [heq] at hn
            simp at hn
            omega
          have hysmall : sizeOf y < n := by
            rw [heq] at hn
            simp at hn
            omega
          have hrsmall : sizeOf r < n := by
            simp at hn
            omega
          subst l
          obtain ⟨x', y', rfl, hx, hy⟩ := parallel_two_prefix hl
          change Parallel (.app (.app (.app .s x') y') r')
            (.app (.app (completeDevelopment x) (completeDevelopment r))
              (.app (completeDevelopment y) (completeDevelopment r)))
          exact Parallel.root (ih x x' hxsmall hx)
            (ih y y' hysmall hy) (ih r r' hrsmall hr)
        · rw [development_nonroot l r hroot]
          have hlsmall : sizeOf l < n := by
            simp at hn
            omega
          have hrsmall : sizeOf r < n := by
            simp at hn
            omega
          exact Parallel.app (ih l l' hlsmall hl) (ih r r' hrsmall hr)
      | @root x y z x' y' z' hx hy hz =>
        have hxsmall : sizeOf x < n := by
          simp at hn
          omega
        have hysmall : sizeOf y < n := by
          simp at hn
          omega
        have hzsmall : sizeOf z < n := by
          simp at hn
          omega
        change Parallel _ (.app (.app (completeDevelopment x) (completeDevelopment z))
          (.app (completeDevelopment y) (completeDevelopment z)))
        exact Parallel.app
          (Parallel.app (ih x x' hxsmall hx) (ih z z' hzsmall hz))
          (Parallel.app (ih y y' hysmall hy) (ih z z' hzsmall hz))
  exact aux (sizeOf t + 1) t u (by omega) h

theorem parallel_diamond {t u v : Template} (h : Parallel t u) (k : Parallel t v) :
    ∃ w, Parallel u w ∧ Parallel v w :=
  ⟨completeDevelopment t, parallel_development_triangle h, parallel_development_triangle k⟩

inductive ParallelSteps : Template → Template → Prop where
  | refl (t : Template) : ParallelSteps t t
  | next {a b c : Template} : Parallel a b → ParallelSteps b c → ParallelSteps a c

theorem parallel_steps_sequential {a b : Template} (h : ParallelSteps a b) :
    SymbolicSteps a b := by
  induction h with
  | refl t => exact SymbolicSteps.refl t
  | next hs ht ih => exact symbolic_steps_trans (parallel_sequential hs) ih

theorem symbolic_steps_parallel_steps {a b : Template} (h : SymbolicSteps a b) :
    ParallelSteps a b := by
  induction h with
  | refl t => exact ParallelSteps.refl t
  | next hs ht ih => exact ParallelSteps.next (symbolic_step_parallel hs) ih

theorem parallel_strip {a b c : Template} (h : Parallel a b) (k : ParallelSteps a c) :
    ∃ d, ParallelSteps b d ∧ Parallel c d := by
  induction k generalizing b with
  | refl t => exact ⟨b, ParallelSteps.refl b, h⟩
  | next hs ht ih =>
    obtain ⟨w, hbw, hmid⟩ := parallel_diamond h hs
    obtain ⟨d, hwd, hcd⟩ := ih hmid
    exact ⟨d, ParallelSteps.next hbw hwd, hcd⟩

theorem parallel_steps_confluent {a b c : Template}
    (h : ParallelSteps a b) (k : ParallelSteps a c) :
    ∃ d, ParallelSteps b d ∧ ParallelSteps c d := by
  induction h generalizing c with
  | refl t => exact ⟨c, k, ParallelSteps.refl c⟩
  | next hs ht ih =>
    obtain ⟨w, hmid, hcw⟩ := parallel_strip hs k
    obtain ⟨d, hbd, hwd⟩ := ih hmid
    exact ⟨d, hbd, ParallelSteps.next hcw hwd⟩

theorem symbolic_steps_confluent {a b c : Template}
    (h : SymbolicSteps a b) (k : SymbolicSteps a c) :
    ∃ d, SymbolicSteps b d ∧ SymbolicSteps c d := by
  obtain ⟨d, hb, hc⟩ := parallel_steps_confluent
    (symbolic_steps_parallel_steps h) (symbolic_steps_parallel_steps k)
  exact ⟨d, parallel_steps_sequential hb, parallel_steps_sequential hc⟩

theorem permanently_protected_predecessor {a b : Template}
    (h : SymbolicSteps a b) (hb : PermanentlyProtected b) :
    PermanentlyProtected a := by
  intro u hu hbad
  obtain ⟨v, hbv, huv⟩ := symbolic_steps_confluent h hu
  exact hb v hbv (symbolic_unsafe_steps huv hbad)

theorem t14_seed_protected : PermanentlyProtected t14Seed :=
  permanently_protected_predecessor
    (SymbolicSteps.next (head_step_symbolic t14_seed_step) (SymbolicSteps.refl _))
    t14_reduct_protected

#print axioms development_nonroot
#print axioms parallel_two_prefix
#print axioms parallel_development_triangle
#print axioms parallel_diamond
#print axioms parallel_steps_sequential
#print axioms symbolic_steps_parallel_steps
#print axioms parallel_strip
#print axioms parallel_steps_confluent
#print axioms symbolic_steps_confluent
#print axioms permanently_protected_predecessor
#print axioms t14_seed_protected

-- W2-CB: first two D-family certificates (T1,T7,T2).

def d13Family1Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 10, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family1Op (x y : Fin 24) : Fin 24 := (d13Family1Table[x.val]!)[y.val]!
def d13Family1HeadMask : Array Nat := #[0, 0, 0, 14327816, 0, 0, 0, 1152, 0, 0, 0, 0, 0, 1056768, 0, 8192, 0, 8192, 0, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family1ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 288, 512, 1024, 7792181, 5677056, 7791109, 7790594, 7790593, 7790624, 7790880, 7857717, 2113536, 7790593, 7856417]
abbrev d13Family1HeadRel (x y : Fin 24) : Prop := (d13Family1HeadMask[x.val]!).testBit y.val = true
abbrev d13Family1ArgRel (x y : Fin 24) : Prop := (d13Family1ArgMask[x.val]!).testBit y.val = true
abbrev d13Family1Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family1Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family1Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family1Op
  headRel := d13Family1HeadRel
  argRel := d13Family1ArgRel
  bad := d13Family1Bad
  accept := d13Family1Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T1 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) .s) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
def frontier13T1Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s (.app (.app .s .s) .s)))) (.app .s (.hole 0))))
theorem frontier13T1_entry : SymbolicSteps frontier13T1 frontier13T1Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _))
theorem frontier13T1_protected : PermanentlyProtected frontier13T1 := by
  apply permanently_protected_predecessor frontier13T1_entry
  apply observation_certificate_sound d13Family1Certificate
  change d13Family1Accept (symbolicEval 0 1 d13Family1Op frontier13T1Entry)
  decide

def frontier13T7 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s .s)) (.app .s .s)) .s)) (.app .s (.hole 0))))
def frontier13T7Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s (.app (.app .s .s) .s)))) (.app .s (.hole 0))))
theorem frontier13T7_entry : SymbolicSteps frontier13T7 frontier13T7Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _)))
theorem frontier13T7_protected : PermanentlyProtected frontier13T7 := by
  apply permanently_protected_predecessor frontier13T7_entry
  apply observation_certificate_sound d13Family1Certificate
  change d13Family1Accept (symbolicEval 0 1 d13Family1Op frontier13T7Entry)
  decide

def d13Family2Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 10, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 22, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family2Op (x y : Fin 24) : Fin 24 := (d13Family2Table[x.val]!)[y.val]!
def d13Family2HeadMask : Array Nat := #[0, 0, 0, 14065672, 0, 0, 0, 128, 0, 0, 0, 0, 0, 1056768, 0, 0, 0, 8192, 8192, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family2ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 36, 512, 1024, 7792181, 5677056, 7790593, 7790594, 7790593, 7791141, 7790628, 7857717, 2113536, 7790593, 7856165]
abbrev d13Family2HeadRel (x y : Fin 24) : Prop := (d13Family2HeadMask[x.val]!).testBit y.val = true
abbrev d13Family2ArgRel (x y : Fin 24) : Prop := (d13Family2ArgMask[x.val]!).testBit y.val = true
abbrev d13Family2Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family2Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family2Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family2Op
  headRel := d13Family2HeadRel
  argRel := d13Family2ArgRel
  bad := d13Family2Bad
  accept := d13Family2Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T2 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s .s))) (.app .s (.hole 0))))
def frontier13T2Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem frontier13T2_entry : SymbolicSteps frontier13T2 frontier13T2Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T2_protected : PermanentlyProtected frontier13T2 := by
  apply permanently_protected_predecessor frontier13T2_entry
  apply observation_certificate_sound d13Family2Certificate
  change d13Family2Accept (symbolicEval 0 1 d13Family2Op frontier13T2Entry)
  decide

#print axioms d13Family1Certificate
#print axioms frontier13T1_entry
#print axioms frontier13T1_protected
#print axioms frontier13T7_entry
#print axioms frontier13T7_protected
#print axioms d13Family2Certificate
#print axioms frontier13T2_entry
#print axioms frontier13T2_protected

-- W2-CE: D-family batch 2 (T3,T4,T6).

def d13Family3Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 10, 11, 7, 7, 13, 7, 15, 21, 15, 3, 15, 3, 15, 21, 15, 15, 15, 15, 3, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 3, 17, 17, 17, 17, 17, 17, 3, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 22, 16, 3, 16, 3, 16, 22, 16, 16, 16, 16, 3, 16],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 3, 19, 19, 19, 19, 19, 19, 3, 19],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 25, 14, 3, 14, 3, 14, 25, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 27, 27, 27, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 3, 26, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20]
]
def d13Family3Op (x y : Fin 28) : Fin 28 := (d13Family3Table[x.val]!)[y.val]!
def d13Family3HeadMask : Array Nat := #[0, 0, 0, 93929480, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 9453568, 0, 16777216, 0, 0, 33554432, 68157440, 0, 16777216, 76546048, 8404992, 134217728, 76546048, 1048576]
def d13Family3ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 16357, 32, 5, 256, 512, 257, 4096, 200659509, 198524928, 200655365, 200654850, 200654880, 200655105, 200790581, 2129920, 2129921, 200790581, 200655365, 200654880, 200786209, 60850177]
abbrev d13Family3HeadRel (x y : Fin 28) : Prop := (d13Family3HeadMask[x.val]!).testBit y.val = true
abbrev d13Family3ArgRel (x y : Fin 28) : Prop := (d13Family3ArgMask[x.val]!).testBit y.val = true
abbrev d13Family3Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family3Accept (x : Fin 28) : Prop := (267911159 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family3Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := d13Family3Op
  headRel := d13Family3HeadRel
  argRel := d13Family3ArgRel
  bad := d13Family3Bad
  accept := d13Family3Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T3 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.hole 0))))
def frontier13T3Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T3_entry : SymbolicSteps frontier13T3 frontier13T3Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T3_protected : PermanentlyProtected frontier13T3 := by
  apply permanently_protected_predecessor frontier13T3_entry
  apply observation_certificate_sound d13Family3Certificate
  change d13Family3Accept (symbolicEval 0 1 d13Family3Op frontier13T3Entry)
  decide

def d13Family4Table : Array (Array (Fin 22)) := #[
  #[2, 4, 6, 3, 3, 9, 8, 10, 8, 8, 8, 12, 8, 14, 20, 14, 3, 3, 3, 14, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[5, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[11, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[8, 3, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 3, 3, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3]
]
def d13Family4Op (x y : Fin 22) : Fin 22 := (d13Family4Table[x.val]!)[y.val]!
def d13Family4HeadMask : Array Nat := #[0, 0, 0, 3055624, 0, 0, 0, 0, 384, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 786432, 2621440, 0, 2621440]
def d13Family4ArgMask : Array Nat := #[0, 0, 1, 4194303, 2, 5, 4, 5, 8165, 32, 128, 129, 2048, 1632309, 565248, 1630245, 1630210, 1630213, 1630341, 1697845, 1064960, 1695877]
abbrev d13Family4HeadRel (x y : Fin 22) : Prop := (d13Family4HeadMask[x.val]!).testBit y.val = true
abbrev d13Family4ArgRel (x y : Fin 22) : Prop := (d13Family4ArgMask[x.val]!).testBit y.val = true
abbrev d13Family4Bad (x : Fin 22) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family4Accept (x : Fin 22) : Prop := (3801079 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family4Certificate : ObservationCertificate (Fin 22) where
  s0 := 0
  h0 := 1
  op := d13Family4Op
  headRel := d13Family4HeadRel
  argRel := d13Family4ArgRel
  bad := d13Family4Bad
  accept := d13Family4Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T4 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
def frontier13T4Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T4_entry : SymbolicSteps frontier13T4 frontier13T4Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T4_protected : PermanentlyProtected frontier13T4 := by
  apply permanently_protected_predecessor frontier13T4_entry
  apply observation_certificate_sound d13Family4Certificate
  change d13Family4Accept (symbolicEval 0 1 d13Family4Op frontier13T4Entry)
  decide

def frontier13T6 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s .s) .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T6Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T6_entry : SymbolicSteps frontier13T6 frontier13T6Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))))) (SymbolicSteps.refl _))
theorem frontier13T6_protected : PermanentlyProtected frontier13T6 := by
  apply permanently_protected_predecessor frontier13T6_entry
  apply observation_certificate_sound d13Family4Certificate
  change d13Family4Accept (symbolicEval 0 1 d13Family4Op frontier13T6Entry)
  decide

#print axioms d13Family3Certificate
#print axioms frontier13T3_entry
#print axioms frontier13T3_protected
#print axioms d13Family4Certificate
#print axioms frontier13T4_entry
#print axioms frontier13T4_protected
#print axioms frontier13T6_entry
#print axioms frontier13T6_protected

-- W2-CG: final D-family certificates and entries for T5, T8-T13.

def d13Family5Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 20, 14, 3, 14, 3, 14, 20, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 3, 17, 17, 17, 3],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 21, 13, 3, 13, 3, 13, 21, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 22, 22, 22, 3]
]
def d13Family5Op (x y : Fin 23) : Fin 23 := (d13Family5Table[x.val]!)[y.val]!
def d13Family5HeadMask : Array Nat := #[0, 0, 0, 7249928, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 2097152, 4718592, 0, 524288, 4718592]
def d13Family5ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 8165, 32, 5, 512, 513, 2048, 3861045, 2793472, 3858981, 3858434, 3858437, 3858945, 3926581, 1064960, 3858437, 3924485]
abbrev d13Family5HeadRel (x y : Fin 23) : Prop := (d13Family5HeadMask[x.val]!).testBit y.val = true
abbrev d13Family5ArgRel (x y : Fin 23) : Prop := (d13Family5ArgMask[x.val]!).testBit y.val = true
abbrev d13Family5Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family5Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family5Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := d13Family5Op
  headRel := d13Family5HeadRel
  argRel := d13Family5ArgRel
  bad := d13Family5Bad
  accept := d13Family5Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T5 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) .s)) (.app .s (.hole 0))))
def frontier13T5Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) .s)) (.app .s (.hole 0))))
theorem frontier13T5_entry : SymbolicSteps frontier13T5 frontier13T5Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T5_protected : PermanentlyProtected frontier13T5 := by
  apply permanently_protected_predecessor frontier13T5_entry
  apply observation_certificate_sound d13Family5Certificate
  change d13Family5Accept (symbolicEval 0 1 d13Family5Op frontier13T5Entry)
  decide

def d13Family8Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 11, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family8Op (x y : Fin 24) : Fin 24 := (d13Family8Table[x.val]!)[y.val]!
def d13Family8HeadMask : Array Nat := #[0, 0, 0, 14327816, 0, 0, 0, 2176, 0, 0, 0, 0, 0, 1056768, 0, 8192, 0, 8192, 0, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family8ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 512, 1536, 2048, 7793205, 5677056, 7790629, 7790594, 7790597, 7791104, 7792128, 7858741, 2113536, 7790597, 7857669]
abbrev d13Family8HeadRel (x y : Fin 24) : Prop := (d13Family8HeadMask[x.val]!).testBit y.val = true
abbrev d13Family8ArgRel (x y : Fin 24) : Prop := (d13Family8ArgMask[x.val]!).testBit y.val = true
abbrev d13Family8Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family8Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family8Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family8Op
  headRel := d13Family8HeadRel
  argRel := d13Family8ArgRel
  bad := d13Family8Bad
  accept := d13Family8Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T8 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) .s) (.app .s .s)) .s)) (.app .s (.hole 0))))
def frontier13T8Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) (.app .s (.app (.app .s (.app .s .s)) .s)))) (.app .s (.hole 0))))
theorem frontier13T8_entry : SymbolicSteps frontier13T8 frontier13T8Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _))))
theorem frontier13T8_protected : PermanentlyProtected frontier13T8 := by
  apply permanently_protected_predecessor frontier13T8_entry
  apply observation_certificate_sound d13Family8Certificate
  change d13Family8Accept (symbolicEval 0 1 d13Family8Op frontier13T8Entry)
  decide

def frontier13T9 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s (.app .s .s)) .s) .s) .s)) (.app .s (.hole 0))))
def frontier13T9Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) (.app .s (.app (.app .s (.app .s .s)) .s)))) (.app .s (.hole 0))))
theorem frontier13T9_entry : SymbolicSteps frontier13T9 frontier13T9Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _)))))
theorem frontier13T9_protected : PermanentlyProtected frontier13T9 := by
  apply permanently_protected_predecessor frontier13T9_entry
  apply observation_certificate_sound d13Family8Certificate
  change d13Family8Accept (symbolicEval 0 1 d13Family8Op frontier13T9Entry)
  decide

def d13Family10Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 20, 14, 3, 14, 3, 14, 20, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 21, 13, 3, 13, 3, 13, 21, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 22, 22, 22, 3]
]
def d13Family10Op (x y : Fin 23) : Fin 23 := (d13Family10Table[x.val]!)[y.val]!
def d13Family10HeadMask : Array Nat := #[0, 0, 0, 7249928, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 2097152, 4718592, 0, 524288, 4718592]
def d13Family10ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 8165, 32, 5, 33, 512, 1024, 3860021, 2793472, 3858981, 3858434, 3858433, 3858465, 3925557, 1064960, 3858433, 3924001]
abbrev d13Family10HeadRel (x y : Fin 23) : Prop := (d13Family10HeadMask[x.val]!).testBit y.val = true
abbrev d13Family10ArgRel (x y : Fin 23) : Prop := (d13Family10ArgMask[x.val]!).testBit y.val = true
abbrev d13Family10Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family10Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family10Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := d13Family10Op
  headRel := d13Family10HeadRel
  argRel := d13Family10ArgRel
  bad := d13Family10Bad
  accept := d13Family10Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T10 : Template := (.app (.app (.app .s (.app .s .s)) (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T10Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T10_entry : SymbolicSteps frontier13T10 frontier13T10Entry := by
  exact (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))
theorem frontier13T10_protected : PermanentlyProtected frontier13T10 := by
  apply permanently_protected_predecessor frontier13T10_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T10Entry)
  decide

def frontier13T11 : Template := (.app (.app (.app (.app .s .s) .s) (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T11Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T11_entry : SymbolicSteps frontier13T11 frontier13T11Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _)))
theorem frontier13T11_protected : PermanentlyProtected frontier13T11 := by
  apply permanently_protected_predecessor frontier13T11_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T11Entry)
  decide

def frontier13T12 : Template := (.app (.app (.app (.app .s (.app .s .s)) .s) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T12Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T12_entry : SymbolicSteps frontier13T12 frontier13T12Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))
theorem frontier13T12_protected : PermanentlyProtected frontier13T12 := by
  apply permanently_protected_predecessor frontier13T12_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T12Entry)
  decide

def frontier13T13 : Template := (.app (.app (.app (.app .s .s) .s) (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)
def frontier13T13Entry : Template := (.app (.app (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))) (.app (.app .s (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)) (.app .s (.app (.app .s (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)))
theorem frontier13T13_entry : SymbolicSteps frontier13T13 frontier13T13Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))
theorem frontier13T13_protected : PermanentlyProtected frontier13T13 := by
  apply permanently_protected_predecessor frontier13T13_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T13Entry)
  decide

#print axioms d13Family5Certificate
#print axioms frontier13T5_entry
#print axioms frontier13T5_protected
#print axioms d13Family8Certificate
#print axioms frontier13T8_entry
#print axioms frontier13T8_protected
#print axioms frontier13T9_entry
#print axioms frontier13T9_protected
#print axioms d13Family10Certificate
#print axioms frontier13T10_entry
#print axioms frontier13T10_protected
#print axioms frontier13T11_entry
#print axioms frontier13T11_protected
#print axioms frontier13T12_entry
#print axioms frontier13T12_protected
#print axioms frontier13T13_entry
#print axioms frontier13T13_protected


-- W2-CP: forty-three direct fourteen-leaf recurrence certificates.
-- Tables exported by exact audited Rust run 46211183936; all finite
-- obligations below are rechecked by kernel reduction, not trusted execution.

-- original: P=((S((SS)S))(S(SS)))
def f14Direct1Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 10, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def f14Direct1Op (x y : Fin 24) : Fin 24 := (f14Direct1Table[x.val]!)[y.val]!
def f14Direct1HeadMask : Array Nat := #[0, 0, 0, 13803528, 0, 0, 0, 128, 0, 0, 0, 0, 0, 1056768, 0, 8192, 0, 8192, 0, 4194304, 9437184, 0, 1048576, 9437184]
def f14Direct1ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 96, 512, 1024, 7792181, 5677056, 7791141, 7790594, 7790593, 7790596, 7790688, 7857717, 2113536, 7790593, 7856225]
abbrev f14Direct1HeadRel (x y : Fin 24) : Prop := (f14Direct1HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct1ArgRel (x y : Fin 24) : Prop := (f14Direct1ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct1Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct1Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct1Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct1Op
  headRel := f14Direct1HeadRel
  argRel := f14Direct1ArgRel
  bad := f14Direct1Bad
  accept := f14Direct1Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct1Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s (.app .s .s)))) (.app .s (.hole 0))))
theorem f14Direct1_protected : PermanentlyProtected f14Direct1Input := by
  apply observation_certificate_sound f14Direct1Certificate
  change f14Direct1Accept (symbolicEval 0 1 f14Direct1Op f14Direct1Input)
  decide
#print axioms f14Direct1Certificate
#print axioms f14Direct1_protected

-- original: P=((S((SS)S))((SS)S))
def f14Direct2Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 20, 14, 3, 14, 3, 14, 20, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 10, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 21, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 22, 22, 22, 3]
]
def f14Direct2Op (x y : Fin 23) : Fin 23 := (f14Direct2Table[x.val]!)[y.val]!
def f14Direct2HeadMask : Array Nat := #[0, 0, 0, 6987784, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 2097152, 4718592, 0, 524288, 4718592]
def f14Direct2ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 8165, 32, 5, 32, 512, 1024, 3860021, 2793472, 3858981, 3858434, 3858433, 3858464, 3925557, 1064960, 3858433, 3924001]
abbrev f14Direct2HeadRel (x y : Fin 23) : Prop := (f14Direct2HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct2ArgRel (x y : Fin 23) : Prop := (f14Direct2ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct2Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct2Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct2Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f14Direct2Op
  headRel := f14Direct2HeadRel
  argRel := f14Direct2ArgRel
  bad := f14Direct2Bad
  accept := f14Direct2Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct2Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
theorem f14Direct2_protected : PermanentlyProtected f14Direct2Input := by
  apply observation_certificate_sound f14Direct2Certificate
  change f14Direct2Accept (symbolicEval 0 1 f14Direct2Op f14Direct2Input)
  decide
#print axioms f14Direct2Certificate
#print axioms f14Direct2_protected

-- original: P=((S(S((SS)S)))(SS))
def f14Direct3Table : Array (Array (Fin 29)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 10, 11, 7, 7, 13, 7, 15, 22, 15, 3, 15, 15, 3, 15, 22, 15, 15, 15, 15, 3, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 23, 3, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3, 19],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 12, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 3, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 25, 3, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 25, 3, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 25, 3, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 26, 3, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 25, 3, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 25, 3, 14, 14, 3, 14, 14, 14, 28, 28, 28, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 3, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 27, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 3, 27, 27, 27, 27, 27, 27, 3, 27],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 24, 27, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3, 21]
]
def f14Direct3Op (x y : Fin 29) : Fin 29 := (f14Direct3Table[x.val]!)[y.val]!
def f14Direct3HeadMask : Array Nat := #[0, 0, 0, 186990600, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 2113536, 0, 0, 0, 16384, 0, 67108864, 136314880, 0, 16384, 153092096, 18890752, 268435456, 153092096, 2097152]
def f14Direct3ArgMask : Array Nat := #[0, 0, 1, 536870911, 2, 1, 4, 16357, 32, 5, 256, 512, 260, 4096, 401461813, 397230080, 401457153, 401457154, 401457669, 401457184, 401457412, 401592885, 4227072, 65537, 401592885, 401457669, 401457184, 401588517, 117506049]
abbrev f14Direct3HeadRel (x y : Fin 29) : Prop := (f14Direct3HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct3ArgRel (x y : Fin 29) : Prop := (f14Direct3ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct3Bad (x : Fin 29) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct3Accept (x : Fin 29) : Prop := (535822327 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct3Certificate : ObservationCertificate (Fin 29) where
  s0 := 0
  h0 := 1
  op := f14Direct3Op
  headRel := f14Direct3HeadRel
  argRel := f14Direct3ArgRel
  bad := f14Direct3Bad
  accept := f14Direct3Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct3Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct3_protected : PermanentlyProtected f14Direct3Input := by
  apply observation_certificate_sound f14Direct3Certificate
  change f14Direct3Accept (symbolicEval 0 1 f14Direct3Op f14Direct3Input)
  decide
#print axioms f14Direct3Certificate
#print axioms f14Direct3_protected

-- original: P=((S((SS)(SS)))(SS))
def f14Direct4Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 9, 8, 10, 8, 8, 8, 12, 8, 14, 21, 14, 3, 14, 3, 3, 14, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 15, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 3, 16, 16, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 17, 17, 17, 3, 17, 3, 3, 17, 17, 3],
  #[5, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 17, 17, 17, 3, 17, 3, 3, 17, 17, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 18, 3, 3, 18, 18, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 17, 17, 17, 3, 17, 3, 3, 17, 17, 3],
  #[8, 3, 11, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 3, 3, 19, 19, 3],
  #[8, 3, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 3, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 3, 3, 20, 20, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 3, 22, 22, 3]
]
def f14Direct4Op (x y : Fin 23) : Fin 23 := (f14Direct4Table[x.val]!)[y.val]!
def f14Direct4HeadMask : Array Nat := #[0, 0, 0, 6201352, 0, 0, 0, 0, 384, 0, 0, 0, 0, 1056768, 0, 0, 0, 8192, 8192, 1572864, 5242880, 0, 5242880]
def f14Direct4ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 5, 4, 5, 8165, 32, 128, 132, 2048, 3336245, 1220608, 3334145, 3334146, 3334181, 3334149, 3334277, 3401781, 2113536, 3399813]
abbrev f14Direct4HeadRel (x y : Fin 23) : Prop := (f14Direct4HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct4ArgRel (x y : Fin 23) : Prop := (f14Direct4ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct4Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct4Accept (x : Fin 23) : Prop := (7602167 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct4Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f14Direct4Op
  headRel := f14Direct4HeadRel
  argRel := f14Direct4ArgRel
  bad := f14Direct4Bad
  accept := f14Direct4Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct4Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct4_protected : PermanentlyProtected f14Direct4Input := by
  apply observation_certificate_sound f14Direct4Certificate
  change f14Direct4Accept (symbolicEval 0 1 f14Direct4Op f14Direct4Input)
  decide
#print axioms f14Direct4Certificate
#print axioms f14Direct4_protected

-- original: P=((S((S(SS))S))(SS))
def f14Direct5Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 11, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 22, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def f14Direct5Op (x y : Fin 24) : Fin 24 := (f14Direct5Table[x.val]!)[y.val]!
def f14Direct5HeadMask : Array Nat := #[0, 0, 0, 14065672, 0, 0, 0, 128, 0, 0, 0, 0, 0, 1056768, 0, 0, 0, 8192, 8192, 4194304, 9437184, 0, 1048576, 9437184]
def f14Direct5ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 512, 516, 2048, 7793205, 5677056, 7790593, 7790594, 7791141, 7790597, 7791108, 7858741, 2113536, 7790597, 7856645]
abbrev f14Direct5HeadRel (x y : Fin 24) : Prop := (f14Direct5HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct5ArgRel (x y : Fin 24) : Prop := (f14Direct5ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct5Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct5Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct5Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct5Op
  headRel := f14Direct5HeadRel
  argRel := f14Direct5ArgRel
  bad := f14Direct5Bad
  accept := f14Direct5Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct5Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct5_protected : PermanentlyProtected f14Direct5Input := by
  apply observation_certificate_sound f14Direct5Certificate
  change f14Direct5Accept (symbolicEval 0 1 f14Direct5Op f14Direct5Input)
  decide
#print axioms f14Direct5Certificate
#print axioms f14Direct5_protected

-- original: P=((S(((SS)S)S))(SS))
def f14Direct6Table : Array (Array (Fin 25)) := #[
  #[2, 4, 6, 3, 3, 9, 10, 10, 12, 10, 10, 9, 10, 14, 10, 16, 23, 16, 3, 16, 3, 3, 16, 23, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 17, 17, 17, 3, 17, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 3, 3, 18, 18, 3],
  #[8, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 19, 3, 3, 19, 19, 3],
  #[11, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 19, 3, 3, 19, 19, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 20, 20, 3, 20, 3, 3, 20, 20, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 20, 20, 3, 20, 3, 3, 20, 20, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 19, 3, 3, 19, 19, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 19, 3, 3, 19, 19, 3],
  #[10, 3, 13, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 21, 21, 21, 3, 21, 3, 3, 21, 21, 3],
  #[10, 3, 10, 3, 15, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 3, 3, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 3, 22, 22, 3],
  #[19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 3, 3, 24, 24, 3]
]
def f14Direct6Op (x y : Fin 25) : Fin 25 := (f14Direct6Table[x.val]!)[y.val]!
def f14Direct6HeadMask : Array Nat := #[0, 0, 0, 24805384, 0, 0, 0, 0, 128, 0, 1024, 0, 0, 0, 0, 4227072, 0, 0, 0, 32768, 1081344, 6291456, 20971520, 0, 20971520]
def f14Direct6ArgMask : Array Nat := #[0, 0, 1, 33554431, 2, 1, 4, 5, 1, 2080, 32741, 5, 256, 260, 8192, 13346869, 4882432, 13336577, 13336578, 13338661, 13336581, 13336837, 13609013, 8454144, 13598981]
abbrev f14Direct6HeadRel (x y : Fin 25) : Prop := (f14Direct6HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct6ArgRel (x y : Fin 25) : Prop := (f14Direct6ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct6Bad (x : Fin 25) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct6Accept (x : Fin 25) : Prop := (30408695 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct6Certificate : ObservationCertificate (Fin 25) where
  s0 := 0
  h0 := 1
  op := f14Direct6Op
  headRel := f14Direct6HeadRel
  argRel := f14Direct6ArgRel
  bad := f14Direct6Bad
  accept := f14Direct6Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct6Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s .s) .s) .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct6_protected : PermanentlyProtected f14Direct6Input := by
  apply observation_certificate_sound f14Direct6Certificate
  change f14Direct6Accept (symbolicEval 0 1 f14Direct6Op f14Direct6Input)
  decide
#print axioms f14Direct6Certificate
#print axioms f14Direct6_protected

-- original: P=((S(S(S((SS)S))))S)
def f14Direct7Table : Array (Array (Fin 30)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 10, 11, 12, 7, 7, 14, 7, 16, 22, 16, 3, 3, 3, 16, 22, 16, 16, 16, 3, 16, 16, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 17, 17, 17, 3, 17, 17, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 3, 3, 18, 18, 18, 18, 18, 3, 18, 18, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 17, 27, 27, 3, 17, 17, 17],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 17, 17, 17, 3, 17, 17, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 23, 17, 3, 3, 3, 17, 23, 17, 17, 17, 3, 17, 17, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 17, 17, 17, 3, 17, 17, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 17, 17, 17, 3, 17, 17, 17],
  #[13, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 3, 3, 20, 20, 20, 20, 20, 3, 20, 20, 20],
  #[7, 3, 7, 3, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 3, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 25, 15, 3, 3, 3, 15, 25, 15, 28, 28, 3, 15, 15, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 25, 15, 3, 3, 3, 15, 25, 15, 15, 15, 3, 15, 15, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 3, 3, 3, 3, 3, 20, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 21, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 25, 15, 3, 3, 3, 15, 25, 15, 28, 28, 3, 15, 15, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 25, 15, 3, 3, 3, 15, 25, 15, 29, 29, 3, 15, 15, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 21, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 3, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 3, 3, 26, 26, 26, 26, 26, 3, 26, 26, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 25, 15, 3, 3, 3, 15, 25, 15, 15, 15, 3, 15, 29, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 3, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 24, 21, 26, 3, 3, 21, 24, 21, 21, 21, 3, 21, 21, 21]
]
def f14Direct7Op (x y : Fin 30) : Fin 30 := (f14Direct7Table[x.val]!)[y.val]!
def f14Direct7HeadMask : Array Nat := #[0, 0, 0, 120750088, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 18907136, 0, 33554432, 0, 0, 537919488, 69206016, 0, 0, 85983232, 285245440, 85983232, 33554432, 0, 538968064]
def f14Direct7ArgMask : Array Nat := #[0, 0, 1, 1073741823, 2, 1, 4, 32741, 32, 5, 256, 512, 1024, 1025, 8192, 1004773941, 1000505344, 1004765733, 1004765186, 1004765440, 1004766465, 1005036085, 4259840, 4259872, 1005036085, 1004765733, 1005028641, 50331649, 1004765184, 323026977]
abbrev f14Direct7HeadRel (x y : Fin 30) : Prop := (f14Direct7HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct7ArgRel (x y : Fin 30) : Prop := (f14Direct7ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct7Bad (x : Fin 30) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct7Accept (x : Fin 30) : Prop := (1072168951 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct7Certificate : ObservationCertificate (Fin 30) where
  s0 := 0
  h0 := 1
  op := f14Direct7Op
  headRel := f14Direct7HeadRel
  argRel := f14Direct7ArgRel
  bad := f14Direct7Bad
  accept := f14Direct7Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct7Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app .s (.app (.app .s .s) .s)))) .s)) (.app .s (.hole 0))))
theorem f14Direct7_protected : PermanentlyProtected f14Direct7Input := by
  apply observation_certificate_sound f14Direct7Certificate
  change f14Direct7Accept (symbolicEval 0 1 f14Direct7Op f14Direct7Input)
  decide
#print axioms f14Direct7Certificate
#print axioms f14Direct7_protected

-- original: P=((S(S((SS)(SS))))S)
def f14Direct8Table : Array (Array (Fin 26)) := #[
  #[2, 4, 6, 3, 3, 9, 8, 10, 8, 8, 11, 8, 13, 8, 15, 21, 15, 3, 3, 3, 15, 21, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 3, 3, 3, 16, 16, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3, 17, 17, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 3, 3, 3, 16, 16, 3, 16, 16, 3],
  #[5, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 3, 3, 3, 16, 16, 3, 16, 16, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 22, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 3, 3, 3, 16, 16, 3, 16, 16, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[12, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 3, 3, 19, 19, 3, 19, 19, 3],
  #[8, 3, 8, 3, 14, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 3, 3, 20, 23, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 3, 3, 14, 24, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 3, 3, 14, 24, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 3, 3, 20, 23, 3, 20, 20, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 3, 3, 14, 24, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 3, 3, 20, 23, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 3, 3, 20, 23, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 3, 3, 25, 25, 3, 25, 25, 3]
]
def f14Direct8Op (x y : Fin 26) : Fin 26 := (f14Direct8Table[x.val]!)[y.val]!
def f14Direct8HeadMask : Array Nat := #[0, 0, 0, 64569352, 0, 0, 0, 0, 384, 0, 0, 0, 0, 0, 9453568, 0, 16777216, 0, 0, 1572864, 34603008, 0, 16384, 42991616, 8404992, 42991616]
def f14Direct8ArgMask : Array Nat := #[0, 0, 1, 67108863, 2, 5, 4, 5, 16357, 32, 128, 1024, 1025, 4096, 28430389, 26296320, 28426277, 28426242, 28426368, 28427397, 28561461, 2129920, 2129925, 28561461, 28426277, 28558469]
abbrev f14Direct8HeadRel (x y : Fin 26) : Prop := (f14Direct8HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct8ArgRel (x y : Fin 26) : Prop := (f14Direct8ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct8Bad (x : Fin 26) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct8Accept (x : Fin 26) : Prop := (62128119 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct8Certificate : ObservationCertificate (Fin 26) where
  s0 := 0
  h0 := 1
  op := f14Direct8Op
  headRel := f14Direct8HeadRel
  argRel := f14Direct8ArgRel
  bad := f14Direct8Bad
  accept := f14Direct8Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct8Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) (.app .s .s)))) .s)) (.app .s (.hole 0))))
theorem f14Direct8_protected : PermanentlyProtected f14Direct8Input := by
  apply observation_certificate_sound f14Direct8Certificate
  change f14Direct8Accept (symbolicEval 0 1 f14Direct8Op f14Direct8Input)
  decide
#print axioms f14Direct8Certificate
#print axioms f14Direct8_protected

-- original: P=((S(S((S(SS))S)))S)
def f14Direct9Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 11, 7, 13, 7, 15, 21, 15, 3, 15, 3, 15, 21, 15, 15, 15, 15, 3, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 3, 17, 17, 17, 17, 17, 17, 3, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 22, 16, 3, 16, 3, 16, 22, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 3, 19, 19, 19, 19, 19, 19, 3, 19],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 25, 14, 3, 14, 3, 14, 25, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 27, 27, 27, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 3, 26, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20]
]
def f14Direct9Op (x y : Fin 28) : Fin 28 := (f14Direct9Table[x.val]!)[y.val]!
def f14Direct9HeadMask : Array Nat := #[0, 0, 0, 93929480, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 9453568, 0, 16777216, 0, 0, 33554432, 68157440, 0, 16777216, 76546048, 8404992, 134217728, 76546048, 1048576]
def f14Direct9ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 16357, 32, 5, 512, 1024, 1025, 4096, 200659509, 198524928, 200654885, 200654850, 200655360, 200655873, 200790581, 2129920, 2129925, 200790581, 200654885, 200655360, 200787461, 60850181]
abbrev f14Direct9HeadRel (x y : Fin 28) : Prop := (f14Direct9HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct9ArgRel (x y : Fin 28) : Prop := (f14Direct9ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct9Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct9Accept (x : Fin 28) : Prop := (267911159 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct9Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := f14Direct9Op
  headRel := f14Direct9HeadRel
  argRel := f14Direct9ArgRel
  bad := f14Direct9Bad
  accept := f14Direct9Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct9Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s (.app .s .s)) .s))) .s)) (.app .s (.hole 0))))
theorem f14Direct9_protected : PermanentlyProtected f14Direct9Input := by
  apply observation_certificate_sound f14Direct9Certificate
  change f14Direct9Accept (symbolicEval 0 1 f14Direct9Op f14Direct9Input)
  decide
#print axioms f14Direct9Certificate
#print axioms f14Direct9_protected

-- original: P=((S(S(((SS)S)S)))S)
def f14Direct10Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 9, 10, 10, 12, 10, 10, 9, 13, 10, 15, 10, 17, 23, 17, 3, 3, 3, 17, 23, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3, 19, 19, 3],
  #[8, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[11, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 24, 3, 3, 3, 3, 3, 24, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 24, 3, 3, 3, 3, 3, 24, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 18, 18, 18, 3, 3, 3, 18, 18, 3, 18, 18, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 20, 20, 20, 3, 3, 3, 20, 20, 3, 20, 20, 3],
  #[14, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 21, 21, 21, 3, 3, 3, 21, 21, 3, 21, 21, 3],
  #[10, 3, 10, 3, 16, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 25, 22, 3, 3, 3, 22, 25, 3, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 26, 16, 3, 3, 3, 16, 26, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 26, 16, 3, 3, 3, 16, 26, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 25, 22, 22, 3, 3, 22, 25, 3, 22, 22, 3],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 26, 16, 3, 3, 3, 16, 26, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 25, 22, 22, 3, 3, 22, 25, 3, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 25, 22, 3, 3, 3, 22, 25, 3, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 3, 3, 27, 27, 3, 27, 27, 3]
]
def f14Direct10Op (x y : Fin 28) : Fin 28 := (f14Direct10Table[x.val]!)[y.val]!
def f14Direct10HeadMask : Array Nat := #[0, 0, 0, 241500168, 0, 0, 0, 0, 128, 0, 1024, 0, 0, 0, 0, 0, 37814272, 0, 67108864, 0, 0, 6291456, 138412032, 0, 16842752, 171966464, 33619968, 171966464]
def f14Direct10ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 5, 1, 2080, 65509, 5, 256, 4096, 4097, 16384, 113723445, 105185280, 113707045, 113704962, 113705216, 113709317, 114247733, 8519680, 8519685, 114247733, 113707045, 114233605]
abbrev f14Direct10HeadRel (x y : Fin 28) : Prop := (f14Direct10HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct10ArgRel (x y : Fin 28) : Prop := (f14Direct10ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct10Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct10Accept (x : Fin 28) : Prop := (248512503 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct10Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := f14Direct10Op
  headRel := f14Direct10HeadRel
  argRel := f14Direct10ArgRel
  bad := f14Direct10Bad
  accept := f14Direct10Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct10Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app (.app .s .s) .s) .s))) .s)) (.app .s (.hole 0))))
theorem f14Direct10_protected : PermanentlyProtected f14Direct10Input := by
  apply observation_certificate_sound f14Direct10Certificate
  change f14Direct10Accept (symbolicEval 0 1 f14Direct10Op f14Direct10Input)
  decide
#print axioms f14Direct10Certificate
#print axioms f14Direct10_protected

-- original: P=((S((SS)(S(SS))))S)
def f14Direct11Table : Array (Array (Fin 22)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 20, 14, 3, 3, 3, 14, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 9, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 3, 3, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3]
]
def f14Direct11Op (x y : Fin 22) : Fin 22 := (f14Direct11Table[x.val]!)[y.val]!
def f14Direct11HeadMask : Array Nat := #[0, 0, 0, 2924552, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 786432, 2621440, 0, 2621440]
def f14Direct11ArgMask : Array Nat := #[0, 0, 1, 4194303, 2, 5, 4, 8165, 32, 65, 512, 513, 2048, 1632309, 565248, 1630245, 1630210, 1630273, 1630785, 1697845, 1064960, 1696321]
abbrev f14Direct11HeadRel (x y : Fin 22) : Prop := (f14Direct11HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct11ArgRel (x y : Fin 22) : Prop := (f14Direct11ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct11Bad (x : Fin 22) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct11Accept (x : Fin 22) : Prop := (3801079 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct11Certificate : ObservationCertificate (Fin 22) where
  s0 := 0
  h0 := 1
  op := f14Direct11Op
  headRel := f14Direct11HeadRel
  argRel := f14Direct11ArgRel
  bad := f14Direct11Bad
  accept := f14Direct11Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct11Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s (.app .s .s)))) .s)) (.app .s (.hole 0))))
theorem f14Direct11_protected : PermanentlyProtected f14Direct11Input := by
  apply observation_certificate_sound f14Direct11Certificate
  change f14Direct11Accept (symbolicEval 0 1 f14Direct11Op f14Direct11Input)
  decide
#print axioms f14Direct11Certificate
#print axioms f14Direct11_protected

-- original: P=((S((SS)((SS)S)))S)
def f14Direct12Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 8, 7, 13, 7, 15, 21, 15, 3, 3, 3, 15, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 3, 3, 20, 20, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 3, 3, 22, 22, 3]
]
def f14Direct12Op (x y : Fin 23) : Fin 23 := (f14Direct12Table[x.val]!)[y.val]!
def f14Direct12HeadMask : Array Nat := #[0, 0, 0, 6111240, 0, 0, 0, 640, 0, 0, 0, 0, 0, 0, 1064960, 0, 16384, 0, 16384, 1572864, 5242880, 0, 5242880]
def f14Direct12ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 16357, 1056, 33, 5, 512, 513, 4096, 3265589, 1130496, 3261477, 3260418, 3260449, 3260961, 3396661, 2129920, 3392033]
abbrev f14Direct12HeadRel (x y : Fin 23) : Prop := (f14Direct12HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct12ArgRel (x y : Fin 23) : Prop := (f14Direct12ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct12Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct12Accept (x : Fin 23) : Prop := (7602167 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct12Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f14Direct12Op
  headRel := f14Direct12HeadRel
  argRel := f14Direct12ArgRel
  bad := f14Direct12Bad
  accept := f14Direct12Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct12Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app (.app .s .s) .s))) .s)) (.app .s (.hole 0))))
theorem f14Direct12_protected : PermanentlyProtected f14Direct12Input := by
  apply observation_certificate_sound f14Direct12Certificate
  change f14Direct12Accept (symbolicEval 0 1 f14Direct12Op f14Direct12Input)
  decide
#print axioms f14Direct12Certificate
#print axioms f14Direct12_protected

-- original: P=((S((S(SS))(SS)))S)
def f14Direct13Table : Array (Array (Fin 22)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 20, 14, 3, 3, 3, 14, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[5, 3, 9, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 3, 3, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3]
]
def f14Direct13Op (x y : Fin 22) : Fin 22 := (f14Direct13Table[x.val]!)[y.val]!
def f14Direct13HeadMask : Array Nat := #[0, 0, 0, 2924552, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 786432, 2621440, 0, 2621440]
def f14Direct13ArgMask : Array Nat := #[0, 0, 1, 4194303, 2, 5, 4, 8165, 32, 4, 512, 513, 2048, 1632309, 565248, 1630245, 1630210, 1630212, 1630725, 1697845, 1064960, 1696261]
abbrev f14Direct13HeadRel (x y : Fin 22) : Prop := (f14Direct13HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct13ArgRel (x y : Fin 22) : Prop := (f14Direct13ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct13Bad (x : Fin 22) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct13Accept (x : Fin 22) : Prop := (3801079 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct13Certificate : ObservationCertificate (Fin 22) where
  s0 := 0
  h0 := 1
  op := f14Direct13Op
  headRel := f14Direct13HeadRel
  argRel := f14Direct13ArgRel
  bad := f14Direct13Bad
  accept := f14Direct13Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct13Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem f14Direct13_protected : PermanentlyProtected f14Direct13Input := by
  apply observation_certificate_sound f14Direct13Certificate
  change f14Direct13Accept (symbolicEval 0 1 f14Direct13Op f14Direct13Input)
  decide
#print axioms f14Direct13Certificate
#print axioms f14Direct13_protected

-- original: P=((S(((SS)S)(SS)))S)
def f14Direct14Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 12, 8, 7, 7, 14, 7, 16, 22, 16, 3, 3, 3, 16, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 9, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[10, 3, 7, 3, 3, 7, 11, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[13, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[7, 3, 7, 3, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 3, 3, 3, 3, 3, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 3, 3, 23, 23, 3]
]
def f14Direct14Op (x y : Fin 24) : Fin 24 := (f14Direct14Table[x.val]!)[y.val]!
def f14Direct14HeadMask : Array Nat := #[0, 0, 0, 12222472, 0, 0, 0, 640, 0, 2048, 0, 0, 0, 0, 0, 2129920, 0, 32768, 0, 557056, 3145728, 10485760, 0, 10485760]
def f14Direct14ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 32741, 1056, 5, 5, 68, 512, 513, 8192, 6530101, 2260992, 6521893, 6520834, 6520901, 6521413, 6792245, 4259840, 6783557]
abbrev f14Direct14HeadRel (x y : Fin 24) : Prop := (f14Direct14HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct14ArgRel (x y : Fin 24) : Prop := (f14Direct14ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct14Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct14Accept (x : Fin 24) : Prop := (15204343 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct14Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct14Op
  headRel := f14Direct14HeadRel
  argRel := f14Direct14ArgRel
  bad := f14Direct14Bad
  accept := f14Direct14Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct14Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s .s) .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem f14Direct14_protected : PermanentlyProtected f14Direct14Input := by
  apply observation_certificate_sound f14Direct14Certificate
  change f14Direct14Accept (symbolicEval 0 1 f14Direct14Op f14Direct14Input)
  decide
#print axioms f14Direct14Certificate
#print axioms f14Direct14_protected

-- original: P=((S((S(S(SS)))S))S)
def f14Direct15Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 9, 7, 7, 7, 11, 7, 13, 7, 15, 21, 15, 3, 3, 3, 15, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 3, 3, 20, 20, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 3, 3, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 3, 3, 22, 22, 3]
]
def f14Direct15Op (x y : Fin 23) : Fin 23 := (f14Direct15Table[x.val]!)[y.val]!
def f14Direct15HeadMask : Array Nat := #[0, 0, 0, 6111240, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 1064960, 0, 16384, 0, 16384, 1572864, 5242880, 0, 5242880]
def f14Direct15ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 5, 4, 16357, 32, 64, 65, 1024, 1025, 4096, 3264565, 1130496, 3260453, 3260418, 3260481, 3261505, 3395637, 2129920, 3392577]
abbrev f14Direct15HeadRel (x y : Fin 23) : Prop := (f14Direct15HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct15ArgRel (x y : Fin 23) : Prop := (f14Direct15ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct15Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct15Accept (x : Fin 23) : Prop := (7602167 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct15Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f14Direct15Op
  headRel := f14Direct15HeadRel
  argRel := f14Direct15ArgRel
  bad := f14Direct15Bad
  accept := f14Direct15Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct15Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s (.app .s .s))) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct15_protected : PermanentlyProtected f14Direct15Input := by
  apply observation_certificate_sound f14Direct15Certificate
  change f14Direct15Accept (symbolicEval 0 1 f14Direct15Op f14Direct15Input)
  decide
#print axioms f14Direct15Certificate
#print axioms f14Direct15_protected

-- original: P=((S((S((SS)S))S))S)
def f14Direct16Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 7, 16, 22, 16, 3, 3, 3, 16, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[13, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[7, 3, 7, 3, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 3, 3, 3, 3, 3, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 3, 3, 23, 23, 3]
]
def f14Direct16Op (x y : Fin 24) : Fin 24 := (f14Direct16Table[x.val]!)[y.val]!
def f14Direct16HeadMask : Array Nat := #[0, 0, 0, 12222472, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 2129920, 0, 32768, 0, 32768, 3145728, 10485760, 0, 10485760]
def f14Direct16ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 32741, 32, 5, 33, 512, 1024, 1025, 8192, 6529589, 2260992, 6521381, 6520834, 6520865, 6521889, 6791733, 4259840, 6784033]
abbrev f14Direct16HeadRel (x y : Fin 24) : Prop := (f14Direct16HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct16ArgRel (x y : Fin 24) : Prop := (f14Direct16ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct16Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct16Accept (x : Fin 24) : Prop := (15204343 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct16Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct16Op
  headRel := f14Direct16HeadRel
  argRel := f14Direct16ArgRel
  bad := f14Direct16Bad
  accept := f14Direct16Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct16Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct16_protected : PermanentlyProtected f14Direct16Input := by
  apply observation_certificate_sound f14Direct16Certificate
  change f14Direct16Accept (symbolicEval 0 1 f14Direct16Op f14Direct16Input)
  decide
#print axioms f14Direct16Certificate
#print axioms f14Direct16_protected

-- original: P=((S(((SS)(SS))S))S)
def f14Direct17Table : Array (Array (Fin 25)) := #[
  #[2, 4, 6, 3, 3, 9, 8, 8, 8, 8, 8, 9, 13, 8, 15, 8, 17, 23, 17, 3, 3, 3, 17, 23, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[11, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[12, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[14, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[8, 3, 8, 3, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 3, 3, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 3, 3, 22, 22, 3],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 3, 3, 24, 24, 3]
]
def f14Direct17Op (x y : Fin 25) : Fin 25 := (f14Direct17Table[x.val]!)[y.val]!
def f14Direct17HeadMask : Array Nat := #[0, 0, 0, 24444936, 0, 0, 0, 0, 4480, 0, 0, 0, 1024, 0, 0, 0, 4259840, 0, 65536, 0, 1114112, 6291456, 20971520, 0, 20971520]
def f14Direct17ArgMask : Array Nat := #[0, 0, 1, 33554431, 2, 1, 4, 5, 65509, 2080, 33, 5, 5, 4096, 4097, 16384, 13060149, 4521984, 13043749, 13041666, 13041701, 13045797, 13584437, 8519680, 13570085]
abbrev f14Direct17HeadRel (x y : Fin 25) : Prop := (f14Direct17HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct17ArgRel (x y : Fin 25) : Prop := (f14Direct17ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct17Bad (x : Fin 25) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct17Accept (x : Fin 25) : Prop := (30408695 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct17Certificate : ObservationCertificate (Fin 25) where
  s0 := 0
  h0 := 1
  op := f14Direct17Op
  headRel := f14Direct17HeadRel
  argRel := f14Direct17ArgRel
  bad := f14Direct17Bad
  accept := f14Direct17Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct17Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s .s) (.app .s .s)) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct17_protected : PermanentlyProtected f14Direct17Input := by
  apply observation_certificate_sound f14Direct17Certificate
  change f14Direct17Accept (symbolicEval 0 1 f14Direct17Op f14Direct17Input)
  decide
#print axioms f14Direct17Certificate
#print axioms f14Direct17_protected

-- original: P=((S(((S(SS))S)S))S)
def f14Direct18Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 7, 8, 12, 7, 14, 7, 16, 22, 16, 3, 3, 3, 16, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[7, 3, 9, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[10, 3, 7, 3, 3, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[13, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[7, 3, 7, 3, 15, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 3, 3, 3, 3, 3, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 3, 3, 23, 23, 3]
]
def f14Direct18Op (x y : Fin 24) : Fin 24 := (f14Direct18Table[x.val]!)[y.val]!
def f14Direct18HeadMask : Array Nat := #[0, 0, 0, 12222472, 0, 0, 0, 128, 0, 512, 0, 512, 0, 0, 0, 2129920, 0, 32768, 0, 557056, 3145728, 10485760, 0, 10485760]
def f14Direct18ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 32741, 1056, 69, 5, 5, 2048, 2049, 8192, 6530101, 2260992, 6521893, 6520834, 6520901, 6522949, 6792245, 4259840, 6785093]
abbrev f14Direct18HeadRel (x y : Fin 24) : Prop := (f14Direct18HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct18ArgRel (x y : Fin 24) : Prop := (f14Direct18ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct18Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct18Accept (x : Fin 24) : Prop := (15204343 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct18Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct18Op
  headRel := f14Direct18HeadRel
  argRel := f14Direct18ArgRel
  bad := f14Direct18Bad
  accept := f14Direct18Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct18Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s (.app .s .s)) .s) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct18_protected : PermanentlyProtected f14Direct18Input := by
  apply observation_certificate_sound f14Direct18Certificate
  change f14Direct18Accept (symbolicEval 0 1 f14Direct18Op f14Direct18Input)
  decide
#print axioms f14Direct18Certificate
#print axioms f14Direct18_protected

-- original: P=((S((((SS)S)S)S))S)
def f14Direct19Table : Array (Array (Fin 26)) := #[
  #[2, 4, 6, 3, 3, 9, 10, 10, 10, 10, 10, 10, 9, 14, 10, 16, 10, 18, 24, 18, 3, 3, 3, 18, 24, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 3, 3, 20, 20, 3],
  #[8, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[12, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[11, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[13, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 21, 21, 21, 3, 3, 3, 21, 21, 3],
  #[15, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 3, 3, 22, 22, 3],
  #[10, 3, 10, 3, 17, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 3, 3, 23, 23, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 3, 3, 23, 23, 3],
  #[19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 3, 3, 25, 25, 3]
]
def f14Direct19Op (x y : Fin 26) : Fin 26 := (f14Direct19Table[x.val]!)[y.val]!
def f14Direct19HeadMask : Array Nat := #[0, 0, 0, 48889864, 0, 0, 0, 0, 128, 0, 1024, 2048, 0, 2048, 0, 0, 0, 8519680, 0, 131072, 0, 2228224, 12582912, 41943040, 0, 41943040]
def f14Direct19ArgMask : Array Nat := #[0, 0, 1, 67108863, 2, 1, 4, 5, 1, 4128, 131045, 37, 5, 1, 8192, 8193, 32768, 26120245, 9043968, 26087461, 26083330, 26083365, 26091557, 27168821, 17039360, 27140133]
abbrev f14Direct19HeadRel (x y : Fin 26) : Prop := (f14Direct19HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct19ArgRel (x y : Fin 26) : Prop := (f14Direct19ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct19Bad (x : Fin 26) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct19Accept (x : Fin 26) : Prop := (60817399 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct19Certificate : ObservationCertificate (Fin 26) where
  s0 := 0
  h0 := 1
  op := f14Direct19Op
  headRel := f14Direct19HeadRel
  argRel := f14Direct19ArgRel
  bad := f14Direct19Bad
  accept := f14Direct19Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct19Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app (.app .s .s) .s) .s) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct19_protected : PermanentlyProtected f14Direct19Input := by
  apply observation_certificate_sound f14Direct19Certificate
  change f14Direct19Accept (symbolicEval 0 1 f14Direct19Op f14Direct19Input)
  decide
#print axioms f14Direct19Certificate
#print axioms f14Direct19_protected

-- generic: P=(((SS)S)(S((SS)S)))
def f14Direct20Table : Array (Array (Fin 27)) := #[
  #[2, 4, 6, 3, 3, 7, 6, 8, 6, 11, 6, 6, 13, 20, 13, 3, 13, 13, 13, 13, 20, 13, 13, 13, 13, 3, 13],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 15, 15, 3, 15],
  #[6, 3, 6, 3, 3, 6, 6, 9, 6, 6, 6, 6, 14, 14, 14, 3, 14, 21, 14, 14, 14, 14, 14, 14, 14, 3, 14],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 14, 14, 14, 3, 14],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[6, 3, 6, 3, 3, 6, 6, 6, 10, 6, 6, 6, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3, 17],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[6, 3, 6, 3, 12, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 23, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 23, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 24, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 23, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 25, 12, 23, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 23, 12, 12, 12, 12, 12, 12, 12, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 23, 12, 12, 12, 12, 26, 26, 26, 3, 12],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 25, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 25, 19, 22, 19, 19, 19, 19, 19, 19, 19, 3, 19]
]
def f14Direct20Op (x y : Fin 27) : Fin 27 := (f14Direct20Table[x.val]!)[y.val]!
def f14Direct20HeadMask : Array Nat := #[0, 0, 0, 46682120, 0, 0, 64, 0, 0, 1024, 0, 0, 528384, 0, 8409088, 0, 0, 0, 17039360, 34078720, 0, 4096, 38273024, 13111296, 67108864, 38273024, 524288]
def f14Direct20ArgMask : Array Nat := #[0, 0, 1, 134217727, 2, 1, 4069, 32, 128, 129, 384, 512, 100630517, 99569664, 100630501, 100626434, 100626464, 100626560, 100626817, 100663285, 1056768, 131073, 100663285, 100630501, 100626464, 100659617, 29491201]
abbrev f14Direct20HeadRel (x y : Fin 27) : Prop := (f14Direct20HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct20ArgRel (x y : Fin 27) : Prop := (f14Direct20ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct20Bad (x : Fin 27) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct20Accept (x : Fin 27) : Prop := (134217719 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct20Certificate : ObservationCertificate (Fin 27) where
  s0 := 0
  h0 := 1
  op := f14Direct20Op
  headRel := f14Direct20HeadRel
  argRel := f14Direct20ArgRel
  bad := f14Direct20Bad
  accept := f14Direct20Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct20Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) .s) (.app .s (.app (.app .s .s) .s)))) (.app .s (.hole 0))))
theorem f14Direct20_protected : PermanentlyProtected f14Direct20Input := by
  apply observation_certificate_sound f14Direct20Certificate
  change f14Direct20Accept (symbolicEval 0 1 f14Direct20Op f14Direct20Input)
  decide
#print axioms f14Direct20Certificate
#print axioms f14Direct20_protected

-- generic: P=(((SS)S)((SS)(SS)))
def f14Direct21Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 6, 6, 8, 6, 11, 6, 6, 13, 20, 13, 3, 13, 13, 13, 13, 20, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 6, 6, 9, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 10, 6, 6, 6, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 12, 6, 6, 6, 6, 6, 6, 6, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 12, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 12, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 21, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 12, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 22, 12, 12, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3],
  #[14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12, 12, 12, 3, 12, 12, 12, 12, 12, 12, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 19, 19, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 3]
]
def f14Direct21Op (x y : Fin 23) : Fin 23 := (f14Direct21Table[x.val]!)[y.val]!
def f14Direct21HeadMask : Array Nat := #[0, 0, 0, 4739080, 0, 0, 192, 0, 0, 1024, 0, 0, 2625536, 0, 86016, 0, 4096, 0, 2359296, 4718592, 0, 524288, 4718592]
def f14Direct21ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4069, 5, 128, 129, 384, 512, 4161525, 3100672, 4161509, 4157442, 4157445, 4157568, 4157825, 4194293, 1056768, 4157445, 4190597]
abbrev f14Direct21HeadRel (x y : Fin 23) : Prop := (f14Direct21HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct21ArgRel (x y : Fin 23) : Prop := (f14Direct21ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct21Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct21Accept (x : Fin 23) : Prop := (8388599 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct21Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f14Direct21Op
  headRel := f14Direct21HeadRel
  argRel := f14Direct21ArgRel
  bad := f14Direct21Bad
  accept := f14Direct21Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct21Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) .s) (.app (.app .s .s) (.app .s .s)))) (.app .s (.hole 0))))
theorem f14Direct21_protected : PermanentlyProtected f14Direct21Input := by
  apply observation_certificate_sound f14Direct21Certificate
  change f14Direct21Accept (symbolicEval 0 1 f14Direct21Op f14Direct21Input)
  decide
#print axioms f14Direct21Certificate
#print axioms f14Direct21_protected

-- generic: P=(((SS)S)(((SS)S)S))
def f14Direct22Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 6, 6, 6, 9, 6, 12, 6, 6, 14, 21, 14, 3, 14, 14, 14, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[8, 3, 6, 3, 3, 6, 6, 6, 10, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 11, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 13, 6, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 23, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3]
]
def f14Direct22Op (x y : Fin 24) : Fin 24 := (f14Direct22Table[x.val]!)[y.val]!
def f14Direct22HeadMask : Array Nat := #[0, 0, 0, 13803528, 0, 0, 1088, 0, 128, 0, 2048, 0, 0, 1056768, 0, 4759552, 0, 139264, 0, 4718592, 9437184, 0, 5242880, 9437184]
def f14Direct22ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 8165, 5, 1, 256, 257, 768, 1024, 8323061, 6201344, 8323045, 8314882, 8314885, 8315136, 8315649, 8388597, 2113536, 8314885, 8381189]
abbrev f14Direct22HeadRel (x y : Fin 24) : Prop := (f14Direct22HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct22ArgRel (x y : Fin 24) : Prop := (f14Direct22ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct22Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct22Accept (x : Fin 24) : Prop := (16777207 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct22Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct22Op
  headRel := f14Direct22HeadRel
  argRel := f14Direct22ArgRel
  bad := f14Direct22Bad
  accept := f14Direct22Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct22Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) .s) (.app (.app (.app .s .s) .s) .s))) (.app .s (.hole 0))))
theorem f14Direct22_protected : PermanentlyProtected f14Direct22Input := by
  apply observation_certificate_sound f14Direct22Certificate
  change f14Direct22Accept (symbolicEval 0 1 f14Direct22Op f14Direct22Input)
  decide
#print axioms f14Direct22Certificate
#print axioms f14Direct22_protected

-- generic: P=(((SS)(SS))((SS)S))
def f14Direct23Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 6, 6, 6, 6, 12, 6, 6, 14, 21, 14, 3, 14, 14, 14, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 10, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 11, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 13, 6, 6, 6, 6, 6, 6, 6, 6, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 23, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3]
]
def f14Direct23Op (x y : Fin 24) : Fin 24 := (f14Direct23Table[x.val]!)[y.val]!
def f14Direct23HeadMask : Array Nat := #[0, 0, 0, 13803528, 0, 0, 1728, 0, 0, 0, 2048, 0, 0, 1056768, 0, 827392, 0, 8192, 8192, 4718592, 9437184, 0, 1048576, 9437184]
def f14Direct23ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 8165, 5, 32, 33, 37, 544, 1024, 8323061, 6201344, 8323045, 8314882, 8314881, 8314913, 8315429, 8388597, 2113536, 8314881, 8380965]
abbrev f14Direct23HeadRel (x y : Fin 24) : Prop := (f14Direct23HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct23ArgRel (x y : Fin 24) : Prop := (f14Direct23ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct23Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct23Accept (x : Fin 24) : Prop := (16777207 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct23Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := f14Direct23Op
  headRel := f14Direct23HeadRel
  argRel := f14Direct23ArgRel
  bad := f14Direct23Bad
  accept := f14Direct23Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct23Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) (.app .s .s)) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
theorem f14Direct23_protected : PermanentlyProtected f14Direct23Input := by
  apply observation_certificate_sound f14Direct23Certificate
  change f14Direct23Accept (symbolicEval 0 1 f14Direct23Op f14Direct23Input)
  decide
#print axioms f14Direct23Certificate
#print axioms f14Direct23_protected

-- generic: P=(((S(SS))S)((SS)S))
def f14Direct24Table : Array (Array (Fin 31)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 11, 7, 7, 7, 7, 7, 15, 7, 17, 24, 17, 3, 17, 17, 17, 17, 24, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3, 19],
  #[7, 3, 7, 3, 3, 7, 7, 7, 12, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 25, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3, 21],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 16, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 27, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 27, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 28, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 27, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 29, 16, 27, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 27, 16, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 27, 16, 16, 16, 16, 30, 30, 30, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 29, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 3, 29],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 29, 23, 26, 23, 23, 23, 23, 23, 23, 23, 3, 23]
]
def f14Direct24Op (x y : Fin 31) : Fin 31 := (f14Direct24Table[x.val]!)[y.val]!
def f14Direct24HeadMask : Array Nat := #[0, 0, 0, 746913800, 0, 0, 0, 25216, 0, 0, 0, 0, 128, 8192, 8192, 0, 8454144, 0, 138739712, 0, 0, 262144, 272629760, 545259520, 0, 65536, 612368384, 209780736, 1073741824, 612368384, 8388608]
def f14Direct24ArgMask : Array Nat := #[0, 0, 1, 2147483647, 2, 1, 4, 65509, 32, 33, 5, 256, 257, 4385, 37, 16384, 1610088437, 1593114624, 1610088421, 1610022914, 1610022944, 1610023169, 1610027301, 1610612725, 16908288, 2097153, 1610612725, 1610088421, 1610022944, 1610551589, 471859201]
abbrev f14Direct24HeadRel (x y : Fin 31) : Prop := (f14Direct24HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct24ArgRel (x y : Fin 31) : Prop := (f14Direct24ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct24Bad (x : Fin 31) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct24Accept (x : Fin 31) : Prop := (2147483639 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct24Certificate : ObservationCertificate (Fin 31) where
  s0 := 0
  h0 := 1
  op := f14Direct24Op
  headRel := f14Direct24HeadRel
  argRel := f14Direct24ArgRel
  bad := f14Direct24Bad
  accept := f14Direct24Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct24Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
theorem f14Direct24_protected : PermanentlyProtected f14Direct24Input := by
  apply observation_certificate_sound f14Direct24Certificate
  change f14Direct24Accept (symbolicEval 0 1 f14Direct24Op f14Direct24Input)
  decide
#print axioms f14Direct24Certificate
#print axioms f14Direct24_protected

-- generic: P=((((SS)S)S)((SS)S))
def f14Direct25Table : Array (Array (Fin 25)) := #[
  #[2, 4, 6, 3, 3, 9, 6, 6, 6, 6, 6, 6, 13, 6, 15, 22, 15, 3, 15, 15, 15, 15, 22, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 10, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[8, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 11, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 12, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 11, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[6, 3, 6, 3, 14, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 23, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 24, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 24, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3]
]
def f14Direct25Op (x y : Fin 25) : Fin 25 := (f14Direct25Table[x.val]!)[y.val]!
def f14Direct25HeadMask : Array Nat := #[0, 0, 0, 27607048, 0, 0, 5184, 0, 128, 0, 0, 2048, 2048, 0, 2113536, 0, 1654784, 0, 16384, 16384, 9437184, 18874368, 0, 2097152, 18874368]
def f14Direct25ArgMask : Array Nat := #[0, 0, 1, 33554431, 2, 1, 16357, 5, 1, 32, 33, 1061, 33, 4096, 16646133, 12402688, 16646117, 16629762, 16629761, 16629793, 16630821, 16777205, 4227072, 16629761, 16761893]
abbrev f14Direct25HeadRel (x y : Fin 25) : Prop := (f14Direct25HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct25ArgRel (x y : Fin 25) : Prop := (f14Direct25ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct25Bad (x : Fin 25) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct25Accept (x : Fin 25) : Prop := (33554423 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct25Certificate : ObservationCertificate (Fin 25) where
  s0 := 0
  h0 := 1
  op := f14Direct25Op
  headRel := f14Direct25HeadRel
  argRel := f14Direct25ArgRel
  bad := f14Direct25Bad
  accept := f14Direct25Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct25Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) .s) .s) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
theorem f14Direct25_protected : PermanentlyProtected f14Direct25Input := by
  apply observation_certificate_sound f14Direct25Certificate
  change f14Direct25Accept (symbolicEval 0 1 f14Direct25Op f14Direct25Input)
  decide
#print axioms f14Direct25Certificate
#print axioms f14Direct25_protected

-- generic: P=(((S(SS))(SS))(SS))
def f14Direct26Table : Array (Array (Fin 25)) := #[
  #[2, 4, 6, 3, 3, 5, 5, 9, 5, 5, 5, 5, 13, 5, 15, 22, 15, 3, 15, 15, 15, 15, 22, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 5, 5, 10, 5, 5, 5, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[5, 3, 8, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[5, 3, 5, 3, 3, 5, 5, 11, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[5, 3, 12, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 11, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[5, 3, 5, 3, 14, 5, 5, 5, 5, 5, 5, 5, 5, 5, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 23, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 24, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 24, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3]
]
def f14Direct26Op (x y : Fin 25) : Fin 25 := (f14Direct26Table[x.val]!)[y.val]!
def f14Direct26HeadMask : Array Nat := #[0, 0, 0, 18956296, 0, 2208, 0, 0, 0, 0, 0, 2048, 2048, 0, 10502144, 0, 1392640, 0, 16384, 16384, 9437184, 18874368, 0, 2097152, 18874368]
def f14Direct26ArgMask : Array Nat := #[0, 0, 1, 33554431, 2, 16357, 4, 5, 4, 128, 129, 1157, 4, 4096, 16646133, 12402688, 16646117, 16629762, 16629765, 16629889, 16630917, 16777205, 4227072, 16629765, 16761989]
abbrev f14Direct26HeadRel (x y : Fin 25) : Prop := (f14Direct26HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct26ArgRel (x y : Fin 25) : Prop := (f14Direct26ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct26Bad (x : Fin 25) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct26Accept (x : Fin 25) : Prop := (33554423 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct26Certificate : ObservationCertificate (Fin 25) where
  s0 := 0
  h0 := 1
  op := f14Direct26Op
  headRel := f14Direct26HeadRel
  argRel := f14Direct26ArgRel
  bad := f14Direct26Bad
  accept := f14Direct26Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct26Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s .s)) (.app .s .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct26_protected : PermanentlyProtected f14Direct26Input := by
  apply observation_certificate_sound f14Direct26Certificate
  change f14Direct26Accept (symbolicEval 0 1 f14Direct26Op f14Direct26Input)
  decide
#print axioms f14Direct26Certificate
#print axioms f14Direct26_protected

-- generic: P=((((SS)S)(SS))(SS))
def f14Direct27Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 8, 8, 8, 8, 13, 8, 16, 8, 8, 8, 8, 18, 25, 18, 3, 18, 18, 18, 18, 25, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 14, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 9, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 10, 3, 3, 8, 11, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 15, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 12, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 15, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 15, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[8, 3, 8, 3, 17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 27, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 26, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 24],
  #[19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 26, 24, 24, 24, 24, 24, 3, 24]
]
def f14Direct27Op (x y : Fin 28) : Fin 28 := (f14Direct27Table[x.val]!)[y.val]!
def f14Direct27HeadMask : Array Nat := #[0, 0, 0, 84541448, 0, 0, 0, 0, 37760, 2048, 0, 0, 32768, 0, 0, 32768, 0, 16908288, 0, 4849664, 0, 131072, 138412032, 131072, 83886080, 0, 83886080, 16777216]
def f14Direct27ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 5, 131045, 5, 4, 68, 5, 1024, 1025, 17477, 4096, 200278005, 166330368, 200277989, 200146946, 200146948, 200164421, 200147969, 201326581, 33816576, 201212997, 200146948]
abbrev f14Direct27HeadRel (x y : Fin 28) : Prop := (f14Direct27HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct27ArgRel (x y : Fin 28) : Prop := (f14Direct27ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct27Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct27Accept (x : Fin 28) : Prop := (268435447 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct27Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := f14Direct27Op
  headRel := f14Direct27HeadRel
  argRel := f14Direct27ArgRel
  bad := f14Direct27Bad
  accept := f14Direct27Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct27Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) .s) (.app .s .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct27_protected : PermanentlyProtected f14Direct27Input := by
  apply observation_certificate_sound f14Direct27Certificate
  change f14Direct27Accept (symbolicEval 0 1 f14Direct27Op f14Direct27Input)
  decide
#print axioms f14Direct27Certificate
#print axioms f14Direct27_protected

-- generic: P=(((S(S(SS)))S)(SS))
def f14Direct28Table : Array (Array (Fin 27)) := #[
  #[2, 4, 6, 3, 3, 5, 7, 5, 5, 12, 5, 5, 5, 5, 15, 5, 17, 24, 17, 3, 17, 17, 17, 17, 24, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 5, 3, 3, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[5, 3, 8, 3, 3, 5, 5, 5, 5, 13, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[10, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[5, 3, 5, 3, 3, 5, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 11, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 14, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 11, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[5, 3, 5, 3, 16, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 26, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 25, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 25, 23, 23, 23, 23, 23, 3, 23]
]
def f14Direct28Op (x y : Fin 27) : Fin 27 := (f14Direct28Table[x.val]!)[y.val]!
def f14Direct28HeadMask : Array Nat := #[0, 0, 0, 42270728, 0, 16416, 0, 0, 0, 0, 0, 2048, 0, 0, 2048, 0, 8454144, 0, 2424832, 0, 65536, 69206016, 65536, 41943040, 0, 41943040, 8388608]
def f14Direct28ArgMask : Array Nat := #[0, 0, 1, 134217727, 2, 65509, 4, 64, 4, 65, 65, 8773, 512, 516, 69, 16384, 100138997, 83165184, 100138981, 100073474, 100073537, 100082245, 100073988, 100663285, 16908288, 100606533, 100073537]
abbrev f14Direct28HeadRel (x y : Fin 27) : Prop := (f14Direct28HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct28ArgRel (x y : Fin 27) : Prop := (f14Direct28ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct28Bad (x : Fin 27) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct28Accept (x : Fin 27) : Prop := (134217719 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct28Certificate : ObservationCertificate (Fin 27) where
  s0 := 0
  h0 := 1
  op := f14Direct28Op
  headRel := f14Direct28HeadRel
  argRel := f14Direct28ArgRel
  bad := f14Direct28Bad
  accept := f14Direct28Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct28Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s (.app .s .s))) .s) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct28_protected : PermanentlyProtected f14Direct28Input := by
  apply observation_certificate_sound f14Direct28Certificate
  change f14Direct28Accept (symbolicEval 0 1 f14Direct28Op f14Direct28Input)
  decide
#print axioms f14Direct28Certificate
#print axioms f14Direct28_protected

-- generic: P=(((S((SS)S))S)(SS))
def f14Direct29Table : Array (Array (Fin 29)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 17, 7, 19, 26, 19, 3, 19, 19, 19, 19, 26, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[7, 3, 9, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 11, 7, 7, 7, 7, 15, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 16, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[7, 3, 7, 3, 18, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 28, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 27, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3, 27],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 27, 25, 25, 25, 25, 25, 3, 25]
]
def f14Direct29Op (x y : Fin 29) : Fin 29 := (f14Direct29Table[x.val]!)[y.val]!
def f14Direct29HeadMask : Array Nat := #[0, 0, 0, 169082888, 0, 0, 0, 74368, 0, 2048, 0, 0, 0, 8192, 0, 0, 8192, 0, 302252032, 0, 13893632, 0, 262144, 276824064, 262144, 167772160, 0, 167772160, 33554432]
def f14Direct29ArgMask : Array Nat := #[0, 0, 1, 536870911, 2, 1, 4, 262117, 32, 5, 65, 68, 33, 34885, 2048, 2052, 37, 65536, 400556021, 332660736, 400556005, 400293890, 400293956, 400328805, 400295940, 402653173, 67633152, 402425957, 400293956]
abbrev f14Direct29HeadRel (x y : Fin 29) : Prop := (f14Direct29HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct29ArgRel (x y : Fin 29) : Prop := (f14Direct29ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct29Bad (x : Fin 29) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct29Accept (x : Fin 29) : Prop := (536870903 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct29Certificate : ObservationCertificate (Fin 29) where
  s0 := 0
  h0 := 1
  op := f14Direct29Op
  headRel := f14Direct29HeadRel
  argRel := f14Direct29ArgRel
  bad := f14Direct29Bad
  accept := f14Direct29Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct29Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app (.app .s .s) .s)) .s) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct29_protected : PermanentlyProtected f14Direct29Input := by
  apply observation_certificate_sound f14Direct29Certificate
  change f14Direct29Accept (symbolicEval 0 1 f14Direct29Op f14Direct29Input)
  decide
#print axioms f14Direct29Certificate
#print axioms f14Direct29_protected

-- generic: P=((((S(SS))S)S)(SS))
def f14Direct30Table : Array (Array (Fin 29)) := #[
  #[2, 4, 6, 3, 3, 8, 8, 8, 8, 8, 8, 14, 8, 8, 8, 8, 17, 8, 19, 26, 19, 3, 19, 19, 19, 19, 26, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 15, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 9, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[10, 3, 11, 3, 3, 8, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 12, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 12, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[13, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[8, 3, 16, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[8, 3, 8, 3, 18, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 28, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 27, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3, 27],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 27, 25, 25, 25, 25, 25, 3, 25]
]
def f14Direct30Op (x y : Fin 29) : Fin 29 := (f14Direct30Table[x.val]!)[y.val]!
def f14Direct30HeadMask : Array Nat := #[0, 0, 0, 169082888, 0, 0, 0, 0, 70016, 512, 0, 0, 4096, 512, 0, 0, 4096, 0, 33816576, 0, 9699328, 0, 262144, 276824064, 262144, 167772160, 0, 167772160, 33554432]
def f14Direct30ArgMask : Array Nat := #[0, 0, 1, 536870911, 2, 1, 4, 5, 262117, 69, 5, 4, 34885, 5, 2048, 2049, 5, 65536, 400556021, 332660736, 400556005, 400293890, 400293892, 400328773, 400295937, 402653173, 67633152, 402425925, 400293892]
abbrev f14Direct30HeadRel (x y : Fin 29) : Prop := (f14Direct30HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct30ArgRel (x y : Fin 29) : Prop := (f14Direct30ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct30Bad (x : Fin 29) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct30Accept (x : Fin 29) : Prop := (536870903 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct30Certificate : ObservationCertificate (Fin 29) where
  s0 := 0
  h0 := 1
  op := f14Direct30Op
  headRel := f14Direct30HeadRel
  argRel := f14Direct30ArgRel
  bad := f14Direct30Bad
  accept := f14Direct30Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct30Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s (.app .s .s)) .s) .s) (.app .s .s))) (.app .s (.hole 0))))
theorem f14Direct30_protected : PermanentlyProtected f14Direct30Input := by
  apply observation_certificate_sound f14Direct30Certificate
  change f14Direct30Accept (symbolicEval 0 1 f14Direct30Op f14Direct30Input)
  decide
#print axioms f14Direct30Certificate
#print axioms f14Direct30_protected

-- generic: P=(((S(SS))((SS)S))S)
def f14Direct31Table : Array (Array (Fin 26)) := #[
  #[2, 4, 6, 3, 3, 9, 9, 9, 11, 9, 9, 9, 9, 14, 9, 16, 23, 16, 3, 16, 16, 16, 16, 23, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[8, 3, 9, 3, 3, 9, 9, 9, 12, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[9, 3, 9, 3, 3, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[13, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 12, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[9, 3, 9, 3, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 24, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 25, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 22, 3],
  #[17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 25, 22, 22, 22, 22, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3]
]
def f14Direct31Op (x y : Fin 26) : Fin 26 := (f14Direct31Table[x.val]!)[y.val]!
def f14Direct31HeadMask : Array Nat := #[0, 0, 0, 57311240, 0, 0, 0, 0, 128, 512, 0, 0, 4096, 4096, 0, 4227072, 0, 16941056, 0, 557056, 0, 18874368, 37748736, 0, 20971520, 37748736]
def f14Direct31ArgMask : Array Nat := #[0, 0, 1, 67108863, 2, 1, 4, 5, 1, 32741, 36, 256, 2305, 37, 8192, 33292277, 24805376, 33292261, 33259522, 33259525, 33259776, 33261861, 33554421, 8454144, 33259525, 33524005]
abbrev f14Direct31HeadRel (x y : Fin 26) : Prop := (f14Direct31HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct31ArgRel (x y : Fin 26) : Prop := (f14Direct31ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct31Bad (x : Fin 26) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct31Accept (x : Fin 26) : Prop := (67108855 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct31Certificate : ObservationCertificate (Fin 26) where
  s0 := 0
  h0 := 1
  op := f14Direct31Op
  headRel := f14Direct31HeadRel
  argRel := f14Direct31ArgRel
  bad := f14Direct31Bad
  accept := f14Direct31Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct31Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s .s)) (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct31_protected : PermanentlyProtected f14Direct31Input := by
  apply observation_certificate_sound f14Direct31Certificate
  change f14Direct31Accept (symbolicEval 0 1 f14Direct31Op f14Direct31Input)
  decide
#print axioms f14Direct31Certificate
#print axioms f14Direct31_protected

-- generic: P=((((SS)S)((SS)S))S)
def f14Direct32Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 6, 6, 6, 6, 13, 6, 16, 6, 6, 6, 6, 18, 25, 18, 3, 18, 18, 18, 18, 25, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 6, 6, 6, 6, 6, 14, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 6, 3, 3, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 15, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[10, 3, 6, 3, 3, 6, 6, 6, 11, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[12, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[15, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 15, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[6, 3, 6, 3, 17, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 27, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 26, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 24],
  #[19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 3, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 26, 24, 24, 24, 24, 24, 3, 24]
]
def f14Direct32Op (x y : Fin 28) : Fin 28 := (f14Direct32Table[x.val]!)[y.val]!
def f14Direct32HeadMask : Array Nat := #[0, 0, 0, 225050632, 0, 0, 21056, 128, 0, 2048, 0, 0, 32768, 0, 0, 32768, 0, 16908288, 0, 13238272, 0, 131072, 138412032, 131072, 83886080, 0, 83886080, 16777216]
def f14Direct32ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 131045, 5, 32, 33, 33, 288, 33, 1024, 1025, 17701, 4096, 200278005, 166330368, 200277989, 200146946, 200146977, 200164645, 200147969, 201326581, 33816576, 201213221, 200146977]
abbrev f14Direct32HeadRel (x y : Fin 28) : Prop := (f14Direct32HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct32ArgRel (x y : Fin 28) : Prop := (f14Direct32ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct32Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct32Accept (x : Fin 28) : Prop := (268435447 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct32Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := f14Direct32Op
  headRel := f14Direct32HeadRel
  argRel := f14Direct32ArgRel
  bad := f14Direct32Bad
  accept := f14Direct32Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct32Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) .s) (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct32_protected : PermanentlyProtected f14Direct32Input := by
  apply observation_certificate_sound f14Direct32Certificate
  change f14Direct32Accept (symbolicEval 0 1 f14Direct32Op f14Direct32Input)
  decide
#print axioms f14Direct32Certificate
#print axioms f14Direct32_protected

-- generic: P=(((S(S(SS)))(SS))S)
def f14Direct33Table : Array (Array (Fin 33)) := #[
  #[2, 4, 6, 3, 3, 8, 11, 7, 12, 7, 7, 7, 7, 7, 7, 7, 17, 7, 19, 26, 19, 3, 19, 19, 19, 19, 26, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3, 21],
  #[7, 3, 7, 3, 3, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 27, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 15, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 23, 23, 23, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3, 23],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 24],
  #[16, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 18, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 29, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 29, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 30, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 29, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 31, 18, 29, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 29, 18, 18, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 29, 18, 18, 18, 18, 32, 32, 32, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 31, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3, 31],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 31, 25, 28, 25, 25, 25, 25, 25, 25, 25, 3, 25]
]
def f14Direct33Op (x y : Fin 33) : Fin 33 := (f14Direct33Table[x.val]!)[y.val]!
def f14Direct33HeadMask : Array Nat := #[0, 0, 0, 3004432392, 0, 0, 0, 17024, 0, 0, 0, 0, 0, 128, 16384, 0, 16384, 0, 33816576, 0, 554958848, 0, 0, 1048576, 1090519040, 2181038080, 0, 262144, 2449473536, 839122944, 4294967296, 2449473536, 33554432]
def f14Direct33ArgMask : Array Nat := #[0, 0, 1, 8589934591, 2, 1, 4, 262117, 32, 33, 5, 64, 256, 257, 8485, 68, 69, 65536, 6440353781, 6372458496, 6440353765, 6440091650, 6440091680, 6440091905, 6440100197, 6442450933, 67633152, 8388609, 6442450933, 6440353765, 6440091680, 6442197349, 1887436801]
abbrev f14Direct33HeadRel (x y : Fin 33) : Prop := (f14Direct33HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct33ArgRel (x y : Fin 33) : Prop := (f14Direct33ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct33Bad (x : Fin 33) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct33Accept (x : Fin 33) : Prop := (8589934583 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct33Certificate : ObservationCertificate (Fin 33) where
  s0 := 0
  h0 := 1
  op := f14Direct33Op
  headRel := f14Direct33HeadRel
  argRel := f14Direct33ArgRel
  bad := f14Direct33Bad
  accept := f14Direct33Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct33Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s (.app .s .s))) (.app .s .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct33_protected : PermanentlyProtected f14Direct33Input := by
  apply observation_certificate_sound f14Direct33Certificate
  change f14Direct33Accept (symbolicEval 0 1 f14Direct33Op f14Direct33Input)
  decide
#print axioms f14Direct33Certificate
#print axioms f14Direct33_protected

-- generic: P=(((S((SS)S))(SS))S)
def f14Direct34Table : Array (Array (Fin 25)) := #[
  #[2, 4, 6, 3, 3, 8, 6, 6, 6, 6, 6, 6, 13, 6, 15, 22, 15, 3, 15, 15, 15, 15, 22, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[7, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 10, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 11, 3, 3, 6, 6, 6, 6, 10, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[12, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[6, 3, 6, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[6, 3, 6, 3, 14, 6, 6, 6, 6, 6, 6, 6, 6, 6, 16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 23, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 24, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 14, 14, 3, 14, 14, 14, 14, 14, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 24, 21, 21, 21, 21, 21, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3]
]
def f14Direct34Op (x y : Fin 25) : Fin 25 := (f14Direct34Table[x.val]!)[y.val]!
def f14Direct34HeadMask : Array Nat := #[0, 0, 0, 28655624, 0, 0, 576, 128, 0, 0, 1024, 0, 1024, 0, 2113536, 0, 606208, 0, 16384, 16384, 9437184, 18874368, 0, 2097152, 18874368]
def f14Direct34ArgMask : Array Nat := #[0, 0, 1, 33554431, 2, 1, 16357, 5, 32, 33, 549, 36, 37, 4096, 16646133, 12402688, 16646117, 16629762, 16629761, 16629793, 16630309, 16777205, 4227072, 16629761, 16761381]
abbrev f14Direct34HeadRel (x y : Fin 25) : Prop := (f14Direct34HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct34ArgRel (x y : Fin 25) : Prop := (f14Direct34ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct34Bad (x : Fin 25) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct34Accept (x : Fin 25) : Prop := (33554423 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct34Certificate : ObservationCertificate (Fin 25) where
  s0 := 0
  h0 := 1
  op := f14Direct34Op
  headRel := f14Direct34HeadRel
  argRel := f14Direct34ArgRel
  bad := f14Direct34Bad
  accept := f14Direct34Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct34Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app (.app .s .s) .s)) (.app .s .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct34_protected : PermanentlyProtected f14Direct34Input := by
  apply observation_certificate_sound f14Direct34Certificate
  change f14Direct34Accept (symbolicEval 0 1 f14Direct34Op f14Direct34Input)
  decide
#print axioms f14Direct34Certificate
#print axioms f14Direct34_protected

-- generic: P=((((SS)(SS))(SS))S)
def f14Direct35Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 8, 8, 8, 8, 13, 8, 8, 8, 8, 16, 8, 18, 25, 18, 3, 18, 18, 18, 18, 25, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 14, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[8, 3, 8, 3, 3, 8, 8, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[10, 3, 11, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[15, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[14, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 14, 8, 8, 8, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 23, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 23, 3],
  #[8, 3, 8, 3, 17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 26, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 27, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 3],
  #[19, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 17, 17, 17, 17, 17, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 24, 24, 24, 27, 24, 24, 24, 24, 24, 24, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3]
]
def f14Direct35Op (x y : Fin 28) : Fin 28 := (f14Direct35Table[x.val]!)[y.val]!
def f14Direct35HeadMask : Array Nat := #[0, 0, 0, 229244936, 0, 0, 0, 0, 36224, 0, 512, 4096, 0, 0, 16384, 16384, 0, 84017152, 0, 78249984, 0, 2228224, 0, 75497472, 150994944, 0, 83886080, 150994944]
def f14Direct35ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 5, 131045, 33, 5, 5, 132, 1024, 9349, 5, 32768, 133169141, 99221504, 133169125, 133038082, 133038117, 133039104, 133047429, 134217717, 33816576, 133038117, 134096037]
abbrev f14Direct35HeadRel (x y : Fin 28) : Prop := (f14Direct35HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct35ArgRel (x y : Fin 28) : Prop := (f14Direct35ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct35Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct35Accept (x : Fin 28) : Prop := (268435447 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct35Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := f14Direct35Op
  headRel := f14Direct35HeadRel
  argRel := f14Direct35ArgRel
  bad := f14Direct35Bad
  accept := f14Direct35Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct35Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) (.app .s .s)) (.app .s .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct35_protected : PermanentlyProtected f14Direct35Input := by
  apply observation_certificate_sound f14Direct35Certificate
  change f14Direct35Accept (symbolicEval 0 1 f14Direct35Op f14Direct35Input)
  decide
#print axioms f14Direct35Certificate
#print axioms f14Direct35_protected

-- generic: P=(((((SS)S)S)(SS))S)
def f14Direct36Table : Array (Array (Fin 29)) := #[
  #[2, 4, 6, 3, 3, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 17, 9, 19, 26, 19, 3, 19, 19, 19, 19, 26, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 21, 3],
  #[8, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 15, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 9, 3, 3, 9, 9, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[11, 3, 12, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 13, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[15, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[16, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 15, 9, 9, 9, 23, 23, 23, 3, 23, 23, 23, 23, 23, 23, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 3],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 3],
  #[9, 3, 9, 3, 18, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 25, 25, 25, 25, 25, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 27, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 28, 18, 18, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3],
  #[20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 28, 25, 25, 25, 25, 25, 25, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 3]
]
def f14Direct36Op (x y : Fin 29) : Fin 29 := (f14Direct36Table[x.val]!)[y.val]!
def f14Direct36HeadMask : Array Nat := #[0, 0, 0, 458489864, 0, 0, 0, 0, 128, 76288, 0, 1024, 4096, 4096, 0, 32768, 32768, 0, 168034304, 0, 156499968, 0, 4456448, 0, 150994944, 301989888, 0, 167772160, 301989888]
def f14Direct36ArgMask : Array Nat := #[0, 0, 1, 536870911, 2, 1, 4, 5, 1, 262117, 33, 5, 133, 5, 2048, 18565, 5, 65536, 266338293, 198443008, 266338277, 266076162, 266076197, 266078208, 266094725, 268435445, 67633152, 266076197, 268191909]
abbrev f14Direct36HeadRel (x y : Fin 29) : Prop := (f14Direct36HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct36ArgRel (x y : Fin 29) : Prop := (f14Direct36ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct36Bad (x : Fin 29) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct36Accept (x : Fin 29) : Prop := (536870903 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct36Certificate : ObservationCertificate (Fin 29) where
  s0 := 0
  h0 := 1
  op := f14Direct36Op
  headRel := f14Direct36HeadRel
  argRel := f14Direct36ArgRel
  bad := f14Direct36Bad
  accept := f14Direct36Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct36Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app (.app .s .s) .s) .s) (.app .s .s)) .s)) (.app .s (.hole 0))))
theorem f14Direct36_protected : PermanentlyProtected f14Direct36Input := by
  apply observation_certificate_sound f14Direct36Certificate
  change f14Direct36Accept (symbolicEval 0 1 f14Direct36Op f14Direct36Input)
  decide
#print axioms f14Direct36Certificate
#print axioms f14Direct36_protected

-- generic: P=(((S(S(S(SS))))S)S)
def f14Direct37Table : Array (Array (Fin 29)) := #[
  #[2, 4, 6, 3, 3, 5, 7, 11, 5, 13, 5, 5, 5, 5, 5, 5, 17, 5, 19, 26, 19, 3, 19, 19, 19, 19, 26, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 5, 3, 3, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 8, 3, 3, 5, 5, 5, 5, 14, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[10, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 5, 3, 3, 5, 12, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 12, 5, 5, 5, 5, 5, 5, 5, 5, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[5, 3, 12, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[15, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 12, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[16, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[5, 3, 5, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[5, 3, 5, 3, 18, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 28, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 27, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 3, 25],
  #[20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 18, 18, 3, 18, 18, 18, 18, 18, 3, 18],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3, 27],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 27, 25, 25, 25, 25, 25, 3, 25]
]
def f14Direct37Op (x y : Fin 29) : Fin 29 := (f14Direct37Table[x.val]!)[y.val]!
def f14Direct37HeadMask : Array Nat := #[0, 0, 0, 177471496, 0, 32, 0, 0, 0, 0, 0, 0, 4096, 0, 0, 0, 4096, 0, 33816576, 0, 1310720, 0, 262144, 276824064, 262144, 167772160, 0, 167772160, 33554432]
def f14Direct37ArgMask : Array Nat := #[0, 0, 1, 536870911, 2, 262117, 4, 64, 4, 65, 65, 128, 16965, 512, 516, 129, 129, 65536, 400556021, 332660736, 400556005, 400293890, 400293953, 400310981, 400294404, 402653173, 67633152, 402408133, 400293953]
abbrev f14Direct37HeadRel (x y : Fin 29) : Prop := (f14Direct37HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct37ArgRel (x y : Fin 29) : Prop := (f14Direct37ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct37Bad (x : Fin 29) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct37Accept (x : Fin 29) : Prop := (536870903 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct37Certificate : ObservationCertificate (Fin 29) where
  s0 := 0
  h0 := 1
  op := f14Direct37Op
  headRel := f14Direct37HeadRel
  argRel := f14Direct37ArgRel
  bad := f14Direct37Bad
  accept := f14Direct37Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct37Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s (.app .s (.app .s .s)))) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct37_protected : PermanentlyProtected f14Direct37Input := by
  apply observation_certificate_sound f14Direct37Certificate
  change f14Direct37Accept (symbolicEval 0 1 f14Direct37Op f14Direct37Input)
  decide
#print axioms f14Direct37Certificate
#print axioms f14Direct37_protected

-- generic: P=(((S(S((SS)S)))S)S)
def f14Direct38Table : Array (Array (Fin 31)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 13, 7, 7, 15, 7, 7, 7, 7, 7, 7, 19, 7, 21, 28, 21, 3, 21, 21, 21, 21, 28, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[7, 3, 9, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 11, 7, 7, 7, 7, 16, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 14, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[17, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 26, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[18, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 20, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 3, 27, 27, 27, 27, 27, 3, 27],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 30, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 29, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3, 27],
  #[22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 3, 29],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 29, 27, 27, 27, 27, 27, 3, 27]
]
def f14Direct38Op (x y : Fin 31) : Fin 31 := (f14Direct38Table[x.val]!)[y.val]!
def f14Direct38HeadMask : Array Nat := #[0, 0, 0, 709885960, 0, 0, 0, 17024, 0, 2048, 0, 0, 0, 0, 16384, 0, 0, 0, 16384, 0, 1209008128, 0, 55574528, 0, 1048576, 1107296256, 1048576, 671088640, 0, 671088640, 134217728]
def f14Direct38ArgMask : Array Nat := #[0, 0, 1, 2147483647, 2, 1, 4, 1048549, 32, 5, 65, 68, 33, 256, 67685, 2048, 2052, 257, 257, 262144, 1602224117, 1330642944, 1602224101, 1601175554, 1601175620, 1601243493, 1601177604, 1610612725, 270532608, 1609632101, 1601175620]
abbrev f14Direct38HeadRel (x y : Fin 31) : Prop := (f14Direct38HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct38ArgRel (x y : Fin 31) : Prop := (f14Direct38ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct38Bad (x : Fin 31) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct38Accept (x : Fin 31) : Prop := (2147483639 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct38Certificate : ObservationCertificate (Fin 31) where
  s0 := 0
  h0 := 1
  op := f14Direct38Op
  headRel := f14Direct38HeadRel
  argRel := f14Direct38ArgRel
  bad := f14Direct38Bad
  accept := f14Direct38Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct38Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct38_protected : PermanentlyProtected f14Direct38Input := by
  apply observation_certificate_sound f14Direct38Certificate
  change f14Direct38Accept (symbolicEval 0 1 f14Direct38Op f14Direct38Input)
  decide
#print axioms f14Direct38Certificate
#print axioms f14Direct38_protected

-- generic: P=(((S((S(SS))S))S)S)
def f14Direct39Table : Array (Array (Fin 30)) := #[
  #[2, 4, 6, 3, 3, 8, 8, 8, 8, 8, 13, 14, 8, 8, 8, 8, 8, 18, 8, 20, 27, 20, 3, 20, 20, 20, 20, 27, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 15, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[8, 3, 9, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[10, 3, 11, 3, 3, 8, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 12, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 12, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[16, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 12, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[17, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[8, 3, 8, 3, 19, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 29, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 28, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 26, 26, 26, 26, 3, 26],
  #[21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 28, 28, 28, 28, 28, 28, 28, 28, 28, 3, 28],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 28, 26, 26, 26, 26, 26, 3, 26]
]
def f14Direct39Op (x y : Fin 30) : Fin 30 := (f14Direct39Table[x.val]!)[y.val]!
def f14Direct39HeadMask : Array Nat := #[0, 0, 0, 354942984, 0, 0, 0, 0, 4480, 512, 0, 0, 4096, 0, 0, 0, 0, 4096, 0, 67633152, 0, 19398656, 0, 524288, 553648128, 524288, 335544320, 0, 335544320, 67108864]
def f14Direct39ArgMask : Array Nat := #[0, 0, 1, 1073741823, 2, 1, 4, 5, 524261, 69, 5, 4, 34885, 1024, 2048, 2049, 1025, 1025, 131072, 801112053, 665321472, 801112037, 800587778, 800587780, 800623685, 800589825, 805306357, 135266304, 804817989, 800587780]
abbrev f14Direct39HeadRel (x y : Fin 30) : Prop := (f14Direct39HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct39ArgRel (x y : Fin 30) : Prop := (f14Direct39ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct39Bad (x : Fin 30) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct39Accept (x : Fin 30) : Prop := (1073741815 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct39Certificate : ObservationCertificate (Fin 30) where
  s0 := 0
  h0 := 1
  op := f14Direct39Op
  headRel := f14Direct39HeadRel
  argRel := f14Direct39ArgRel
  bad := f14Direct39Bad
  accept := f14Direct39Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct39Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app (.app .s (.app .s .s)) .s)) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct39_protected : PermanentlyProtected f14Direct39Input := by
  apply observation_certificate_sound f14Direct39Certificate
  change f14Direct39Accept (symbolicEval 0 1 f14Direct39Op f14Direct39Input)
  decide
#print axioms f14Direct39Certificate
#print axioms f14Direct39_protected

-- generic: P=((((S(SS))(SS))S)S)
def f14Direct40Table : Array (Array (Fin 30)) := #[
  #[2, 4, 6, 3, 3, 8, 9, 9, 9, 9, 9, 9, 15, 9, 9, 9, 9, 18, 9, 20, 27, 20, 3, 20, 20, 20, 20, 27, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 9, 9, 9, 9, 9, 9, 9, 16, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[7, 3, 9, 3, 3, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 11, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 13, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[12, 3, 9, 3, 3, 9, 9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[13, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[14, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 23, 23, 23, 3, 23, 23, 23, 23, 23, 3, 23],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[17, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 13, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[9, 3, 9, 3, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[9, 3, 9, 3, 19, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 21, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 29, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 28, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 26, 26, 26, 26, 3, 26],
  #[21, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 19, 19, 19, 19, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 28, 28, 28, 28, 28, 28, 28, 28, 28, 3, 28],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 28, 26, 26, 26, 26, 26, 3, 26]
]
def f14Direct40Op (x y : Fin 30) : Fin 30 := (f14Direct40Table[x.val]!)[y.val]!
def f14Direct40HeadMask : Array Nat := #[0, 0, 0, 900202504, 0, 0, 0, 128, 0, 66048, 1024, 0, 0, 8192, 1024, 0, 0, 8192, 0, 67633152, 0, 36175872, 0, 524288, 553648128, 524288, 335544320, 0, 335544320, 67108864]
def f14Direct40ArgMask : Array Nat := #[0, 0, 1, 1073741823, 2, 1, 4, 5, 32, 524261, 289, 4, 33, 69925, 5, 4096, 4097, 5, 131072, 801112053, 665321472, 801112037, 800587778, 800587809, 800657701, 800591873, 805306357, 135266304, 804852005, 800587809]
abbrev f14Direct40HeadRel (x y : Fin 30) : Prop := (f14Direct40HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct40ArgRel (x y : Fin 30) : Prop := (f14Direct40ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct40Bad (x : Fin 30) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct40Accept (x : Fin 30) : Prop := (1073741815 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct40Certificate : ObservationCertificate (Fin 30) where
  s0 := 0
  h0 := 1
  op := f14Direct40Op
  headRel := f14Direct40HeadRel
  argRel := f14Direct40ArgRel
  bad := f14Direct40Bad
  accept := f14Direct40Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct40Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s (.app .s .s)) (.app .s .s)) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct40_protected : PermanentlyProtected f14Direct40Input := by
  apply observation_certificate_sound f14Direct40Certificate
  change f14Direct40Accept (symbolicEval 0 1 f14Direct40Op f14Direct40Input)
  decide
#print axioms f14Direct40Certificate
#print axioms f14Direct40_protected

-- generic: P=(((((SS)S)(SS))S)S)
def f14Direct41Table : Array (Array (Fin 34)) := #[
  #[2, 4, 6, 3, 3, 7, 7, 7, 7, 13, 7, 7, 7, 7, 7, 18, 7, 7, 7, 7, 22, 24, 7, 7, 31, 24, 3, 24, 24, 24, 24, 31, 3, 24],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 3, 3, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[7, 3, 8, 3, 3, 7, 7, 7, 7, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[9, 3, 7, 3, 3, 7, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 20, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[14, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[15, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[16, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 14, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[17, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 27, 7, 7, 27, 27, 3, 27, 27, 27, 27, 27, 3, 27],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 23, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 27, 7, 7, 27, 27, 3, 27, 27, 27, 27, 27, 3, 27],
  #[7, 3, 7, 3, 21, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 25, 7, 7, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 28, 7, 7, 28, 28, 3, 28, 28, 28, 28, 28, 3, 28],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 3, 3, 29, 29, 3, 29, 29, 29, 29, 29, 3, 29],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 25, 7, 17, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 30, 7, 7, 30, 30, 3, 30, 30, 30, 30, 30, 3, 30],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 32, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 3, 21, 21, 21, 33, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 3, 29],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[25, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 21, 21, 3, 21, 21, 21, 21, 21, 3, 21],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 32, 3, 3, 32, 32, 32, 32, 32, 32, 32, 32, 3, 32],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 3, 3, 29, 29, 32, 29, 29, 29, 29, 29, 3, 29]
]
def f14Direct41Op (x y : Fin 34) : Fin 34 := (f14Direct41Table[x.val]!)[y.val]!
def f14Direct41HeadMask : Array Nat := #[0, 0, 0, 5001707528, 0, 0, 0, 690304, 1024, 0, 0, 16384, 256, 0, 16384, 131072, 0, 131072, 0, 0, 0, 538968064, 0, 128, 0, 169869312, 0, 8724152320, 2097152, 4831838208, 33554432, 0, 4831838208, 536870912]
def f14Direct41ArgMask : Array Nat := #[0, 0, 1, 17179869183, 2, 1, 4, 14680037, 5, 5, 68, 5, 5, 512, 8773, 5, 513, 9511493, 32768, 65537, 65540, 12817793013, 1048576, 1049089, 10638852096, 12817792997, 12803112962, 12812624453, 12803178500, 12884901877, 12804162049, 2164260864, 12879733317, 12803178500]
abbrev f14Direct41HeadRel (x y : Fin 34) : Prop := (f14Direct41HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct41ArgRel (x y : Fin 34) : Prop := (f14Direct41ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct41Bad (x : Fin 34) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct41Accept (x : Fin 34) : Prop := (17179869175 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct41Certificate : ObservationCertificate (Fin 34) where
  s0 := 0
  h0 := 1
  op := f14Direct41Op
  headRel := f14Direct41HeadRel
  argRel := f14Direct41ArgRel
  bad := f14Direct41Bad
  accept := f14Direct41Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct41Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app (.app .s .s) .s) (.app .s .s)) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct41_protected : PermanentlyProtected f14Direct41Input := by
  apply observation_certificate_sound f14Direct41Certificate
  change f14Direct41Accept (symbolicEval 0 1 f14Direct41Op f14Direct41Input)
  decide
#print axioms f14Direct41Certificate
#print axioms f14Direct41_protected

-- generic: P=((((S((SS)S))S)S)S)
def f14Direct42Table : Array (Array (Fin 31)) := #[
  #[2, 4, 6, 3, 3, 9, 10, 10, 10, 10, 10, 10, 15, 10, 10, 10, 10, 10, 19, 10, 21, 28, 21, 3, 21, 21, 21, 21, 28, 21, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 11, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 3, 23, 23, 23, 23, 23, 23, 3],
  #[8, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 16, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 10, 3, 3, 10, 10, 13, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[12, 3, 13, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 13, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[14, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 24, 24, 24, 3, 24, 24, 24, 24, 24, 24, 3],
  #[16, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[17, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 16, 10, 10, 10, 10, 25, 25, 25, 3, 25, 25, 25, 25, 25, 25, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 26, 26, 26, 3, 26, 26, 26, 26, 26, 26, 3],
  #[18, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[10, 3, 10, 3, 3, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 26, 26, 26, 3, 26, 26, 26, 26, 26, 26, 3],
  #[10, 3, 10, 3, 20, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 22, 22, 22, 3, 22, 22, 22, 22, 22, 22, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 3, 27, 27, 27, 27, 27, 27, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 29, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 30, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 3],
  #[22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 20, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27, 27, 27, 30, 27, 27, 27, 27, 27, 27, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 3]
]
def f14Direct42Op (x y : Fin 31) : Fin 31 := (f14Direct42Table[x.val]!)[y.val]!
def f14Direct42HeadMask : Array Nat := #[0, 0, 0, 1833959432, 0, 0, 0, 0, 128, 0, 5120, 0, 2048, 8192, 0, 0, 65536, 8192, 65536, 0, 672137216, 0, 558891008, 0, 17825792, 0, 603979776, 1207959552, 0, 671088640, 1207959552]
def f14Direct42ArgMask : Array Nat := #[0, 0, 1, 2147483647, 2, 1, 4, 5, 1, 32, 1048549, 33, 5, 133, 33, 4096, 36997, 33, 33, 262144, 1065353205, 793772032, 1065353189, 1064304642, 1064304677, 1064308736, 1064341669, 1073741813, 270532608, 1064304677, 1072730277]
abbrev f14Direct42HeadRel (x y : Fin 31) : Prop := (f14Direct42HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct42ArgRel (x y : Fin 31) : Prop := (f14Direct42ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct42Bad (x : Fin 31) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct42Accept (x : Fin 31) : Prop := (2147483639 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct42Certificate : ObservationCertificate (Fin 31) where
  s0 := 0
  h0 := 1
  op := f14Direct42Op
  headRel := f14Direct42HeadRel
  argRel := f14Direct42ArgRel
  bad := f14Direct42Bad
  accept := f14Direct42Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct42Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s (.app (.app .s .s) .s)) .s) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct42_protected : PermanentlyProtected f14Direct42Input := by
  apply observation_certificate_sound f14Direct42Certificate
  change f14Direct42Accept (symbolicEval 0 1 f14Direct42Op f14Direct42Input)
  decide
#print axioms f14Direct42Certificate
#print axioms f14Direct42_protected

-- generic: P=(((((S(SS))S)S)S)S)
def f14Direct43Table : Array (Array (Fin 33)) := #[
  #[2, 4, 6, 3, 3, 7, 7, 7, 7, 12, 7, 7, 7, 7, 7, 7, 19, 7, 20, 7, 7, 7, 23, 30, 23, 3, 23, 23, 23, 23, 30, 3, 23],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 17, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 25, 25, 25, 3, 25, 25, 25, 25, 25, 3, 25],
  #[7, 3, 8, 3, 3, 7, 7, 7, 7, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[9, 3, 7, 3, 3, 7, 8, 7, 7, 7, 7, 7, 7, 7, 7, 18, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[13, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[14, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[15, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 26, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[16, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 21, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 26, 26, 26, 3, 26, 26, 26, 26, 26, 3, 26],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 27, 27, 27, 3, 27, 27, 27, 27, 27, 3, 27],
  #[7, 3, 7, 3, 22, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 13, 24, 24, 24, 3, 24, 24, 24, 24, 24, 3, 24],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 28, 28, 28, 3, 28, 28, 28, 28, 28, 3, 28],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 29, 3, 29, 29, 29, 29, 29, 3, 29],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 31, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 32, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 29, 29, 29, 29, 29, 29, 29, 3, 29],
  #[24, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 3, 22, 22, 22, 22, 22, 3, 22],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 31, 31, 31, 31, 31, 31, 31, 31, 31, 3, 31],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 29, 29, 29, 31, 29, 29, 29, 29, 29, 3, 29]
]
def f14Direct43Op (x y : Fin 33) : Fin 33 := (f14Direct43Table[x.val]!)[y.val]!
def f14Direct43HeadMask : Array Nat := #[0, 0, 0, 2772434952, 0, 0, 0, 139392, 256, 0, 1024, 256, 0, 8192, 1024, 0, 8192, 0, 0, 0, 0, 128, 541065216, 0, 88080384, 0, 4362076160, 4194304, 16777216, 2684354560, 0, 2684354560, 536870912]
def f14Direct43ArgMask : Array Nat := #[0, 0, 1, 8589934591, 2, 1, 4, 4194277, 69, 5, 4677, 5, 512, 2396741, 5, 513, 5, 32769, 32772, 65536, 262144, 262657, 6408896501, 5322571776, 6408896485, 6404702210, 6407098949, 6404734980, 6404964865, 6442450933, 1082130432, 6440653381, 6404734980]
abbrev f14Direct43HeadRel (x y : Fin 33) : Prop := (f14Direct43HeadMask[x.val]!).testBit y.val = true
abbrev f14Direct43ArgRel (x y : Fin 33) : Prop := (f14Direct43ArgMask[x.val]!).testBit y.val = true
abbrev f14Direct43Bad (x : Fin 33) : Prop := (8 : Nat).testBit x.val = true
abbrev f14Direct43Accept (x : Fin 33) : Prop := (8589934583 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f14Direct43Certificate : ObservationCertificate (Fin 33) where
  s0 := 0
  h0 := 1
  op := f14Direct43Op
  headRel := f14Direct43HeadRel
  argRel := f14Direct43ArgRel
  bad := f14Direct43Bad
  accept := f14Direct43Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def f14Direct43Input : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app (.app .s (.app .s .s)) .s) .s) .s) .s)) (.app .s (.hole 0))))
theorem f14Direct43_protected : PermanentlyProtected f14Direct43Input := by
  apply observation_certificate_sound f14Direct43Certificate
  change f14Direct43Accept (symbolicEval 0 1 f14Direct43Op f14Direct43Input)
  decide
#print axioms f14Direct43Certificate
#print axioms f14Direct43_protected

end Lemora.PureS
