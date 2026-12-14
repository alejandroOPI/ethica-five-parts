import Ethica.Proofs.Association

namespace Ethica.Proofs.III

variable {X F : Type}

/-- Earlier episodes register both attended features and objects.
An object can subsequently be presented under a subset of its features. -/
structure Memory (X F : Type) where
  history : Nat → F ⊕ X → Prop
  now : Nat
  feature : X → F → Prop

namespace Memory

variable (m : Memory X F)

def freshFeature (f : F) := ¬ ∃ t, t < m.now ∧ m.history t (.inl f)

def novel (x : X) := ∃ f, m.feature x f ∧ m.freshFeature f

def familiar (x : X) :=
  (∃ f, m.feature x f) ∧ ∀ f, m.feature x f →
    ∃ y t, y ≠ x ∧ t < m.now ∧ m.history t (.inl f) ∧ m.history t (.inr y)

def attends (x : X) (f : F) :=
  m.feature x f ∧ (m.novel x → m.freshFeature f)

def turn (view : X → F → Prop) (x y : X) :=
  y ≠ x ∧ stirred m.history m.now (view x) y

theorem turnIff (view : X → F → Prop) (x y : X) :
    m.turn view x y ↔ y ≠ x ∧
      ∃ f t, view x f ∧ t < m.now ∧ m.history t (.inl f) ∧ m.history t (.inr y) := by
  rw [turn, (featureHistory _ _ _ _).1]

theorem familiarTurn {x : X} (old : m.familiar x) : ∃ y, m.turn m.attends x y := by
  obtain ⟨f, visible⟩ := old.1
  obtain ⟨y, t, other, prior, pair⟩ := old.2 f visible
  have known : ¬ m.novel x := by
    rintro ⟨g, seen, new⟩
    obtain ⟨_, u, _, earlier, noticed, _⟩ := old.2 g seen
    exact new ⟨u, earlier, noticed⟩
  exact ⟨y, (m.turnIff _ _ _).mpr
    ⟨other, f, t, ⟨visible, fun fresh => (known fresh).elim⟩, prior, pair⟩⟩

theorem novelStill {x : X} (new : m.novel x) : ¬ ∃ y, m.turn m.attends x y := by
  rintro ⟨y, jump⟩
  obtain ⟨_, f, t, selected, prior, seen, _⟩ := (m.turnIff _ _ _).mp jump
  exact selected.2 new ⟨t, prior, seen⟩

/-- Free association during an uninterrupted interval. A recalled
alternative is followed when available, with no ordering among ties. -/
def run (view : X → F → Prop) (path : Nat → X) (limit : Nat) :=
  ∀ t, t < limit →
    ((∃ y, m.turn view (path t) y) → m.turn view (path t) (path (t+1))) ∧
    (¬ (∃ y, m.turn view (path t) y) → path (t+1) = path t)

theorem possible (view : X → F → Prop) (x : X) :
    ∃ path : Nat → X, path 0 = x ∧ ∀ limit, m.run view path limit := by
  classical
  let next (z : X) := if h : ∃ y, m.turn view z y then Classical.choose h else z
  let path : Nat → X := Nat.rec x (fun _ z => next z)
  refine ⟨path, rfl, fun _ t _ => ?_⟩
  change ((∃ y, m.turn view (path t) y) → m.turn view (path t) (next (path t))) ∧
    (¬ (∃ y, m.turn view (path t) y) → next (path t) = path t)
  constructor
  · intro h
    simpa [next, h] using Classical.choose_spec h
  · intro no
    simp [next, no]

theorem leavesIff {view : X → F → Prop} {path : Nat → X} {limit : Nat}
    (rule : m.run view path limit) (time : 0 < limit) :
    path 1 ≠ path 0 ↔ ∃ y, m.turn view (path 0) y := by
  have first := rule 0 time
  exact ⟨fun change => Classical.byContradiction fun none => change (first.2 none),
    fun jump => (first.1 jump).1⟩

end Memory

theorem featurePriority (m : Memory X F) (first second : Nat → X) {limit : Nat}
    (time : 0 < limit) (old : m.familiar (first 0)) (new : m.novel (second 0))
    (left : m.run m.attends first limit) (right : m.run m.attends second limit) :
    first 1 ≠ first 0 ∧ ∀ t, t ≤ limit → second t = second 0 := by
  refine ⟨(m.leavesIff left time).mpr (m.familiarTurn old), ?_⟩
  intro t bound
  induction t with
  | zero => rfl
  | succ t ih =>
    have prior := ih (Nat.le_of_succ_le bound)
    have still := m.novelStill new
    apply Eq.trans _ prior
    apply (right t bound).2
    rwa [prior]

end Ethica.Proofs.III
