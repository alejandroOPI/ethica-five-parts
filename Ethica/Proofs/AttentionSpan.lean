import Ethica.Proofs.Attention

namespace Ethica.Proofs.III.AttentionSpan

variable {X F : Type}

open Classical in
/-- Length of the initial uninterrupted look, capped at the number
of observations. A return to the object does not extend that look. -/
noncomputable def dwell (path : Nat → X) : Nat → Nat
  | 0 => 0
  | n+1 => if ∀ t, t ≤ n → path t = path 0 then n+1 else dwell path n

theorem exitAt {path : Nat → X} {n : Nat}
    (held : ∀ t, t < n → path t = path 0) (left : path n ≠ path 0)
    {observations : Nat} (long : n ≤ observations) : dwell path observations = n := by
  induction observations with
  | zero => simp [Nat.eq_zero_of_le_zero long,dwell]
  | succ k ih =>
    rw [dwell]
    split
    · next still =>
      exact Nat.le_antisymm (Nat.lt_of_not_ge fun le => left (still n le)) long
    · next moved =>
      have le : n ≤ k := Nat.le_of_not_gt fun lt =>
        moved fun t bound => held t (Nat.lt_of_le_of_lt bound lt)
      exact ih le

variable (m : Memory X F)

/-- An object can itself serve as the cue. The left copy of a
historical entry is a potential cue and the right copy a target.
No additional encounter is inserted. -/
def replay : Memory X (F ⊕ X) where
  history t := Sum.elim (m.history t) (fun x => m.history t (.inr x))
  now := m.now
  feature x := Sum.elim (m.feature x) (fun y => y = x)

def view (select : X → F → Prop) (x : X) : F ⊕ X → Prop :=
  Sum.elim (select x) (fun y => y = x)

def companion (x y : X) :=
  y ≠ x ∧ ∃ t, t < m.now ∧ m.history t (.inr x) ∧ m.history t (.inr y)

/-- II.18 with the whole object recurring. Feature selection cannot
suppress this association while recognition remains available. -/
theorem recallCompanion (select : X → F → Prop) {x y : X} (prior : companion m x y) :
    (replay m).turn (view select) x y := by
  obtain ⟨other,t,earlier,pair⟩ := prior
  let stimulus := probe (replay m).history m.now (view select x)
  have past : stimulus t (.inl (.inr x)) ∧ stimulus t (.inr y) := by
    simpa only [stimulus,probe,earlier,ite_true,replay,Sum.elim] using pair
  have back : II.Trace stimulus (fun _ _ => True) m.now (.inl (.inr x)) :=
    .contact (by simp [stimulus,probe,view])
  exact ⟨other,II.memoryReport earlier past back⟩

theorem alternatives (select : X → F → Prop) (x y : X) :
    (replay m).turn (view select) x y ↔ companion m x y ∨ m.turn select x y := by
  constructor
  · intro jump
    obtain ⟨ne, f | z, t, active, prior, pair⟩ := ((replay m).turnIff _ _ _).mp jump
    · exact Or.inr ((m.turnIff _ _ _).mpr ⟨ne,f,t,active,prior,pair⟩)
    · change z = x at active
      subst z
      exact Or.inl ⟨ne,t,prior,pair⟩
  · rintro (past|feature)
    · exact recallCompanion m select past
    obtain ⟨ne,f,t,active,prior,pair⟩ := (m.turnIff _ _ _).mp feature
    exact ((replay m).turnIff _ _ _).mpr ⟨ne,.inl f,t,active,prior,pair⟩

/-- Either a previously seen companion or a familiar feature suffices.
The object in the first case can even have new features. -/
theorem immediate {path : Nat → X}
    (old : (∃ y, companion m (path 0) y) ∨ m.familiar (path 0))
    (run : (replay m).run (view m.attends) path 1) :
    path 1 ≠ path 0 := by
  apply ((replay m).leavesIff run Nat.zero_lt_one).mpr
  rcases old with ⟨y,past⟩ | common
  · exact ⟨y,recallCompanion m _ past⟩
  obtain ⟨y,hit⟩ := m.familiarTurn common
  exact ⟨y,(alternatives m _ _ _).mpr (.inr hit)⟩

/-- The Latin "vel" allows either route to the first switch. On the
second path only new features are attended during the stated interval.
Earlier companions must also be absent, since recognition is enabled. -/
theorem longer {a b : Nat → X} {k : Nat} (time : 0 < k)
    (old : (∃ y, companion m (a 0) y) ∨ m.familiar (a 0))
    (new : m.novel (b 0)) (alone : ¬ ∃ y, companion m (b 0) y)
    (first : (replay m).run (view m.attends) a 1)
    (focus : (replay m).run (view m.attends) b k) :
    (∀ t, t ≤ k → b t = b 0) ∧ dwell a (k+1) = 1 ∧ dwell b (k+1) = k+1 ∧
    dwell a (k+1) < dwell b (k+1) := by
  have still (t) (bound : t ≤ k) : b t = b 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have here := ih (Nat.le_of_succ_le bound)
      refine Eq.trans ((focus t bound).2 ?_) here
      rw [here]
      rintro ⟨y,jump⟩
      exact ((alternatives m _ _ _).mp jump).elim
        (fun h => alone ⟨y,h⟩) (fun h => m.novelStill new ⟨y,h⟩)
  have left : dwell a (k+1) = 1 :=
    exitAt (fun t lt => by rw [Nat.lt_one_iff.mp lt]) (immediate m old first) (by omega)
  have right : dwell b (k+1) = k+1 := by rw [dwell,ite_eq_left still]
  exact ⟨still,left,right,by omega⟩

/-- Under this rule a new feature protects the second look exactly
when recognition of the object itself supplies no other target. -/
theorem longerIff {a b : Nat → X} {k : Nat} (time : 0 < k)
    (old : (∃ y, companion m (a 0) y) ∨ m.familiar (a 0))
    (new : m.novel (b 0))
    (first : (replay m).run (view m.attends) a 1)
    (focus : (replay m).run (view m.attends) b k) :
    dwell a (k+1) < dwell b (k+1) ↔ ¬ ∃ y, companion m (b 0) y := by
  refine ⟨?_,fun alone => (longer m time old new alone first focus).2.2.2⟩
  intro lt companionAtStart
  have once : (replay m).run (view m.attends) b 1 :=
    fun t h => focus t (Nat.lt_of_lt_of_le h time)
  have one (path : Nat → X) (left : path 1 ≠ path 0) : dwell path (k+1) = 1 :=
    exitAt (fun t h => by rw [Nat.lt_one_iff.mp h]) left (by omega)
  rw [one a (immediate m old first),one b (immediate m (.inl companionAtStart) once)] at lt
  exact Nat.lt_irrefl _ lt

/-- A mixed image can hold attention for a finite time. Once an
associated feature is readmitted, the very next step ends the look.
Increasing the observation window no longer changes either count. -/
theorem release {a b : Nat → X} {k : Nat} (time : 0 < k)
    (old : (∃ y, companion m (a 0) y) ∨ m.familiar (a 0))
    (new : m.novel (b 0)) (alone : ¬ ∃ y, companion m (b 0) y)
    (first : (replay m).run (view m.attends) a 1)
    (focus : (replay m).run (view m.attends) b k)
    (shared : ∃ y, m.turn m.feature (b 0) y)
    (openView : (replay m).run (view m.feature) (fun t => b (k+t)) 1)
    {n : Nat} (enough : k+1 ≤ n) :
    b (k+1) ≠ b 0 ∧ dwell a n = 1 ∧ dwell b n = k+1 ∧ dwell a n < dwell b n := by
  have still := (longer m time old new alone first focus).1
  obtain ⟨y,hit⟩ := shared
  have here := still k (Nat.le_refl _)
  have moved : b (k+1) ≠ b k := by
    apply ((replay m).leavesIff openView Nat.zero_lt_one).mpr
    exact ⟨y,(alternatives m _ _ _).mpr (.inr (here.symm ▸ hit))⟩
  rw [here] at moved
  have left : dwell a n = 1 :=
    exitAt (fun t lt => by rw [Nat.lt_one_iff.mp lt]) (immediate m old first) (by omega)
  have right : dwell b n = k+1 := exitAt (fun t lt => still t (Nat.le_of_lt_succ lt)) moved enough
  exact ⟨moved,left,right,by omega⟩

end Ethica.Proofs.III.AttentionSpan

namespace Ethica.Proofs.III

open AttentionSpan
open Classical

/-- III.52. Take the disjunction in the Latin literally. Construct
runs from both starting objects. Regardless of which association wins
a tie, the novel object holds attention longer exactly when recognition
of that very object does not already recall a companion. -/
theorem immediateAttention {X F : Type} (m : Memory X F) (x z : X)
    (old : (∃ y, companion m x y) ∨ m.familiar x) (new : m.novel z) :
    let follow := (replay m).run (view m.attends)
    (∃ a b : Nat → X, a 0 = x ∧ b 0 = z ∧ ∀ n, follow a n ∧ follow b n) ∧
    ∀ (a b : Nat → X) (k : Nat), 0 < k → a 0 = x → b 0 = z →
      follow a k → follow b k →
      dwell a (k+1) = 1 ∧
      (if ∃ y, companion m z y then dwell b (k+1) = 1 else dwell b (k+1) = k+1) ∧
      (dwell a (k+1) < dwell b (k+1) ↔ ¬ ∃ y, companion m z y) := by
  intro follow
  obtain ⟨a,start,run⟩ := (replay m).possible (view m.attends) x
  obtain ⟨b,init,focus⟩ := (replay m).possible (view m.attends) z
  refine ⟨⟨a,b,start,init,fun n => ⟨run n,focus n⟩⟩,?_⟩
  intro left right k pos first second walks stays
  subst first second
  have once : follow left 1 := fun t h => walks t (Nat.lt_of_lt_of_le h pos)
  have exit := immediate m old once
  refine ⟨exitAt (fun t h => by rw [Nat.lt_one_iff.mp h]) exit (by omega),?_,
    longerIff m pos old new once stays⟩
  split
  · rename_i past
    have step : follow right 1 := fun t h => stays t (Nat.lt_of_lt_of_le h pos)
    exact exitAt (fun t h => by rw [Nat.lt_one_iff.mp h]) (immediate m (.inl past) step) (by omega)
  · rename_i alone
    exact (longer m pos old new alone once stays).2.2.1

end Ethica.Proofs.III
