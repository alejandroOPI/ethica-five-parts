import Ethica.Proofs.Reflection
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III.SelfPower

variable {Y T O V : Type} (a : Measures Y) {y : Y}
  (e : II.Experience (a.observer y) T)

/-- A trial at x realizes just the movements whose occurrence can be
affirmed from this view at the current situation. Keep the same body.
This is a substantive link between discrimination and the III.11 scale. -/
def realizes (x : Y) (view : T → O) :=
  (a.observer x).body = (a.observer y).body ∧
  ∀ z, (a.observer x).event (a.observer x).body z ↔
    knows view e.here (fun t => e.occurs t z)

theorem full : realizes a e y (II.Reflection e) := by
  refine ⟨rfl,fun z => ⟨fun actual t eq =>
    Eq.mp (reflectedEvent e z _ _ eq) ((e.actual z).mpr actual),
    fun knowsNow => (e.actual z).mp (knowsNow _ rfl)⟩⟩

/-- A stronger mental response requires one more independently
affirmable movement. No linear reward per distinction is required. -/
theorem gain {x z : Y} {old : T → O} {view : T → V}
    (before : realizes a e x old) (after : realizes a e z view)
    (keeps : PartII.Determines view old) :
    a.mind x < a.mind z ↔ ∃ r, learned old view e.here (fun t => e.occurs t r) := by
  have retained (r) (was : (a.observer x).event (a.observer x).body r) :=
    (after.2 r).mpr (preserves keeps _ _ ((before.2 r).mp was))
  rw [← (parallelScales a x z).1, Measures.body, Measures.body, scaleComparison a.bodyScale,
    freshMovement (a.countBody x) (a.countBody z) retained]
  simp only [before.2,after.2,learned]

/-- Every old alternative either lacks some current affection or
agrees on all of them. This allows alternatives with extra events
as long as at least one current event is missing there. -/
def covered (old : T → O) :=
  ∀ t, old e.here = old t → (∀ z, e.occurs e.here z → e.occurs t z) →
    e.occurs e.here = e.occurs t

theorem comparison (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e (a.observer y).body) (self : II.SelfKnowledge e)
    {x : Y} {old : T → O} (before : realizes a e x old)
    (keeps : PartII.Determines (II.Reflection e) old) :
    (a.mind x < a.mind y ↔
      ∃ t r, old e.here = old t ∧ e.occurs e.here r ∧ ¬ e.occurs t r) ∧
    (a.mind x < a.mind y → growth old (II.Reflection e) e.here) ∧
    (covered a e old → (growth old (II.Reflection e) e.here ↔ a.mind x < a.mind y)) := by
  obtain ⟨_,split,actual,_,_⟩ := reflectiveGain (U := Unit) e a.ground c locality remove old keeps self
  have rise := gain a e before (full a e) keeps
  have criterion : a.mind x < a.mind y ↔
      ∃ t r, old e.here = old t ∧ e.occurs e.here r ∧ ¬ e.occurs t r := by
    rw [rise]
    constructor
    · rintro ⟨r,learn⟩
      have here := learn.1 _ rfl
      obtain ⟨t,same,no⟩ := (actual r ((e.actual _).mp here)).mp learn
      exact ⟨t,r,same,here,no⟩
    · rintro ⟨t,r,same,here,no⟩
      exact ⟨r,(actual r ((e.actual _).mp here)).mpr ⟨t,same,no⟩⟩
  have grows (h : a.mind x < a.mind y) : growth old (II.Reflection e) e.here := by
    obtain ⟨r,learn⟩ := rise.mp h
    exact ⟨preserves keeps _,_,learn⟩
  refine ⟨criterion,grows,fun cover => ⟨fun h => ?_,grows⟩⟩
  obtain ⟨t,r,same,diff⟩ := split.mp h
  apply criterion.mpr
  exact Classical.byContradiction fun none => diff (congrFun (cover t same fun z yes =>
    Classical.byContradiction fun no => none ⟨t,z,same,yes,no⟩) r)

/-- Compare two gains against a common baseline. The finer report
must settle at least one additional positive question. -/
theorem stronger {base x z : Y} {old : T → O} {view : T → V}
    (before : realizes a e x old) (after : realizes a e z view)
    (keeps : PartII.Determines view old) (up : a.mind base ≤ a.mind x) :
    a.mind x - a.mind base < a.mind z - a.mind base ↔
      ∃ r, learned old view e.here (fun t => e.occurs t r) := by
  rw [← gain a e before after keeps]
  omega

end Ethica.Proofs.III.SelfPower
