import Ethica.Proofs.Carried
import Ethica.Proofs.BlameTests

namespace Ethica.Proofs.III.CarriedTests

open PartIII Affect ImageOf BlameTests OutlookTests EndeavourTests

/-- The sender and 8 share a name. The observer, the beloved and the
messenger all have the other name. Both observers read the names alike. -/
def group (x : Nat) : Bool := decide (x = 5 ∨ x = 8)

def reading : II.Judgment Nat Bool Bool :=
  ⟨group,group,id,fun x => ⟨x,rfl,rfl⟩⟩

def quiet (_ : Bool) := False

theorem accurate (x : Nat) : II.Accurate reading x ∧ ¬ II.CanDoubt reading x := by
  refine ⟨rfl,?_⟩
  rintro ⟨_,⟨_,same,rfl⟩,other⟩
  exact other same

/-- No mark of the original display comes from 8. Neither observer
can blame 8 for it, and 8 never appears in the stored encounter. -/
theorem unrelated (qs : List Nat) (mentioned : Prop) :
    (∀ c, ¬ sources.supplies 8 c) ∧ ¬ (eye qs).hates (8 : Nat) ∧
    (∀ t g, ¬ ((eye qs).archive reading mentioned).met t (8 : Nat) g) := by
  have absent (c) : ¬ sources.supplies 8 c := by
    intro yes
    rcases (sources.supplied _ _).mp yes with ⟨eq,_⟩|⟨_,_,_,eq,_⟩
    · exact (by decide : (8 : Nat) ≠ 5) eq
    · exact (by decide : (8 : Nat) ≠ 6) eq
  refine ⟨absent,?_,fun _ _ h => (by decide : (8 : Nat) ≠ 5) h.2.1⟩
  intro hate
  have changed := (((eye qs).observer (loves _) (good.sameActivity _) hurt _).mp hate).2
  obtain ⟨c,_,_,_,supplied⟩ := (eye qs).needed _ changed
  exact absent c supplied

/-- With one threshold the observer blames 5. Even without a
bystander's mention the name carries the response to exactly 5 and 8. -/
theorem carried :
    let w := eye [1]
    let r := w.archive reading False
    w.hates (5 : Nat) ∧ (r.images reading).hate 0 (visitor (5 : Nat) true) ∧
    r.robust reading 1 quiet true ((friend [1]).reaction pair.own pair.received) ∧
    (r.test reading quiet).hate 1 (person (8 : Nat)) ∧
    (∀ x : Nat, (r.test reading quiet).hate 1 (person x) ↔ x = 5 ∨ x = 8) := by
  intro w r
  have why := (w.observer (loves _) (good.sameActivity _) hurt _).mp difference.2.2.2.1
  have run := w.fromHostility reading (loves _) (good.sameActivity _) _ original sources
    (by decide : true ≠ false) why.1 why.2 quiet
  refine ⟨run.1,run.2.1,run.2.2.1.mpr ⟨id,fun y _ => (accurate y).2⟩,
    (run.2.2.2 (8 : Nat)).mpr ⟨rfl,id⟩,?_⟩
  intro x
  refine (run.2.2.2 x).trans ?_
  change (decide (x = 5 ∨ x = 8) = true ∧ ¬ False) ↔ _
  simp

/-- With two thresholds the observer still feels pain, yet never
credits 5 with it. An independent mention is now necessary and
sufficient for pairing the name with the pain and for hatred of 8. -/
theorem incidental (mentioned : Prop) :
    let w := eye [1,2]
    let r := w.archive reading mentioned
    let a := (friend [1,2]).reaction pair.own pair.received
    0 < a.pain ∧ ¬ w.hates (5 : Nat) ∧
    ¬ (r.images reading).hate 0 (visitor (5 : Nat) true) ∧
    (r.paired 1 true a ↔ mentioned) ∧
    ((r.test reading quiet).hate 1 (person (8 : Nat)) ↔ mentioned) := by
  intro w r a
  have pain : 0 < a.pain := difference.2.2.1
  have no : ¬ w.hates (5 : Nat) := difference.2.2.2.2
  have unchanged : ¬ w.changes (5 : Nat) := fun yes =>
    no ((w.observer (loves _) (good.sameActivity _) hurt _).mpr
      ⟨(Witnessing.threshold (d := pair) (loves _) (good.sameActivity _) _).mp pain,yes⟩)
  refine ⟨pain,no,?_,(w.entry reading mentioned _ _).trans ?_,
    (w.carries reading mentioned (loves _) (good.sameActivity _) hurt quiet (8 : Nat)).trans ?_⟩
  · rintro ⟨_,_,credit,_⟩
    exact unchanged credit.2.2.2.2
  · exact ⟨fun h => h.2.1.resolve_right unchanged,fun said => ⟨rfl,Or.inl said,rfl⟩⟩
  · exact ⟨fun h => (h.2.2.resolve_left no).1,fun said => ⟨rfl,id,Or.inr ⟨said,pain⟩⟩⟩

/-- All later targets for arbitrary questions, background cues and
independent mentions in the same two-loss encounter. -/
theorem later (qs : List Nat) (mentioned : Prop) (bg : Bool → Prop) (x : Nat) :
    (((eye qs).archive reading mentioned).test reading bg).hate 1 (person x) ↔
      (x = 5 ∨ x = 8) ∧ ¬ bg true ∧
        ((1 ∈ qs ∧ 2 ∉ qs) ∨ mentioned ∧ (1 ∈ qs ∨ 2 ∈ qs)) := by
  refine ((eye qs).carries reading mentioned (loves _) (good.sameActivity _) hurt bg x).trans ?_
  have name : reading.interpret (reading.signal x) = reading.reality 5 ↔ x = 5 ∨ x = 8 := by
    change decide (x = 5 ∨ x = 8) = true ↔ _
    simp
  have blame : (eye qs).hates (5 : Nat) ↔ 1 ∈ qs ∧ 2 ∉ qs := by
    simpa using (verdict qs 5).2
  have seen : 0 < ((friend qs).reaction pair.own pair.received).pain ↔ 1 ∈ qs ∨ 2 ∈ qs := by
    exact ((Witnessing.threshold (d := pair) (loves _) (good.sameActivity _) _).trans
      (visible qs)).trans (crossesTwo qs)
  exact and_congr name (and_congr Iff.rfl (or_congr blame (and_congr Iff.rfl seen)))

end Ethica.Proofs.III.CarriedTests
