import Ethica.Proofs.ReferenceTests

namespace Ethica.Proofs.V.RemedyTests

open I I.Witness II.Tests III.StrivingTests PartIII Affect

/-- The occurrence is particular and informative. A second fact
about the episode still varies within that report. -/
theorem detail :
    III.judged experience.signal experience.here (bodily experience 2) ∧
    III.learned III.blank experience.signal experience.here (bodily experience 2) ∧
    ¬ PartII.Determines experience.signal (fun s => bodily experience 2 s ∧ s.2 = true) := by
  have result := p4 experience ground 2 rfl
  refine ⟨result.2.2.1,result.2.2.2.2 canRemove,fun knows => ?_⟩
  have yes : bodily experience 2 (true,true) := (result.2.1 _).mpr ((experience.actual 2).mpr rfl)
  exact Bool.false_ne_true (Eq.mp (knows (true,true) (true,false) rfl) ⟨yes,rfl⟩).2

/-- Crediting another cause can redistribute a fixed pool, or it
can prompt further attention while leaving the original credit intact. -/
theorem addedAttention :
    let a := negative 2
    let original := [2,2,2]
    force a [2,2] < force a original ∧
    force a original + force a [3] > force a original ∧
    ¬ force a (original.filter (fun _ => true)) < force a original ∧
    force a (original.filter (fun _ => false)) < force a original := by
  intro a original
  have comparison := redistribution a (Or.inr (by decide : 0 < 2)) [2,2] [2] (by decide)
  have test := filterForce a (Or.inr (by decide : 0 < 2)) original (fun _ => true) (fun _ => false)
  have drop := test.2.2.2.1.mpr ⟨2,by decide,rfl⟩
  refine ⟨comparison.1,by decide,?_,drop⟩
  intro h
  obtain ⟨_,_,eq⟩ := test.2.2.1.mp h
  cases eq

def thing (s : Bool) := if s then 2 else 3

def indistinct : II.Judgment Bool Unit Nat where
  signal _ := ()
  reality s := thing s + 1
  interpret _ := 3
  supported _ := ⟨true,rfl,rfl⟩

theorem passive : III.Passive indistinct :=
  ⟨true,false,rfl,(by decide : 3 ≠ 4)⟩

/-- Both actions follow a unique law. The constant announcement
of this fact does not identify the action in either situation. -/
theorem determinedYetUnknown :
    (∀ w s, order.acts w (thing s) (indistinct.reality s) ∧
      ∀ act, order.acts w (thing s) act → act = indistinct.reality s) ∧
    III.Passive indistinct ∧ ¬ II.Accurate indistinct false :=
  ⟨fun _ _ => ⟨rfl,fun _ same => same⟩,passive,(by decide : 3 ≠ 4)⟩

theorem corrected :
    (∃ k : II.Judgment Bool (Unit × Nat) Nat, k.reality = indistinct.reality ∧
      III.Active k ∧ ¬ III.Passive k ∧ k.interpret (k.signal false) = 4) ∧
    ∃ chain : Nat → Nat, chain 0 = 2 ∧ (∀ n, frame.cause (chain (n+1)) (chain n)) ∧
      ∀ depth, 0 < depth →
        force (negative 1) [2] < force (negative 1) (predecessors chain depth ++ [2]) := by
  obtain ⟨g,_,correct,all,active,no,_,explain⟩ := p6 ground production order consistent.2.1
    presentation scope origin calendar thing indistinct (fun _ => ⟨false,rfl⟩)
  obtain ⟨_,chain,start,step,weaker⟩ := explain true (finiteAbove (by decide))
  exact ⟨⟨prediction presentation order g thing indistinct correct,rfl,active,no,
    (all false false).1⟩,chain,start,fun n => (step n).2,
    fun n pos => (weaker n pos (negative 1) (Or.inr Nat.zero_lt_one) [2]).1⟩

end Ethica.Proofs.V.RemedyTests
