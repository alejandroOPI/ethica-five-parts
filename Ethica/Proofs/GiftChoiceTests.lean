import Ethica.Proofs.GiftChoice
import Ethica.Proofs.UngratefulResponseTests

namespace Ethica.Proofs.III.GiftChoiceTests

open II PartIII Affect HelpfulImageTests PowerVariation HelpfulImage
open UngratefulResponse UngratefulResponseTests PreservingLoveTests PromotingAction
open ApprovalEffortTests (audience regard)
open FavouredBeliefTests (claim)

/-- Book the hall or secure a second venue. Free time is needed
in either case. We compare each setting with both venues initially
unavailable. The venue codes belong to the forecast only. -/
def venues : PromotingAction.Plan Nat where
  operations v := v = 4 ∨ v = 7
  key v := if v = 4 then 8 else 10
  background _ z := z = 9
  rule y req := y = 2 ∧ (req = pair 8 9 ∨ req = pair 10 9)

theorem either : venues.pivotal 2 4 ∧ venues.pivotal 2 7 := by
  constructor
  · refine ⟨⟨_,⟨rfl,.inl rfl⟩,fun _ mem diff => mem.resolve_left diff⟩,?_⟩
    rintro _ ⟨_,rfl|rfl⟩ rest
    · exact .inl rfl
    exact False.elim ((by decide : (10:Nat) ≠ 9) (rest 10 (.inl rfl) (by decide)))
  refine ⟨⟨_,⟨rfl,.inr rfl⟩,fun _ mem diff => mem.resolve_left diff⟩,?_⟩
  rintro _ ⟨_,rfl|rfl⟩ rest
  · exact False.elim ((by decide : (8:Nat) ≠ 9) (rest 8 (.inl rfl) (by decide)))
  exact .inl rfl

theorem inactive : venues.operations 7 ∧ venues.turns 2 true 7 ∧
    ¬ Starts (claim true) venues 7 := by
  refine ⟨.inr rfl,(venues.turnsIff 2 7 true).mpr either.2,fun start => ?_⟩
  exact (by decide : Scene.recall ≠ Scene.fatigue) start.2.2.2.2.1.2.2

theorem booked :
    Deed (audience true) (claim true) venues 4 ∧
    decisive account (d.date 2) (d.date 0) 4 6 ∧
    decisive account (d.date 2) (d.date 0) 14 16 ∧
    (known.report 1).glory venues 4 < (known.report 2).glory venues 4 ∧
    ¬ Motor (claim true) venues := by
  have select : ∀ z, d.event 2 1 z → IncludesNature frame z 2 →
      I.Link (claim true).q 11 (ideas.idea z) ∧ venues.operations z ∧ venues.pivotal 2 z ∧
      ∀ s, (known.report s).code (known.report s).deed = venues.key z := by
    intro z ev has
    rw [carrierOnly 2 (by decide) z ev has]
    exact ⟨(SupportForImagesTests.partner (z := 14) (.inr rfl)).2.2,
      .inl rfl,either.1,key true true⟩
  obtain ⟨v,gift,has,move,thought,rank,_⟩ := GiftChoice.choice (plan := venues)
    known 1 2 0 hope (fun _ => True) ⟨trivial,trivial⟩ zero ground reg
    newOnly useAgain (power 2) test.control (regard true) select
  have eq := carrierOnly 2 (by decide) v gift.act.2.2.2.2.1 has
  subst v
  refine ⟨gift,move,thought,rank,fun all => ?_⟩
  have other := (all.isolate 7 inactive.1).1
  obtain ⟨_,_,member,active⟩ := move.1
  exact move.2.1 (other 4 (by decide) (active _ member))

/-- Use the new forecast throughout, including the later report. -/
theorem result :
    known.excludesJoy 0 venues 4 ∧ moreWays (mind 4) (mind 2) ∧ ¬ Starts (claim true) venues 7 := by
  obtain ⟨_,_,_,_,_,no,_,_,_,down,_⟩ :=
    III.p42 booked.1 known 0 1 2 (key _ _) (claim true) ground reg
      hope (fun _ => True) ⟨trivial,trivial⟩
      (by
        intro s hit yes
        have eq : s = 0 := Fin.ext hit.symm
        subst s
        exact zero ((known.joy booked.1.turn 0 (key _ _ _)).mp
          ((known.response booked.1.turn 0 (key _ _ _)).mp yes).1))
      (fun _ _ _ => rfl) mark (by
        refine { test with conflict := ?_ }
        intro a added
        obtain ⟨budget,tight⟩ := shortage a added.1.1
        exact ⟨budget,fun z ev sign => tight z ev ⟨sign.1.1,sign.2.1⟩⟩)
  exact ⟨no,down,inactive.2.2⟩

end Ethica.Proofs.III.GiftChoiceTests
