import Ethica.Proofs.SeparateDuties
import Ethica.Proofs.OwnLawsTests

namespace Ethica.Proofs.IV.SeparateDutiesTests

open I II III III.OriginOfAction III.OriginOfActionTests
open II.ConstitutiveAnswerTests (observer World active)
open II.DurationKnowledgeTests (ground)
open OwnLawsTests ReasonEnd SeparateDuties

theorem twoLines : audible (rule true) (story.source observer.now) 9 false := by
  intro z l use
  have who : z = 12 := use.2.1
  subst z
  cases l <;> simp [solo,rule,active]

theorem withdrawn (w : World) (z : Nat) :
    without story (rule true) 9 w z false ↔ 12 ≠ z ∧ w.1 = true := by
  unfold without
  change (active 9 ∧ ((12 ≠ z ∧ Readout story (rule true) w 12 false True) ∨
    (true = true ∧ false = false ∧ 12 ≠ z ∧ Readout story (rule true) w 12 true True))) ↔ _
  rw [readIff ground (governed true),readIff ground (governed true),actual,actual]
  simp [OriginOfActionTests.dated,active]
  <;> grind

/-- The public act and *every* single-supplier withdrawal agree
globally at a fixed view. Both lines of supplier 12 really have
an effect. Testing them separately exposes the disagreement. -/
theorem masked :
    (∀ w v, self w = self v →
      value story (rule true) 9 false w = value story (rule true) 9 false v ∧
      ∀ z, without story (rule true) 9 w z false = without story (rule true) 9 v z false) ∧
    ¬ GuidedLife.uniform self story (rule true) 9 false ∧
    ∃ w v, self w = self v ∧
      play story (rule true) 9 false w 12 true ≠ play story (rule true) 9 false v 12 true := by
  refine ⟨?_,?_,observer.now,(true,1),rfl,?_⟩
  · intro w v same
    change w.1 = v.1 at same
    rw [actual,actual]
    exact ⟨by simp [OriginOfActionTests.dated,same],
      fun z => propext ((withdrawn w z).trans (by rw [same]; exact (withdrawn v z).symm))⟩
  · rintro ⟨decode,law⟩
    obtain ⟨v,_,same,ne⟩ := answerOnly.2.2
    apply ne
    apply (accountIff ground (governed true)).mp
    rw [← law,← law,same]
  unfold play
  rw [actual,actual]
  change solo (rule true) _ 9 false 12 true (OriginOfActionTests.dated (true,0) 12 true) ≠ _
  have low : ¬ OriginOfActionTests.dated (true,0) 12 true := by unfold OriginOfActionTests.dated active; decide
  have high : OriginOfActionTests.dated (true,1) 12 true := by unfold OriginOfActionTests.dated active; decide
  rw [eq_false low,eq_true high]
  exact (twoLines 12 true (uses mixed.2.2.1)).symm

end Ethica.Proofs.IV.SeparateDutiesTests
