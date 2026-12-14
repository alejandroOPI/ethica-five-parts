import Ethica.Proofs.JudgingDesire
import Ethica.Proofs.ConsciousValueTests
import Ethica.Proofs.PromotingActionTests

namespace Ethica.Proofs.IV.JudgingDesireTests

open I II III III.HelpfulImageTests III.FavouredBeliefTests
open III.StrengthOfDesireTests (circuit)
open III.PromotingAction III.PromotingActionTests JudgingDesire

def trial (up : Bool) : JudgingDesire.Appraisal circuit (claim up) 3 2 Unit where
  evidence := ConsciousValueTests.evidence
  lower := ConsciousValueTests.low
  higher := ConsciousValueTests.high
  current := by cases up; exact ConsciousValueTests.low; exact ConsciousValueTests.high
  matchLow := by cases up; rfl; exact HelpfulImageTests.sameMind.symm
  matchHigh := by cases up <;> rfl
  fixed := ConsciousValueTests.controlled
  one := by
    rintro _ (rfl|rfl) hit
    · change edge 4 5 at hit
      unfold edge at hit
      omega
    rfl
  extended := by rintro _ (rfl|rfl) <;> rfl
  dates := fun e _ w _ => (HelpfulImageTests.dated (ideas.idea e) w).mpr
  detect := fun _ _ => ImaginedAffection.earlier _ (HelpfulImageTests.small _)
  carrier := carrierOnly _ (by cases up <;> decide)

theorem sourceAnalysis : FiniteAnalysis frame (· = circuit.source 6) := by
  apply narrowAnalysis (HelpfulImageTests.analysis (claim true).date)
  rintro _ rfl
  exact (trial true).identify.1.event

theorem laws (up invited : Bool) : reports circuit (claim up) (booking invited) := by
  rintro _ (rfl : _ = 4)
  exact fun _ _ => ⟨rfl,RecallReliefTests.monitor⟩

theorem decides (up : Bool) :
    (claim up).aim ∧ Starts (claim up) plan 4 ∧ plan.turns 2 up 4 ∧
    command (claim up) 4 :=
  (IV.p19 (trial up) ConsciousValueTests.knows
    (PromotingActionTests.ready up) (laws up false)).2.2

/-- The same effort, bodily movement and necessary command survive
a change of forecast that removes control over the performance. -/
theorem invited (up : Bool) :
    (claim up).aim ∧ Starts (claim up) (booking true) 4 ∧
    command (claim up) 4 ∧ ¬Begins (claim up) (booking true) := by
  have change := (JudgingDesire.response (trial up) ConsciousValueTests.knows).2.2.2
  obtain ⟨effort,u,start⟩ := movement (claim up) (booking true)
    ground reg change (motor up true)
  have eq : u = 4 := start.1
  subst u
  exact ⟨effort,start,JudgingDesire.necessary (trial up) (.inr rfl) (laws up true) start,
    (bypass up).2.2⟩

open III.SupportForImagesTests (scope history rule send name)

/-- Assign the same nature label to 11 in both trials. The very
same mechanism issues opposite commands. The exercised inputs
cannot have stayed fixed. -/
theorem opposite :
    name 11 (d.date 2) = name 11 (d.date 3) ∧
    ActualEssence.striving scope history rule send 11 (d.date 2) 14 () True ∧
    ActualEssence.striving scope history rule send 11 (d.date 3) 14 () False ∧
    ¬ NecessityOfReason.inputs history rule 11 () (d.date 2) (d.date 3) ∧
    ¬ ActualEssence.striving scope history rule send 11 (d.date 3) 14 () True := by
  obtain ⟨k,_,yes⟩ := (decides true).2.2.2
  obtain ⟨j,_,no⟩ := (decides false).2.2.2
  have on := yes (d.date 2) (.inl rfl)
  have off := no (d.date 3) (.inl rfl)
  have impossible : ¬ ActualEssence.striving scope history rule send 11 (d.date 3) 14 () True := by
    rintro ⟨_,rfl,_,_,act,works,test⟩
    change act = SupportForImagesTests.response (d.date 3) 11 at works
    subst act
    have positive : SupportForImagesTests.response (d.date 3) 11 := of_eq_true test
    exact (by decide : Scene.idle ≠ Scene.recall) positive.2.2
  have pos : (true = true) = True := eq_true rfl
  have neg : (false = true) = False := eq_false Bool.false_ne_true
  refine ⟨rfl,?_,?_,fun h => impossible ?_,impossible⟩
  · rw [← pos]
    exact on
  · rw [← neg]
    exact off
  rw [← pos]
  exact yes (d.date 3) (.inr h)

/-- Invariance under the relevant inputs reaches beyond alternatives
with the same view. Trial 4 also loses exercise 5. -/
theorem fatigue :
    o.view 11 (d.date 3) ≠ o.view 11 (d.date 4) ∧
    NecessityOfReason.inputs history rule 11 () (d.date 3) (d.date 4) ∧
    ActualEssence.striving scope history rule send 11 (d.date 4) 14 () False := by
  have same : NecessityOfReason.inputs history rule 11 () (d.date 3) (d.date 4) := by
    intro y k _ z
    change (∃ a, a = SupportForImagesTests.response (d.date 3) y ∧ a = z) ↔
      (∃ a, a = SupportForImagesTests.response (d.date 4) y ∧ a = z)
    simp [SupportForImagesTests.response,d,stage]
  obtain ⟨_,_,no⟩ := (decides false).2.2.2
  refine ⟨by decide,same,?_⟩
  rw [← eq_false Bool.false_ne_true]
  exact no (d.date 4) (.inr same)

end Ethica.Proofs.IV.JudgingDesireTests
