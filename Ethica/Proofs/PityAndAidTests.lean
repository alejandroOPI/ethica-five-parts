import Ethica.Proofs.PityAndAid
import Ethica.Proofs.HarmfulHatredTests
import Ethica.Proofs.CertainValueTests

namespace Ethica.Proofs.IV.PityAndAidTests

open HarmfulHatredTests (lesson topic)
open I II III PartIII PartIII.Affect III.ApprovalEffort III.PowerVariation
open III.ApprovalEffortTests (audience regard only path sole)
open III.FavouredBeliefTests (claim)
open III.PromotingActionTests (plan)
open III.StrengthOfDesireTests (circuit mental3 grow32)
open SharingUnderstandingTests (reason signal)
open PityAndAid RationalSources III.HelpfulImageTests III.PromotingAction

private theorem track : tracks (audience false) (2 : Nat) (claim false) 14 := by
  have loss := ApprovalEffort.movement (up := false) (only false)
    ((audience false).copy (up := false) (regard false))
  exact ⟨iff_of_true ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩ loss.1,
    iff_of_false (by simp [claim,account,acts,d,stage,ideas,live,pattern]) loss.2⟩

/-- The negative response stops a performance. In the independent
positive trial another way to open the lesson is already forecast. -/
theorem comparison (mute : Bool) :
    avoids (audience false).response ∧ (claim false).feels ∧
    DirectValue.improves (day 3) (day 2) panel ∧
    (claim false).aim ∧ Starts (claim false) plan 4 ∧
    (PityAndAid.access (lesson mute) () (plan.forecast 2 4 true ∨ ¬ plan.forecast 2 4 false)
      ↔ PityAndAid.access (lesson mute) () (plan.forecast 2 4 true)) ∧
    II.ConsequentIdeas.Reason (d.during 2) signal ∧ (claim true).aim ∧
    Starts (claim true) plan 4 ∧ JudgingDesire.command (claim true) 4 ∧
    ((lesson mute).teaches () (plan.forecast 2 4) ↔ mute = false) := by
  obtain ⟨echo,loss,cost,withdraw,⟨op,go,_,same⟩,clear,want,start,issued,_⟩ :=
    pityAndAid (audience false) (regard false) (only false) track (.inr rfl)
      path (sole false) (PromotingActionTests.ready false) (JudgingDesireTests.trial true)
      mental3 (fun y on => by
        obtain ⟨e,hit,rfl⟩ := (correspondence ground need (power 3) y).mp on
        exact (correspondence ground need (power 2) _).mpr ⟨e,grow32 e hit,rfl⟩)
      (PromotingActionTests.ready true) (JudgingDesireTests.laws true false)
      (lesson mute) (fun _ => ()) (fun _ => reason) (.read ()) (topic mute)
  have eq : op = 4 := go.1
  subst op
  exact ⟨echo,loss,cost,withdraw,go,same,clear,want,start,issued,
    (HarmfulHatredTests.paired mute).2.2.2.2.2.2.2.2⟩

theorem withdrawal :
    avoids (audience false).response ∧ (claim false).aim ∧ Starts (claim false) plan 4 ∧
    plan.turns 2 false 4 ∧ JudgingDesire.command (claim false) 4 :=
  ⟨(comparison false).1,resist (JudgingDesireTests.trial false) StrengthOfDesireTests.more32
    (PromotingActionTests.ready false) (JudgingDesireTests.laws false false)⟩

/-- Change only the actual disposition of the spectator in the
scene, leaving the imagination of the viewer intact. The same
display that elicits pity accompanies a gain for the other. -/
theorem falseTears :
    avoids (audience false).depicted ∧ avoids (audience false).response ∧
    seeks ((FellowFeelingTests.build true).body.change (FellowFeelingTests.picture 5)) ∧
    Starts (claim false) plan 4 :=
  ⟨regard false,(comparison false).1,FellowFeelingTests.mistaken.2.2.2.1,
    (comparison false).2.2.2.2.1⟩

section
open II.ConsequentIdeasTests (facts)
open II.ExternalDurationTests (W history mechanism operation)
open ReasonEndTests (tests verdict more)
open CertainValueTests (hidden unknown usingBoth)

theorem menu :
    let good (z : Nat) := CertainValue.appraisal history mechanism 15 z verdict True
      (fun _ _ => False) false
    helps (readings facts) good ∧
      (helps (fun w => (readings facts w,hidden w)) good ↔ helps (readings facts) good) :=
  assessed II.DurationKnowledgeTests.ground operation usingBoth tests more True hidden

/-- Add a different practical question about a danger whose
occurrence depends on hidden duration. An informative sign of
that danger can improve the choice, even given the same stock. -/
theorem warning :
    let choose (z : Prop) (w : W) := z = hidden w
    ¬ helps (readings facts) choose ∧
      helps (fun w => (readings facts w,hidden w)) choose := by
  refine ⟨?_,Prod.snd,fun _ _ => rfl⟩
  rintro ⟨policy,law⟩
  exact unknown.2.1 (factor.mpr ⟨policy,fun w => law w ⟨_,rfl⟩⟩)

end
end Ethica.Proofs.IV.PityAndAidTests
