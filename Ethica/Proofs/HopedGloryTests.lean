import Ethica.Proofs.HopedGlory
import Ethica.Proofs.UngratefulResponseTests

namespace Ethica.Proofs.III.HopedGloryTests

open II PartIII Affect HelpfulImageTests PowerVariation HelpfulImage
open UngratefulResponse UngratefulResponseTests PreservingLoveTests PromotingAction
open ReturnedJoyTests (report)
open ApprovalEffortTests (audience regard)
open FavouredBeliefTests (claim)
open PromotingActionTests (plan ready booking)

/-- No deed or decision is supplied to this calculation. The
two possible reports are distinguished before any later sign. -/
theorem resolution :
    Deed (audience true) (claim true) plan 4 ∧
    decisive account (d.date 2) (d.date 0) 14 16 ∧
    (report 0 1).glory plan 4 < (report 0 2).glory plan 4 ∧
    (∃ s, 0 < (known.report s).glory plan 4) ∧
    (∃ s, ¬ 0 < (known.report s).glory plan 4) := by
  obtain ⟨v,gift,only,_,key,rank,⟨good,_,yes⟩,⟨bad,_,no⟩⟩ :=
    HopedGlory.start known 1 2 0 hope (fun _ => True) ⟨trivial,trivial⟩ zero
      ground reg newOnly useAgain test.control (ready true) (regard true)
      (fun _ _ => key true true)
  have eq := only 4 rfl
  subst v
  exact ⟨gift,key,rank,⟨good,yes⟩,⟨bad,no⟩⟩

/-- The same donor can now receive the negative report. -/
theorem disappointed :
    moreWays (mind 4) (mind 2) ∧ known.excludesJoy 0 plan 4 ∧
    decisive account (d.date 2) (d.date 0) 14 16 := by
  obtain ⟨_,_,_,_,_,no,_,_,_,down,_⟩ :=
    III.p42 resolution.1 known 0 1 2 (key _ _) (claim true) ground reg
      hope (fun _ => True) ⟨trivial,trivial⟩ negative (fun _ _ _ => rfl) mark test
  exact ⟨down,no,resolution.2.1⟩

/-- Keep the observed movements but allow a standing invitation.
The booking can no longer be credited with securing the concert. -/
theorem invited :
    (∃ v, Starts (claim true) (booking true) v) ∧
    ¬ ∃ v, Deed (audience true) (claim true) (booking true) v := by
  obtain ⟨_,started,none⟩ := PromotingActionTests.bypass true
  exact ⟨started,fun ⟨v,gift⟩ => none ⟨v,gift.act,gift.turn⟩⟩

end Ethica.Proofs.III.HopedGloryTests
