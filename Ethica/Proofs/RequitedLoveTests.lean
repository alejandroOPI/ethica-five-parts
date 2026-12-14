import Ethica.Proofs.RequitedLove
import Ethica.Proofs.ApprovalEffortTests

namespace Ethica.Proofs.III.RequitedLoveTests

open I II PartII PartIII Affect FellowFeeling FavouredBelief ApprovalEffort PromotingAction
open RequitedLove HelpfulImageTests PreservingLoveTests
open ApprovalEffortTests (audience regard only)
open FavouredBeliefTests (claim)
open PromotingActionTests (plan)

noncomputable section

/-- In the remembered encounter body 1 loves person 2. In
the audience scene these are respectively observer 3 and
spectator 1. The performance has its own numbering in III.29. -/
def bond : Bond (audience true) where
  B := Nat
  Attribute := Nat
  State := World
  Report := World
  frame := frame
  ideas := ideas
  viewer := o
  trials := d
  account := account
  ground := ground
  registered := reg
  checks := panel
  person := 2
  movement := 6
  names y := if y = 1 then (3 : Nat) else (1 : Nat)
  lover := rfl
  beloved := rfl
  reflection := claim true

theorem replay : bond.Replayable := by
  refine ⟨need,power 0,power 1,power 2,useAgain,?_⟩
  intro z ev has
  rw [carrierOnly 2 (by decide) z ev has]
  exact HelpfulImageTests.isolated 2 (by decide)

private theorem initial :
    account.exerts (d.date (claim true).base) 14 (ideas.idea 6) ↔
      (audience true).own.body.available (fun _ => False) (2 : Nat) := by
  have before : ¬ account.exerts (d.date (claim true).base) 14 (ideas.idea 6) := by
    simp [account,acts,claim,d,stage,ideas,live,pattern]
  refine iff_of_false before ?_
  intro yes
  obtain ⟨_,_,law,all,_⟩ := ((audience true).own.realizes _ _).mp yes
  exact all false (law.2.1.symm ▸ (show FellowFeelingTests.pos true false from ⟨rfl,rfl⟩))

private theorem link :
    account.exerts (d.date (claim true).date) 14 (ideas.idea 6) ↔
      bond.attends ∧ (audience true).own.body.available (audience true).signs (2 : Nat) :=
  ApprovalEffortTests.alternateRoute.2.1.2.trans
    (and_iff_right (bond.attention originalLove replay).2).symm

/-- Booking 8 may or may not carry the lover's name. Free
time 9 is arranged by a different person, 7, in both cases. -/
def tag (signed : Bool) (_ v : Nat) : Option Nat :=
  if v = 8 ∧ signed = true then some 3 else if v = 9 then some 7 else none

theorem booking :
    bond.reflection.aim ∧ bond.attends ∧ seeks (audience true).response ∧
      (claim true).aim ∧ seeksReturn (audience true) plan (claim true) (tag true) :=
  III.p33 (audience true) bond (claim true) plan ground reg
    originalLove replay (regard true) (only true) initial link (.inr rfl)
    ApprovalEffortTests.path (ApprovalEffortTests.sole true)
    (PromotingActionTests.ready true) (tag true) (fun _ _ => rfl)

abbrev response (signed : Bool) := reply (audience true) plan 4 (tag signed 4)

theorem shared (signed : Bool) : (response signed).love (7 : Nat) true := by
  apply (creditIff (audience true) plan 4 (regard true)
    (PromotingActionTests.settings true).2.1 (tag signed 4) (7 : Nat)).mpr
  refine ⟨9,by cases signed <;> rfl,?_⟩
  rintro _ ⟨_,rfl|⟨bad,_⟩⟩ _
  · exact .inr rfl
  contradiction

/-- The same agent makes the same attempt, anticipating the
same joy. An anonymous booking cannot bring love for that
agent on the spectator's projected reading, even while the
spectator can give another person credit. -/
theorem anonymous :
    bond.loves ∧ bond.attends ∧ Begins (claim true) plan ∧
    (response true).love (3 : Nat) true ∧
    (response false).joy true ∧ (response false).love (7 : Nat) true ∧
    ¬ (response false).love (3 : Nat) true ∧
    ¬ seeksReturn (audience true) plan (claim true) (tag false) := by
  obtain ⟨_,focus,_,_,v,start,turn,named,_⟩ := booking
  have eq : v = 4 := start.1
  subst v
  have miss : ¬ (response false).love (3 : Nat) true := by
    rintro ⟨_,k,_,name⟩
    change tag false 4 k = some 3 at name
    simp [tag] at name
  refine ⟨originalLove,focus,⟨4,start,turn⟩,named,named.1,shared false,miss,?_⟩
  rintro ⟨w,begun,_,credit,_⟩
  have eq : w = 4 := begun.1
  subst w
  exact miss credit

end
end Ethica.Proofs.III.RequitedLoveTests
