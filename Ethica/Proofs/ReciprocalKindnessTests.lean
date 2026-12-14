import Ethica.Proofs.ReciprocalKindness
import Ethica.Proofs.ReciprocatedHatredTests
import Ethica.Proofs.ResemblingAffectTests

namespace Ethica.Proofs.III.ReciprocalKindnessTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReciprocatedHatred
open ReciprocatedHatredTests ReciprocalKindness AccidentalAffect
open AccidentalAffectTests (d ground reg account panel topic ink excludes stranger frame)

noncomputable section

/-- The performer is 3 in their own account and the stranger 9
in the listener's account. Their remembered act 9 is a distinct
item in their own history. The listener is 1 in each account. -/
def code (z : Nat) : Nat := if z = 3 then 9 else z

abbrev pictured (allow : Nat → Prop) :=
  incoming (hear true) (named (hear true) code d account (panel true) 0 5 6 allow)

theorem learned :
    Incidental d account (panel true) ink excludes 0 4 6 1 5 9 8 (topic true) :=
  (ResemblingAffectTests.transfer true).2.2.2.2.2.2.2.1

theorem incomingLove :
    seeks (hear true).depicted ∧
    ∀ allow, (pictured allow).love (3 : Nat) () ↔ allow 9 := by
  apply byResemblance (y:=9) (hear true) code rfl rfl ground reg learned rfl
  · change Fits _ (ReturnedJoyTests.report 0 1).start
    rw [ReturnedJoyTests.origin]
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,fun ⦃j⦄ => Fin.elim0 j⟩
  intro k fit
  change k ≤ (ReturnedJoyTests.report 0 1).finish
  rw [ReturnedJoyTests.endAt]
  have now : thoughts d account (panel true) 5 16 := learned.change.2.2.1
  apply (CapacityTests.single 16 now ?_).2 k fit
  rintro _ ⟨⟨e,eq,rfl⟩,_⟩
  exact congrArg AccidentalAffectTests.ideas.idea (show e = 6 from eq)

theorem first (l) (lt : l < 5) : ¬ frame.holds (d.date l) 9 := by
  change ¬ stranger l
  unfold stranger
  omega

theorem access (extra : Nat) (ne : extra ≠ 9) :
    opportunity (reading true extra) (memory true) d account 5 9 := by
  rintro a t prior _ ⟨_,_,⟨_,rfl|rfl⟩,_⟩ hit
  all_goals
    have lt : t < 1 := prior.2.1
    have eq : t = 0 := by omega
    subst t
    have act : a = (9 : Nat) := (ImageTrials.eventIff 1 a).mp prior.1
  · exact ((by decide : (9:Nat) ≠ 1) (act.symm.trans hit)).elim
  exact (ne (hit.symm.trans act)).elim

theorem love :
    (pictured (fun _ => True)).love (3 : Nat) () ∧
    (reading true 1).unearned (memory true) true ∧
    Reading.image (hear true) (1 : Nat) ∧ seeks (hear true).response ∧
    (reading true 1).reply.love (1 : Nat) () := by
  have loved := (incomingLove.2 (fun _ => True)).mpr trivial
  have free := noOccasion _ _ incomingLove.1 first (access 1 (by decide))
  exact ⟨loved,free,p41 (reading true 1) (memory true) loved free
    (ReciprocatedHatredTests.dated true) (cover true 1 (.inl rfl)) (meet true)⟩

/-- Same first contact, but requiring direct production blocks
the incoming attribution while an independent explanation defeats
the return under the broader attribution. -/
theorem twoFailures :
    seeks (hear true).depicted ∧
    ¬ (pictured (fun v => IdeaEvents.input account (d.date 5) v 6)).love (3 : Nat) () ∧
    (pictured (fun _ => True)).love (3 : Nat) () ∧
    (reading true 5).unearned (memory true) true ∧
    seeks (hear true).response ∧ ¬ (reading true 5).reply.love (1 : Nat) () :=
  ⟨incomingLove.1,mt (incomingLove.2 _).mp learned.indirect,love.1,
    noOccasion _ _ incomingLove.1 first (access 5 (by decide)),
    love.2.2.2.1,(retained true 5 (by decide)).2⟩

theorem invented :
    (∀ l < 5, ¬ frame.holds (d.date l) 9) ∧
    (pictured (fun _ => True)).love (3 : Nat) () ∧
    ¬ (ownDeed true).unearned (memory true) true ∧
    ¬ opportunity (ownDeed true) (memory true) d account 5 9 :=
  ⟨first,love.1,(selfCredit true).2.2.1,fun possible =>
    (selfCredit true).2.2.1 (noOccasion _ _ incomingLove.1 first possible)⟩

end
end Ethica.Proofs.III.ReciprocalKindnessTests
