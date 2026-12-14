import Ethica.Proofs.ActiveJoyTests
import Ethica.Proofs.Withdrawal
import Ethica.Proofs.ActiveLimitTests
import Ethica.Proofs.HinderingImageTests

namespace Ethica.Proofs.III.WithdrawalTests

open I II PartII PartIII PowerVariation HelpfulImage StrengthOfDesire StrengthOfDesire.Circuit
open KindsOfAffect ActiveLimit ActiveJoy Withdrawal

section Detail
open ActiveLimitTests ActiveLimitTests.Detail

theorem external :
    control (atTime full 1) (atTime full 0) account panel 4 := by
  rintro _ _ (rfl : _ = 6) here
  obtain ⟨_,a,b⟩ := HinderingImageTests.matched 3 () 6 rfl here
  exact ⟨(),fun z ne on => ⟨a z ne on.1,on.2⟩,fun z ne on => ⟨b z ne on.1,on.2⟩⟩

/-- Even with the negative answer active in the more informative
report, the subject's contribution by itself does not explain the
loss. A second input has failed on every working rule. -/
theorem twoQuestions :
    active precise 1 6 ∧ refers precise 0 1 6 .pain ∧
    replay full account panel 0 1 6 ∧ broken full account 0 1 6 ∧
    ¬ moreWays (replay full account panel 0 1) (body full account panel 0) := by
  have same := controlled (by decide) external
  have lost : thoughts full account panel 0 1 false 6 := ActiveLimitTests.Detail.paired.2.1
  have was : body full account panel 0 6 := by
    rw [parallelChange precise.ground precise.need (ok 0).power (ok 1).power] at lost
    exact lost.1
  have held := (replayIff precise.need was).mpr (same 6 was)
  exact ⟨ActiveLimitTests.Detail.paired.2.2.2.2.2.2.1,lost,held,interruption precise (ok 0) (ok 1) lost held,
    (netLoss precise (ok 0) (ok 1) ActiveLimitTests.Detail.paired.1 same).1⟩

end Detail

section Fatigue
open HelpfulImageTests StrengthOfDesireTests

/-- Fatigue also disables the contribution of the body itself.
Replay loses the last exercise. Calling that contribution internal
leaves its own cause an open question. -/
theorem ownLoss :
    thoughts d account panel 3 4 false 5 ∧ ¬ replay d account panel 3 4 5 ∧
    moreWays (replay d account panel 3 4) (body d account panel 3) ∧
    ¬ broken d account 3 4 5 := by
  have off : ¬ account.exerts (d.date 4) 1 5 := fun h => h.2.2 rfl
  have loss := (ownIff circuit (good 3 (by decide)) (good 4 (by decide)) (e := 5)).mpr
    ⟨(at3 5).mpr rfl,off⟩
  refine ⟨loss.1,loss.2,⟨1,cap3.1,?_⟩,?_⟩
  · rintro ⟨a,all,_⟩
    have hit := all 0
    rcases hit.1 with eq|eq
    · exact loss.2 (eq ▸ hit)
    obtain ⟨_,req,law,works⟩ := hit
    rw [eq] at law works
    change Rule 6 req at law
    cases law with
    | general => simp_all
    | old =>
      have bad : Scene.idle = Scene.encounter := ((works 3 (.inr rfl)).2 (by decide)).1
      cases bad
    | fresh =>
      have bad := ((works 4 (.inr rfl)).2 (by decide))
      simp [account,d,stage,acts] at bad
  intro cut
  obtain ⟨z,key,ne,_⟩ := cut _ Rule.plain (by rintro _ rfl; exact ⟨rfl,rfl,by decide⟩)
  exact ne key

end Fatigue
open HelpfulImageTests StrengthOfDesireTests

/-- The fatigue trial defeats a proposed repair of III.59. Even
requiring both an active answer and sufficiency of the immediate
contribution leaves this loss admissible. Both body and thought
fail on replay, and the repertoire strictly shrinks. -/
theorem activeLoss :
    refers circuit 3 4 5 .pain ∧ active circuit 4 5 ∧
    moreWays (mind d account panel 4) (mind d account panel 3) ∧
    ¬ replay d account panel 3 4 5 ∧ ¬ mentalReplay d account 3 4 5 ∧
    (mentalReplay d account 3 4 5 ↔ mind d account panel 4 15) := by
  obtain ⟨loss,off,_⟩ := ownLoss
  have test := (sufficesIff ((good 3 (by decide)).standBy 5 (.inl rfl))
    ((good 4 (by decide)).standBy 5 (.inl rfl)) loss).mpr rfl
  exact ⟨loss,exactView circuit 4 5 (fun _ same => same),more43,off,mt test.mp loss.2,test⟩

/-- Even adding the replay test to the action condition in III.59
cannot replace the premise about indistinguishable failures. -/
theorem insufficient :
    ¬ (∀ s t e family, circuit.Trial s → circuit.Trial t →
      refers circuit s t e family → active circuit t e →
      (mentalReplay d account s t e ↔ mind d account panel t (ideas.idea e)) →
      family = .joy ∨ family = .desire) := by
  obtain ⟨felt,act,_,_,_,same⟩ := activeLoss
  intro all
  rcases all 3 4 5 .pain (good 3 (by decide)) (good 4 (by decide)) felt act same with bad|bad
  all_goals cases bad

/-- In the reverse comparison the same immediate test permits joy.
No change to the mechanism, observer or designated source is made. -/
theorem activeReturn :
    joint circuit 4 3 5 ∧ mentalReplay d account 4 3 5 := by
  have gain : thoughts d account panel 4 3 true 5 := ownLoss.1
  have first := good 4 (by decide)
  have last := good 3 (by decide)
  have body := (congrFun (parallelChange ground need first.power last.power true) 5).mp gain
  have ask := (circuit.callsIff (b := true) first last (.inl rfl)).mpr body
  have reverse := (reversal (last.standBy 5 (.inl rfl)) (first.standBy 5 (.inl rfl))
    ownLoss.1).mp activeLoss.2.2.2.2.2
  exact ⟨⟨more43,gain,ask,exactView circuit 3 5 (fun _ same => same)⟩,reverse.mpr gain.1⟩

/-- Conversely the active joy of III.58 involves an external source.
Replaying only the mind's input misses the newly acquired thought. -/
theorem jointGain :
    joint circuit 3 2 6 ∧ ¬ mentalReplay d account 3 2 6 := by
  have gain := ActiveJoyTests.bothActive.2.2.2.2.1
  have thought : thoughts d account panel 3 2 true 6 := gain.2.1
  have test := sufficesIff ((good 3 (by decide)).standBy 6 (.inr rfl))
    ((good 2 (by decide)).standBy 6 (.inr rfl)) thought
  exact ⟨gain,fun yes => (by decide : (4:Nat) ≠ 1) (test.mp (iff_of_true yes thought.1))⟩

end Ethica.Proofs.III.WithdrawalTests
