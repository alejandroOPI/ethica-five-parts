import Ethica.Proofs.JointTrials
import Ethica.Proofs.PassiveAgreementTests

namespace Ethica.Proofs.IV.JointTrialsTests

open III.OriginOfAction III.StrengthOfDesireTests
open III.HelpfulImageTests (World ground)
open PassiveAgreement PassiveAgreementTests JointTrials

/-- Two performances are observed together only when the
circumstances coincide. A passive supplier separates the trials. -/
theorem locked :
    matchOn Eq (supports scope history rule send 11 true) second ∧
    ∃ z l, rule.uses (z,l) (11,true) ∧ ¬ clear (one false) history rule z l ∧
      ∃ v, report false now = report false v ∧ ¬ Reach Eq now v ∧
        (SelfPreservation.effort scope history rule send z now l ↔
          ¬ SelfPreservation.effort scope history rule send z v l) := by
  have same : matchOn Eq (supports scope history rule send 11 true) second := by
    rintro v _ rfl
    exact parallel v
  have loss := paired.2.2.1
  obtain ⟨z,l,used,_,unclear,v,held,gap,flip⟩ := separation ground op back loss same
  exact ⟨same,z,l,used,unclear,v,held,gap,flip⟩

/-- Permit at most one player to leave the initial setting. -/
def rehearsal (v z : World) :=
  report false now = report false v ∧ report false now = report false z ∧
    (v = now ∨ z = now)

theorem singleChange :
    report false now = report false idle ∧ ¬ rehearsal idle idle ∧
    (∀ v, report false now = report false v → Reach rehearsal now v) ∧
    ∀ b : World → Input → Prop, ¬ matchOn rehearsal (supports scope history rule send 11 true) b := by
  have cover : ∀ v, report false now = report false v → Reach rehearsal now v := by
    intro v held
    exact Reach.step (z := now) .start ⟨rfl,rfl,.inl rfl⟩ ⟨held,rfl,.inr rfl⟩
  have ne : idle ≠ now := by decide
  exact ⟨same,fun both => both.2.2.elim ne ne,cover,
    rulesOut ground op back paired.2.2.1 cover⟩

/-- A common partner for each pair of histories is unnecessary.
The middle trial can occur with either partner. -/
def links (i : Nat) (b : Bool) := if b then i = 0 ∨ i = 1 else i = 1 ∨ i = 2

theorem chain :
    (¬ ∃ b, links 0 b ∧ links 2 b) ∧ Reach links 0 2 ∧
    ∀ {S : Type} (a : Nat → S) (b : Bool → S), matchOn links a b → a 0 = a 2 := by
  have path : Reach links 0 2 :=
    Reach.step (z := false) (Reach.step (v := 1) (z := true) .start (by simp [links]) (by simp [links]))
      (by simp [links]) (by simp [links])
  refine ⟨?_,path,fun {_} _ _ same => invariant same path⟩
  rintro ⟨b,h,k⟩
  cases b <;> simp [links] at *

end Ethica.Proofs.IV.JointTrialsTests
