import Ethica.Proofs.SameMovement
import Ethica.Proofs.ActiveLimitTests
import Ethica.Proofs.JudgingDesireTests

namespace Ethica.Proofs.IV.SameMovementTests

open I II III II.CommonFeatures II.ConsequentIdeas II.BodilyDispositions
open III.ActiveLimitTests
open III.HelpfulImageTests (World Scene frame ideas ground pair pattern)
open III.StrengthOfDesire.Circuit III.OriginOfAction SameMovement

/-- A separate test of the operating conditions of 4. Record
the background input alongside 1 on the idle trial. In fatigue
or successful recall, 1 can supply the pattern without that
input. The subject's original contributions are unchanged. -/
def calibration : CausalAccount frame where
  rule e req := ActiveLimitTests.account.rule e req ∨ e = 4 ∧ req = pair 1 0
  exerts w z e := ActiveLimitTests.account.exerts w z e ∧
    (e = 4 → z = 0 → w.1 = true → w.2 = Scene.idle)
  produces := by
    rintro _ _ (previous|⟨rfl,rfl⟩) z key
    · exact ActiveLimitTests.account.produces _ _ previous _ key
    rcases key with rfl|rfl <;> simp [frame,HelpfulImageTests.edge]
  external := by
    rintro _ _ (previous|⟨rfl,rfl⟩) z key
    · exact ActiveLimitTests.account.external _ _ previous _ key
    rcases key with rfl|rfl <;> decide
  present _ _ _ hit := hit.1.1.1
  covers := by
    intro w e live
    by_cases yes : e = 4 ∧ w.1 = true
    · rcases yes with ⟨rfl,present⟩
      refine ⟨_,.inl HelpfulImageTests.Rule.trace,?_⟩
      rintro _ rfl
      exact ⟨⟨⟨present,live⟩,by simp [HelpfulImageTests.edge]⟩,
        fun _ bad => ((by decide : 1 ≠ 0) bad).elim⟩
    obtain ⟨req,previous,on⟩ := ActiveLimitTests.account.covers _ _ live
    exact ⟨_,.inl previous,fun z key => ⟨on z key,fun eq _ alive => (yes ⟨eq,alive⟩).elim⟩⟩
  sufficient := by
    rintro _ _ (previous|⟨rfl,rfl⟩) w all
    · exact ActiveLimitTests.account.sufficient _ _ previous w (fun z key => (all z key).1)
    exact (all 1 (.inl rfl)).1.1.2

abbrev better := Detail.full.during 1

def inspect : Trials better Nat where
  date _ := d.date 1
  actual _ := better.actual
  fidelity _ := better.fidelity
  event _ x y := x = 1 ∧ y = 4

theorem together : contact inspect.event calibration inspect.date 0 1 0 4 := by
  refine ⟨⟨rfl,rfl⟩,by decide,_,.inr ⟨rfl,rfl⟩,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl) <;> simp [calibration,ActiveLimitTests.account,
    HelpfulImageTests.acts,HelpfulImageTests.live,HelpfulImageTests.edge,inspect,d,pattern]

theorem registered : inspect.Registered calibration 1 := by
  have laws (n) : Registration (inspect.during n) calibration (inspect.event n) := by
    constructor
    · exact fun _ e _ _ => HelpfulImageTests.dated e
    · rintro _ _ _ ⟨rfl,rfl⟩
      obtain ⟨req,rule,one,_,on⟩ := together.2.2
      exact ⟨_,rule,one,on⟩
    intro _ _ _ _ _ active v same
    have eq : d.date 1 = v := same
    exact eq ▸ active
  have hit : inspect.event 0 1 4 := ⟨rfl,rfl⟩
  exact ⟨laws,⟨0,4,hit,II.p12 _ ground (laws 0) 1 rfl 4 hit⟩,fun no => (no rfl).elim⟩

def fact (w : World) := w.1 = true ∧ w.2 = Scene.idle

theorem rational : Reason better fact := by
  let response : Response calibration 1 0 4 (fun _ _ => False) (fun w _ => fact w) Prop :=
    ⟨1,0,.inl rfl,.inl rfl,fun x _ => x,fun _ => True,by
      rintro w ⟨_,_,one,zero,on⟩
      have present : w.1 = true := (on _ one).1.1.1
      exact (eq_true (show fact w from ⟨present,(on _ zero).2 rfl rfl present⟩)).symm⟩
  have common : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => fact w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have yes := atObject inspect ground rfl rfl registered together common
    (fun _ _ => ⟨trivial,trivial⟩) response (fun _ _ eq => eq)
  exact .internal (feature := fun w _ => fact w) inspect rfl yes

theorem precise {v} (same : fact (d.date 1) = fact v) : d.date 1 = v :=
  Prod.ext (same.mp ⟨rfl,rfl⟩).1.symm (same.mp ⟨rfl,rfl⟩).2.symm

theorem repeated :
    III.OriginOfAction.passion (d.during 1) history rule 11 true ∧
    action better history rule 11 true ∧ ¬ passion better history rule 11 true ∧
    OwnLaws.byNature history rule fact (d.date 1) 11 true ∧
    performs circuit (d.date 1) 6 4 false ∧
    ∃ v, code (d.date 1) = code v ∧ fact (d.date 1) ≠ fact v := by
  have pass := ActiveLimitTests.contrast.2.2.2.1
  have motion : retained (o := observer) (r := ActiveLimitTests.account) fact (d.date 1) 4 := by
    obtain ⟨req,law,one,on⟩ := (registration 1).active 1 4 rfl (four 1)
    exact ⟨req,law,one,fun v same => (precise same) ▸ on⟩
  have change := (circuit.callsIff (good 0) (good 1) (a := 6) rfl).mp ActiveLimitTests.contrast.2.2.1
  obtain ⟨_,_,act,no,own,move,_,richer⟩ :=
    sameMovement circuit (good 0) (good 1) rfl change pass (y := 4) rfl better rfl rfl fact
      rational (fun _ _ _ _ ne same => ne (congrArg _ (precise same)))
      (fun _ same => (precise same) ▸ (show circuit.q.present 11 (d.date 1) 0 from
        ⟨.inl rfl,rfl,.inr (.inl rfl)⟩)) motion
  exact ⟨pass,act,no,own,move,richer⟩

/-- A second, coarser question at the same contact records the
occurrence of the pattern without a successful exercise of 6. -/
theorem limited : Reason better code := by
  let response : Response calibration 1 0 4 (fun _ _ => False) (fun w _ => code w) Nat :=
    ⟨1,0,.inl rfl,.inl rfl,fun x _ => x,fun _ => 1,by
      rintro w ⟨_,_,one,zero,on⟩
      have present : w.1 = true := (on _ one).1.1.1
      simp [code,present,(on _ zero).2 rfl rfl present]⟩
  have common : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => code w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have yes := atObject inspect ground rfl rfl registered together common
    (fun _ _ => ⟨trivial,trivial⟩) response (fun _ _ eq => eq)
  exact .internal (feature := fun w _ => code w) inspect rfl yes

theorem sameButObscure :
    Reason better code ∧
    (∀ v, code (d.date 1) = code v → performs circuit v 6 4 false) ∧
    ¬ OwnLaws.byNature history rule code (d.date 1) 11 true ∧
    ¬ distinguishes circuit code (d.date 1) 6 := by
  have no : ¬ OwnLaws.byNature history rule code (d.date 1) 11 true := by
    obtain ⟨v,same,ne⟩ := repeated.1
    exact fun yes => ne ((OwnLaws.criterion ground op).mp yes _ same)
  refine ⟨limited,?_,no,fun test => no ((exactTest _ _ _ _).mp test)⟩
  intro v eq
  obtain ⟨act,send⟩ := ActiveLimitTests.contrast.2.2.1.2 v ((display.same _ _ _).mpr eq)
  exact ⟨rfl,⟨_,HelpfulImageTests.Rule.trace,rfl,by
    rintro _ rfl
    rcases alternativesAt 1 v eq with same|⟨_,rfl⟩
    · subst v
      exact ⟨⟨rfl,.inr (.inl rfl)⟩,by simp [HelpfulImageTests.edge]⟩
    exact ⟨⟨rfl,.inr (.inr rfl)⟩,by simp [HelpfulImageTests.edge]⟩⟩,act.1,send⟩

/- Conversely, holding the recorded operation alone fixed in
IV.19 allows its further use to reverse. -/
open III.FavouredBeliefTests III.PromotingAction III.PromotingActionTests in
theorem differentUse :
    Starts (claim true) plan 4 ∧ Starts (claim false) plan 4 ∧
    HelpfulImageTests.account.exerts (HelpfulImageTests.d.date 2) 4 6 ∧
    ¬ HelpfulImageTests.account.exerts (HelpfulImageTests.d.date 3) 4 6 := by
  have yes := (JudgingDesireTests.decides true).2.1
  have no := (JudgingDesireTests.decides false).2.1
  exact ⟨yes,no,yes.2.2.2.2.2.2.2.1.mpr rfl,
    fun hit => Bool.false_ne_true (no.2.2.2.2.2.2.2.1.mp hit)⟩

end Ethica.Proofs.IV.SameMovementTests
