import Ethica.Proofs.PraisedEstimate
import Ethica.Proofs.ReciprocatedHatredTests

namespace Ethica.Proofs.IV.PraisedEstimateTests

open I II III PartIII Affect III.FellowFeeling III.ApprovalEffort
open III.ReciprocatedHatred III.HelpfulImageTests
open III.ReciprocatedHatredTests (hear memory seen earlier reading ownDeed)
open III.FavouredBeliefTests (claim)
open PraisedEstimate
noncomputable section

abbrev u := hear true
abbrev esteem := (incoming u (· = (3 : Nat))).love u.observer.subject ()

theorem seenLove : esteem := seen true

def praise (yes : Prop) : Nat := by
  classical
  exact if yes then 2 else 0

theorem inflated : heard u (· = (3 : Nat)) praise = 2 := by
  change praise esteem = 2
  simp [praise,seenLove]

/-- Both versions allow the full praise. Exactly one also
allows the intermediate estimate. The original estimate is
correct at zero in either version. -/
def judgment (step : Bool) : Judgment Nat Unit Nat where
  signal _ := ()
  reality n := if n = 1 ∧ step = false then 0 else n
  interpret _ := 0
  supported _ := ⟨0,rfl,by simp⟩

theorem first (step) :
    SelfError.possible (judgment step) 0 1 ↔ step = true := by
  constructor
  · rintro ⟨t,_,yes⟩
    simp only [judgment] at yes
    split at yes
    · contradiction
    grind
  rintro rfl
  exact ⟨1,rfl,rfl⟩

theorem sole : isolated u.own u.signs (2 : Nat) := by
  rintro z ne pos neg (⟨⟨j,rfl⟩,_,_⟩|⟨⟨j,_⟩,_,_⟩)
  · exact (ne (by change j.val + 2 = 2; have : j.val < 1 := j.isLt; omega)).elim
  exact Fin.elim0 j

theorem heardSign : u.signs false := by
  have yes : FellowFeelingTests.read 5 false := by
    have present := (ImageTrials.eventIff 0 6).mpr rfl
    exact ⟨id,6,present,ImageTrials.d.represented DispositionTests.ground ImageTrials.reg _ _ present,
      .via (.inr (.inr (.inl ⟨by decide,by decide,.inr (.inr (.inl rfl))⟩))) (.self 4)⟩
  exact yes

theorem weight : lift u = 1 := by
  change Nat.sub ((ReturnedJoyTests.movements true 0 1).state u.signs)
    ((ReturnedJoyTests.movements true 0 1).state (fun _ => False)) = 1
  simp [ReturnedJoyTests.movements,heardSign]

theorem monitor : tracks u (2 : Nat) (claim true) 14 := by
  constructor
  · apply iff_of_false
    · simp [claim,account,acts,d,stage,live,pattern]
    intro on
    obtain ⟨_,_,⟨_,rfl,_⟩|⟨⟨j,_⟩,_,_⟩,yes,_⟩ :=
      (u.own.realizes _ _).mp on
    · exact yes false rfl
    exact Fin.elim0 j
  apply iff_of_true
  · exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  apply (u.own.realizes _ _).mpr
  exact ⟨_,_,.inl ⟨⟨⟨0,by decide⟩,rfl⟩,rfl,rfl⟩,by rintro _ rfl; exact heardSign,
    fun _ bad => bad.elim⟩

abbrev credited := glory (ownDeed true) (memory true) (9 : Nat) 0

def later (step : Bool) (resistance : Nat) :=
  revise (judgment step) (heard u (· = (3 : Nat)) praise)
    (allowance u credited (claim true).aim resistance)

theorem verdict (step : Bool) (resistance : Nat) :
    credited ∧ (claim true).aim ∧ SelfError.possible (judgment step) 0 2 ∧
    (0 < SelfError.estimate (later step resistance) 0 ↔ resistance = 0 ∧ step = true) ∧
    (0 < SelfError.estimate (later step resistance) 0 →
      ¬ ClearAt (later step resistance) 0 ∧ CanDoubt (later step resistance) 0) := by
  have needed : ∀ req, (ownDeed true).active req → req (9 : Nat) := by
    rintro _ ⟨_,_,⟨_,rfl⟩,_⟩
    rfl
  have high : (judgment step).reality 0 < heard u (· = (3 : Nat)) praise := by
    rw [inflated]
    change 0 < 2
    decide
  obtain ⟨_,credit,_,_,effort,criterion,bad⟩ :=
    p49 (ownDeed true) (memory true) (earlier true) needed (· = (3 : Nat))
      praise (judgment step) 0 rfl (by simp [praise,judgment]) high
      (claim true) ground reg sole monitor (.inr rfl)
      ApprovalEffortTests.path (ApprovalEffortTests.sole true) resistance
  refine ⟨credit,effort,⟨2,rfl,by simp [judgment]⟩,criterion.trans ?_,bad⟩
  change resistance < lift u ∧ SelfError.possible (judgment step) 0 1 ↔ _
  rw [weight,first]
  exact and_congr (by omega) Iff.rfl

theorem intermediate :
    SelfError.estimate (later true 0) 0 = 1 ∧
    ¬ ClearAt (later true 0) 0 ∧ CanDoubt (later true 0) 0 := by
  obtain ⟨credit,effort,_,yes,no⟩ := verdict true 0
  have high := yes.mpr ⟨rfl,rfl⟩
  refine ⟨?_,no high⟩
  have room : allowance u credited (claim true).aim 0 = 1 := by
    simp [allowance,credit,effort,weight]
  have bound : SelfError.estimate (later true 0) 0 ≤ 0 + allowance u credited (claim true).aim 0 :=
    (walk (Candidates (judgment true) ()) (heard u (· = (3 : Nat)) praise)
      (allowance u credited (claim true).aim 0) 0).2.1
  rw [room] at bound
  omega

theorem blocked :
    SelfError.estimate (later false 0) 0 = 0 ∧
    SelfError.estimate (later true 1) 0 = 0 := by
  have gap := (verdict false 0).2.2.2.1
  have cost := (verdict true 1).2.2.2.1
  simp at gap cost
  exact ⟨gap,cost⟩

theorem alternative :
    esteem ∧ seeks u.response ∧ (claim true).aim ∧
    SelfError.estimate (revise (judgment true) 2
      (allowance u (glory (reading true 9) (memory true) (9 : Nat) 0) (claim true).aim 0)) 0 = 0 := by
  have no : ¬ glory (reading true 9) (memory true) (9 : Nat) 0 :=
    ReciprocatedHatredTests.innocent true 9 _ _ (earlier true)
  refine ⟨seenLove,u.copy (up := true) seenLove.1,(verdict true 0).2.1,?_⟩
  rw [show allowance u _ _ _ = 0 from ite_eq_right (fun h => no h.1)]
  rfl

end
end Ethica.Proofs.IV.PraisedEstimateTests
