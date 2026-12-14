import Ethica.Proofs.ForecastRestraint
import Ethica.Proofs.StrengthOfDesireTests
import Ethica.Proofs.RequitedLoveTests
import Ethica.Proofs.DatedAffectTests

namespace Ethica.Proofs.III.ForecastRestraintTests

open I II PartII PartIII Affect Imagery TemporalRecall PowerVariation HelpfulImage RecalledAffect
open FavouredBelief ApprovalEffort PromotingAction RequitedLove StrengthOfDesire StrengthOfDesire.Circuit ForecastRestraint
open HelpfulImageTests StrengthOfDesireTests
open FavouredBeliefTests (claim)
open ApprovalEffortTests (audience regard)
open PromotingActionTests (plan)

noncomputable section

private theorem rest : ∀ z, z ≠ ideas.idea 6 → mind d account panel 2 z → mind d account panel 3 z := by
  intro z ne hit
  obtain ⟨b,live,eq⟩ := (correspondence ground need (power 2) z).mp hit
  rcases live.1 with rfl | rfl
  · exact (correspondence ground need (power 3) _).mpr ⟨5,(at3 5).mpr rfl,eq⟩
  · exact (ne eq.symm).elim

def other : Audience Bool (3 : Nat) :=
  { audience true with names := fun _ => some 3, refers := rfl }

/-- One withdrawal, two descriptions of what the other enjoys. -/
theorem withdrawal :
    (SoughtRelief.feeling d (day 2) account panel 3).hate 2 () ∧
    (claim false).aim ∧ Starts (claim false) plan 4 ∧ plan.turns 2 false 4 ∧
    affects (audience true) plan 4 false ∧ ¬ affects other plan 4 false := by
  have hate := sameObject.2.2.1
  obtain ⟨aim,⟨v,started,turn⟩,test⟩ :=
    hostile (claim false) plan ground reg hate rest (PromotingActionTests.ready false)
      other (regard true)
  have eq : v = 4 := started.1
  subst v
  refine ⟨hate,aim,started,turn,(affectsIff _ (regard true) _ _ _).mpr PromotingActionTests.critical,?_⟩
  intro yes
  obtain ⟨⟨_,r,_⟩,_⟩ := (test 4 started).mp yes
  exact (by decide : (3:Nat) ≠ 2) r.1

/-- Benefit is possible without being loved in return. -/
theorem gift :
    RequitedLoveTests.bond.loves ∧ Starts (claim true) plan 4 ∧
    affects (audience true) plan 4 true ∧
    ¬ (RequitedLoveTests.response false).love (3 : Nat) true := by
  obtain ⟨love,_,begun,_,_,_,no,_⟩ := RequitedLoveTests.anonymous
  obtain ⟨v,op,_,benefit⟩ := help (audience true) (claim true) plan (regard true) begun
  have eq : v = 4 := op.1
  subst v
  exact ⟨love,op,benefit,no⟩

/-- The timing cue and the threat are pictured by two different
carriers at fatigue, after prior contact with both at the encounter. -/
def stamp : ForecastRestraint.Dating Nat HelpfulImageTests.World where
  marks x z k := k=x ∧ (x=2 ∧ (z=3∨z=4) ∨ x=3 ∧ (z=6∨z=7))
  excludes := excludes
  clock := {
    read := fun _ => .morning
    sun := fun p => match p with
      | .morning => 4
      | .noon => 2
      | .evening => 8
    different := by intro a b; cases a <;> cases b <;> simp }
  t := 1
  slot := .noon

theorem alarm : warning d account panel 2 4 3 stamp := by
  refine ⟨more42,rfl,⟨3,hit,?_⟩,⟨6,RecalledAffectTests.see3,?_⟩⟩
  · apply (II.p17 d ground reg hit (.inr rfl) (marks := stamp.marks 2)
      ⟨2,rfl,.inl ⟨rfl,.inl rfl⟩⟩ (by decide : 1 ≤ 4) (RecalledAffectTests.clear 4 2)).mpr
    rintro k ⟨eq,_⟩
    exact ⟨4,⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,eq,.inl ⟨rfl,.inr rfl⟩⟩
  apply (II.p17 d ground reg RecalledAffectTests.see3 (.inr rfl) (marks := stamp.marks 3)
    ⟨3,rfl,.inr ⟨rfl,.inl rfl⟩⟩ (by decide : 1 ≤ 4) (RecalledAffectTests.clear 4 3)).mpr
  rintro k ⟨eq,_⟩
  exact ⟨7,⟨rfl,.inr (.inr (.inl rfl)),rfl⟩,eq,.inr ⟨rfl,.inr rfl⟩⟩

def risk (bypass : Bool) : Risk Nat where
  State := Bool
  Report := Unit
  here := true
  signal _ := ()
  background w x := x=8 ∧ w=true
  law req := req=pair 4 8 ∨ (bypass=true ∧ req=(·=8))

private theorem exposed : ∀ k, pair 4 8 k → (risk b).exposed 4 true k := by
  rintro _ (rfl|rfl)
  · exact .inl rfl
  exact .inr ⟨rfl,rfl⟩

theorem uncertainty (b : Bool) : (risk b).unsettled 4 := by
  refine ⟨⟨true,rfl,pair 4 8,.inl rfl,exposed⟩,false,rfl,?_⟩
  rintro ⟨req,law,all⟩
  have uses : req 8 := by
    rcases law with rfl|⟨_,rfl⟩
    · exact .inr rfl
    rfl
  rcases all 8 uses with bad|⟨_,bad⟩ <;> cases bad

theorem required (b : Bool) : (risk b).necessary 4 ↔ b = false := by
  constructor
  · intro must
    cases b
    · rfl
    exact absurd (must true rfl (·=8) (.inr ⟨rfl,rfl⟩)
      (fun _ eq => .inr ⟨eq,rfl⟩)) (by decide : (4:Nat) ≠ 8)
  rintro rfl _ _ _ (rfl|⟨bad,_⟩) _
  · exact .inl rfl
  cases bad

def survives (bypass shared : Bool) :=
  stands (risk bypass) 4 (warning d account panel 2 4 3 stamp)
    (circuit.wants (means shared) 2 3 false) (circuit.wants (means shared) 2 4 false)

theorem experiment (bypass shared : Bool) :
    Starts (claim false) plan 4 ∧ affects (audience true) plan 4 false ∧
    (¬ survives bypass shared ↔ bypass = false ∧ shared = false) := by
  obtain ⟨v,start,_,harm,_,strict⟩ :=
    III.p39 (claim false) plan (audience true) (regard true)
      (PromotingActionTests.ready false) (fun _ => sameObject.2.2.1.2)
      (fun z ne loss => loss.2 (rest z ne loss.1))
      (PromotingActionTests.ready false).forecast (risk bypass) 3 stamp circuit (means shared)
      (good 2 (by decide)) (good 3 (by decide)) (good 4 (by decide))
      alarm more32 (useful shared 6) (loss shared).2.1
  have eq : v = 4 := start.1
  subst v
  refine ⟨start,harm,?_⟩
  exact (strict rfl more43 grow32 grow43).trans ((and_iff_right (uncertainty bypass)).trans
    (and_congr (required bypass) (loss shared).2.2))

theorem contrasts :
    ¬ survives false false ∧ survives true false ∧ survives false true := by
  refine ⟨(experiment false false).2.2.mpr ⟨rfl,rfl⟩,?_,?_⟩
  · exact Classical.byContradiction fun no => (by decide : true ≠ false) ((experiment true false).2.2.mp no).1
  exact Classical.byContradiction fun no => (by decide : true ≠ false) ((experiment false true).2.2.mp no).2

end
end Ethica.Proofs.III.ForecastRestraintTests
