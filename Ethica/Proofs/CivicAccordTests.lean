import Ethica.Proofs.CivicAccord
import Ethica.Proofs.CertainValueTests
import Ethica.Proofs.MutualReasonTests

namespace Ethica.Proofs.IV.CivicAccordTests

open I II III III.OriginOfAction III.AwareEffortTests II.Certainty
open II.ConstitutiveAnswerTests (observer book fit target)
open II.DurationKnowledgeTests II.ExternalDurationTests II.EncounterJudgment
open II.ConsequentIdeasTests (facts)
open GuidedLife GuidedLifeTests RationalSources ReasonEnd ReasonEndTests
open CertainValueTests CivicAccord JointTrials SeparateDuties

/-- Partners see the same present flag. Their dates may differ. -/
def trials (u v : W) := u.1 = v.1

theorem connected (w v : W) (eq : fact w = fact v) : Reach trials w v := by
  have flag : w.1 = v.1 := congrFun ((RationalSourcesTests.same w v).mpr eq) true
  exact Reach.step (z := v) .start flag rfl

theorem presentAccount :
    matchOn trials (account history mechanism 15 0)
      (fun v => account history mechanism 15 0 (v.1,0)) := by
  intro w v same
  apply (inputsIff ground operation).mp (guidesToday w)
  exact propext ((reading w).trans ((iff_of_eq (congrArg (· = true) same)).trans
    (reading (v.1,0)).symm))

theorem audibleToday : audible mechanism (history.source observer.now) 15 0 := by
  intro z l use
  obtain ⟨_,rfl,rfl⟩ := use
  simp [solo,mechanism]

theorem single (y j : Nat) (use : mechanism.uses (y,j) (15,0)) :
    ∃ partner : W → Prop, matchOn trials (fun w => play history mechanism 15 0 w y j) partner := by
  refine ⟨fun v => play history mechanism 15 0 (v.1,0) y j,fun w v pair => ?_⟩
  exact (performances ground operation observer.now audibleToday _ _).mp
    (presentAccount w v pair) y j use

theorem contract : fulfils panel = verdict := by
  funext e a
  exact propext ⟨fun all => all 0 rfl,by rintro yes _ rfl; exact yes⟩

theorem joint :
    (∀ bad, From facts (question bad) ∧ question bad observer.now ∧
      Certain observer 3 book (alone false) CertaintyTests.answer (question bad)) ∧
    frame.cause 16 15 ∧
    ∃ v, outage observer.now v ∧ ¬ value history mechanism 15 0 v ∧
      SelfPreservation.effort loop history mechanism out 15 observer.now 0 := by
  have risk : ∀ u v, fact u = fact v → ∀ d, outage u d ↔ outage v d := by
    intro u v eq d
    have same : u.1 = v.1 := congrFun ((RationalSourcesTests.same u v).mpr eq) true
    simp [outage,same]
  have on : ∀ k, panel k → value history mechanism 15 k observer.now := by
    rintro _ rfl
    exact yes
  have fail : ¬ value history mechanism 15 0 (false,0) := by rw [actual]; simp [clock]
  obtain ⟨read,⟨_,_,_,_,_,_,cause,_⟩,v,k,bad,mem,off,_,work⟩ :=
    p40 (o := observer) (z := 16) ground operation AwareEffortTests.laws present
      RationalSourcesTests.original usingBoth tests.via tests.fromView tests.fromSelf
      (by rintro _ rfl; exact audibleToday) (fun _ _ => trials) (fun _ _ _ _ _ => connected)
      (by rintro _ rfl; exact single) on ⟨0,rfl,no⟩ risk
      ⟨(false,0),⟨rfl,rfl⟩,0,rfl,fail⟩
  change k = 0 at mem
  subst k
  rw [contract] at read
  exact ⟨fun b => ⟨(read b).1,(read b).2,(integrated b).1⟩,cause,v,bad,off,work⟩

/-- Both agree perfectly on every synchronized history. Switch
the rehearsal protocol without changing the exercise. No report
on the other side can now match it. -/
theorem synchronized :
    matchOn Eq (account history mechanism 15 1) (account history mechanism 15 1) ∧
    ¬ uniform fact history mechanism 15 1 ∧
    ¬ ∃ partner : W → _, matchOn trials (account history mechanism 15 1) partner := by
  have absent : ¬ uniform fact history mechanism 15 1 :=
    fun law => duration.2.1 (((uniformIff ground operation observer.now).mp law).1)
  exact ⟨fun _ _ eq => congrArg _ eq,absent,
    fun yes => absent (rule ground operation observer.now connected yes)⟩

open AgreeingPowerTests (network)
open MutualReasonTests (rivals bothActive arranged compatible)
open III.ExternalDestructionTests (start)

/-- Incompatible private rankings can coexist with active judgment
and mutual aid. With shared discriminating activities the same
network allows a public choice respecting both rankings. -/
theorem rankings :
    AgreeingPower.helps network 3 5 0 start ∧ AgreeingPower.helps network 5 3 0 start ∧
    action (MutualReasonTests.viewer 2) history mechanism
      (ideas.idea 3) 0 ∧
    action (MutualReasonTests.viewer 4) history mechanism
      (ideas.idea 5) 0 ∧
    (¬ ∃ take, honours network (MutualReasonTests.pool start) 3 3 5 take ∧ honours network (MutualReasonTests.pool start) 5 3 5 take) ∧
    ∃ take, honours network (MutualReasonTests.pool start) 4 3 6 take ∧ honours network (MutualReasonTests.pool start) 3 3 6 take := by
  obtain ⟨left,right,_,_,first,second,_⟩ := rivals
  exact ⟨left,right,bothActive.1,bothActive.2.1,fun yes => (decision first).mp yes second,
    (sharedChoice arranged compatible.2.1 compatible.1).2⟩

end Ethica.Proofs.IV.CivicAccordTests
