import Ethica.Proofs.HatredExchange
import Ethica.Proofs.ReciprocalKindnessTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.III.HatredExchangeTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReciprocatedHatred
open SelfAppraisal StrengthOfDesire StrengthOfDesire.Circuit HatredExchange
open HelpfulImageTests StrengthOfDesireTests
open ReturnedJoyTests (report origin endAt happy)
open ReciprocatedHatredTests (hear memory reading seen innocent dated cover meet)

noncomputable section

/-- 1 in the audience description is person 2 on the agent's panel. -/
def code (z : Nat) := if z = 1 then 2 else 1

theorem hostile (together : Bool) :
    (reading false 1).reply.hate (1 : Nat) () ∧
    properPart (lost d account panel 2 3) (lost d account panel 2 4) ∧
    (∃ e, panel e ∧ circuit.calls 2 4 false e ∧ ¬ circuit.calls 2 3 false e) ∧
    (circuit.fresh (means together) 2 3 4 false ↔ together = false) := by
  have small : Capacity (mind d account panel 3) (report 1 0).start := by
    rw [origin]
    exact mental3
  have large : Capacity (mind d account panel 4) (report 1 0).finish := by
    rw [endAt]
    exact mental4
  have ok : evidence (reading false 1) false :=
    .inl ⟨memory false,_,innocent false 1,ReciprocatedHatredTests.dated _,cover _ _ (.inl rfl),meet _⟩
  obtain ⟨back,new,test,more,_⟩ :=
    III.p43 (b := false) circuit (means together) (reading false 1)
      (seen false) ok code sameObject.2.2.1 (good 2 (by decide)) (good 2 (by decide))
      (good 3 (by decide)) (good 4 (by decide)) (fun eq => nomatch eq) (fun _ => rfl)
      small large grow32 grow43 (loss together).1 (loss together).1 (loss together).2.1
  exact ⟨back,more rfl,new,test.symm.trans (by cases together <;> decide)⟩

/-- Keep the old hatred, the pictured attack and both losses.
A sign with an independent explanation need not start new hatred. -/
theorem independent :
    (state d account panel 2 3).hate 2 () ∧
    (incoming (hear false) (· = (3:Nat))).hate (hear false).observer.subject () ∧
    properPart (lost d account panel 2 3) (lost d account panel 2 4) ∧
    ¬ evidence (reading false 5) false ∧
    ¬ (reading false 5).reply.hate (1 : Nat) () := by
  have off := ReciprocatedHatredTests.thirdParty.2.2.2.2
  exact ⟨sameObject.2.2.1,seen false,(hostile false).2.1,
    fun source => off (answer _ (b := false) (seen false) source),off⟩

/-- III.43 omits the condition about the other's attitude being
unearned. In this story both the person and my deed are needed. -/
abbrev audience := (report 1 2).heard

def joint : Reading audience where
  story k req := shown audience.frame audience.mark audience.feeling k ∧ req = pair 1 9
  scene := pair 1 9
  fits _ _ := ⟨fun ⟨_,law,_⟩ => law.1,fun yes => ⟨_,⟨yes,rfl⟩,fun _ => id⟩⟩

def remembered : Reading.Memory audience where
  view := (report 1 2).view
  dates := (report 1 2).dates
  back _ := (report 1 2).back

theorem loved : (incoming audience (· = (3:Nat))).love audience.observer.subject () :=
  ⟨happy 1 2 (by decide),_,rfl,rfl⟩

theorem earned :
    credits seeks (owns audience.account remembered.view (remembered.back 0)
      (audience.trials.date audience.date) (9:Nat))
      audience.response audience.own (joint.without (9:Nat)) ∧
    ¬ joint.unearned remembered true ∧ evidence joint true ∧ joint.reply.love audience.spectator () := by
  have past : remembered.earlier (9:Nat) 0 :=
    ⟨(report 1 2).registered,(report 1 2).prior,(report 1 2).past,(report 1 2).retain⟩
  apply HatredExchange.shared joint remembered loved past
  rintro _ ⟨_,_,⟨_,rfl⟩,_⟩
  exact ⟨.inr rfl,.inl rfl⟩

/-- The spectator of the report is the spectator in the forecast
of III.29. The pleasing operation can start despite the old hatred.
These two readings use the same people, with different movements. -/
theorem pleasing :
    (state d account panel 2 3).hate (code audience.spectator) () ∧
    joint.reply.love audience.spectator () ∧
    (report 1 2).people (ApprovalEffortTests.audience true).spectator = audience.spectator ∧
    (report 1 2).people (ApprovalEffortTests.audience true).observer.subject =
      audience.observer.subject ∧
    PromotingAction.Begins (FavouredBeliefTests.claim true) PromotingActionTests.plan :=
  ⟨sameObject.2.2.1,earned.2.2.2,(report 1 2).beloved,(report 1 2).self,
    (ApprovalEffortTests.performance true).2.2.2⟩

/-- Exercise 6 can be restored by control 7, or, in the
alternative environment, requires an unavailable control 9. -/
def remedy (works : Bool) : Story Nat Nat :=
  fun e req => e = 6 ∧ req = (· = if works then 7 else 9)

abbrev harm (together) := circuit.wants (means together) 2 3 false
abbrev help (together) := circuit.wants (means together) 4 2 true

theorem available (together works : Bool) :
    serves (remedy works) (body d account panel 2) (body d account panel 3)
      (help together) ↔ works = true := by
  constructor
  · intro yes
    obtain ⟨_,⟨_,rfl⟩,all⟩ := yes 6 ((at2 6).mpr (.inr rfl)) (mt (at3 6).mp (by decide))
    obtain ⟨_,_,_,_,ops,_⟩ := all _ rfl
    change (if works then 7 else 9) = 7 ∨ (if works then 7 else 9) = 8 at ops
    cases works <;> simp_all
  rintro rfl e yes no
  have eq := ((at2 e).mp yes).resolve_left (mt (at3 e).mpr no)
  subst e
  refine ⟨_,⟨rfl,rfl⟩,?_⟩
  rintro _ rfl
  exact (circuit.wantsIff (means together) (good 4 (by decide)) (good 2 (by decide)) _).mpr
    ⟨5,⟨(at2 5).mpr (.inl rfl),at4 5⟩,useful together 5,by cases together <;> rfl⟩

def result (together works : Bool) := if together || !works then 3 else 2

theorem applies (together works : Bool) :
    Restoration joint (remedy works) (body d account panel 2) (body d account panel 3)
      (harm together) (help together) (body d account panel (result together works)) := by
  have win : moreWays (harm together) (help together) ↔ together = false :=
    (PerceptualCounts.moreWaysIff (loss together).1 (gain together).2.1).trans
      (by cases together <;> decide)
  refine ⟨?_,?_,?_⟩
  · cases together <;> cases works <;> first | exact grow32 | exact fun _ => id
  · intro e old
    rcases (at2 e).mp old with rfl|rfl
    · have fixed : body d account panel (result together works) 5 := by
        cases together <;> cases works <;>
          first | exact (at3 _).mpr rfl | exact (at2 _).mpr (.inl rfl)
      exact iff_of_true fixed (.inl ((at3 5).mpr rfl))
    have off := mt (at3 6).mp (by decide : (6:Nat) ≠ 5)
    rw [or_iff_right off]
    constructor
    · intro fixed
      have ready : together = false ∧ works = true := by
        cases together <;> cases works <;> first | exact ⟨rfl,rfl⟩ | exact (off fixed).elim
      obtain ⟨req,law,all⟩ := (available together works).mpr ready.2 6 old off
      exact ⟨req,law,fun v yes => ⟨earned.2.2.2,win.mpr ready.1,all v yes⟩⟩
    rintro ⟨req,law,all⟩
    have ready : together = false ∧ works = true := by
      have used : ∃ v, req v := by obtain ⟨_,rfl⟩ := law; exact ⟨_,rfl⟩
      obtain ⟨v,key⟩ := used
      refine ⟨win.mp (all v key).2.1,(available together works).mp ?_⟩
      intro e live miss
      have eq := ((at2 e).mp live).resolve_left (mt (at3 e).mpr miss)
      subst e
      exact ⟨req,law,fun v yes => (all v yes).2.2⟩
    rcases ready with ⟨rfl,rfl⟩
    exact old
  rintro e _ _ _ ⟨_,rfl⟩
  exact ⟨_,rfl⟩

theorem friendly (together works : Bool) :
    joint.reply.love audience.spectator () ∧
    (¬ (state d account panel 2 (result together works)).hate 2 () ↔
      together = false ∧ works = true) := by
  have small : Capacity (mind d account panel 3) (report 1 2).start := by
    rw [origin]
    exact mental3
  have large : Capacity (mind d account panel 2) (report 1 2).finish := by
    rw [endAt]
    exact mental2
  obtain ⟨back,_,_,_,repair⟩ :=
    III.p43 (b := true) circuit (means together) joint loved earned.2.2.1
      code sameObject.2.2.1 (good 2 (by decide)) (good 4 (by decide))
      (good 3 (by decide)) (good 2 (by decide)) (fun _ => more43) (fun eq => nomatch eq)
      small large grow43 grow32 (loss together).1 (gain together).1 (gain together).2.1
  have bound : 2 ≤ result together works := by unfold result; split <;> decide
  have counted : ∃ k, Capacity (body d account panel (result together works)) k := by
    unfold result
    split
    · exact ⟨1,cap3⟩
    exact ⟨2,cap2⟩
  have test := repair rfl _ _ (good _ bound) counted (cause _ _ bound) (applies together works)
  rw [(gain together).2.2,available] at test
  exact ⟨back,test⟩

/-- The tie leaves a potentially effective control undeployed.
Conversely a winning effort need not reach the missing exercise. -/
theorem contrast :
    (serves (remedy true) (body d account panel 2) (body d account panel 3) (help true) ∧
      (state d account panel 2 (result true true)).hate 2 ()) ∧
    (moreWays (harm false) (help false) ∧
      (state d account panel 2 (result false false)).hate 2 ()) ∧
    ¬ (state d account panel 2 (result false true)).hate 2 () := by
  refine ⟨⟨(available true true).mpr rfl,?_⟩,
    ⟨(PerceptualCounts.moreWaysIff (loss false).1 (gain false).2.1).mpr (by decide),?_⟩,
    (friendly false true).2.mpr ⟨rfl,rfl⟩⟩
  · exact Classical.byContradiction fun off =>
      (by decide : true ≠ false) ((friendly true true).2.mp off).1
  exact Classical.byContradiction fun off =>
    Bool.false_ne_true ((friendly false false).2.mp off).2

end
end Ethica.Proofs.III.HatredExchangeTests
