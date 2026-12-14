import Ethica.Proofs.EffortOrigins
import Ethica.Proofs.AwareEffortTests
import Ethica.Proofs.OriginOfActionTests

namespace Ethica.Proofs.III.EffortOriginsTests

open I II PartII EffortOrigins AwareEffort ActualEssence OriginOfAction
open AwareEffortTests (loop pair same sync)
open DurationKnowledgeTests
open ExternalDestructionTests (profile world start)
open ConstitutiveAnswerTests (observer active)
open OriginOfActionTests (rule story governed actual)
open UniversalKnowledgeTests (display)

def send : Output Nat Bool Prop :=
  fun x k _ => if x = 15 then some (if k then 14 else 16) else none

theorem laws : Laws loop profile world send 15 pair :=
  { AwareEffortTests.laws with
    register := by
      intro y edge
      rcases edge.2.2.1 with ⟨_,eq⟩|⟨_,rfl⟩
      · change 15 = (if y ≤ 2 then 3-y else y+1) at eq
        have hy : y = 14 := by split at eq <;> omega
        subst y
        exact ⟨true,fun _ => rfl⟩
      · exact ⟨false,fun _ => rfl⟩ }

theorem nowRoute : route loop send 15 16 false :=
  ⟨AwareEffortTests.today.1,fun _ => rfl⟩

private theorem today (mix : Bool) (z : Nat) : clear observer story (rule mix) z false := by
  intro v eq
  rw [actual,actual]
  have same : true = v.1 := congrArg Prod.fst eq
  simp [OriginOfActionTests.dated,observer,viewer,same.symm]

/-- In each law the subject knows both the exercise and today's
actual contribution. The extra input to the mixed law affects
the answer on separate interventions alone. -/
theorem recognized (mix : Bool) :
    Knows same (indefinite loop profile story (rule mix) send 15 16 false) start ∧
    ∃ z, Knows same (fun v => striving loop story (rule mix) send 15 v 16 false z) start := by
  refine ⟨fun v eq => onRoute ground (governed mix) laws.returning nowRoute ?_,
    (answerIff ground (governed mix) display nowRoute).mpr (today mix 15)⟩
  have visible := (display.same 1 start v).mp eq
  exact .inr ⟨(congrArg Prod.fst visible).symm,Nat.zero_le _⟩

theorem masked :
    (∀ w, striving loop story (rule false) send 15 w =
      striving loop story (rule true) send 15 w) ∧
    action observer story (rule false) 15 false ∧
    passion observer story (rule true) 15 false ∧
    ¬ reveals observer story (rule true) 15 false ∧
    ¬ Paired ideas story (rule true) 4 false := by
  have edge : (rule true).uses (18,true) (15,false) :=
    ⟨by unfold active; decide,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
  have no : ¬ clear observer story (rule true) 18 true := by
    intro all
    have eq := all (true,1) rfl
    rw [actual,actual] at eq
    simp [OriginOfActionTests.dated,observer,viewer,active] at eq
  refine ⟨?_,?_,(origins ground (governed true) observer 15 false).2.mpr ⟨_,_,edge,no⟩,
    fun yes => no ((origins ground (governed true) observer 15 false).1.mp
      ((knowsAccount ground (governed true) display nowRoute).mpr
        ⟨(recognized true).2,yes⟩) 18 true edge),?_⟩
  · intro w
    funext y k z
    apply propext
    have fixed (mix : Bool) : striving loop story (rule mix) send 15 w y k z ↔
        feeds loop 15 y ∧ send 15 k z = some y ∧ OriginOfActionTests.dated w 15 k = z := by
      rw [← actual mix,← readIff ground (governed mix)]
      exact ⟨fun ⟨_,rfl,details⟩ => details,fun details => ⟨15,rfl,details⟩⟩
    exact (fixed false).trans (fixed true).symm
  · apply (origins ground (governed false) observer 15 false).1.mpr
    rintro z j ⟨_,_,rfl|⟨bad,_⟩⟩
    · exact today _ _
    · cases bad
  · intro pair
    obtain ⟨_,_,bad⟩ := (pair.edges 18 true).mp edge
    exact (by unfold active; decide : ¬ active 4) bad.1

end Ethica.Proofs.III.EffortOriginsTests
