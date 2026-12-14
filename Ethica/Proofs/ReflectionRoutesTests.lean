import Ethica.Proofs.ReflectionRoutes
import Ethica.Proofs.EnjoyingPowerTests

namespace Ethica.Proofs.III.ReflectionRoutesTests

open I II PartII IdeaEvents SelfAccess PowerVariation HelpfulImage EnjoyingPower
open HelpfulImageTests EnjoyingPowerTests
open StrengthOfDesireTests (mental2 mental3 mental4)

def spare : Panel 1 d account panel :=
  { meter with guide := fun _ => 4, read := fun y => if y = 5 then 3 else 6 }

theorem tracks {B : Type} {view : World → B} {s : Nat}
    (last : account.exerts (d.date s) 4 6 ↔ affirmed account 1 view now 6) :
    spare.tracks account now view s := by
  rintro _ (rfl|rfl)
  · constructor
    · intro act
      have wrong : 4 = 1 := act.2.1
      cases wrong
    intro yes
    have impossible : live now 3 := occurs (yes now rfl)
    exact ((by decide : Scene.recall ≠ Scene.encounter) impossible).elim
  exact last

theorem comparable {s t : Nat} (hs : s = 3 ∨ s = 2) (ht : t = 3 ∨ t = 2) :
    spare.matching s t := by
  rintro _ ⟨check,_,_⟩ z ne act
  change z ≠ 4 at ne
  rcases check with rfl|rfl
  · have eq : z = 1 := act.2.1
    subst z
    rcases ht with rfl|rfl <;> exact ⟨rfl,rfl,by decide⟩
  have key : z = 1 ∨ z = 3 ∨ (z = 4 ∧ stage s = .recall) := act.2
  rcases key with rfl|rfl|⟨eq,_⟩
  · exact ⟨rfl,.inl rfl⟩
  · have bad : stage s = .encounter := act.1
    rcases hs with rfl|rfl <;> cases bad
  exact (ne eq).elim

theorem bypass : spare.bypass 3 5 :=
  ⟨_,Rule.plain,by decide,by rintro _ rfl; exact ⟨rfl,rfl,by decide⟩⟩

/-- The independent response keeps working. Only the second response
needs a prepared rule using the monitored input. -/
theorem gains : spare.bypass 3 5 ∧ ¬ spare.ready 2 5 ∧
    moreWays (spare.thinks 3) (spare.thinks 2) := by
  refine ⟨bypass,?_,?_⟩
  · rintro ⟨req,law,key,_⟩
    change Rule 5 req at law
    cases law <;> simp_all [spare]
  exact (spare.improvement (power 3) (power 2)
    (tracks (clearer 6 (.inr rfl))) (tracks (sharp 6 (.inr rfl)))
    (comparable (.inl rfl) (.inr rfl)) (comparable (.inr rfl) (.inl rfl))
    (fun _ eq => congrArg finer eq) mental3).mpr
    ⟨6,.inr rfl,ready _ _ (.inr rfl),onlyGuide 3 (.inr rfl) 6 (.inr rfl),
      (sharp 6 (.inr rfl)).mp ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,six⟩

/-- Strictly finer information and faithful tracking coexist with a
decrease if the independent route is allowed to lapse. -/
theorem fatigue :
    (∀ v, finer now = finer v → mid now = mid v) ∧
    (∃ v, mid now = mid v ∧ finer now ≠ finer v) ∧
    spare.tracks account now mid 3 ∧ spare.tracks account now finer 4 ∧
    ¬ spare.matching 3 4 ∧ moreWays (spare.thinks 4) (spare.thinks 3) := by
  have before := tracks (coarse 6 (.inr rfl))
  have after : spare.tracks account now finer 4 := by
    apply tracks
    exact ⟨fun h => by simp [account,d,stage,acts] at h,fun h => (six h).elim⟩
  refine ⟨absence.1,⟨d.date 1,rfl,by decide⟩,before,after,?_,
    1,mental3.1,fun many => Nat.not_succ_le_self _ (mental4.2 _ many)⟩
  intro keep
  have hit := spare.retained before after keep absence.1 5 (spare.independent (.inl rfl) bypass)
  have impossible := (actionIff 4 5).mp hit
  simp [live,stage] at impossible

end Ethica.Proofs.III.ReflectionRoutesTests
