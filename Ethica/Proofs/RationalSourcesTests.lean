import Ethica.Proofs.RationalSources
import Ethica.Proofs.GuidedLifeTests

namespace Ethica.Proofs.IV.RationalSourcesTests

open I II III II.ConsequentIdeas III.OriginOfAction III.AwareEffortTests
open II.ConstitutiveAnswerTests (observer)
open II.ConsequentIdeasTests (facts premises)
open II.DurationKnowledgeTests II.ExternalDurationTests
open GuidedLife GuidedLifeTests OwnLaws RationalSources

theorem original (j : Bool) : Reason observer (facts j) := by
  cases j
  · exact .external ConsequentIdeasTests.d rfl premises.2.1
  · exact .internal ConsequentIdeasTests.d rfl premises.1

theorem same (u v : W) : readings facts u = readings facts v ↔ fact u = fact v := by
  constructor
  · intro eq
    have flag : u.1 = v.1 := congrFun eq true
    exact propext ((reading u).trans ((iff_of_eq (congrArg (· = true) flag)).trans
      (reading v).symm))
  intro eq
  have test : u.1 = true ↔ v.1 = true := (reading u).symm.trans (eq.to_iff.trans (reading v))
  have flag : u.1 = v.1 := by cases hu : u.1 <;> cases hv : v.1 <;> simp_all
  funext j
  cases j <;> exact flag

theorem current : From facts (account history mechanism 15 0) := by
  apply (globalTest ground operation facts observer.now).mpr
  exact fun w z l edge v eq => guidesToday w z l edge v ((same w v).mp eq)

theorem tomorrow :
    ¬ ∃ (B : Type) (signal : W → B), From facts signal ∧
      guides signal history mechanism 15 1 observer.now := by
  intro yes
  have all := (localTest facts observer.now).mp yes
  exact duration.2.1 fun z l edge v eq => all z l edge v ((same _ _).mpr eq)

/-- The same account is rational on the unrestricted reading
and impossible to infer from these particular common notions.
Some inference still guides the present act. -/
theorem split :
    Reason observer (account scheduled mechanism 15 1) ∧
    (∃ (B : Type) (signal : W → B), From facts signal ∧
      guides signal scheduled mechanism 15 1 observer.now) ∧
    ¬ From facts (account scheduled mechanism 15 1) := by
  obtain ⟨mine,_,_,no,reason⟩ := localOnly
  refine ⟨reason,(byLaw ground law original (sameCases fromView)
    (sameCases fun v eq => fromSelf v ((same _ _).mp eq))).mp mine,?_⟩
  intro proof
  have all := (globalTest ground law facts observer.now).mp proof
  have fixed (w) : guides fact scheduled mechanism 15 1 w :=
    fun z l edge v eq => all w z l edge v ((same _ _).mpr eq)
  exact no ((uniformIff ground law observer.now).mpr ⟨fixed _,fun v _ => fixed v⟩)

end Ethica.Proofs.IV.RationalSourcesTests
