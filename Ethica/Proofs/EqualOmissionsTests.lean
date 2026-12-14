import Ethica.Proofs.EqualOmissions
import Ethica.Proofs.HighestUnderstandingTests
import Ethica.Proofs.UniversalKnowledgeTests

namespace Ethica.Proofs.IV.EqualOmissionsTests

open I II III III.AwareEffortTests II.DurationKnowledgeTests II.ExternalDurationTests
open II.ConstitutiveAnswerTests (observer)
open II.ConsequentIdeasTests (facts ev)
open HighestUnderstanding HighestUnderstandingTests EqualOmissions

/-- Every concept ties in this frame, for any collection of
the observer's common notions. The frame makes every nonzero
referent depend conceptually on every object. -/
theorem all {J G : Type} {events : J → Nat} {read : J → W → G}
    (access : ∀ j, source observer (events j) (read j)) (x : Nat) :
    greatest ideas events read x := by
  apply (greatestIff mind.1 ideas events read observer.now x).mpr
  intro u v
  funext j
  have seen := (reading (access j.val)).1
  obtain ⟨_,_,_,_,_,z,_,_,_,eq,_⟩ := access j.val
  rw [eq] at seen
  have nz : z ≠ 0 := by
    intro same
    rw [same] at seen
    exact UniversalKnowledgeTests.source.2.2.2.2.2.1 seen
  apply False.elim
  apply j.property.2
  rw [eq]
  simp only [IdeaOrder,ideas.faithful]
  exact Or.inr nz

/-- Missing the benefit and its guidance is compatible with
two distinct maximizers. Only one is indispensable also for
understanding the contents of those same encounters. -/
theorem separate :
    greatest ideas carrier facts 4 ∧ greatest ideas carrier facts 0 ∧
    lost ideas carrier facts 4 (CertainValueTests.question false) ∧
    blocked ideas carrier facts 4 history mechanism 15 0 observer.now ∧
    indispensable observer 0 ∧ ¬ indispensable observer 4 := by
  obtain ⟨g,root,_,_,diff,body,top,only⟩ := distinguish ground powers ev original
  have eq : g = 0 := (root.1.2 0 Witness.sub).symm
  subst g
  obtain ⟨_,_,_,_,benefit,_,_,_,stop⟩ := mind
  exact ⟨body,top,(body 0).1 _ benefit,(body 0).2 _ _ _ _ _ stop,
    (only 0).mpr rfl,fun yes => diff ((only 4).mp yes)⟩

end Ethica.Proofs.IV.EqualOmissionsTests
