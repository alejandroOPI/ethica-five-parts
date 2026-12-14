import Ethica.Proofs.HighestUnderstanding
import Ethica.Proofs.CertainValueTests

namespace Ethica.Proofs.IV.HighestUnderstandingTests

open I II III II.ConsequentIdeas II.UniversalKnowledge II.EssentialKnowledge
open III.OriginOfAction III.AwareEffortTests II.DurationKnowledgeTests II.ExternalDurationTests
open II.ConstitutiveAnswerTests (observer)
open II.ConsequentIdeasTests (facts premises ev shared special)
open RationalSources GuidedLifeTests ReasonEndTests HighestUnderstanding

/-- The common property and the regional property are both
read at event 3, whose idea is 12. -/
def carrier (_ : Bool) := 12

theorem original (j : Bool) : source observer (carrier j) (facts j) := by
  cases j
  · exact ⟨ConsequentIdeasTests.d,ConsequentIdeasTests.joint,4,0,2,3,special,rfl,premises.2.1,rfl,.inr rfl⟩
  exact ⟨ConsequentIdeasTests.d,ConsequentIdeasTests.joint,4,0,2,3,shared,rfl,premises.1,rfl,.inl rfl⟩

abbrev benefit := CertainValue.appraisal history mechanism 15 16 verdict True
  (fun _ _ => False) false

theorem sameQuestion : benefit = CertainValueTests.question false := by
  funext w
  simp [benefit,CertainValueTests.question,CertainValue.appraisal]

theorem mind :
    Root frame 0 ∧ understood observer 0 1 ∧
    recover (A := Nat) (graph ideas 12) = understood observer ∧
    greatest ideas carrier facts 0 ∧
    lost ideas carrier facts 0 (CertainValueTests.question false) ∧
    OwnLaws.byNature history mechanism self observer.now 15 0 ∧
    SelfPreservation.effort loop history mechanism out 15 observer.now 0 ∧
    lost ideas carrier facts 0 (OriginOfAction.account history mechanism 15 0) ∧
    blocked ideas carrier facts 0 history mechanism 15 0 observer.now := by
  have assess : benefit observer.now := by
    rw [sameQuestion,CertainValueTests.actualQuestion]
    rfl
  have contrast : ¬ verdict True (fun k => value history mechanism 15 k (false,0)) := by
    change ¬ value history mechanism 15 0 (false,0)
    rw [actual]
    simp [clock]
  obtain ⟨g,root,_,_,content,read,top,lack,_,rfl,_,_,mine,effort,rest⟩ :=
    IV.p28 ground operation ev AwareEffortTests.laws present
      original CertainValueTests.usingBoth tests more assess ⟨_,contrast⟩
  have eq : g = 0 := (root.1.2 0 Witness.sub).symm
  subst g
  exact ⟨root,(content 0 1).mpr ⟨rfl,root.1.1.2.1 _⟩,(read true).2,top,
    sameQuestion ▸ (show lost ideas carrier facts 0 benefit from lack),mine,effort,rest⟩

/-- The same mind loses rational guidance under conceptual
withdrawal of 0. In the actual law it is 16, rather than 0,
whose silence changes the answer. -/
theorem twoWithdrawals :
    greatest ideas carrier facts 0 ∧ greatest ideas carrier facts 16 ∧
    ReasonEnd.without history mechanism 15 observer.now 0 0 ∧
    ¬ ReasonEnd.without history mechanism 15 observer.now 16 0 ∧
    blocked ideas carrier facts 0 history mechanism 15 0 observer.now := by
  refine ⟨mind.2.2.2.1,(greatestIff mind.1 _ _ _ observer.now 16).mpr ?_,?_,
    onlyProbe.1,mind.2.2.2.2.2.2.2.2⟩
  · intro u v
    funext j
    have dep : IdeaOrder frame ideas (ideas.idea 16) (carrier j) := .inr (by
      change ideas.object (ideas.idea 3) ≠ 0
      rw [ideas.faithful]
      decide)
    exact (j.property.2 dep).elim
  exact .inr ⟨by decide,_,(actIff _ _ _).mpr rfl,eq_true (.inr ⟨rfl,by decide⟩)⟩

/-- Presenting the very same divine content at every history
cannot replace a single variable reading or guide the exercise. -/
def alone (_ : Unit) (_ : W) := understood observer

theorem insufficient :
    ¬ From alone (CertainValueTests.question false) ∧
    ¬ ∃ (B : Type) (facts : W → B), From alone facts ∧
      GuidedLife.guides facts history mechanism 15 0 observer.now := by
  constructor
  · rw [CertainValueTests.actualQuestion]
    intro proof
    obtain ⟨decode,law⟩ := factor.mp proof
    have diff := (law (true,0)).symm.trans (law (false,0))
    exact Bool.false_ne_true (Eq.mp diff rfl)
  intro work
  have guide := (localTest alone observer.now).mp work
  have val := guide 16 0 ⟨by decide,rfl,rfl⟩ (false,0) rfl
  rw [actual,actual] at val
  exact Bool.false_ne_true (((Eq.mp val (.inr ⟨rfl,by decide⟩)).resolve_left (by decide)).1)

end Ethica.Proofs.IV.HighestUnderstandingTests
