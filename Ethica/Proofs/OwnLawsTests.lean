import Ethica.Proofs.OwnLaws
import Ethica.Proofs.OriginOfActionTests
import Ethica.Proofs.SelfPreservationTests

namespace Ethica.Proofs.IV.OwnLawsTests

open I II III III.OriginOfAction III.OriginOfActionTests IV.OwnLaws
open DurationKnowledgeTests
open ConstitutiveAnswerTests (observer World active)

def self (w : World) := w.1

theorem matchesView (v : World) :
    self observer.now = self v ↔ view observer observer.now = view observer v :=
  ⟨fun eq => Prod.ext eq rfl,congrArg Prod.fst⟩

theorem day (mix : Bool) :
    produces (rule mix) (story.source observer.now) 12 false 9 false := by
  refine ⟨True,True,?_⟩
  simp [OriginOfAction.probe,rule,active]

theorem night (mix : Bool) : ¬ clear observer story (rule mix) 12 true := by
  intro yes
  have eq := yes (true,1) rfl
  rw [actual,actual] at eq
  exact (show ¬ OriginOfActionTests.dated (true,0) 12 true by unfold OriginOfActionTests.dated active; decide)
    (Eq.mpr eq (by unfold OriginOfActionTests.dated active; decide))

/-- A single perceived idea has one rational determination and
another genuinely inadequate one. The latter does not defeat the
former in the mechanism with separate input channels. -/
theorem dividedCredit :
    ConsequentIdeas.Reason observer (OriginOfAction.value story (rule false) 12 false) ∧
    byNature story (rule false) self observer.now 9 false ∧
    ∃ y j, produces (rule false) (story.source observer.now) 12 true y j ∧
      passion observer story (rule false) y j ∧ ¬ byNature story (rule false) self observer.now y j := by
  have claim := p23 ground (governed false) observer self held
    (show eligible 12 from ⟨by decide,rfl⟩) (visiblePower false true)
    (fun _ _ _ => sameCases (fun v => (matchesView v).mp))
    (fun _ _ _ => sameCases (fun v => (matchesView v).mpr))
  exact ⟨today false,(iffAction ground (governed false) _ _ matchesView _ _).mpr OriginOfActionTests.divided.1,
    claim.2.1 (night false)⟩

/-- The original output remains uniformly affirmative. Tomorrow's
input can produce the output by itself in a probe. Its contribution
is hidden under the usual description of the subject. -/
theorem mixed :
    ConsequentIdeas.Reason observer (OriginOfAction.value story (rule true) 12 false) ∧
    produces (rule true) (story.source observer.now) 12 false 9 false ∧
    produces (rule true) (story.source observer.now) 12 true 9 false ∧
    (∀ v, self observer.now = self v → OriginOfAction.value story (rule true) 9 false v = True) ∧
    ¬ ∃ y j, produces (rule true) (story.source observer.now) 12 false y j ∧
      byNature story (rule true) self observer.now y j := by
  have claim := p23 ground (governed true) observer self held
    (show eligible 12 from ⟨by decide,rfl⟩) (visiblePower true false)
    (fun _ _ _ => sameCases (fun v => (matchesView v).mp))
    (fun _ _ _ => sameCases (fun v => (matchesView v).mpr))
  refine ⟨today true,day true,masking.2.2.2.1,?_,?_⟩
  · intro v same
    rw [actual]
    exact eq_true ⟨⟨by decide,rfl⟩,same.symm,.inl rfl⟩
  intro yes
  obtain ⟨_,y,j,made,others⟩ := claim.2.2.2.mp yes
  obtain ⟨act,source,_⟩ := uses made
  have edge : (rule true).uses (12,true) (y,j) :=
    ⟨act,source,by cases j; exact .inr ⟨rfl,rfl,rfl⟩; exact .inl rfl⟩
  exact night true (others _ _ edge (by decide))

/-- The extra information specifies only survival tomorrow,
leaving many later histories indistinguishable. -/
def detailed (w : World) := (w.1, 0 < w.2)

theorem richer :
    passion observer story (rule true) 9 false ∧
    byNature story (rule true) detailed observer.now 9 false ∧
    ¬ covers story (rule true) detailed (view observer) observer.now 9 false := by
  have good : byNature story (rule true) detailed observer.now 9 false := by
    apply (criterion ground (governed true)).mpr
    intro v same
    apply (accountIff ground (governed true)).mpr
    intro z l _ a
    have first : true = v.1 := congrArg Prod.fst same
    have next : (0 < (0 : Nat)) = (0 < v.2) := congrArg Prod.snd same
    rw [readIff ground (governed true),readIff ground (governed true),actual,actual]
    change OriginOfActionTests.dated (true,0) z l = a ↔ OriginOfActionTests.dated v z l = a
    simp only [OriginOfActionTests.dated,← first,← next]
  obtain ⟨v,eq,ne⟩ := masking.2.2.2.2.1
  exact ⟨masking.2.2.2.2.1,good,fun enough =>
    ne (transfer ground (governed true) enough ((criterion ground (governed true)).mp good) v eq)⟩

theorem poorer :
    action observer story (rule false) 9 false ∧
    ¬ byNature story (rule false) (fun _ => ()) observer.now 9 false ∧
    ¬ covers story (rule false) (view observer) (fun _ => ()) observer.now 9 false := by
  have bad : ¬ byNature story (rule false) (fun _ => ()) observer.now 9 false := by
    intro good
    have eq := congrArg Prod.fst ((criterion ground (governed false)).mp good (false,0) rfl)
    change OriginOfAction.value story (rule false) 9 false (true,0) =
      OriginOfAction.value story (rule false) 9 false (false,0) at eq
    rw [actual,actual] at eq
    exact Bool.false_ne_true (Eq.mp eq ⟨⟨by decide,rfl⟩,rfl,.inl rfl⟩).2.1
  exact ⟨OriginOfActionTests.divided.1,bad,fun enough => bad ((criterion ground (governed false)).mpr
    (transfer ground (governed false) enough OriginOfActionTests.divided.1))⟩

/-- Even testing every actual exercise as in IV.20, the affirmative
answer may be fixed without a law for its proximate explanation.
The obstruction in this case already occurs among live histories. -/
theorem answerOnly :
    SelfPreservation.own clock story (rule true) 9 self observer.now false ∧
    ¬ byNature story (rule true) self observer.now 9 false ∧
    ∃ v, clock.present 9 v 0 ∧ self observer.now = self v ∧
      ¬ NecessityOfReason.inputs story (rule true) 9 false observer.now v := by
  refine ⟨?_,fun ok => mixed.2.2.2.2 ⟨9,false,day true,ok⟩,(true,1),.inr ⟨rfl,by decide⟩,rfl,?_⟩
  · intro v _ same a act
    exact ((((governed true).law v 9 a).mp act).2 false).trans (mixed.2.2.2.1 v same)
  intro inputs
  have eq := inputs 12 true (uses mixed.2.2.1) True
  rw [readIff ground (governed true),readIff ground (governed true),actual,actual] at eq
  have yes := eq.mpr (eq_true (by unfold OriginOfActionTests.dated active; decide))
  exact (show ¬ OriginOfActionTests.dated (true,0) 12 true by
    unfold OriginOfActionTests.dated active; decide) (Eq.mpr yes trivial)

section Return
open II.ExternalDurationTests III.SustainingTests III.ActualEssenceTests
open SelfPreservationTests

/-- With only a separate test at each date, the very same
description suffices for today's positive contribution. -/
theorem returning :
    byNature history mechanism self (true,0) 3 0 ∧
    SelfPreservation.own assisted history mechanism 3 self (true,0) 0 ∧
    SelfPreservation.effort assisted history mechanism (send true) 3 (true,0) 0 := by
  have good : byNature history mechanism self (true,0) 3 0 := by
    apply (criterion ground operation).mpr
    intro v same
    apply (accountIff ground operation).mpr
    intro z l used a
    have key : l = 0 := used.2.2
    subst l
    have eq : true = v.1 := same
    simp [Readout,actIff,mechanism,clock,← eq]
  have hit := (readIff ground operation _ _ _ _).mp ((records 0 _).mp (alive 0))
  exact ⟨good,OwnLaws.contributes ground operation (SelfPreservationTests.laws true)
    (alive 0) (back 0) hit good⟩

end Return

/-- Tomorrow can trigger the rule against silence. But an isolated
variation of tomorrow across admissible histories never changes
today's answer. The strong reading counts even this premise. -/
theorem neverDecisive :
    produces (rule true) (story.source observer.now) 12 true 9 false ∧
    ¬ byNature story (rule true) self observer.now 9 false ∧
    ∀ u v, OriginOfAction.value story (rule true) 12 false u =
      OriginOfAction.value story (rule true) 12 false v →
      OriginOfAction.value story (rule true) 9 false u =
      OriginOfAction.value story (rule true) 9 false v := by
  refine ⟨mixed.2.2.1,answerOnly.2.1,?_⟩
  intro u v same
  rw [actual,actual] at same ⊢
  simpa [OriginOfActionTests.dated,active] using same

end Ethica.Proofs.IV.OwnLawsTests
