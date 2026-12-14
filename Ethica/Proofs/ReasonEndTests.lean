import Ethica.Proofs.ReasonEnd
import Ethica.Proofs.RationalSourcesTests

namespace Ethica.Proofs.IV.ReasonEndTests

open I II III III.OriginOfAction III.AwareEffort III.AwareEffortTests
open II.ConstitutiveAnswerTests (observer)
open II.DurationKnowledgeTests II.ExternalDurationTests
open II.ConsequentIdeasTests (rational query adequate fromPremise)
open II.ConsequentIdeas GuidedLife GuidedLifeTests OwnLaws ReasonEnd

def panel (k : Nat) := k = 0

theorem tests : Panel observer loop history mechanism out self fact panel where
  via := by rintro _ rfl; exact ⟨16,today⟩
  rule := by rintro _ rfl; exact guided.2.2.2.2.2.1
  fromView _ _ := sameCases GuidedLifeTests.fromView
  fromSelf _ _ := sameCases GuidedLifeTests.fromSelf

def verdict (_ : Prop) (a : Nat → Prop) := a 0

theorem more : ReasonEnd.monotone panel verdict := fun _ _ _ more => more 0 rfl

theorem yes : verdict True (fun k => value history mechanism 15 k observer.now) :=
  Eq.mpr positive trivial

theorem no : ¬ verdict False (without history mechanism 15 observer.now 16) := by
  simp [verdict,without,mechanism]

/-- Supplying 16 makes a difference to an affirmative mental
exercise, explicable from the original pair of common notions. -/
theorem useful :
    Reason observer (account history mechanism 15 0) ∧
    SelfPreservation.effort loop history mechanism out 15 observer.now 0 ∧
    frame.cause 16 15 ∧ ∃ k, mechanism.uses (16,k) (15,0) ∧ clear observer history mechanism 16 k := by
  obtain ⟨_,_,rfl,_,_,rest⟩ :=
    p26 ground operation AwareEffortTests.laws present rational tests more yes no id
  exact rest

theorem consequence :
    First observer.toActivity 15 ∧ Profiles.Settled (view observer) (query 0) observer.now :=
  ReasonEnd.consequence ground operation rational (tests.rule 0 rfl)
    (ConsequentIdeasTests.expressed 0) adequate fromPremise

/-- The account of the test at 15 is inferred from the same two
encounters. The further question at 9 requires no additional facts. -/
theorem inherited :
    RationalSources.From ConsequentIdeasTests.facts (query 0) ∧
    ¬ RationalSources.From ConsequentIdeasTests.facts (query 1) := by
  refine ⟨ReasonEnd.transmitted ground operation
    (j := 0) (RationalSources.factor.mp RationalSourcesTests.current)
    (ConsequentIdeasTests.expressed 0) adequate fromPremise,?_⟩
  exact fun yes => ConsequentIdeasTests.hiddenTest.2.2.2.2.2
    (RationalSources.origin RationalSourcesTests.original yes)

/-- Missing support for this exercise does not entail that there
is a live comparison in which the first idea lacks that answer. -/
theorem onlyProbe :
    ¬ without history mechanism 15 observer.now 16 0 ∧
    ∀ v, loop.present 15 v 0 → value history mechanism 15 0 v := by
  exact ⟨no,fun v live => by rw [actual]; exact live⟩

def prize (e : Prop) (a : Nat → Prop) := e ∧ a 0

theorem conditional : ReasonEnd.monotone panel prize :=
  fun _ _ _ more yes => ⟨yes.1,more 0 rfl yes.2⟩

def nights (b : Bool) : W := (true, if b then 1 else 0)

theorem live (b) : loop.present 15 (nights b) 0 := .inr ⟨rfl,Nat.zero_le _⟩

/-- These two performances share the exercise of the same route.
The prize can still decide the verdict, even though removing its
alleged source leaves every answer unaltered. -/
theorem ulterior :
    (∃ y j, route loop out 15 y j ∧ ∀ a (judge : Prop → (Nat → Prop) → Prop),
      judge (indefinite loop ExternalDestructionTests.profile history mechanism out
        15 y j (nights true)) a ↔
      judge (indefinite loop ExternalDestructionTests.profile history mechanism out
        15 y j (nights false)) a) ∧
    ReasonEnd.monotone panel prize ∧
    prize True (fun k => value history mechanism 15 k observer.now) ∧
    ¬ prize False (without history mechanism 15 observer.now 14) ∧
    (∀ k, without history mechanism 15 observer.now 14 k =
      value history mechanism 15 k observer.now) ∧
    ¬ (∀ e d a b, prize e a → ¬ prize d b → ∃ j, panel j ∧ a j ∧ ¬ b j) := by
  refine ⟨standing ground operation AwareEffortTests.laws nights live,
    conditional,⟨trivial,yes⟩,fun bad => bad.1,?_,?_⟩
  · intro k
    simp [without,value,mechanism]
  intro all
  exact ((comparison panel prize).mp all).2 (fun _ => True) True False ⟨trivial,trivial⟩ |>.1

/-- No external goal is needed to defeat the inference if fewer
available answers are preferred. -/
theorem less :
    let judge : Prop → (Nat → Prop) → Prop := fun _ a => ¬ a 1
    (∀ a e d, judge e a → judge d a) ∧
    ¬ ReasonEnd.monotone (fun _ => True) judge := by
  intro judge
  exact ⟨fun _ _ _ yes => yes,fun more =>
    more True (fun _ => False) (fun _ => True) (fun _ _ _ => trivial) id trivial⟩

end Ethica.Proofs.IV.ReasonEndTests
