import Ethica.Proofs.CertainValue
import Ethica.Proofs.ReasonEndTests
import Ethica.Proofs.CertaintyTests

namespace Ethica.Proofs.IV.CertainValueTests

open I II III III.OriginOfAction III.AwareEffortTests II.Certainty
open II.ConstitutiveAnswerTests (observer book fit target)
open II.DurationKnowledgeTests II.ExternalDurationTests II.EncounterJudgment
open II.ConsequentIdeasTests (facts)
open GuidedLifeTests RationalSources ReasonEnd ReasonEndTests

theorem usingBoth : From facts fact := by
  apply factor.mpr
  exact ⟨fun packet => packet true = true,fun w => propext (reading w).symm⟩

/-- A specified change of circumstances switches off the
availability on which the current exercise depends. -/
def outage (u v : W) := u.1 = true ∧ v.1 = false

def question (bad : Bool) :=
  CertainValue.appraisal history mechanism 15 16 verdict True outage bad

theorem actualQuestion (bad : Bool) : question bad = target := by
  funext w
  apply propext
  refine ⟨fun hit => (reading w).mp (Eq.mp (actual 15 0 w) hit.1),fun on => ?_⟩
  refine ⟨Eq.mpr (actual 15 0 w) ((reading w).mpr on),?_,fun _ => ?_⟩
  · simp [verdict,without,mechanism]
  refine ⟨(false,0),⟨on,rfl⟩,?_⟩
  change ¬ value history mechanism 15 0 (false,0)
  rw [actual]
  simp [clock]

/-- Both questions have the full certificate from II.43.
Apply IV.27 with the two prior readings from II.38–39. -/
theorem integrated (bad : Bool) :
    Certain observer 3 book (alone false) CertaintyTests.answer (question bad) ∧
    (∀ (a : Form.Display observer) n,
      a.knowsAgain (right observer CertaintyTests.answer (question bad)) n observer.now) ∧
    frame.cause 16 15 ∧ clear observer history mechanism 16 0 ∧
    SelfPreservation.effort loop history mechanism out 15 observer.now 0 ∧
    (bad = true → ∃ v, outage observer.now v ∧ ¬ value history mechanism 15 0 v ∧
      value history mechanism 16 0 observer.now ≠ value history mechanism 16 0 v) := by
  have cert : Certain observer 3 book (alone false) CertaintyTests.answer (question bad) := by
    rw [actualQuestion]
    exact CertaintyTests.integrated.1
  have accepted : ¬ book.excluded (alone false)
      (fun w => question bad w = CertaintyTests.answer (view observer observer.now)) observer.now := by
    rw [actualQuestion]
    exact CertaintyTests.openAnswer false
  have stable : bad = true → ∀ u v, fact u = fact v → ∀ d, outage u d ↔ outage v d := by
    intro _ u v eq d
    exact and_congr ((reading u).symm.trans (eq.to_iff.trans (reading v))) Iff.rfl
  obtain ⟨again,⟨_,rfl,_,_,_,effort,cause,k,edge,clear⟩,risk⟩ :=
    p27 (z := 16) (e := True) ground operation AwareEffortTests.laws present
      RationalSourcesTests.original usingBoth tests more stable fit (keys := (· = false))
      (fun _ eq => eq) CertaintyTests.access CertaintyTests.answer rfl accepted
  have key : k = 0 := edge.2.2
  subst k
  refine ⟨cert,again,cause,clear,effort,fun test => ?_⟩
  obtain ⟨v,_,possible,rfl,_,no,_,_,y,l,used,diff⟩ := risk test
  have who : y = 16 := used.2.1
  have what : l = 0 := used.2.2
  subst y l
  exact ⟨v,possible,no,diff⟩

/-- The causal account of the current good is unchanged. If
possible disturbances depend on an unobserved duration, the
judgment of risk can be true here and fail in the same view. -/
def conditionalOutage (u v : W) := outage u v ∧ u.2 = 0

def hidden :=
  CertainValue.appraisal history mechanism 15 16 verdict True conditionalOutage true

theorem unknown :
    hidden observer.now ∧ ¬ From facts hidden ∧
    ∀ a : Form.Display observer, ∀ n,
      ¬ a.knowsAgain (right observer CertaintyTests.answer hidden) n observer.now := by
  have known : question true observer.now := Eq.mpr (congrFun (actualQuestion true) _) rfl
  obtain ⟨v,possible,loss⟩ := known.2.2 rfl
  have yes : hidden observer.now :=
    ⟨known.1,known.2.1,fun _ => ⟨v,⟨possible,rfl⟩,loss⟩⟩
  have no : ¬ hidden (true,1) := by
    intro bad
    obtain ⟨_,⟨_,absurd⟩,_⟩ := bad.2.2 rfl
    cases absurd
  have unsettled : ¬ Profiles.Settled (view observer) hidden observer.now :=
    fun stable => no (Eq.mp (stable (true,1) rfl) yes)
  exact ⟨yes,fun path => unsettled (origin RationalSourcesTests.original path).settled,
    fun a n sure => unsettled ((reflectionIff a _ _ n _).mp sure).2⟩

/-- A benefit for another activity can be known with precisely
the same certainty. Input 8 sustains response 7, yet its removal
does nothing to the constitutive act 15. -/
def elsewhere :=
  CertainValue.appraisal history mechanism 7 8 verdict True outage false

theorem differentEnd :
    Certain observer 3 book (alone false) CertaintyTests.answer elsewhere ∧
    elsewhere observer.now ∧ ¬ frame.cause 8 15 ∧
    ∀ k, value history mechanism 15 k observer.now =
      without history mechanism 15 observer.now 8 k := by
  have eq : elsewhere = target := by
    funext w
    apply propext
    refine ⟨fun yes => ?_,fun on => ?_⟩
    · have flag := Eq.mp (actual 7 0 w) yes.1
      exact (Or.resolve_left flag (by decide)).1
    refine ⟨Eq.mpr (actual 7 0 w) (.inr ⟨on, Nat.zero_le _⟩),?_,by intro eq; cases eq⟩
    simp [verdict,without,mechanism]
  rw [eq]
  refine ⟨CertaintyTests.integrated.1,rfl,?_,fun k => ?_⟩
  · rintro (zero | ⟨_,next | larger⟩) <;> simp_all
  simp [value,without,mechanism]

end Ethica.Proofs.IV.CertainValueTests
