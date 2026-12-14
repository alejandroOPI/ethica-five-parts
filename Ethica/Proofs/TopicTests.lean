import Ethica.Proofs.DesireKinds
import Ethica.Proofs.ExtremesTests
import Ethica.Proofs.PerfectionTests
import Ethica.Proofs.PowerTests

namespace Ethica.Proofs.V.TopicTests

open I I.Witness III.StrivingTests

def question (_ : Unit) := PerfectionTests.twoBodies

theorem firstGain {T Move N : Type} {l : III.Life contest T Move}
    {o : Order frame Bool Nat} (d : III.Dynamics l o N)
    (different : d.essence 1 ≠ d.essence 2) :
    IV.extendsPower (particular d question III.blank) (particular d question id) := by
  have known (k) : particular d question id k :=
    fun _ _ eq => congrArg (fun u => d.essence (question k u)) eq
  exact ⟨fun k _ => known k,(),known (),fun old => different (old false true rfl)⟩

/-- Reuse the solitary response in the IV.56 training example.
Only 1 claims a position alone, so 2 and 3 coincide in all offered
settings. The tested pair 1 and 2 remains distinguishable. -/
noncomputable def alone := III.Desire.redirect IV.ExtremesTests.selective (fun _ => none)

theorem restricted :
    ¬ separatesActual alone ∧ separatesOn alone question ∧
    IV.extendsPower (particular alone question III.blank) (particular alone question id) ∧
    ∀ w, IV.extendsPower (exercisedAnswer alone question 0 w III.blank)
      (exercisedAnswer alone question 0 w id) := by
  have localTest : separatesOn alone question := by
    intro k s t same
    have eq := congrFun same none
    cases s <;> cases t <;> first | rfl | cases eq
  have gain := firstGain alone (by exact (by decide : (1 : Nat) ≠ 2))
  obtain ⟨g,r⟩ := root ground
  rw [only r.1.1.1] at r
  exact ⟨fun test => (by decide : (2 : Nat) ≠ 3) (test 2 3 rfl),localTest,gain,
    fun w => (exercisedGrowth alone question ground IV.VirtueKnowledgeTests.embodied.real
      localTest r _ _ w).mp gain⟩

/-- Keep precisely the same prescriptions as in III.7, but use
the existing I.35 order where 1 cannot act. -/
def sleeping : III.Dynamics living PowerTests.selective Nat where
  essence := play.essence
  response := play.response
  perform := play.perform
  nature := play.nature
  internal w x a act := play.internal w x a act.2

theorem dormant :
    IV.extendsPower (IV.manifestation sleeping 0 question III.blank)
      (IV.manifestation sleeping 0 question id) ∧
    (∀ w, ∃ a, I.Determines PowerTests.selective.history w 0 2 a) ∧
    ∀ w, ¬ exercisedAnswer sleeping question 0 w id () := by
  have localTest : separatesOn sleeping question :=
    fun _ _ _ same => congrArg Prod.fst (congrFun same none)
  have gain := firstGain sleeping (by exact (by decide : (1 : Nat) ≠ 2))
  refine ⟨(p24 sleeping question localTest divine _ _).mp gain,fun w =>
    ⟨3,⟨by decide,rfl⟩,.inl rfl⟩,?_⟩
  intro w known
  obtain ⟨a,hit,_⟩ := known false
  exact PowerTests.dormant.2.2.2.2.2.2 ⟨w,a,hit.1⟩

end Ethica.Proofs.V.TopicTests
