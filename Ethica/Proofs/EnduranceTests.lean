import Ethica.Proofs.Endurance
import Ethica.Proofs.SelfPreservationTests

namespace Ethica.Proofs.IV.EnduranceTests

open I II III PartIII III.ActualEssence III.ExternalDestructionTests III.SustainingTests
open II.DurationKnowledgeTests II.ExternalDurationTests III.ActualEssenceTests
open SelfPreservation SelfPreservationTests

/-- The disposition records full pairs of dates. It never
identifies the live history, even at the smallest reserve. -/
def band (w : W) := w.2 / 2

theorem range (n : Nat) :
    band (true,2*n) = band (true,2*n+1) ∧
    (∀ k, credit band (true,n) k ↔ k ≤ 2*(n/2)) := by
  constructor
  · simp [band]
    omega
  intro k
  unfold SelfPreservationTests.credit
  rw [Endurance.test ground operation (laws true) band back records]
  constructor
  · intro all
    have eq : band (true,n) = band (true,2*(n/2)) := by simp [band]
    exact (budget (alive _) _).mp (all _ (alive _) eq)
  intro le v live same
  apply (budget live _).mpr
  change n / 2 = v.2 / 2 at same
  omega

/-- An extra exercise can be credited even though the last
affirmative response still relies on external circumstances. -/
theorem newCredit :
    moreWays (credit band (true,1)) (credit band (true,3)) ∧
    work (true,3) 3 ∧ ¬ credit band (true,3) 3 ∧
    ¬ SelfPreservation.controls assisted history mechanism 3 band (true,3) 3 := by
  have missing : ¬ credit band (true,3) 3 := mt ((range 3).2 3).mp (by decide)
  have actual := (succeeds 3 3).mpr (by decide)
  refine ⟨?_,actual,missing,fun all => missing (supported ground operation _ (back _) actual all)⟩
  exact (Endurance.increase ground operation (laws true) band back records).mpr
    ⟨2,(true,0),alive _,rfl,mt (budget (alive 0) 2).mp (by decide),
      (Endurance.test ground operation (laws true) band back records _ _).mp
        (((range 3).2 2).mpr (by decide))⟩

theorem unchanged :
    assisted.present 3 (true,3) 3 ∧ ¬ assisted.present 3 (true,2) 3 ∧
    credit band (true,2) = credit band (true,3) := by
  refine ⟨(budget (alive _) _).mpr (by decide),mt (budget (alive 2) 3).mp (by decide),?_⟩
  funext k
  exact propext (((range 2).2 k).trans ((range 3).2 k).symm)

theorem arbitrary :
    (∀ n, ∃ v, profile 3 start = profile 3 v ∧ assisted.present 3 v 0 ∧ Fits (work v) (n+1)) ∧
    ∀ v, profile 3 start = profile 3 v → ¬ Fits (credit (profile 3) v) 2 :=
  Endurance.indefinite ground operation (laws true) back records (alive 0)
    (mt (budget (alive 0) 1).mp (by decide))

end Ethica.Proofs.IV.EnduranceTests
