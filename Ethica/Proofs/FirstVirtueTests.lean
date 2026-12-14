import Ethica.Proofs.FirstVirtue
import Ethica.Proofs.SelfPreservationTests

namespace Ethica.Proofs.IV.FirstVirtueTests

open I II III PartIII III.ActualEssence III.ExternalDestructionTests III.SustainingTests
open II.DurationKnowledgeTests II.ExternalDurationTests III.ActualEssenceTests
open SelfPreservation SelfPreservationTests FirstVirtue

abbrev strivingAt := striving assisted history mechanism (send true) 3
abbrev powerAt (self : W → Nat) := own assisted history mechanism 3 self

theorem controlled (v : W) (here : assisted.present 3 v 0) (k : Nat)
    (_ : effort assisted history mechanism (send true) 3 v k) :
    SelfPreservation.controls assisted history mechanism 3 (reserve 3) v k := by
  obtain ⟨b,t⟩ := v
  have eq : b = true := on here
  subst b
  exact fixed t k

theorem full (n : Nat) :
    same assisted 3 (powerAt (reserve 3)) (true,n) =
      same assisted 3 strivingAt (true,n) ∧
    ¬ Earlier (same assisted 3 (powerAt (reserve 3)) (true,n))
      (same assisted 3 strivingAt (true,n)) ∧
    ∀ k, powerAt (reserve 3) (true,n) k ↔ k ≤ n := by
  obtain ⟨eq,none,read,_⟩ := IV.p22 ground operation (laws true) back
    (reserve 3) controlled (alive n)
  exact ⟨eq,none,fun k => (read k).trans (succeeds n k)⟩

theorem onlyBasis (n : Nat) :
    (∀ C, FirstVirtue.first assisted 3 (powerAt (reserve 3)) (true,n) C ↔
      C = same assisted 3 strivingAt (true,n)) ∧
    ∀ v, same assisted 3 strivingAt (true,n) v →
      powerAt (reserve 3) v 0 ∧ effort assisted history mechanism (send true) 3 v 0 :=
  FirstVirtue.corollary ground operation (laws true) back (reserve 3)
    controlled (alive n) (records 0)

/-- The description used to test indefinite duration identifies
the subject across changes in its reserve. It retains one real
power, and now its entire virtue profile is strictly earlier. -/
theorem coarse :
    powerAt (profile 3) (true,0) 0 ∧
    Earlier (same assisted 3 (powerAt (profile 3)) (true,0))
      (same assisted 3 strivingAt (true,0)) ∧
    ¬ FirstVirtue.stable assisted history mechanism 3 (profile 3) := by
  have forgotten : ∀ w, powerAt (profile 3) (true,0) = powerAt (profile 3) w :=
    fun _ => invariant _ rfl
  have diff : strivingAt (true,0) ≠ strivingAt (true,1) :=
    mt (ActualEssenceTests.recover _ _ (alive 0) (alive 1)).mp (by decide)
  refine ⟨(thin 0 0).mpr rfl,⟨fun u h => ⟨h.1,forgotten u⟩,
    (true,1),⟨alive 1,forgotten _⟩,fun h => diff h.2⟩,?_⟩
  intro stable
  have eq := (sameIff ground operation (laws true) back _).mpr stable _ (alive 0)
  have hit : same assisted 3 (powerAt (profile 3)) (true,0) (true,1) :=
    ⟨alive 1,forgotten _⟩
  unfold powerAt at hit
  rw [eq] at hit
  exact diff hit.2

/-- Even under the adequate description, an individual virtue
can be less informative. Having a reserve for one more day admits
both a one-day and a two-day reserve but excludes no reserve. -/
theorem part :
    powerAt (reserve 3) (true,1) 1 ∧ ¬ powerAt (reserve 3) (true,0) 1 ∧
    Earlier (same assisted 3 (fun w => powerAt (reserve 3) w 1) (true,1))
      (same assisted 3 strivingAt (true,1)) := by
  have yes := (full 1).2.2 1
  refine ⟨yes.mpr (by decide),mt ((full 0).2.2 1).mp (by decide),?_,?_⟩
  · intro w sameAct
    rw [← (full 1).1] at sameAct
    exact ⟨sameAct.1,congrFun sameAct.2 1⟩
  refine ⟨(true,2),⟨alive 2,propext (iff_of_true (yes.mpr (by decide))
    (((full 2).2.2 1).mpr (by decide)))⟩,fun sameAct => ?_⟩
  exact (by decide : (1 : Nat) ≠ 2)
    ((ActualEssenceTests.recover _ _ (alive 1) (alive 2)).mp sameAct.2)

end Ethica.Proofs.IV.FirstVirtueTests
