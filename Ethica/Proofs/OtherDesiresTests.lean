import Ethica.Proofs.OtherDesires
import Ethica.Proofs.WeakerDesireTests

namespace Ethica.Proofs.IV.OtherDesiresTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImageTests
open III.StrengthOfDesireTests
open TruthAndForceTests (first mid last six)
open OtherDesires
open WeakerDesireTests (pressure sixOnly)

theorem one : Capacity (OtherDesires.rival circuit (means false) 3 2) 1 := by
  refine ⟨many circuit (means false) mid grow32 (fun _ => 5)
    (fun _ => (at3 5).mpr rfl) (fun _ => ⟨4,last,?_⟩)
    (fun _ => useful false _) (fun _ => WeakerDesireTests.pressure false)
    (fun _ e hit => ?_) (fun _ e hit => CounteringAffectTests.pressure e hit.1)
    (fun ⦃_ _⦄ _ => Subsingleton.elim _ _),fun _ => OtherDesires.bound circuit (means false) cap3⟩
  · simp [account,d,stage,acts,o]
  · rw [sixOnly e hit]
    exact (by decide : (8 : Nat) ≠ 7)

theorem seven : OtherDesires.rival circuit (means false) 3 2 7 := by
  obtain ⟨family,yes,_⟩ := one.1
  have hit := yes 0
  obtain ⟨_,_,_,_,_,_,e,on,_,_,eq⟩ := yes 0
  rw [(at3 e).mp on] at eq
  change 7 = family 0 at eq
  rw [eq]
  exact hit

theorem merged : Capacity (OtherDesires.rival circuit (means true) 3 2) 0 := by
  apply CapacityTests.empty
  rintro u ⟨separate,_,_,_,_,_,e,on,_,_,eq⟩
  apply separate
  rw [← eq]
  exact (WeakerDesireTests.scenario true).2.2.2.1

theorem exposed :
    ∃ t, circuit.wants (means false) 2 t false 7 ∧
      d.event t 1 7 ∧ CounteringAffect.checked circuit 3 2 t true ∧
      WeakerDesire.extinguished circuit (means false) 3 2 t := by
  obtain ⟨t,trial,want,event,off,ends⟩ := quench circuit (means false) first mid seven
  exact ⟨t,want,event,off,ends (fun e on => (at2 e).mpr on.1)⟩

theorem transparent :
    ¬ (∀ v, circuit.Trial v → ∀ e, body d account panel 3 e → circuit.calls 2 v false e →
      ActiveLimit.alternatives circuit v e) := by
  intro ways
  obtain ⟨t,e,_,_,_,v,same,diff⟩ := passive circuit (means false) mid seven ways
  exact diff (ActiveJoy.exactView circuit t e (fun _ eq => eq) v same)

end Ethica.Proofs.IV.OtherDesiresTests
