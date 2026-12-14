import Ethica.Proofs.TemporalAffects
import Ethica.Proofs.AwarenessTests

namespace Ethica.Proofs.III.TemporalTests

open I I.Witness II.Tests V PartIII Affect

/-- Tomorrow's date has been associated with pain independently
of the object that still appears to the observer. -/
def deadline : Impressions Nat := fun n z =>
  n = 0 ∧ (z = .inl (.inr 1) ∨ z = .inr (negative 1))

def response := fun d =>
  stirred deadline 1 (dated 3 (II.Appears observer brief removed 1 3) d)

theorem dateMatters :
    II.Appears observer brief removed 1 3 ∧ response (some (-1)) = response none ∧
      response (some 1) (negative 1) ∧ ¬ response none (negative 1) := by
  have clear (j : Nat) (le : j ≤ 1) : ¬ removed (0+j) 3 := fun no => by
    have := no.1
    omega
  obtain ⟨_, isolated, datedEq⟩ := recalledDate (m := observer) ground (record := brief)
    (excluded := removed) (start := 0) (x := 3) (e := 2) ⟨rfl,rfl⟩ rfl
    ⟨contact.own 2 rfl, Or.inr ⟨by decide, Or.inl rfl⟩⟩ 1 clear deadline
  refine ⟨lingeringImage.1, (datedEq (-1)).mpr ?_, ?_, ?_⟩
  · rintro a ⟨k, _, ⟨_, diff | diff⟩, _⟩ <;> cases diff
  · exact (dateEffect deadline 1 3 _ (some 1) _).mpr
      (Or.inr ⟨1, rfl, 0, by decide, ⟨rfl, Or.inl rfl⟩, rfl, Or.inr rfl⟩)
  · change response none = paired deadline 1 (.inl 3) at isolated
    rw [isolated]
    rintro ⟨k, _, ⟨_, diff | diff⟩, _⟩ <;> cases diff

open StrivingTests

/-- The same recalled forecast can accompany doubt or certainty.
Only the doubtful case fits the reading of hope or fear. -/
theorem contrast (x : Nat) (outcome : Bool) :
    ∃ h n, anticipation confused experience.here 1 outcome h n (fun y => y = x) ∧
      ¬ anticipation clear experience.here 1 outcome h n (fun y => y = x) ∧
      ¬ anticipation confused experience.here 1 outcome h n (fun _ => False) := by
  obtain ⟨h, n, openCase, without, _⟩ :=
    (recalledForecast confused experience.here 1 x outcome).mpr ⟨by decide, bothConditions.2.2.2.2.2.2⟩
  exact ⟨h, n, openCase, certain clear experience.here (bothConditions.1 _) _ _ _ _ _, without⟩

end Ethica.Proofs.III.TemporalTests
